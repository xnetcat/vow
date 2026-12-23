//! Threads for the reference interpreter.
//!
//! One thread runs at a time, and which one is decided here, so a run is determined by the
//! program and a seed. Without a seed a thread runs until it waits; with one, it may also be
//! interrupted at any memory access and at any operation of this file, which explores orders
//! that are rare on a machine. `Par` makes its calls in order in the thread that reaches it.
//!
//! Each thread of the program is one of the host, because the interpreter recurses. They
//! pass a mutex along: the one whose turn it is holds it.

use crate::interp::State;
use crate::BackendError;
use std::collections::VecDeque;
use std::sync::{Condvar, Mutex, MutexGuard, PoisonError};

/// Which threads there are and what each waits for. Part of the interpreter's state.
#[derive(Default)]
pub(crate) struct Threads {
    /// The thread whose turn it is.
    current: usize,
    /// How many were started, `main` included.
    count: usize,
    ready: VecDeque<usize>,
    /// Threads that sleep at an address, in the order in which they came.
    sleeping: Vec<(i64, usize)>,
    /// Threads that want the lock at an address.
    blocked: Vec<(i64, usize)>,
    /// `main` has returned, or the program ended otherwise.
    over: bool,
    /// The state of the generator that decides when to interrupt; 0: never.
    pub(crate) seed: u64,
    /// Accesses until the next interruption.
    left: u32,
}

/// Why a thread stops before its function returned.
pub(crate) enum Stop {
    Over,
    Error(BackendError),
}

/// What the threads of one run share.
pub(crate) struct Shared<'s, 'h> {
    pub(crate) state: &'s Mutex<State<'h>>,
    pub(crate) turn: &'s Condvar,
}

impl Clone for Shared<'_, '_> {
    fn clone(&self) -> Self {
        *self
    }
}

impl Copy for Shared<'_, '_> {}

impl<'h> Shared<'_, 'h> {
    /// Ends the program from a thread that has no turn.
    pub(crate) fn over(&self, mut state: MutexGuard<'_, State<'h>>) {
        state.threads.over = true;
        self.turn.notify_all();
    }
}

/// Access to the state for the thread whose turn it is.
pub(crate) enum Turn<'s, 'h> {
    /// The only thread there will be.
    Alone(&'s mut State<'h>),
    /// The guard is there except while [`switch`](Turn::switch) waits.
    Shared { shared: Shared<'s, 'h>, guard: Option<MutexGuard<'s, State<'h>>>, me: usize },
}

impl<'h> std::ops::Deref for Turn<'_, 'h> {
    type Target = State<'h>;
    fn deref(&self) -> &State<'h> {
        match self {
            Turn::Alone(s) => s,
            Turn::Shared { guard, .. } => guard.as_ref().expect("the turn of this thread"),
        }
    }
}

impl std::ops::DerefMut for Turn<'_, '_> {
    fn deref_mut(&mut self) -> &mut Self::Target {
        match self {
            Turn::Alone(s) => s,
            Turn::Shared { guard, .. } => guard.as_mut().expect("the turn of this thread"),
        }
    }
}

impl<'s, 'h> Turn<'s, 'h> {
    /// `main`, which has the first turn.
    pub(crate) fn main(shared: Shared<'s, 'h>) -> Turn<'s, 'h> {
        let mut t = Turn::Shared { shared, guard: Some(lock(shared.state)), me: 0 };
        t.threads.count = 1;
        t
    }

    /// The number of a thread that is about to start.
    pub(crate) fn start(&mut self) -> usize {
        let t = &mut self.threads;
        t.count += 1;
        t.ready.push_back(t.count - 1);
        t.count - 1
    }

    /// The thread `me`, once it has a turn; `None` when the program ended before that.
    pub(crate) fn thread(shared: Shared<'s, 'h>, me: usize) -> Option<Turn<'s, 'h>> {
        let mut t = Turn::Shared { shared, guard: Some(lock(shared.state)), me };
        t.wait_for_turn().ok()?;
        Some(t)
    }

    pub(crate) fn others(&self) -> Option<Shared<'s, 'h>> {
        match self {
            Turn::Alone(_) => None,
            Turn::Shared { shared, .. } => Some(*shared),
        }
    }

    /// Ends the program: no thread gets another turn.
    pub(crate) fn finish(&mut self) {
        self.threads.over = true;
        self.notify();
    }

    fn notify(&self) {
        if let Turn::Shared { shared, .. } = self {
            shared.turn.notify_all();
        }
    }

    fn me(&self) -> usize {
        match self {
            Turn::Alone(_) => 0,
            Turn::Shared { me, .. } => *me,
        }
    }

    fn wait_for_turn(&mut self) -> Result<(), Stop> {
        let Turn::Shared { shared, guard, me } = self else { return Ok(()) };
        let mut g = guard.take().expect("the turn of this thread");
        while g.threads.current != *me && !g.threads.over {
            g = shared.turn.wait(g).unwrap_or_else(PoisonError::into_inner);
        }
        let over = g.threads.over;
        *guard = Some(g);
        if over {
            return Err(Stop::Over);
        }
        Ok(())
    }

    /// Gives the turn to the next thread that can run, and waits for the next one of its own.
    fn switch(&mut self) -> Result<(), Stop> {
        let next = self.threads.pick();
        let Some(next) = next else {
            return Err(Stop::Error(BackendError::runtime("every thread waits for another one: the program would never end")));
        };
        self.threads.current = next;
        self.notify();
        self.wait_for_turn()
    }

    /// The function of this thread has returned.
    pub(crate) fn end(mut self) -> Result<(), Stop> {
        match self.threads.pick() {
            Some(next) => {
                self.threads.current = next;
                self.notify();
                Ok(())
            }
            None => Err(Stop::Error(BackendError::runtime("every thread waits for another one: the program would never end"))),
        }
    }

    /// May interrupt this thread, when there is a seed.
    pub(crate) fn preempt(&mut self) -> Result<(), Stop> {
        let t = &mut self.threads;
        if t.seed == 0 || t.count < 2 {
            return Ok(());
        }
        if t.left > 0 {
            t.left -= 1;
            return Ok(());
        }
        // Mostly short runs, now and then a long one.
        t.left = match t.random() % 8 {
            0 => 0,
            1..5 => t.random() as u32 % 8,
            5 | 6 => t.random() as u32 % 64,
            _ => t.random() as u32 % 1024,
        };
        let me = self.me();
        self.threads.ready.push_back(me);
        self.switch()
    }

    pub(crate) fn lock(&mut self, addr: i64) -> Result<(), Stop> {
        self.preempt()?;
        while self.word(addr) != 0 {
            let me = self.me();
            self.threads.blocked.push((addr, me));
            self.switch()?;
        }
        self.set_word(addr, 1);
        Ok(())
    }

    pub(crate) fn unlock(&mut self, addr: i64) -> Result<(), Stop> {
        if self.word(addr) == 0 {
            return Err(Stop::Error(BackendError::runtime("a lock is given back that nobody holds")));
        }
        self.set_word(addr, 0);
        let t = &mut self.threads;
        t.blocked.retain(|(a, id)| {
            if *a == addr {
                t.ready.push_back(*id);
            }
            *a != addr
        });
        self.preempt()
    }

    pub(crate) fn sleep(&mut self, addr: i64, seen: i64) -> Result<(), Stop> {
        self.preempt()?;
        if self.word(addr) != seen as u32 {
            return Ok(());
        }
        let me = self.me();
        self.threads.sleeping.push((addr, me));
        self.switch()
    }

    pub(crate) fn wake(&mut self, addr: i64, count: i64) -> Result<(), Stop> {
        let t = &mut self.threads;
        let mut left = count;
        t.sleeping.retain(|(a, id)| {
            let chosen = *a == addr && left > 0;
            if chosen {
                left -= 1;
                t.ready.push_back(*id);
            }
            !chosen
        });
        self.preempt()
    }

    /// The low half of the word at `addr`, which the caller has checked.
    fn word(&self, addr: i64) -> u32 {
        let m = &self.memory[addr as usize..][..4];
        u32::from_le_bytes([m[0], m[1], m[2], m[3]])
    }

    fn set_word(&mut self, addr: i64, v: u32) {
        self.memory[addr as usize..][..4].copy_from_slice(&v.to_le_bytes());
    }
}

impl Threads {
    /// Before a run, whose threads are interrupted at random when `seed` is not 0.
    pub(crate) fn new(seed: u64) -> Threads {
        Threads { seed, ..Threads::default() }
    }

    /// The next thread that can run: the one that has waited longest, or any with a seed.
    fn pick(&mut self) -> Option<usize> {
        if self.seed == 0 || self.ready.is_empty() {
            return self.ready.pop_front();
        }
        let i = self.random() as usize % self.ready.len();
        self.ready.swap_remove_back(i)
    }

    /// xorshift64
    fn random(&mut self) -> u64 {
        self.seed ^= self.seed << 13;
        self.seed ^= self.seed >> 7;
        self.seed ^= self.seed << 17;
        self.seed >> 11
    }
}

fn lock<'s, 'h>(m: &'s Mutex<State<'h>>) -> MutexGuard<'s, State<'h>> {
    m.lock().unwrap_or_else(PoisonError::into_inner)
}
