//! Threads for the reference interpreter.
//!
//! One thread runs at a time, and which one is decided here, so a run is determined by the
//! program and a seed. Without a seed a thread runs until it waits; with one, it may also be
//! interrupted at any memory access and at any operation of this file, which explores orders
//! that are rare on a machine. `Par` makes its calls in order in the thread that reaches it.
//!
//! Each thread of the program is one of the host, because the interpreter recurses. They
//! pass a mutex along: the one whose turn it is holds it.
//!
//! With a [`Plan`] (`schedule.rs`) that decides instead, and a thread only gives its turn away where the plan is asked:
//! before an operation that others can notice, and when it waits.

use crate::interp::{Sent, State};
use crate::schedule::{call_of, Op, Places, Plan, What};
use crate::BackendError;
use std::collections::VecDeque;
use std::sync::{Mutex, MutexGuard, PoisonError};

/// Which threads there are and what each waits for. Part of the interpreter's state.
#[derive(Default)]
pub(crate) struct Threads {
    /// The thread whose turn it is.
    current: usize,
    /// How many were started, `main` included.
    count: usize,
    ready: VecDeque<usize>,
    /// Threads that sleep, in the order in which they came.
    sleeping: Vec<Sleeper>,
    /// Threads that want the lock at an address.
    blocked: Vec<(i64, usize)>,
    /// `main` has returned, or the program ended otherwise.
    over: bool,
    /// The state of the generator that decides when to interrupt; 0: never.
    pub(crate) seed: u64,
    /// Accesses until the next interruption.
    left: u32,
    pub(crate) plan: Option<Box<Plan>>,
    /// The threads of the host, once they wait for a turn.
    hosts: Vec<Option<std::thread::Thread>>,
}

/// A thread that sleeps until it is woken at the address `at`, or the time `until` of the world's
/// monotonic clock has come.
pub(crate) struct Sleeper {
    at: i64,
    pub(crate) thread: usize,
    pub(crate) until: Option<i64>,
}

/// An address at which nobody is woken.
const NOWHERE: i64 = i64::MIN;

/// Why a thread stops before its function returned.
pub(crate) enum Stop {
    Over,
    Error(BackendError),
}

/// What the threads of one run share.
pub(crate) struct Shared<'s, 'h> {
    pub(crate) state: &'s Mutex<State<'h>>,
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
        state.threads.notify();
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
        match &mut t.plan {
            Some(p) => p.started(),
            None => t.ready.push_back(t.count - 1),
        }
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
        self.threads.notify();
    }

    pub(crate) fn me(&self) -> usize {
        match self {
            Turn::Alone(_) => 0,
            Turn::Shared { me, .. } => *me,
        }
    }

    fn wait_for_turn(&mut self) -> Result<(), Stop> {
        let Turn::Shared { shared, guard, me } = self else { return Ok(()) };
        let mut g = guard.take().expect("the turn of this thread");
        let gone = |t: &Threads| t.over || t.plan.as_ref().is_some_and(|p| p.taken_back(*me));
        while g.threads.current != *me && !gone(&g.threads) {
            g.threads.wait(*me);
            drop(g);
            std::thread::park();
            g = lock(shared.state);
        }
        let over = gone(&g.threads);
        *guard = Some(g);
        if over {
            return Err(Stop::Over);
        }
        Ok(())
    }

    /// Gives the turn to the next thread that can run, and waits for the next one of its own.
    fn switch(&mut self) -> Result<(), Stop> {
        let next = self.next()?;
        if self.threads.plan.is_some() && next == self.me() {
            return Ok(());
        }
        self.threads.current = next;
        self.threads.notify();
        self.wait_for_turn()
    }

    /// The function of this thread has returned.
    pub(crate) fn end(mut self, result: Option<Sent>) -> Result<(), Stop> {
        let me = self.me();
        if let Some(p) = &mut self.threads.plan {
            p.over(me, result);
            self.wake(call_of(me), i64::MAX)?;
        }
        self.threads.current = self.next()?;
        self.threads.notify();
        Ok(())
    }

    /// May interrupt this thread, when there is a seed.
    pub(crate) fn preempt(&mut self) -> Result<(), Stop> {
        let t = &mut self.threads;
        if t.seed == 0 || t.count < 2 || t.plan.is_some() {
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
        if self.word(addr) != 0 {
            match &self.threads.plan {
                // `main` has returned and keeps it.
                Some(p) if p.closing() => return self.wait_at(NOWHERE, -1),
                Some(_) => return Err(Stop::Error(BackendError::runtime("a lock is held by a thread that gave its turn away"))),
                None => {}
            }
        }
        while self.word(addr) != 0 {
            let me = self.me();
            self.threads.blocked.push((addr, me));
            self.set_word(addr, 2);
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

    /// The next thread that can run. When all wait, time passes until the first limit of one.
    fn next(&mut self) -> Result<usize, Stop> {
        let me = self.me();
        let (threads, world) = self.threads_and_world();
        if let Some(p) = &mut threads.plan {
            return p.next(me, &mut threads.sleeping, world).map_err(Stop::Error);
        }
        if let Some(t) = threads.pick() {
            return Ok(t);
        }
        let limits = threads.sleeping.iter().enumerate().filter_map(|(i, s)| Some((i, s.until?)));
        let Some((i, until)) = limits.min_by_key(|(_, t)| *t) else {
            return Err(Stop::Error(BackendError::runtime("every thread waits for another one: the program would never end")));
        };
        world.pass_until(until);
        Ok(threads.sleeping.remove(i).thread)
    }

    pub(crate) fn sleep(&mut self, addr: i64, seen: i64, ns: i64) -> Result<(), Stop> {
        self.preempt()?;
        if self.word(addr) != seen as u32 {
            return Ok(());
        }
        // It only looks, and is not to come after all that others can do.
        if ns == 0 {
            if self.threads.plan.is_some() {
                return Ok(());
            }
            let me = self.me();
            self.threads.ready.push_back(me);
            return self.switch();
        }
        self.wait_at(addr, ns)
    }

    fn wait_at(&mut self, at: i64, ns: i64) -> Result<(), Stop> {
        let thread = self.me();
        let until = (ns >= 0).then(|| self.world_mut().monotonic().saturating_add(ns));
        self.threads.sleeping.push(Sleeper { at, thread, until });
        if let Some(p) = &mut self.threads.plan {
            p.waits(thread);
        }
        self.switch()
    }

    pub(crate) fn wake(&mut self, addr: i64, count: i64) -> Result<(), Stop> {
        let t = &mut self.threads;
        let mut left = count;
        t.sleeping.retain(|s| {
            let chosen = s.at == addr && left > 0;
            if chosen {
                left -= 1;
                match &mut t.plan {
                    Some(p) => p.woken(s.thread),
                    None => t.ready.push_back(s.thread),
                }
            }
            !chosen
        });
        self.preempt()
    }

    // With a plan

    /// Before an operation that other threads can notice: another one may go first.
    pub(crate) fn before(&mut self, op: Op) -> Result<(), Stop> {
        let me = self.me();
        if let Some(p) = &mut self.threads.plan {
            p.before(me, op);
            if !op.alone() {
                self.switch()?;
            }
        }
        Ok(())
    }

    /// If this thread waits next, then in `op`.
    pub(crate) fn waits_in(&mut self, op: Op) {
        let me = self.me();
        if let Some(p) = &mut self.threads.plan {
            p.waits_in(me, op);
        }
    }

    /// Something that happened, for the report.
    pub(crate) fn note(&mut self, what: What) {
        let me = self.me();
        if let Some(p) = &mut self.threads.plan {
            p.note(me, what);
        }
    }

    /// Sleeps for `ns`, which lets the others run.
    pub(crate) fn rest(&mut self, ns: i64) -> Result<(), Stop> {
        self.wait_at(NOWHERE, ns.max(0))
    }

    /// The number of a thread that is about to start with a call of a `par let`, if nobody else begins it before.
    pub(crate) fn offer(&mut self, places: Places) -> usize {
        let (me, t) = (self.me(), self.start());
        if let Some(p) = &mut self.threads.plan {
            p.offered(me, places);
        }
        t
    }

    /// The result of the call that was offered as the thread `t`, or `None` when this thread is to run it itself.
    pub(crate) fn take_back(&mut self, t: usize, places: Places) -> Result<Option<Sent>, Stop> {
        self.before(Op { object: call_of(t), site: places[0], places, ..Op::NONE })?;
        loop {
            let Some(p) = &mut self.threads.plan else { return Ok(None) };
            if p.take_back(t) {
                self.threads.unpark(t);
                return Ok(None);
            }
            if p.is_over(t) {
                return Ok(p.result(t));
            }
            self.wait_at(call_of(t), -1)?;
        }
    }

    /// `main` has returned: the others go on until they wait.
    pub(crate) fn close(&mut self) -> Result<(), Stop> {
        if let Some(p) = &mut self.threads.plan {
            p.close();
            self.switch()?;
        }
        Ok(())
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

    /// The thread `me` waits for its turn.
    fn wait(&mut self, me: usize) {
        if self.hosts.len() <= me {
            self.hosts.resize(me + 1, None);
        }
        if self.hosts[me].is_none() {
            self.hosts[me] = Some(std::thread::current());
        }
    }

    fn unpark(&self, t: usize) {
        if let Some(Some(host)) = self.hosts.get(t) {
            host.unpark();
        }
    }

    /// Tells the thread whose turn it is, or all when the program is over.
    fn notify(&self) {
        if self.over {
            self.hosts.iter().flatten().for_each(std::thread::Thread::unpark);
        } else {
            self.unpark(self.current);
        }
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
