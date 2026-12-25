//! Runs a program in many orders of its threads, each decided completely (`vow test --schedules`).
//!
//! A program that was lowered for this (`vow_lower::lower_schedules`) announces every operation that another thread
//! can notice: on a channel (a cell of `std/shared.vow` is one), on a token of `std/task.vow`, sleeping. One thread
//! runs at a time, and another one gets its turn only at these places. What one thread does in between nobody
//! else can see, because threads share nothing but channels, tokens and what cannot be changed (docs/THREADS.md), so
//! every result that some order on a machine has, one of these orders has. Every thread stops *before* its next
//! operation, so what it is going to do is known when one of them is chosen.
//!
//! The choices are a list of numbers: 0 goes on with the same thread, if it can and has not for long, and the same numbers
//! are the same run. Time is made up: it stands still while a thread can run, and jumps to the next limit when all
//! wait. When there is none either, the threads wait for ever, and [`End::Deadlock`] says for what.
//!
//! [`explore`] makes the choices in two ways, in turns:
//!
//! - **In all ways**, one after the other, without those that differ from one before only in the order of operations
//!   that have nothing to do with each other (sleep sets: Godefroid, *Partial-Order Methods for the Verification of
//!   Concurrent Systems*). When this comes to its end, all orders were tried.
//! - **At random with few changes**: each thread has a rank, the highest that can run does, and at a few places the one
//!   that runs gets the lowest (Burckhardt and others, *A Randomized Scheduler with Probabilistic Guarantees of
//!   Finding Bugs*). Most mistakes need one or two changes at the right places, and this finds those soon in a
//!   program that has far too many orders.

use std::time::{Duration, Instant};

use vow_ir::{Expr, FuncId, Program};

use crate::interp::{run_planned, Exit, Sent};
use crate::threads::Sleeper;
use crate::world::World;
use crate::BackendError;

/// The module of the imports with which a program announces what it does.
pub const MODULE: &str = "vow.schedule";
/// `at(site)`: the function that says so is at `site` of the user's code.
pub const AT: &str = "at";
/// `op(site, object, token)`: the operation comes next. `object` is the address of what it changes, or 0.
pub const OP: &str = "op";
/// `made(site, object)`: a channel or a token is new.
pub const MADE: &str = "made";

/// What an operation has to do with tokens. Stopping one stops others, so all count as one thing here.
pub const NO_TOKEN: i64 = 0;
pub const ASKS_TOKEN: i64 = 1;
pub const STOPS_TOKEN: i64 = 2;

/// The message of the interpreter when [`Limits::time`] is over.
pub(crate) const OUT_OF_TIME: &str = "out of time";

/// A thread that asked for a token so many times, while nobody did anything else, lets the others go first: it
/// waits for something, though it does not say so.
const PATIENCE: u32 = 100;

/// Calls that are not over yet, as far as the program announces them, the innermost first.
pub type Places = [Option<u32>; 3];

/// After so many operations in a row a thread is behind the others that can go on. No machine lets one wait for ever,
/// and a program may count on that: a thread that works until it is told to stop.
const TURN: u64 = 100;

/// An operation that other threads can notice.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Op {
    /// The numbers are those of the lowering, whose list says what is there.
    pub site: Option<u32>,
    /// Where the user's code is meanwhile: the innermost call first.
    pub places: Places,
    pub object: i64,
    pub token: i64,
}

impl Op {
    pub(crate) const NONE: Op = Op { site: None, places: [None; 3], object: 0, token: NO_TOKEN };

    /// Whether the two have the same effect in either order.
    fn free_of(&self, other: &Op) -> bool {
        let apart = self.object == 0 || self.object != other.object;
        apart && (self.token.max(other.token) != STOPS_TOKEN || self.token.min(other.token) == NO_TOKEN)
    }

    /// Whether no other thread can notice it.
    pub(crate) fn alone(&self) -> bool {
        self.object == 0 && self.token == NO_TOKEN
    }

    fn only_asks(&self) -> bool {
        self.object == 0 && self.token == ASKS_TOKEN
    }
}

/// Something that happened in a run.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Step {
    pub thread: usize,
    pub what: What,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum What {
    /// The thread does this. [`What::Waits`] follows when it cannot.
    Does(Op),
    Waits(Op),
    /// It goes on with what it waited in, and may have to wait again.
    GoesOn(Op),
    Makes(Op),
    Starts {
        thread: usize,
        places: Places,
    },
    /// It runs a call of a `par let` that was free for any thread to take, `whose` it is.
    Takes {
        from: usize,
    },
    Ends,
    /// All wait, so the time is now this many nanoseconds after the start.
    Time(i64),
}

/// A thread that waits for ever.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Waiting {
    pub thread: usize,
    pub op: Op,
}

/// How a run ended.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum End {
    Returned(i64),
    Aborted(i64),
    /// Every thread waits. `free`: calls of a `par let` that no thread has taken, which only helps where a processor
    /// has nothing else to do.
    Deadlock {
        waiting: Vec<Waiting>,
        free: usize,
    },
    /// It did more operations than [`Limits::steps`].
    Endless,
    /// It took longer than [`Limits::time`].
    Late,
    Error(String),
}

/// One run.
#[derive(Clone, Debug)]
pub struct Ran {
    pub end: End,
    pub output: Vec<u8>,
    /// The choices, without the zeros at the end.
    pub tape: Vec<u32>,
    /// How often a thread that could go on had to let another one go first.
    pub changes: u32,
    /// How many operations the threads did.
    pub length: u64,
    pub steps: Vec<Step>,
}

/// What one run may use.
#[derive(Clone, Copy, Debug)]
pub struct Limits {
    pub memory: i64,
    /// Calls.
    pub fuel: u64,
    /// Operations that others can notice.
    pub steps: u64,
    /// For a thread that does none of these and does not end either.
    pub time: Duration,
}

#[derive(Clone, Copy, Debug)]
pub struct Settings {
    /// The most orders.
    pub orders: u64,
    pub seed: u64,
    /// Until no other order begins.
    pub time: Duration,
    /// The same for making an order that fails simpler.
    pub shrink: Duration,
    pub limits: Limits,
}

/// What [`explore`] found out.
#[derive(Clone, Debug)]
pub struct Explored {
    /// The orders that were tried, the failing one included.
    pub orders: u64,
    /// These were all there are.
    pub all: bool,
    /// The time was over before.
    pub stopped: bool,
    pub elapsed: Duration,
    pub failed: Option<Failed>,
}

#[derive(Clone, Debug)]
pub struct Failed {
    pub ran: Ran,
    /// The changes of the order that was found first, and how many were tried to find one with fewer.
    pub first_changes: u32,
    pub tries: u64,
    /// Every order with fewer changes was tried, and none fails.
    pub fewest: bool,
}

/// The plan of one run: what the threads are doing, and who decides which one is next.
pub(crate) struct Plan {
    chooser: Chooser,
    threads: Vec<Thread>,
    tape: Vec<u32>,
    changes: u32,
    steps: u64,
    most_steps: u64,
    /// How many operations the last thread did without another one in between.
    turn: u64,
    /// `main` has returned: what is left runs as far as it can, for the mistakes that a thread makes by itself.
    closing: bool,
    /// No thread had to be put behind because it only asked.
    exact: bool,
    /// Why the run ends, if not by itself.
    found: Option<Found>,
    /// What happened, if somebody wants to know.
    trace: Option<Vec<Step>>,
    start: Option<i64>,
}

enum Found {
    End(End),
    /// Another order that was tried has the same effect.
    Known,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum State {
    /// Nobody can notice what it does next, so it goes on until that is different.
    New,
    Runs,
    /// Before `op`.
    Before,
    /// In `op`, and it waits.
    Waits,
    /// In `op`, and it need not wait any more.
    Woken,
    Over,
}

struct Thread {
    state: State,
    op: Op,
    /// The step at which it last had a turn.
    last: u64,
    asked: u32,
    /// It is a call of a `par let` that nobody has begun, and whose thread that is.
    free: Option<usize>,
    /// The thread that offered the call runs it itself.
    taken_back: bool,
    result: Option<Sent>,
}

impl Thread {
    fn new(state: State) -> Thread {
        Thread { state, op: Op::NONE, last: 0, asked: 0, free: None, taken_back: false, result: None }
    }
}

/// The address at which one waits for the call that the thread `t` runs.
pub(crate) fn call_of(t: usize) -> i64 {
    -(t as i64)
}

impl Plan {
    fn new(chooser: Chooser, most_steps: u64, trace: bool) -> Plan {
        Plan {
            chooser,
            threads: vec![Thread::new(State::Runs)],
            tape: Vec::new(),
            changes: 0,
            steps: 0,
            most_steps,
            turn: 0,
            closing: false,
            exact: true,
            found: None,
            trace: trace.then(Vec::new),
            start: None,
        }
    }

    pub(crate) fn note(&mut self, thread: usize, what: What) {
        if let Some(t) = &mut self.trace {
            t.push(Step { thread, what });
        }
    }

    pub(crate) fn started(&mut self) {
        self.threads.push(Thread::new(State::New));
    }

    /// The thread that was just started is a call of `owner` that waits for somebody to run it.
    pub(crate) fn offered(&mut self, owner: usize, places: Places) {
        let me = self.threads.len() - 1;
        let t = &mut self.threads[me];
        t.state = State::Before;
        t.free = Some(owner);
        t.op = Op { site: places[0], places, object: call_of(me), token: NO_TOKEN };
    }

    pub(crate) fn before(&mut self, me: usize, op: Op) {
        self.threads[me].op = op;
        if !op.alone() {
            self.threads[me].state = State::Before;
        }
    }

    pub(crate) fn waits_in(&mut self, me: usize, op: Op) {
        self.threads[me].op = op;
    }

    pub(crate) fn waits(&mut self, me: usize) {
        self.threads[me].state = State::Waits;
        self.note(me, What::Waits(self.threads[me].op));
    }

    pub(crate) fn woken(&mut self, t: usize) {
        let t = &mut self.threads[t];
        t.state = if t.op.alone() { State::New } else { State::Woken };
    }

    pub(crate) fn over(&mut self, me: usize, result: Option<Sent>) {
        self.threads[me].state = State::Over;
        self.threads[me].result = result;
        self.note(me, What::Ends);
    }

    /// Takes the call back that the thread `t` is to run, if it has not begun.
    pub(crate) fn take_back(&mut self, t: usize) -> bool {
        let free = self.threads[t].free.take().is_some();
        if free {
            self.threads[t].taken_back = true;
            self.threads[t].state = State::Over;
        }
        free
    }

    pub(crate) fn taken_back(&self, t: usize) -> bool {
        self.threads[t].taken_back
    }

    pub(crate) fn is_over(&self, t: usize) -> bool {
        self.threads[t].state == State::Over
    }

    pub(crate) fn result(&mut self, t: usize) -> Option<Sent> {
        self.threads[t].result.take()
    }

    pub(crate) fn closing(&self) -> bool {
        self.closing
    }

    pub(crate) fn close(&mut self) {
        self.threads[0].state = State::Over;
        self.closing = true;
    }

    /// Which thread is next, after `me`. An error ends the run; what it is, is in `found`.
    pub(crate) fn next(&mut self, me: usize, sleeping: &mut Vec<Sleeper>, world: &mut World) -> Result<usize, BackendError> {
        self.decide(me, sleeping, world).map_err(|found| {
            let text = match &found {
                Found::End(End::Deadlock { .. }) => "every thread waits for another one: the program would never end",
                Found::End(_) => "the threads do more than they may",
                Found::Known => "this order is known",
            };
            self.found = Some(found);
            BackendError::runtime(text)
        })
    }

    fn decide(&mut self, me: usize, sleeping: &mut Vec<Sleeper>, world: &mut World) -> Result<usize, Found> {
        let start = *self.start.get_or_insert(world.monotonic());
        loop {
            if let Some(t) = self.threads.iter().position(|t| t.state == State::New) {
                self.threads[t].state = State::Runs;
                return Ok(t);
            }
            let mut can: Vec<usize> =
                (0..self.threads.len()).filter(|t| matches!(self.threads[*t].state, State::Before | State::Woken)).collect();
            let long = self.turn >= TURN;
            can.sort_by_key(|t| (*t != me || long, self.threads[*t].last, *t));
            if self.closing {
                can.truncate(1);
                match can.pop() {
                    Some(t) if self.steps < self.most_steps => return Ok(self.go(t)),
                    _ => return Ok(0),
                }
            }
            let able = can.len();
            let impatient: Vec<usize> = can.iter().copied().filter(|t| self.threads[*t].asked < PATIENCE).collect();
            self.exact &= impatient.len() == able;
            // A call that nobody has begun is nobody's hope: there may be no thread for it.
            let hopeless = can.iter().all(|t| self.threads[*t].free.is_some());
            if impatient.is_empty() || hopeless {
                // Computing takes time, so also those that only ask see it go by.
                if let Some(until) = sleeping.iter().filter_map(|s| s.until).min() {
                    world.pass_until(until);
                    self.note(me, What::Time(world.monotonic() - start));
                    self.threads.iter_mut().for_each(|t| t.asked = 0);
                    sleeping.retain(|s| {
                        let due = s.until.is_some_and(|u| u <= until);
                        if due {
                            self.woken(s.thread);
                        }
                        !due
                    });
                    continue;
                }
            }
            if !impatient.is_empty() {
                can = impatient;
            }
            if can.iter().all(|t| self.threads[*t].free.is_some()) {
                let waiting = |(i, t): (usize, &Thread)| (t.state == State::Waits).then_some(Waiting { thread: i, op: t.op });
                let waiting = self.threads.iter().enumerate().filter_map(waiting).collect();
                return Err(Found::End(End::Deadlock { waiting, free: can.len() }));
            }
            if self.steps >= self.most_steps {
                return Err(Found::End(End::Endless));
            }
            let stays = can[0] == me && !long;
            let i = self.choose(&can, stays).ok_or(Found::Known)?;
            if can.len() > 1 {
                self.tape.push(i as u32);
                self.changes += u32::from(stays && i != 0);
            }
            self.turn = if can[i] == me { self.turn + 1 } else { 0 };
            return Ok(self.go(can[i]));
        }
    }

    /// The thread `t` has its turn.
    fn go(&mut self, t: usize) -> usize {
        self.steps += 1;
        let thread = &mut self.threads[t];
        thread.last = self.steps;
        let (op, state) = (thread.op, thread.state);
        thread.state = State::Runs;
        let what = match (thread.free.take(), state) {
            (Some(from), _) => What::Takes { from },
            (None, State::Woken) => What::GoesOn(op),
            _ => What::Does(op),
        };
        if op.only_asks() {
            self.threads[t].asked += 1;
        } else {
            self.threads.iter_mut().for_each(|t| t.asked = 0);
        }
        self.note(t, what);
        t
    }

    fn choose(&mut self, can: &[usize], stays: bool) -> Option<usize> {
        match &mut self.chooser {
            Chooser::Tape(tape) if can.len() > 1 => Some(tape.get(self.tape.len()).map_or(0, |n| *n as usize % can.len())),
            Chooser::Tape(_) => Some(0),
            Chooser::Random(r) => Some(r.choose(can)),
            Chooser::All(a) => {
                let ops: Vec<(usize, Op)> = can.iter().map(|t| (*t, self.threads[*t].op)).collect();
                a.choose(&ops, stays)
            }
        }
    }
}

enum Chooser {
    /// These numbers, and then 0.
    Tape(Vec<u32>),
    Random(Random),
    All(All),
}

impl Chooser {
    /// The search, to go on with it.
    fn all(&mut self) -> All {
        match std::mem::replace(self, Chooser::Tape(Vec::new())) {
            Chooser::All(all) => all,
            _ => All::new(None, 0),
        }
    }
}

/// Ranks at random, which change at a few places.
struct Random {
    state: u64,
    /// The steps at which the thread that runs gets the lowest rank.
    changes: Vec<u64>,
    /// By thread, a higher one first.
    ranks: Vec<u64>,
    step: u64,
    /// After so many steps all threads are the same: one with a low rank must not wait for ever.
    most: u64,
}

impl Random {
    /// For a run that has about `steps` steps.
    fn new(seed: u64, changes: u64, steps: u64) -> Random {
        // splitmix64, so that seeds next to each other have nothing in common.
        let mut z = seed.wrapping_mul(0x9E37_79B9_7F4A_7C15).wrapping_add(0x9E37_79B9_7F4A_7C15);
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        let mut r = Random { state: (z ^ (z >> 31)) | 1, changes: Vec::new(), ranks: Vec::new(), step: 0, most: 2 * steps + TURN };
        r.changes = (0..changes).map(|_| r.number() % steps.max(1)).collect();
        r
    }

    /// xorshift64
    fn number(&mut self) -> u64 {
        self.state ^= self.state << 13;
        self.state ^= self.state >> 7;
        self.state ^= self.state << 17;
        self.state >> 11
    }

    fn choose(&mut self, can: &[usize]) -> usize {
        while self.ranks.len() <= can.iter().copied().max().unwrap_or(0) {
            // Above all that a change gives.
            let rank = (1 << 32) + self.number() % (1 << 32);
            self.ranks.push(rank);
        }
        let highest = |ranks: &[u64]| (0..can.len()).max_by_key(|i| ranks[can[*i]]).unwrap_or(0);
        let now = self.step;
        self.step += 1;
        if now > self.most {
            return (self.number() % can.len() as u64) as usize;
        }
        if self.changes.contains(&now) {
            let i = highest(&self.ranks);
            self.ranks[can[i]] = (1 << 32) - 1 - now.min((1 << 32) - 1);
        }
        highest(&self.ranks)
    }
}

/// All orders, one after the other: the way of choices to the next one.
struct All {
    way: Vec<Node>,
    /// How far the run is on that way.
    depth: usize,
    /// The most changes, for a search that is to find an order with few of them. It then leaves nothing out that has
    /// the same effect as another, because that one may have more.
    most_changes: Option<u32>,
    changes: u32,
    /// An order that is longer is left out, and then these are not all.
    most: usize,
    exact: bool,
    /// What need not be tried next: each of these was tried before something that has nothing to do with it.
    asleep: Vec<(usize, Op)>,
}

struct Node {
    /// The threads that can go on, and with what.
    can: Vec<(usize, Op)>,
    stays: bool,
    asleep: Vec<(usize, Op)>,
    /// The changes before.
    changes: u32,
    /// Which one is tried; those before it were or need not be.
    now: usize,
}

impl Node {
    /// The next one that is to be tried, from `from` on.
    fn next(&self, from: usize, most: Option<u32>) -> Option<usize> {
        (from..self.can.len()).find(|i| {
            let few = *i == 0 || !self.stays || most.is_none_or(|m| self.changes < m);
            few && self.asleep.iter().all(|(t, _)| *t != self.can[*i].0)
        })
    }
}

impl All {
    fn new(most_changes: Option<u32>, most: u64) -> All {
        All { way: Vec::new(), depth: 0, most_changes, changes: 0, most: most as usize, exact: true, asleep: Vec::new() }
    }

    /// For orders that are like those of `steps` steps.
    fn like(steps: u64) -> u64 {
        4 * steps + 2 * TURN
    }

    fn choose(&mut self, can: &[(usize, Op)], stays: bool) -> Option<usize> {
        if self.depth == self.way.len() {
            if self.depth >= self.most {
                self.exact = false;
                return None;
            }
            let mut node = Node { can: can.to_vec(), stays, asleep: std::mem::take(&mut self.asleep), changes: self.changes, now: 0 };
            node.now = node.next(0, self.most_changes)?;
            self.way.push(node);
        }
        let node = &self.way[self.depth];
        debug_assert_eq!((&*node.can, node.stays), (can, stays), "the same choices are the same run");
        let (thread, op) = node.can[node.now];
        self.asleep = match self.most_changes {
            Some(_) => Vec::new(),
            None => {
                let before = node.can[..node.now].iter().chain(&node.asleep);
                before.filter(|(t, o)| *t != thread && o.free_of(&op)).copied().collect()
            }
        };
        self.changes += u32::from(stays && node.now != 0);
        self.depth += 1;
        Some(node.now)
    }

    /// Goes to the next order; false when there is none.
    fn advance(&mut self) -> bool {
        (self.depth, self.changes) = (0, 0);
        self.asleep.clear();
        while let Some(node) = self.way.last_mut() {
            if let Some(i) = node.next(node.now + 1, self.most_changes) {
                node.now = i;
                return true;
            }
            self.way.pop();
        }
        false
    }
}

/// What a run needs to know about the program.
pub(crate) struct Acts(Vec<bool>);

impl Acts {
    /// The functions in which a thread can come to an operation that others notice.
    fn new(program: &Program) -> Acts {
        let announces: Vec<bool> = program.imports.iter().map(|i| i.module == MODULE && i.name == OP).collect();
        let mut calls: Vec<Vec<FuncId>> = Vec::new();
        let mut acts = Vec::new();
        for f in &program.funcs {
            let (mut to, mut does, mut todo) = (Vec::new(), false, vec![&f.body]);
            while let Some(e) = todo.pop() {
                match e {
                    Expr::Call { func, .. } => to.push(*func),
                    Expr::CallImport { import, .. } => does |= announces[import.0 as usize],
                    Expr::Par { calls, .. } => to.extend(calls.iter().map(|c| c.func)),
                    Expr::Spawn { .. } => does = true,
                    _ => {}
                }
                crate::par::children(e, &mut todo);
            }
            calls.push(to);
            acts.push(does);
        }
        loop {
            let more: Vec<usize> = (0..acts.len()).filter(|f| !acts[*f] && calls[*f].iter().any(|g| acts[g.0 as usize])).collect();
            if more.is_empty() {
                return Acts(acts);
            }
            more.into_iter().for_each(|f| acts[f] = true);
        }
    }

    pub(crate) fn has(&self, f: FuncId) -> bool {
        self.0[f.0 as usize]
    }
}

/// A program that is run again and again.
struct Runner<'p> {
    program: &'p Program,
    acts: Acts,
    limits: Limits,
}

impl Runner<'_> {
    /// One run, and what made its choices; `None` for an order that is known.
    fn run(&self, chooser: Chooser, trace: bool) -> (Option<Ran>, Plan) {
        let plan = Plan::new(chooser, self.limits.steps, trace);
        let (exit, output, mut plan) = run_planned(self.program, &self.acts, plan, &self.limits);
        let end = match (plan.found.take(), exit) {
            (Some(Found::Known), _) => return (None, plan),
            (Some(Found::End(e)), _) => e,
            (None, Ok(Exit::Return(n))) => End::Returned(n),
            (None, Ok(Exit::Abort(n))) => End::Aborted(n),
            (None, Err(e)) if e.message == OUT_OF_TIME => End::Late,
            (None, Err(e)) => End::Error(e.to_string()),
        };
        let mut tape = std::mem::take(&mut plan.tape);
        tape.truncate(tape.iter().rposition(|n| *n != 0).map_or(0, |i| i + 1));
        let ran = Ran { end, output, tape, changes: plan.changes, length: plan.steps, steps: plan.trace.take().unwrap_or_default() };
        (Some(ran), plan)
    }

    fn replay(&self, tape: &[u32], trace: bool) -> Ran {
        match self.run(Chooser::Tape(tape.to_vec()), trace) {
            (Some(ran), _) => ran,
            (None, _) => unreachable!("only a search knows orders"),
        }
    }
}

/// Runs `program` with the choices `tape`, as [`Ran::tape`] has them. It must be valid.
pub fn replay(program: &Program, tape: &[u32], limits: Limits) -> Result<Ran, BackendError> {
    crate::validate(program)?;
    Ok(Runner { program, acts: Acts::new(program), limits }.replay(tape, true))
}

/// Whether a thread of `program` comes to something that others can notice, so that there are orders to try.
pub fn has_orders(program: &Program) -> bool {
    Acts::new(program).has(program.main)
}

/// Runs `program` in many orders, until `passes` does not hold for one (whose steps are not told yet). That one is then made simpler. `between` is
/// called before every run.
pub fn explore(
    program: &Program,
    s: &Settings,
    passes: &dyn Fn(&Ran) -> bool,
    between: &mut dyn FnMut(),
) -> Result<Explored, BackendError> {
    crate::validate(program)?;
    let start = Instant::now();
    let runner = Runner { program, acts: Acts::new(program), limits: s.limits };
    // The first order has the first choice everywhere; it is the measure for how long the others may be.
    let (mut all, mut exact) = (All::new(None, u64::MAX), true);
    // The search through all orders still has some.
    let mut more = true;
    // How long an order usually is. One that is much longer than the first is so because somebody had to wait for long.
    let (mut length, mut longest) = (1, None);
    let mut report = Explored { orders: 0, all: false, stopped: false, elapsed: Duration::ZERO, failed: None };
    let (mut runs, mut searched) = (0, 0);
    let first = loop {
        if report.orders >= s.orders {
            break None;
        }
        if start.elapsed() >= s.time {
            report.stopped = true;
            break None;
        }
        between();
        let (ran, plan) = if more && runs % 2 == 0 {
            let (ran, mut plan) = runner.run(Chooser::All(all), false);
            all = plan.chooser.all();
            exact &= plan.exact && all.exact;
            more = all.advance();
            searched += u64::from(ran.is_some());
            (ran, plan)
        } else {
            let changes = runs / 2 % 4;
            runner.run(Chooser::Random(Random::new(s.seed.wrapping_add(runs), changes, length)), false)
        };
        runs += 1;
        if let Some(ran) = ran {
            let longest = *longest.get_or_insert(4 * plan.steps + TURN);
            length = length.max(plan.steps.min(longest));
            all.most = All::like(length) as usize;
            report.orders += 1;
            if !passes(&ran) {
                break Some(ran);
            }
        }
        if !more && exact {
            (report.all, report.orders) = (true, searched);
            break None;
        }
    };
    report.elapsed = start.elapsed();
    report.failed = first.map(|ran| shrink(&runner, s, passes, between, ran));
    Ok(report)
}

/// Shows `each` every order of `program`, for a test of the search: with `reduced` those that it does not leave out. False when
/// they are more than `most`.
#[doc(hidden)]
pub fn every_order(program: &Program, limits: Limits, most: u64, reduced: bool, each: &mut dyn FnMut(&Ran)) -> Result<bool, BackendError> {
    crate::validate(program)?;
    let runner = Runner { program, acts: Acts::new(program), limits };
    let mut all = All::new((!reduced).then_some(u32::MAX), limits.steps);
    for _ in 0..most {
        let (ran, mut plan) = runner.run(Chooser::All(all), false);
        all = plan.chooser.all();
        ran.iter().for_each(&mut *each);
        if !all.advance() {
            return Ok(all.exact && plan.exact);
        }
    }
    Ok(false)
}

/// Whether the runs ended for the same reason.
fn same_kind(a: &End, b: &End) -> bool {
    std::mem::discriminant(a) == std::mem::discriminant(b)
}

/// Looks for an order that fails in the same way with fewer changes, and with fewer choices that are not 0.
fn shrink(runner: &Runner, s: &Settings, passes: &dyn Fn(&Ran) -> bool, between: &mut dyn FnMut(), first: Ran) -> Failed {
    let weight = |r: &Ran| (r.changes, r.tape.iter().filter(|n| **n != 0).count(), r.tape.len());
    let start = Instant::now();
    let first_changes = first.changes;
    let (mut best, mut tries) = (first, 0);
    if best.end == End::Late {
        // Every other try would take as long, too.
        return Failed { ran: runner.replay(&best.tape, true), first_changes, tries, fewest: best.changes == 0 };
    }
    // Without some of the choices, first many at a time.
    let mut size = best.tape.len();
    while size > 0 {
        let (mut at, mut better) = (0, false);
        loop {
            let chosen: Vec<usize> = (0..best.tape.len()).filter(|i| best.tape[*i] != 0).collect();
            if at >= chosen.len() || start.elapsed() >= s.shrink {
                break;
            }
            let mut tape = best.tape.clone();
            chosen.iter().skip(at).take(size).for_each(|i| tape[*i] = 0);
            tries += 1;
            between();
            let ran = runner.replay(&tape, false);
            if !passes(&ran) && same_kind(&ran.end, &best.end) && weight(&ran) < weight(&best) {
                (best, better) = (ran, true);
            } else {
                at += size;
            }
        }
        size = if better { size } else { size / 2 };
    }
    // Then all orders with no change, with one, and so on.
    let mut fewest = true;
    'more: for most in 0..best.changes {
        let mut all = All::new(Some(most), All::like(best.length));
        loop {
            if start.elapsed() >= s.shrink {
                fewest = false;
                break 'more;
            }
            tries += 1;
            between();
            let (ran, mut plan) = runner.run(Chooser::All(all), false);
            all = plan.chooser.all();
            fewest &= plan.exact && all.exact;
            if let Some(ran) = ran.filter(|r| !passes(r) && same_kind(&r.end, &best.end)) {
                best = ran;
                break 'more;
            }
            if !all.advance() {
                break;
            }
        }
    }
    // This one came to its end before, however busy the machine is now.
    let limits = Limits { time: Duration::MAX, ..runner.limits };
    let ran = Runner { program: runner.program, acts: Acts(runner.acts.0.clone()), limits }.replay(&best.tape, true);
    Failed { ran, first_changes, tries, fewest }
}
