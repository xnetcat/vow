//! The rule of `std/order.vow` for channels, questions and locks, tried on small random programs: each is run in every order of its
//! threads, and none may stop with threads that wait for each other. Each part of the rule is left out once, and then there are such
//! programs. The same programs are written in Vow: the compiler accepts one when the rule here does, and runs it to its end.
//! docs/THREADS.md 4 says what this covers and what not.

mod common;
use common::*;

use std::collections::HashSet;
use std::fmt::Write;

/// xorshift.
struct Rng(u64);

impl Rng {
    fn below(&mut self, n: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 >> 20) as usize % n
    }

    fn percent(&mut self, n: usize) -> bool {
        self.below(100) < n
    }
}

/// A part of the rule that is left out.
#[derive(Clone, Copy, PartialEq, Debug)]
enum Without {
    Nothing,
    /// A thread waits for values at every level.
    Value,
    /// It waits for room at every level.
    Room,
    /// It waits for an answer at every level.
    Ask,
    /// What the thread owes for the end that it asks at does not count, if it took that last, as for `order.send`.
    AskCounts,
    /// What it owes for the end that it waits at never counts, taken last or not.
    Last,
    /// It keeps the question and receives the next one.
    Debt,
    /// It gives any end back, and has the turn from before that.
    Order,
    /// It takes a lock of every level.
    Lock,
    /// It takes ends when the turn is at the highest level already, and stays there.
    Top,
    /// The branches of `order.both` have a turn for all levels.
    Both,
    /// After `order.swap` the turn is only above the end that is last now.
    Swap,
    /// A thread of `order.start` begins with a turn for all levels.
    Start,
}

const PARTS: [Without; 12] = [
    Without::Value,
    Without::Room,
    Without::Ask,
    Without::AskCounts,
    Without::Last,
    Without::Debt,
    Without::Order,
    Without::Lock,
    Without::Top,
    Without::Both,
    Without::Swap,
    Without::Start,
];

#[derive(Clone)]
struct Channel {
    value: i64,
    room: i64,
    fits: usize,
    /// It carries questions.
    asks: bool,
}

/// What a thread has, the first one of its kind for each channel or lock.
#[derive(Clone, Copy, PartialEq, Debug)]
enum What {
    Sender(usize),
    Receiver(usize),
    Lock(usize),
}

/// The same with the level of the turn from before, and a number for its name.
#[derive(Clone, Copy, PartialEq, Debug)]
struct Held {
    what: What,
    back: i64,
    name: usize,
}

#[derive(Clone, Copy, PartialEq, Debug)]
enum Op {
    Send(usize),
    Ask(usize),
    Recv(usize),
    /// Receives a question, and `Reply` answers the one that was received last.
    Next(usize),
    Reply,
    /// `order.put`, `order.recv_for`: they do not wait, or not for ever.
    Put(usize),
    Try(usize),
    Open(usize),
    More(What),
    Close(What),
    Unlock(usize),
    /// Starts a thread, which has got its ends from this one.
    Start(usize),
    /// Two branches, and until both have ended.
    Fork(usize, usize),
    Join(usize, usize),
    Lock(usize),
}

/// `order.above`.
fn above(turn: i64, owes: i64) -> i64 {
    turn.max(owes).saturating_add(1)
}

/// `order.fits`.
fn fits(turn: i64) -> bool {
    turn < i64::MAX
}

/// Programs of threads as the procs of `std/order.vow` make them.
#[derive(Default)]
struct Program {
    channels: Vec<Channel>,
    locks: Vec<i64>,
    /// What each thread does.
    threads: Vec<Vec<Op>>,
    /// The threads that run from the beginning, with their ends.
    first: Vec<Vec<What>>,
    /// The program in Vow, if it begins with one thread.
    text: String,
    /// Something in it is against the rule.
    wrong: bool,
}

/// A thread while it is made.
struct Thread {
    held: Vec<Held>,
    turn: i64,
    ops: Vec<Op>,
    text: String,
    /// The questions that it has not answered yet: it does not have their receivers.
    debts: Vec<usize>,
    /// The first of `held` that belongs to the function or arm that runs, and an end that a branch was given. It borrows the others.
    owned: (usize, Option<usize>),
}

struct Maker<'r> {
    rng: &'r mut Rng,
    without: Without,
    p: Program,
    /// How many channels and threads there may be.
    channels: usize,
    threads: usize,
    names: usize,
    /// It is written in Vow, too.
    whole: bool,
}

/// What a thread may do next.
#[derive(Clone, Copy)]
enum Act {
    Wait(Held),
    Soft(Held),
    More(Held),
    Lock(usize),
    Open,
    Swap,
    Start(usize),
    Both,
    Back(usize),
}

impl Maker<'_> {
    fn level(&mut self, wide: bool) -> i64 {
        match self.rng.below(10) {
            0..=3 if wide => i64::MAX - self.rng.below(7) as i64,
            4 if wide => i64::MIN + self.rng.below(3) as i64,
            5 if wide => -1 - self.rng.below(2) as i64,
            _ => self.rng.below(8) as i64,
        }
    }

    fn channel(&mut self, wide: bool) -> Channel {
        let (value, room) = (self.level(wide), self.level(wide));
        Channel { value, room, fits: 1 + self.rng.below(4) / 3, asks: self.rng.percent(50) }
    }

    fn owes(&self, w: What) -> i64 {
        match w {
            What::Sender(c) => self.p.channels[c].value,
            What::Receiver(c) => self.p.channels[c].room,
            What::Lock(l) => self.p.locks[l],
        }
    }

    fn above(&self, h: &Held) -> i64 {
        above(h.back, self.owes(h.what))
    }

    fn name(&mut self) -> usize {
        self.names += 1;
        self.names
    }

    /// The conditions of `order.send`, `order.recv`, `order.ask`, `order.next`.
    fn waits(&self, t: &Thread, h: &Held, without: Without) -> bool {
        let (level, part) = match h.what {
            What::Sender(c) if self.p.channels[c].asks => (self.p.channels[c].room, Without::Ask),
            What::Sender(c) => (self.p.channels[c].room, Without::Room),
            What::Receiver(c) => (self.p.channels[c].value, Without::Value),
            What::Lock(_) => return false,
        };
        let last = (t.turn == self.above(h) || without == Without::Last) && h.back <= level;
        without == part || t.turn <= level || last && (part != Without::Ask || without == Without::AskCounts)
    }

    /// The condition of `order.use`.
    fn takes(&self, t: &Thread, l: usize, without: Without) -> bool {
        self.p.locks[l] < i64::MAX && (t.turn <= self.p.locks[l] || without == Without::Lock)
    }

    /// The turn after these ends, if it fits, and whether that is so without a part of the rule.
    fn raised(&self, turn: i64, owed: &[i64]) -> Option<(i64, bool)> {
        let turn = owed.iter().fold(turn, |t, o| above(t, *o));
        (fits(turn) || self.without == Without::Top).then_some((turn, fits(turn)))
    }

    /// The procs of a kind of end: more of them, one back, and the free of a receiver.
    fn words(&self, w: What) -> (&'static str, &'static str, &'static str) {
        let free = ", proc(x) => Unit.unit";
        match w {
            What::Sender(c) if self.p.channels[c].asks => ("more_askers", "close_asker", ""),
            What::Sender(_) => ("more_senders", "close", ""),
            What::Receiver(c) if self.p.channels[c].asks => ("more_answerers", "stop_answerer", free),
            What::Receiver(_) => ("more_receivers", "stop", free),
            What::Lock(_) => unreachable!(),
        }
    }

    fn give_back(&self, t: &mut Thread, i: usize) {
        let h = t.held.remove(i);
        let (_, back, free) = self.words(h.what);
        write!(t.text, "let turn = order.{back}(e{}, turn{free}); ", h.name).unwrap();
        t.ops.push(Op::Close(h.what));
        t.turn = h.back;
    }

    /// `steps` steps of a thread that may give back what it took after the first `base` things, and does so at the end.
    fn block(&mut self, t: &mut Thread, base: usize, steps: usize, depth: usize) {
        for _ in 0..steps {
            let mut can: Vec<Act> = Vec::new();
            let usable: Vec<Held> =
                t.held.iter().filter(|h| !t.debts.contains(&h.name) && !matches!(h.what, What::Lock(_))).copied().collect();
            for h in &usable {
                // `order.next` takes the receiver, so in Vow no function or arm inside may do that with one from outside.
                let its_own = !self.whole || t.held[t.owned.0..].contains(h) || t.owned.1 == Some(h.name);
                if matches!(h.what, What::Receiver(c) if self.p.channels[c].asks) && !its_own {
                    continue;
                }
                if self.waits(t, h, self.without) {
                    can.extend([Act::Wait(*h); 4]);
                }
                if self.rng.percent(20) {
                    can.push(Act::Soft(*h));
                }
                if self.rng.percent(20) && self.raised(t.turn, &[self.owes(h.what)]).is_some() {
                    can.push(Act::More(*h));
                }
            }
            let free = |l: &usize| !t.held.iter().any(|h| h.what == What::Lock(*l));
            can.extend((0..self.p.locks.len()).filter(free).filter(|l| self.takes(t, *l, self.without)).flat_map(|l| [Act::Lock(l); 2]));
            if self.p.channels.len() < self.channels {
                can.extend([Act::Open; 3]);
            }
            let own = t.held.len() - base;
            let ends = t.held[base..].iter().rev().take_while(|h| !matches!(h.what, What::Lock(_))).count().min(own);
            if ends >= 2 {
                can.extend([Act::Swap; 2]);
            }
            if self.p.threads.len() < self.threads {
                can.extend((1..=ends.min(3)).flat_map(|n| [Act::Start(n); 3]));
            }
            if depth < 2 && self.p.threads.len() + 1 < self.threads {
                can.push(Act::Both);
            }
            for i in base..t.held.len() {
                if self.without == Without::Order || t.turn == self.above(&t.held[i]) {
                    can.push(Act::Back(i));
                }
            }
            if can.is_empty() {
                continue;
            }
            let act = can[self.rng.below(can.len())];
            self.act(t, act, base, depth);
        }
        while t.held.len() > base {
            let last = t.held.len() - 1;
            let i = (base..=last).rev().find(|i| self.above(&t.held[*i]) == t.turn).unwrap_or(last);
            self.wrong(i != last);
            self.give_back(t, i);
        }
    }

    fn wrong(&mut self, wrong: bool) {
        self.p.wrong |= wrong;
    }

    fn act(&mut self, t: &mut Thread, act: Act, base: usize, depth: usize) {
        match act {
            Act::Wait(h) => {
                self.wrong(!self.waits(t, &h, Without::Nothing));
                let e = h.name;
                match h.what {
                    What::Sender(c) if self.p.channels[c].asks => {
                        t.ops.push(Op::Ask(c));
                        write!(
                            t.text,
                            "match order.ask(e{e}, turn, 1) {{ answer(a) => Unit.unit, refused(q) => Unit.unit, lost => Unit.unit }} "
                        )
                    }
                    What::Sender(c) => {
                        t.ops.push(Op::Send(c));
                        write!(t.text, "match order.send(e{e}, turn, 1) {{ sent => Unit.unit, refused(x) => Unit.unit }} ")
                    }
                    What::Receiver(c) if self.p.channels[c].asks => {
                        t.ops.push(Op::Next(c));
                        if self.without == Without::Debt && self.rng.percent(50) {
                            t.ops.extend([Op::Next(c), Op::Reply]);
                        }
                        // The thread has the question and not the receiver, and does something else before it answers.
                        let before = std::mem::take(&mut t.text);
                        t.debts.push(e);
                        if self.rng.percent(60) {
                            let owned = std::mem::replace(&mut t.owned, (t.held.len(), None));
                            self.block(t, t.held.len(), 1, depth + 1);
                            t.owned = owned;
                        }
                        t.debts.pop();
                        t.ops.push(Op::Reply);
                        let body = std::mem::replace(&mut t.text, before);
                        write!(
                            t.text,
                            "let back(e{e}, turn) = match order.next(e{e}, turn) {{ closed(r) => {{ {body}order.Back.back(r, turn) }}, \
                             got(q, d) => {{ {body}let r = order.reply(d, q); order.Back.back(r, turn) }} }}; "
                        )
                    }
                    What::Receiver(c) => {
                        t.ops.push(Op::Recv(c));
                        write!(t.text, "match order.recv(e{e}, turn) {{ got(x) => Unit.unit, closed => Unit.unit }} ")
                    }
                    What::Lock(_) => unreachable!(),
                }
                .unwrap();
            }
            Act::Soft(h) => {
                let e = h.name;
                match h.what {
                    What::Sender(c) if !self.p.channels[c].asks => {
                        t.ops.push(Op::Put(c));
                        let call = if self.rng.percent(50) { format!("put(e{e}, 1)") } else { format!("send_for(e{e}, 1000, 1)") };
                        write!(t.text, "match order.{call} {{ sent => Unit.unit, refused(x) => Unit.unit, stopped(x) => Unit.unit }} ")
                            .unwrap();
                    }
                    What::Receiver(c) if !self.p.channels[c].asks => {
                        t.ops.push(Op::Try(c));
                        write!(
                            t.text,
                            "match order.recv_for(e{e}, 1000) {{ got(x) => Unit.unit, closed => Unit.unit, stopped => Unit.unit }} "
                        )
                        .unwrap();
                    }
                    _ => {}
                }
            }
            Act::More(h) => {
                let (turn, right) = self.raised(t.turn, &[self.owes(h.what)]).unwrap();
                self.wrong(!right);
                let name = self.name();
                write!(t.text, "let more(e{name}, turn) = order.{}(e{}, turn); ", self.words(h.what).0, h.name).unwrap();
                t.ops.push(Op::More(h.what));
                t.held.push(Held { what: h.what, back: t.turn, name });
                t.turn = turn;
            }
            Act::Lock(l) => {
                self.wrong(!self.takes(t, l, Without::Nothing));
                let (level, before) = (self.p.locks[l], t.turn);
                let use_it = ["order.use(turn, l.a, 0", "order.use_at(turn, l.b, 0, 0"][l];
                write!(t.text, "let back(u, turn) = {use_it}, proc(x, u, turn) => {{ ").unwrap();
                t.ops.push(Op::Lock(l));
                t.held.push(Held { what: What::Lock(l), back: before, name: 0 });
                t.turn = level + 1;
                let owned = std::mem::replace(&mut t.owned, (t.held.len(), None));
                self.block(t, t.held.len(), 2, depth + 1);
                t.owned = owned;
                t.held.pop();
                t.ops.push(Op::Unlock(l));
                t.turn = before;
                t.text += "order.Did.did(x, 0, turn) }); ";
            }
            Act::Open => {
                // Among locks at the top, or alone.
                let wide = self.p.locks.iter().any(|l| *l > 100) || self.p.channels.iter().any(|c| c.value.max(c.room) > 100);
                let wide = wide || self.without == Without::Top || self.rng.percent(15);
                let of = self.channel(wide);
                let Some((turn, right)) = self.raised(t.turn, &[of.value, of.room]) else { return };
                self.wrong(!right);
                let (c, s, r) = (self.p.channels.len(), self.name(), self.name());
                let kind = if of.asks { "open_requests(order.requests(i64, i64" } else { "open(order.channel(i64" };
                write!(
                    t.text,
                    "let opened(e{s}, e{r}, turn) = order.{kind}, value = {}, room = {}), turn, {}); ",
                    of.value, of.room, of.fits
                )
                .unwrap();
                t.held.push(Held { what: What::Sender(c), back: t.turn, name: s });
                t.held.push(Held { what: What::Receiver(c), back: above(t.turn, of.value), name: r });
                t.ops.push(Op::Open(c));
                t.turn = turn;
                self.p.channels.push(of);
            }
            Act::Swap => {
                let n = t.held.len();
                let (x, y) = (t.held[n - 2], t.held[n - 1]);
                let Some((turn, right)) = self.raised(x.back, &[self.owes(y.what), self.owes(x.what)]) else { return };
                self.wrong(!right);
                write!(t.text, "let swapped(e{}, e{}, turn) = order.swap(e{}, e{}, turn); ", y.name, x.name, x.name, y.name).unwrap();
                t.held[n - 2] = Held { back: x.back, ..y };
                t.held[n - 1] = Held { back: above(x.back, self.owes(y.what)), ..x };
                t.turn = if self.without == Without::Swap { above(x.back, self.owes(x.what)) } else { turn };
            }
            Act::Start(n) => {
                let given: Vec<Held> = t.held.drain(t.held.len() - n..).collect();
                t.turn = given[0].back;
                let names: Vec<String> = given.iter().map(|h| format!("e{}", h.name)).collect();
                let names = names.join(", ");
                let proc = ["start", "start2", "start3"][n - 1];
                let id = self.p.threads.len();
                self.p.threads.push(Vec::new());
                t.ops.push(Op::Start(id));
                let whats: Vec<What> = given.iter().map(|h| h.what).collect();
                let numbers: Vec<usize> = given.iter().map(|h| h.name).collect();
                let (held, turn) = self.taken(&whats, &numbers);
                let turn = if self.without == Without::Start { 0 } else { turn };
                let mut new = Thread { held, turn, ops: Vec::new(), text: String::new(), debts: Vec::new(), owned: (0, None) };
                let steps = 1 + self.rng.below(4);
                self.block(&mut new, 0, steps, depth);
                self.p.threads[id] = new.ops;
                write!(
                    t.text,
                    "let turn = order.{proc}({names}, turn, again(l), proc({names}, l, turn) => {{ {}away(l); turn }}); ",
                    new.text
                )
                .unwrap();
            }
            Act::Both => {
                let ids = [self.p.threads.len(), self.p.threads.len() + 1];
                self.p.threads.extend([Vec::new(), Vec::new()]);
                t.ops.extend([Op::Fork(ids[0], ids[1]), Op::Join(ids[0], ids[1])]);
                // The first branch may get the end taken last, and gives it back.
                let given =
                    t.held.last().filter(|h| t.held.len() > base && !matches!(h.what, What::Lock(_))).filter(|_| self.rng.percent(30));
                let given = given.copied();
                let mut texts = Vec::new();
                for (i, id) in ids.into_iter().enumerate() {
                    let turn = if self.without == Without::Both { 0 } else { t.turn };
                    let mut debts = t.debts.clone();
                    debts.extend(given.filter(|_| i == 1).map(|h| h.name));
                    let owned = (t.held.len(), given.filter(|_| i == 0).map(|h| h.name));
                    let mut new = Thread { held: t.held.clone(), turn, ops: Vec::new(), text: String::new(), debts, owned };
                    self.block(&mut new, t.held.len(), 2, depth + 1);
                    self.p.threads[id] = new.ops;
                    texts.push(new.text);
                }
                let end = given.map_or("0".to_string(), |h| format!("e{}", h.name));
                let (param, back) =
                    if given.is_some() { (end.clone(), format!("let two({end}, u) = two; ")) } else { ("u".into(), String::new()) };
                let two = if given.is_some() { "two" } else { "u" };
                write!(
                    t.text,
                    "let back({two}, turn) = order.both(turn, {end}, 0, proc({param}, turn) => {{ {}order.Back.back({end}, turn) }}, \
                     proc(u, turn) => {{ {}order.Back.back(0, turn) }}); {back}",
                    texts[0], texts[1]
                )
                .unwrap();
                if given.is_none() {
                    t.text += "let two(u, v) = u; ";
                }
            }
            Act::Back(i) => {
                self.wrong(t.turn != self.above(&t.held[i]));
                self.give_back(t, i);
            }
        }
    }

    /// These ends as a new thread has them, and its turn.
    fn taken(&self, whats: &[What], names: &[usize]) -> (Vec<Held>, i64) {
        let mut turn = 0;
        let mut held = Vec::new();
        for (what, name) in whats.iter().zip(names) {
            held.push(Held { what: *what, back: turn, name: *name });
            turn = above(turn, self.owes(*what));
        }
        (held, turn)
    }
}

/// A random program that keeps the rule, or the rest of it. `whole`: it begins with one thread that has nothing, and is there as text, too.
/// Else there are two or three threads that have got some ends already, which comes to a difficult place with fewer steps.
fn random(rng: &mut Rng, without: Without, whole: bool) -> Program {
    let wide = rng.percent(20) || without == Without::Top;
    let mut m = Maker { rng, without, p: Program::default(), channels: 0, threads: 0, names: 0, whole };
    m.p.locks = (0..m.rng.below(3)).map(|_| m.level(wide)).collect();
    if whole {
        m.channels = 1 + m.rng.below(3);
        m.threads = 5;
        m.p.threads.push(Vec::new());
        m.p.first.push(Vec::new());
        let mut t = Thread { held: Vec::new(), turn: 0, ops: Vec::new(), text: String::new(), debts: Vec::new(), owned: (0, None) };
        let steps = 5 + m.rng.below(8);
        m.block(&mut t, 0, steps, 0);
        m.p.threads[0] = t.ops;
        m.p.text = t.text;
        return m.p;
    }
    let n = 1 + m.rng.below(3);
    m.p.channels = (0..n).map(|_| m.channel(wide)).collect();
    let threads = 2 + m.rng.below(2);
    m.threads = threads + 2 * usize::from(m.rng.percent(30));
    m.channels = n + usize::from(m.rng.percent(10));
    m.p.threads.resize(threads, Vec::new());
    for id in 0..threads {
        let mut whats: Vec<What> = Vec::new();
        for _ in 0..1 + m.rng.below(3) {
            let c = m.rng.below(n);
            let end = if m.rng.percent(50) { What::Sender(c) } else { What::Receiver(c) };
            whats.push(end);
            // The thread that had it before had a turn that fits, so this has one, too.
            let turn = m.taken(&whats, &[0; 4]).1;
            if whats[..whats.len() - 1].contains(&end) || !fits(turn) && without != Without::Top {
                whats.pop();
            }
        }
        let names: Vec<usize> = whats.iter().map(|_| m.name()).collect();
        let (held, turn) = m.taken(&whats, &names);
        let mut t = Thread { held, turn, ops: Vec::new(), text: String::new(), debts: Vec::new(), owned: (0, None) };
        let steps = 1 + m.rng.below(5);
        m.block(&mut t, 0, steps, 0);
        m.p.threads[id] = t.ops;
        m.p.first.push(whats);
    }
    m.p
}

/// Where a program is.
#[derive(Clone, PartialEq, Eq, Hash)]
struct State {
    /// The next step of each thread. `None`: it has not been started.
    at: Vec<Option<usize>>,
    /// Whether the thread has sent its question and waits for the answer.
    asked: Vec<bool>,
    answered: Vec<bool>,
    /// What is in each channel: the thread that asks, or none.
    queues: Vec<Vec<Option<usize>>>,
    senders: Vec<usize>,
    receivers: Vec<usize>,
    /// The threads whose questions each thread has, and none where the channel was closed.
    debts: Vec<Vec<Option<usize>>>,
    locked: Vec<bool>,
}

#[derive(PartialEq, Debug)]
enum End {
    /// All threads ended, in every order.
    Fine,
    /// Some wait and nobody goes on.
    Stuck,
    TooBig,
}

/// What the thread `t` does next in `s`. `None`: it waits.
fn step(p: &Program, s: &State, t: usize, at: usize) -> Option<State> {
    let mut n = s.clone();
    n.at[t] = Some(at + 1);
    let ended = |t: usize| s.at[t] == Some(p.threads[t].len());
    match p.threads[t][at] {
        Op::Send(c) | Op::Ask(c) | Op::Put(c) if s.receivers[c] == 0 && !s.asked[t] => {}
        Op::Send(c) | Op::Put(c) => {
            if s.queues[c].len() < p.channels[c].fits {
                n.queues[c].push(None);
            } else if matches!(p.threads[t][at], Op::Send(_)) {
                return None;
            }
        }
        Op::Ask(c) if !s.asked[t] => {
            if s.queues[c].len() >= p.channels[c].fits {
                return None;
            }
            n.queues[c].push(Some(t));
            n.asked[t] = true;
            n.at[t] = Some(at);
        }
        // The sender for the answer is gone.
        Op::Ask(_) => {
            if !s.answered[t] {
                return None;
            }
            n.answered[t] = false;
            n.asked[t] = false;
        }
        Op::Recv(c) | Op::Next(c) | Op::Try(c) => {
            let mut got = None;
            if !s.queues[c].is_empty() {
                got = n.queues[c].remove(0);
            } else if s.senders[c] > 0 && !matches!(p.threads[t][at], Op::Try(_)) {
                return None;
            }
            if matches!(p.threads[t][at], Op::Next(_)) {
                n.debts[t].push(got);
            }
        }
        Op::Reply => {
            if let Some(who) = n.debts[t].pop().expect("a question") {
                n.answered[who] = true;
            }
        }
        Op::Open(c) => {
            n.senders[c] += 1;
            n.receivers[c] += 1;
        }
        Op::More(What::Sender(c)) => n.senders[c] += 1,
        Op::More(What::Receiver(c)) => n.receivers[c] += 1,
        Op::Close(What::Sender(c)) => n.senders[c] -= 1,
        Op::Close(What::Receiver(c)) => {
            n.receivers[c] -= 1;
            if n.receivers[c] == 0 {
                for who in std::mem::take(&mut n.queues[c]).into_iter().flatten() {
                    n.answered[who] = true;
                }
            }
        }
        Op::Lock(l) => {
            if s.locked[l] {
                return None;
            }
            n.locked[l] = true;
        }
        Op::Unlock(l) => n.locked[l] = false,
        Op::Start(a) => n.at[a] = Some(0),
        Op::Fork(a, b) => {
            n.at[a] = Some(0);
            n.at[b] = Some(0);
        }
        Op::Join(a, b) => {
            if !(ended(a) && ended(b)) {
                return None;
            }
        }
        Op::More(What::Lock(_)) | Op::Close(What::Lock(_)) => unreachable!(),
    }
    Some(n)
}

/// Whether the step may as well come before all of the others: nobody is hindered by it, it does the same after any of them, and what it lets
/// others do they can do later, too. Whoever holds an end keeps its count above 0, so one more end changes nothing for others.
fn at_once(op: Op, asked: bool) -> bool {
    match op {
        Op::Open(_) | Op::More(_) | Op::Start(_) | Op::Fork(..) | Op::Join(..) | Op::Unlock(_) | Op::Reply | Op::Close(What::Sender(_)) => {
            true
        }
        // The answer is for this thread.
        Op::Ask(_) => asked,
        _ => false,
    }
}

/// Every order of the threads, but for the steps that may come at once: those only in one place, if not `all`.
fn run(p: &Program, all: bool) -> End {
    let (threads, channels) = (p.threads.len(), p.channels.len());
    let count = |w: What| p.first.iter().flatten().filter(|h| **h == w).count();
    let first = State {
        at: (0..threads).map(|t| (t < p.first.len()).then_some(0)).collect(),
        asked: vec![false; threads],
        answered: vec![false; threads],
        queues: vec![Vec::new(); channels],
        senders: (0..channels).map(|c| count(What::Sender(c))).collect(),
        receivers: (0..channels).map(|c| count(What::Receiver(c))).collect(),
        debts: vec![Vec::new(); threads],
        locked: vec![false; p.locks.len()],
    };
    let mut seen = HashSet::from([first.clone()]);
    let mut left = vec![first];
    while let Some(s) = left.pop() {
        let open: Vec<(usize, usize)> =
            (0..threads).filter_map(|t| Some((t, s.at[t]?))).filter(|(t, at)| *at < p.threads[*t].len()).collect();
        let next = |(t, at): &(usize, usize)| step(p, &s, *t, *at);
        let first = open.iter().filter(|(t, at)| !all && at_once(p.threads[*t][*at], s.asked[*t])).find_map(next);
        let next: Vec<State> = first.map_or_else(|| open.iter().filter_map(next).collect(), |n| vec![n]);
        if next.is_empty() && !open.is_empty() {
            return End::Stuck;
        }
        for n in next {
            if seen.len() > 40_000 {
                return End::TooBig;
            }
            if seen.insert(n.clone()) {
                left.push(n);
            }
        }
    }
    End::Fine
}

/// Leaving out orders hides no program that stops.
#[test]
fn a_step_at_once_changes_nothing() {
    let (mut rng, mut kinds) = (Rng(5), [0, 0]);
    for i in 0..4_000 {
        let part = [Without::Nothing, Without::Room, Without::Order, Without::Last, Without::Debt, Without::Lock][i % 6];
        let p = random(&mut rng, part, i % 8 == 0);
        let (one, other) = (run(&p, false), run(&p, true));
        if one != End::TooBig && other != End::TooBig {
            assert_eq!(one, other, "{:?} {:?}", p.first, p.threads);
            kinds[usize::from(one == End::Stuck)] += 1;
        }
    }
    assert!(kinds[0] > 2_000 && kinds[1] > 200, "{kinds:?}");
}

/// How many of `n` random programs stop with threads that wait for each other. With a part left out a few are enough.
fn stuck(n: usize, seed: u64, without: Without, whole: bool) -> usize {
    let mut rng = Rng(seed);
    let (mut stuck, mut waits, mut big) = (0, 0, 0);
    let mut n = n;
    for i in 0..n {
        if without != Without::Nothing && stuck >= 10 && i >= 500 {
            n = i;
            break;
        }
        let p = random(&mut rng, without, whole);
        assert!(without != Without::Nothing || !p.wrong, "a program that is said to be wrong: {:?}", p.threads);
        let wait = |o: &&Op| matches!(o, Op::Send(_) | Op::Ask(_) | Op::Recv(_) | Op::Next(_) | Op::Lock(_) | Op::Join(..));
        waits += p.threads.iter().flatten().filter(wait).count();
        match run(&p, false) {
            End::Fine => {}
            End::TooBig => big += 1,
            End::Stuck => {
                stuck += 1;
                if without == Without::Nothing && stuck == 1 {
                    let levels: Vec<_> = p.channels.iter().map(|c| (c.value, c.room, c.fits, c.asks)).collect();
                    println!("channels {levels:?}, locks {:?}, first {:?}, threads {:?}\n{}", p.locks, p.first, p.threads, p.text);
                }
            }
        }
    }
    println!("without {without:?}, whole {whole}: {n} programs, {waits} waits, {big} too big, {stuck} stuck");
    assert!(waits > 2 * n && big * 50 < n, "the programs say too little: {waits} waits, {big} too big");
    stuck
}

/// Both kinds of programs, `n` for each seed.
fn all_seeds(n: usize, seeds: std::ops::Range<u64>, without: Without) -> usize {
    std::thread::scope(|s| {
        let kind = |i: u64| s.spawn(move || stuck(n, 0x9e37_79b9_7f4a_7c15 ^ (i << 32), without, i.is_multiple_of(2)));
        let runs: Vec<_> = seeds.map(kind).collect();
        runs.into_iter().map(|r| r.join().expect("a run")).sum()
    })
}

#[test]
fn the_rule_lets_nobody_wait_in_a_circle() {
    assert_eq!(all_seeds(20_000, 1..3, Without::Nothing), 0);
}

#[test]
fn without_a_part_of_the_rule_threads_wait_in_a_circle() {
    for part in PARTS {
        // It takes three threads and a channel that is empty and full in turn, which is rare.
        let n = if part == Without::AskCounts { 10_000 } else { 5_000 };
        assert!(all_seeds(n, 1..3, part) > 0, "without {part:?} nothing goes wrong, so this says nothing about it");
    }
}

#[test]
#[ignore = "takes minutes"]
fn the_rule_with_many_programs() {
    assert_eq!(all_seeds(400_000, 10..13, Without::Nothing), 0);
}

/// `programs` as tests of one file in Vow, each on a line of its own, the first one on line `FIRST`.
fn in_vow(programs: &[Program]) -> String {
    let mut text = String::from("import \"std/order.vow\";\n");
    for (i, p) in programs.iter().enumerate() {
        let level = |l: usize| p.locks.get(l).copied().unwrap_or(0);
        let (a, b) = (level(0), level(1));
        // The locks of each program have a type of their own; `again` and `away` are the same but for that.
        let body = p.text.replace("again(l)", &format!("again{i}(l)")).replace("away(l)", &format!("away{i}(l)"));
        writeln!(
            text,
            "type Locks{i} : Own {{ locks(a: order.Lock(i64, {a}), b: order.Row(i64, {b}, 1)) }} \
             proc again{i}(ref l: Locks{i}) -> Locks{i} {{ Locks{i}.locks(order.clone(l.a), order.clone_row(l.b)) }} \
             proc away{i}(l: Locks{i}) {{ let locks(a, b) = l; order.drop(a, proc(x) => Unit.unit); order.drop_row(b, proc(x) => Unit.unit) }} \
             proc test.p{i}() -> Bool {{ let l = Locks{i}.locks(order.new(i64, {a}, 0), order.row(i64, {b}, 1, proc(i) => 0)); \
             let u = order.run(0, proc(u, turn) => {{ {body}order.Back.back(0, turn) }}); away{i}(l); u == 0 }}"
        )
        .unwrap();
    }
    text
}
const FIRST: usize = 2;

/// The compiler accepts the programs that keep the rule and refuses the others, each at one of its calls; then those that it accepts run in
/// `orders` orders of their threads.
fn as_the_compiler_says(n: usize, seed: u64, orders: usize) {
    // `Debt`, `Both`, `Swap` and `Start` cannot be left out in a program: it would not be the library.
    let parts =
        [Without::Value, Without::Room, Without::Ask, Without::AskCounts, Without::Last, Without::Order, Without::Lock, Without::Top];
    let mut rng = Rng(0x2545_f491_4f6c_dd1d ^ (seed << 24));
    // Every other one is wrong, if one of ten is.
    let mut wrong = |i: usize| (0..10).map(|_| random(&mut rng, parts[i / 2 % parts.len()], true)).find(|p| p.wrong);
    let made: Vec<Option<Program>> = (0..n).map(|i| if i % 2 == 0 { None } else { wrong(i) }).collect();
    let all: Vec<Program> = made.into_iter().map(|p| p.unwrap_or_else(|| random(&mut rng, Without::Nothing, true))).collect();
    let dir = TempDir::new("order-model");
    let check = |name: &str, programs: &[Program]| {
        let file = dir.path(name);
        std::fs::write(&file, in_vow(programs)).unwrap();
        (file.to_str().unwrap().to_string(), vow(&["check", file.to_str().unwrap()]))
    };
    let (_, out) = check("all.vow", &all);
    let line = |l: &str| l.split("all.vow:").nth(1)?.split(':').next()?.parse::<usize>().ok();
    let errors: Vec<&str> = out.stderr.lines().filter(|l| l.contains(": error[")).collect();
    let mut found: Vec<usize> = errors.iter().filter_map(|l| line(l)).map(|l| l - FIRST).collect();
    found.dedup();
    let wrong: Vec<usize> = (0..n).filter(|i| all[*i].wrong).collect();
    if let Some(i) = (0..n).find(|i| found.contains(i) != wrong.contains(i)) {
        panic!("program {i}: the rule says wrong = {}\n{}\n{}", all[i].wrong, in_vow(&all[i..=i]), out.stderr);
    }
    for l in errors {
        let level = l.contains("[E2035]") && ["may only wait at a level from", "`order.use", "`order.fits("].iter().any(|p| l.contains(p));
        assert!(level || l.contains("[E2002]"), "{l}");
    }
    let right: Vec<Program> = all.into_iter().filter(|p| !p.wrong).collect();
    assert!(right.len() * 3 > n && wrong.len() * 3 > n, "{} right, {} wrong", right.len(), wrong.len());
    let (file, out) = check("right.vow", &right);
    assert_eq!(out.status, Some(0), "{}", out.stderr);
    let out = vow(&["test", &file, "--schedules", &orders.to_string()]);
    assert!(out.status == Some(0) && out.stdout.contains(&format!("{} passed, 0 failed", right.len())), "{}{}", out.stdout, out.stderr);
}

#[test]
fn the_rule_is_that_of_the_library() {
    as_the_compiler_says(200, 1, 20);
}

/// `VOW_ORDER_SEED`: the first seed.
#[test]
#[ignore = "takes minutes"]
fn the_rule_is_that_of_the_library_with_many_programs() {
    let from = std::env::var("VOW_ORDER_SEED").ok().and_then(|s| s.parse().ok()).unwrap_or(100);
    for seed in from..from + 5 {
        as_the_compiler_says(200, seed, 100);
    }
}
