//! The rule of `std/order.vow` for channels, questions and locks, tried on small random programs: each is run in every order of its
//! threads, and none may stop with threads that wait for each other. Each part of the rule is left out once, and then there are such
//! programs. And the compiler accepts a call when the rule here does. docs/THREADS.md 4 says what this covers and what not.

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
}

const PARTS: [Without; 8] =
    [Without::Value, Without::Room, Without::Ask, Without::AskCounts, Without::Last, Without::Debt, Without::Order, Without::Lock];

struct Channel {
    value: i64,
    room: i64,
    fits: usize,
    /// It carries questions.
    asks: bool,
}

/// What a thread holds, and the level of its turn from before.
#[derive(Clone, Copy, PartialEq, Debug)]
enum Held {
    Sender(usize, i64),
    Receiver(usize, i64),
    Lock(usize, i64),
}

#[derive(Clone, Copy, PartialEq, Debug)]
enum Op {
    Send(usize),
    Ask(usize),
    /// Of a question, too; `Reply` follows then.
    Recv(usize),
    /// Answers the question that was received first.
    Reply,
    CloseSender(usize),
    CloseReceiver(usize),
    Lock(usize),
    Unlock(usize),
}

/// `order.above`.
fn above(turn: i64, owes: i64) -> i64 {
    turn.max(owes) + 1
}

/// The conditions of the procs in `std/order.vow`. `held` is what the thread has, the last one at the end, and `turn` the level of its turn.
fn allowed(op: Op, channels: &[Channel], locks: &[i64], held: &[Held], turn: i64, without: Without) -> bool {
    let of = |end: Held| {
        let it = |h: &&Held| matches!((**h, end), (Held::Sender(a, _), Held::Sender(b, _)) | (Held::Receiver(a, _), Held::Receiver(b, _)) if a == b);
        let found = if without == Without::Last { held.iter().find(it) } else { held.last().filter(it) };
        found.map(|h| match h {
            Held::Sender(_, back) | Held::Receiver(_, back) | Held::Lock(_, back) => *back,
        })
    };
    let waits = |level: i64, back: Option<i64>| turn <= level || back.is_some_and(|b| b <= level);
    match op {
        Op::Recv(c) => without == Without::Value || waits(channels[c].value, of(Held::Receiver(c, 0))),
        Op::Send(c) => without == Without::Room || waits(channels[c].room, of(Held::Sender(c, 0))),
        Op::Ask(c) => {
            let back = of(Held::Sender(c, 0)).filter(|_| without == Without::AskCounts);
            without == Without::Ask || waits(channels[c].room, back)
        }
        Op::Lock(l) => without == Without::Lock || turn <= locks[l],
        _ => true,
    }
}

struct Program {
    channels: Vec<Channel>,
    locks: Vec<i64>,
    /// The ends that each thread begins with, and what it does.
    threads: Vec<(Vec<Held>, Vec<Op>)>,
}

/// A thread takes its ends one after the other, and then does what the rule allows.
fn random(rng: &mut Rng, without: Without) -> Program {
    let level = |rng: &mut Rng| rng.below(8) as i64;
    let channels: Vec<Channel> = (0..1 + rng.below(3))
        .map(|_| Channel { value: level(rng), room: level(rng), fits: 1 + rng.below(4) / 3, asks: rng.percent(50) })
        .collect();
    let locks: Vec<i64> = (0..rng.below(3)).map(|_| level(rng)).collect();
    let mut threads = Vec::new();
    for _ in 0..2 + rng.below(2) {
        let (mut turn, mut held) = (0, Vec::new());
        for _ in 0..1 + rng.below(3) {
            let c = rng.below(channels.len());
            let (end, owes) =
                if rng.percent(50) { (Held::Sender(c, turn), channels[c].value) } else { (Held::Receiver(c, turn), channels[c].room) };
            if !held.iter().any(|h: &Held| std::mem::discriminant(h) == std::mem::discriminant(&end) && channel(h) == Some(c)) {
                held.push(end);
                turn = above(turn, owes);
            }
        }
        let start = held.clone();
        let mut ops = Vec::new();
        for _ in 0..1 + rng.below(5) {
            let mut can: Vec<Op> = Vec::new();
            for h in &held {
                can.extend(match *h {
                    Held::Sender(c, _) if channels[c].asks => Some(Op::Ask(c)),
                    Held::Sender(c, _) => Some(Op::Send(c)),
                    Held::Receiver(c, _) => Some(Op::Recv(c)),
                    Held::Lock(..) => None,
                });
            }
            can.extend((0..locks.len()).filter(|l| !held.iter().any(|h| matches!(h, Held::Lock(o, _) if o == l))).map(Op::Lock));
            can.retain(|op| allowed(*op, &channels, &locks, &held, turn, without));
            if can.is_empty() || rng.percent(20) {
                give_back(rng, without, &mut held, &mut turn, &mut ops);
                continue;
            }
            let op = can[rng.below(can.len())];
            ops.push(op);
            match op {
                Op::Lock(l) => {
                    held.push(Held::Lock(l, turn));
                    turn = locks[l] + 1;
                }
                // The thread has the question and not the receiver, and may do anything else before it answers.
                Op::Recv(c) if channels[c].asks => {
                    if without == Without::Debt && rng.percent(50) {
                        ops.extend([Op::Recv(c), Op::Reply]);
                    } else {
                        can.retain(|op| {
                            *op != Op::Recv(c) && !matches!(op, Op::Recv(c) if channels[*c].asks) && !matches!(op, Op::Lock(_))
                        });
                        if !can.is_empty() && rng.percent(60) {
                            ops.push(can[rng.below(can.len())]);
                        }
                    }
                    ops.push(Op::Reply);
                }
                _ => {}
            }
        }
        while !held.is_empty() {
            give_back(rng, without, &mut held, &mut turn, &mut ops);
        }
        threads.push((start, ops));
    }
    Program { channels, locks, threads }
}

fn channel(h: &Held) -> Option<usize> {
    match h {
        Held::Sender(c, _) | Held::Receiver(c, _) => Some(*c),
        Held::Lock(..) => None,
    }
}

/// The last one, and the turn is that from before.
fn give_back(rng: &mut Rng, without: Without, held: &mut Vec<Held>, turn: &mut i64, ops: &mut Vec<Op>) {
    let Some(last) = held.len().checked_sub(1) else { return };
    let which = if without == Without::Order && channel(&held[last]).is_some() { rng.below(last + 1) } else { last };
    if channel(&held[which]).is_none() && which != last {
        return;
    }
    let (op, back) = match held.remove(which) {
        Held::Sender(c, back) => (Op::CloseSender(c), back),
        Held::Receiver(c, back) => (Op::CloseReceiver(c), back),
        Held::Lock(l, back) => (Op::Unlock(l), back),
    };
    ops.push(op);
    *turn = back;
}

/// Where a program is.
#[derive(Clone, PartialEq, Eq, Hash)]
struct State {
    at: Vec<usize>,
    /// Whether the thread has sent its question and waits for the answer.
    asked: Vec<bool>,
    answered: Vec<bool>,
    /// What is in each channel: the thread that asks, or none.
    queues: Vec<Vec<Option<usize>>>,
    senders: Vec<usize>,
    receivers: Vec<usize>,
    /// The threads whose questions each thread has.
    debts: Vec<Vec<usize>>,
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
fn step(p: &Program, s: &State, t: usize) -> Option<State> {
    let mut n = s.clone();
    n.at[t] += 1;
    match p.threads[t].1[s.at[t]] {
        Op::Send(c) | Op::Ask(c) if s.receivers[c] == 0 && !s.asked[t] => {}
        Op::Send(c) => {
            if s.queues[c].len() >= p.channels[c].fits {
                return None;
            }
            n.queues[c].push(None);
        }
        Op::Ask(c) if !s.asked[t] => {
            if s.queues[c].len() >= p.channels[c].fits {
                return None;
            }
            n.queues[c].push(Some(t));
            n.asked[t] = true;
            n.at[t] -= 1;
        }
        // The sender for the answer is gone.
        Op::Ask(_) => {
            if !s.answered[t] {
                return None;
            }
            n.answered[t] = false;
            n.asked[t] = false;
        }
        Op::Recv(c) => {
            if s.queues[c].is_empty() {
                if s.senders[c] > 0 {
                    return None;
                }
            } else {
                n.debts[t].extend(n.queues[c].remove(0));
            }
        }
        Op::Reply => {
            if !s.debts[t].is_empty() {
                let who = n.debts[t].remove(0);
                n.answered[who] = true;
            }
        }
        Op::CloseSender(c) => n.senders[c] -= 1,
        Op::CloseReceiver(c) => {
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
    }
    Some(n)
}

/// Every order of the threads.
fn run(p: &Program) -> End {
    let (threads, channels) = (p.threads.len(), p.channels.len());
    let count = |sender: bool, c: usize| {
        let all = p.threads.iter().flat_map(|(start, _)| start);
        all.filter(|h| matches!(h, Held::Sender(..)) == sender && channel(h) == Some(c)).count()
    };
    let first = State {
        at: vec![0; threads],
        asked: vec![false; threads],
        answered: vec![false; threads],
        queues: vec![Vec::new(); channels],
        senders: (0..channels).map(|c| count(true, c)).collect(),
        receivers: (0..channels).map(|c| count(false, c)).collect(),
        debts: vec![Vec::new(); threads],
        locked: vec![false; p.locks.len()],
    };
    let mut seen = HashSet::from([first.clone()]);
    let mut left = vec![first];
    while let Some(s) = left.pop() {
        let open: Vec<usize> = (0..threads).filter(|t| s.at[*t] < p.threads[*t].1.len()).collect();
        let next: Vec<State> = open.iter().filter_map(|t| step(p, &s, *t)).collect();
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

/// How many of `n` random programs stop with threads that wait for each other.
fn stuck(n: usize, seed: u64, without: Without) -> usize {
    let mut rng = Rng(seed);
    let (mut stuck, mut waits, mut big) = (0, 0, 0);
    for _ in 0..n {
        let p = random(&mut rng, without);
        waits +=
            p.threads.iter().flat_map(|(_, ops)| ops).filter(|o| matches!(o, Op::Send(_) | Op::Ask(_) | Op::Recv(_) | Op::Lock(_))).count();
        match run(&p) {
            End::Fine => {}
            End::TooBig => big += 1,
            End::Stuck => {
                stuck += 1;
                if without == Without::Nothing && stuck == 1 {
                    let levels: Vec<_> = p.channels.iter().map(|c| (c.value, c.room, c.fits, c.asks)).collect();
                    println!("channels {levels:?}, locks {:?}, threads {:?}", p.locks, p.threads);
                }
            }
        }
    }
    println!("without {without:?}: {n} programs, {} waits, {big} too big, {stuck} stuck", waits);
    assert!(waits > 2 * n && big * 100 < n, "the programs say too little: {waits} waits, {big} too big");
    stuck
}

fn all_seeds(n: usize, seeds: std::ops::Range<u64>, without: Without) -> usize {
    std::thread::scope(|s| {
        let runs: Vec<_> = seeds.map(|i| s.spawn(move || stuck(n, 0x9e37_79b9_7f4a_7c15 ^ (i << 32), without))).collect();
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
        let n = if part == Without::AskCounts { 40_000 } else { 5_000 };
        assert!(all_seeds(n, 1..3, part) > 0, "without {part:?} nothing goes wrong, so this says nothing about it");
    }
}

#[test]
#[ignore = "takes minutes"]
fn the_rule_with_many_programs() {
    assert_eq!(all_seeds(2_000_000, 10..13, Without::Nothing), 0);
}

/// Threads with random ends, and one call each. The compiler accepts what the rule here allows, and refuses the rest at that call.
#[test]
fn the_rule_is_that_of_the_library() {
    let mut rng = Rng(77);
    let mut text = String::from("import \"std/order.vow\";\n");
    let (mut wrong, mut kinds) = (Vec::new(), HashSet::new());
    for i in 0..300 {
        let channels: Vec<Channel> =
            (0..3).map(|_| Channel { value: rng.below(6) as i64, room: rng.below(6) as i64, fits: 1, asks: rng.percent(40) }).collect();
        let lock = rng.below(9) as i64;
        let (mut turn, mut held, mut params) = (0, Vec::new(), String::new());
        for (c, of) in channels.iter().enumerate().take(1 + rng.below(3)) {
            let sends = rng.percent(50);
            let (name, end, owes) = match (sends, of.asks) {
                (true, false) => ("Sender(i64", Held::Sender(c, turn), of.value),
                (true, true) => ("Asker(i64, i64", Held::Sender(c, turn), of.value),
                (false, false) => ("Receiver(i64", Held::Receiver(c, turn), of.room),
                (false, true) => ("Answerer(i64, i64", Held::Receiver(c, turn), of.room),
            };
            write!(params, "e{c}: order.{name}, {}, {}, {turn}), ", of.value, of.room).unwrap();
            held.push(end);
            turn = above(turn, owes);
        }
        let (op, call) = match held[rng.below(held.len())] {
            _ if rng.percent(15) => {
                (Op::Lock(0), "let back(u, turn) = order.use(turn, l, 0, proc(x, u, turn) => order.Did.did(x, u, turn));".to_string())
            }
            Held::Sender(c, _) if channels[c].asks => (
                Op::Ask(c),
                format!("match order.ask(e{c}, turn, 1) {{ answer(a) => Unit.unit, refused(q) => Unit.unit, lost => Unit.unit }}"),
            ),
            Held::Sender(c, _) => {
                (Op::Send(c), format!("match order.send(e{c}, turn, 1) {{ sent => Unit.unit, refused(x) => Unit.unit }}"))
            }
            Held::Receiver(c, _) if channels[c].asks => {
                (Op::Recv(c), format!("let e{c} = match order.next(e{c}, turn) {{ closed(r) => r, got(q, d) => order.reply(d, q) }};"))
            }
            Held::Receiver(c, _) => (Op::Recv(c), format!("match order.recv(e{c}, turn) {{ got(x) => Unit.unit, closed => Unit.unit }}")),
            Held::Lock(..) => unreachable!(),
        };
        let right = allowed(op, &channels, &[lock], &held, turn, Without::Nothing);
        kinds.insert((std::mem::discriminant(&op), right));
        if !right {
            wrong.push(i + 2);
        }
        let mut ends = String::new();
        for h in held.iter().rev() {
            let c = channel(h).unwrap();
            let (sends, asks) = (matches!(h, Held::Sender(..)), channels[c].asks);
            ends += &match (sends, asks) {
                (true, false) => format!(" let turn = order.close(e{c}, turn);"),
                (true, true) => format!(" let turn = order.close_asker(e{c}, turn);"),
                (false, false) => format!(" let turn = order.stop(e{c}, turn, proc(x) => Unit.unit);"),
                (false, true) => format!(" let turn = order.stop_answerer(e{c}, turn, proc(x) => Unit.unit);"),
            };
        }
        writeln!(
            text,
            "proc t{i}({params}ref l: order.Lock(i64, {lock}), turn: order.Turn({turn})) -> order.Turn(0) {{ {call}{ends} turn }}"
        )
        .unwrap();
    }
    assert_eq!(kinds.len(), 8, "not every kind of call is there, allowed and not: {}", kinds.len());
    let dir = TempDir::new("order-model");
    let file = dir.path("t.vow");
    std::fs::write(&file, &text).unwrap();
    let out = vow(&["check", file.to_str().unwrap()]);
    let line = |l: &str| l.split("t.vow:").nth(1)?.split(':').next()?.parse::<usize>().ok();
    let errors: Vec<&str> = out.stderr.lines().filter(|l| l.contains(": error[")).collect();
    let found: Vec<usize> = errors.iter().filter_map(|l| line(l)).collect();
    let other =
        errors.iter().find(|l| !l.contains("[E2035]") || !(l.contains("may only wait at a level from") || l.contains("`order.use`")));
    assert_eq!(other, None, "{}", out.stderr);
    assert_eq!(found, wrong, "{}", out.stderr);
}
