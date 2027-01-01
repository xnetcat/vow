//! Functions that are large in one way: the checker comes to an end with each, soon, and with the stack that a thread has.
//! `VOW_LARGE=10` makes them ten times as large.
//!
//! What is compared is the same graph twice, and one with another number at its end. It does not matter here whether the first is followed.

use super::graphs::{inst, kinds, loads, number, stores, to, Kind, INT, PARAMS, WHOLES};
use super::{check, Said, Was};
use crate::meaning::{Asks, Like, Meaning, Other, Whole};
use crate::{Access, Arg, Block, Does, End, Extend, Function, Is, Stop, Test, Touches, Value};
use std::time::Instant;

/// So many, or more if somebody asks for that.
fn of(n: usize) -> usize {
    n * number("VOW_LARGE").unwrap_or(1) as usize
}

struct Large {
    f: Function,
}

impl Large {
    fn new() -> Large {
        let f = Function { name: String::new(), words: Vec::new(), params: (0..5).collect(), blocks: Vec::new() };
        let mut g = Large { f };
        PARAMS.iter().for_each(|k| _ = g.value(*k));
        g.block(vec![]);
        g
    }

    fn value(&mut self, kind: Kind) -> Value {
        self.f.words.push(kind.words as u8);
        self.f.words.len() as Value - 1
    }

    fn block(&mut self, params: Vec<Value>) -> u32 {
        self.f.blocks.push(Block { params, insts: Vec::new(), end: End::Exit(Arg::Const(0)) });
        self.last()
    }

    fn last(&self) -> u32 {
        self.f.blocks.len() as u32 - 1
    }

    fn put(&mut self, i: crate::Inst) {
        self.f.blocks.last_mut().expect("there is one").insts.push(i);
    }

    fn end(&mut self, b: u32, end: End) {
        self.f.blocks[b as usize].end = end;
    }

    fn op(&mut self, meaning: Meaning, args: &[Arg]) -> Arg {
        let v = self.value(INT);
        self.put(inst(Does::Compute, meaning, args, &[v]));
        Arg::Value(v)
    }

    fn branch(&mut self, b: u32, x: Arg, y: Arg, ways: [(u32, Vec<Arg>); 2]) {
        let edges = ways.map(|(b, args)| to(b, args));
        let test = Some(Test { and: false, is: Is::Less, made: false });
        self.end(b, End::Branch { args: vec![x, y], edges, known: None, test, real: None });
    }

    /// Ends the last block, and compares.
    fn compare(mut self, name: &str, result: Arg) {
        let b = self.last();
        self.end(b, End::Ret(vec![result]));
        let n = self.f.blocks.len() as u32;
        let said = Said { was: (0..n).map(Was::Block).collect(), ..Said::default() };
        let mut other = self.f.clone();
        other.blocks[b as usize].end = End::Ret(vec![Arg::Const(12_345)]);
        for (new, same) in [(&self.f, true), (&other, false)] {
            let t = Instant::now();
            let found = check(&self.f, new, &said, false);
            let took = t.elapsed();
            if let Err(d) = &found {
                assert!(d.unfinished || !same, "{name}: {}", d.message);
            }
            assert!(same || found.is_err(), "{name} is the same with another result");
            assert!(took.as_secs() < 60, "{name} takes {took:?}");
            if took.as_millis() > 300 {
                println!(
                    "{name} {same}: {} ms, {}",
                    took.as_millis(),
                    found.map_or_else(|d| d.message.chars().take(90).collect(), |_| "the same".to_string())
                );
            }
        }
    }
}

const P: Arg = Arg::Value(2);
const Q: Arg = Arg::Value(3);

fn cell(base: Value, index: Arg, disp: i64, store: bool) -> Access {
    Access {
        base: Arg::Value(base),
        index,
        shift: 0,
        disp,
        bytes: 8,
        extend: Extend::Whole,
        load: !store,
        store,
        value: None,
        shared: false,
    }
}

/// Each operation on what it gave before, for all its operands or one of them.
#[test]
fn rows_of_each_operation() {
    for (meaning, sizes, words) in super::every::meanings() {
        let (from, to) = kinds(meaning, &sizes, words);
        for all in [true, false] {
            let mut g = Large::new();
            // A parameter of each kind, or a number out of the memory.
            let mut of_kind = |k: Kind| {
                let v = g.value(k);
                let mut a = cell(0, Arg::Const(0), 64, false);
                a.bytes = 8 * k.words as u16;
                g.put(loads(a, Meaning::Elsewhere, v));
                Arg::Value(v)
            };
            let first: Vec<Arg> = from.iter().map(|k| of_kind(*k)).collect();
            let mut x = None;
            for n in 0..of(1_000) {
                let fits = |k: usize| from[k] == to || from[k].words == to.words && from[k].like == Like::Bits;
                let place = (0..from.len()).find(|k| fits(*k));
                let args: Vec<Arg> = (0..from.len())
                    .map(|k| x.filter(|_| fits(k) && (all || Some(k) == place)).unwrap_or(first[(k + n % 2).min(k)]))
                    .collect();
                let v = g.value(to);
                g.put(inst(Does::Compute, meaning, &args, &[v]));
                x = Some(Arg::Value(v));
            }
            let end = x.filter(|_| to.words == 1).unwrap_or(P);
            if let (Some(Arg::Value(x)), true) = (x, to.words > 1) {
                let mut a = cell(1, Arg::Const(0), 0, true);
                a.bytes = 8 * to.words as u16;
                g.put(stores(a, Meaning::Elsewhere, Arg::Value(x)));
            }
            g.compare(&format!("{meaning:?} {all}"), end);
        }
    }
}

#[test]
fn whole_numbers_of_each_other() {
    for seed in 0..12u64 {
        let mut d = super::rules::Dice(seed * 77 + 1);
        let mut g = Large::new();
        let mut have = vec![P, Q];
        for _ in 0..of(6_000) {
            let near = have.len().min(if seed % 2 == 0 { 3 } else { 300 });
            let any =
                |d: &mut super::rules::Dice| if d.below(6) == 0 { Arg::Const(d.number()) } else { have[have.len() - 1 - d.below(near)] };
            let (x, y, z, w) = (any(&mut d), any(&mut d), any(&mut d), any(&mut d));
            let v = if d.below(4) == 0 {
                let test = Test { and: false, is: [Is::Less, Is::Same, Is::Below][d.below(3)], made: false };
                g.op(Meaning::Choose(Asks::Whole(test), Other::Same), &[x, y, z, w])
            } else {
                let few = if seed % 3 == 0 { 3 } else { WHOLES.len() };
                g.op(Meaning::Whole(WHOLES[d.below(few)]), &[x, y])
            };
            have.push(v);
        }
        g.compare(&format!("whole numbers {seed}"), have[have.len() - 1]);
    }
}

#[test]
fn many_places_in_the_memory() {
    for (name, near) in [("places beside each other", true), ("places anywhere", false)] {
        let mut g = Large::new();
        let (mut x, mut at) = (P, Q);
        for k in 0..of(5_000) as i64 {
            at = if near { at } else { g.op(Meaning::Whole(Whole::Mul), &[at, Arg::Const(13)]) };
            g.put(stores(cell(0, at, if near { 8 * k } else { 0 }, true), Meaning::Elsewhere, x));
            let v = g.value(INT);
            g.put(loads(cell(1, at, if near { 8 * k } else { 0 }, false), Meaning::Elsewhere, v));
            x = g.op(Meaning::Whole(Whole::Add), &[x, Arg::Value(v)]);
        }
        g.compare(name, x);
    }
}

#[test]
fn many_calls_and_ends() {
    let mut g = Large::new();
    let mut x = P;
    for k in 0..of(10_000) {
        let v = g.value(INT);
        let mut i = inst(Does::Call(7), Meaning::Elsewhere, &[x, Q], &[v]);
        i.touches = Touches { memory: k % 3 == 0, size: k % 7 == 0 };
        g.put(i);
        x = Arg::Value(v);
        let v = g.value(INT);
        let mut i = inst(Does::Effect, Meaning::Whole(Whole::Add), &[x, Q], &[v]);
        i.stops = Some(Stop { text: 7, differs: false, steps: &[] });
        g.put(i);
        x = Arg::Value(v);
    }
    g.compare("calls", x);
}

#[test]
fn many_branches() {
    for with in [true, false] {
        let mut g = Large::new();
        let mut x = P;
        for k in 0..of(4_000) as u64 {
            let b = g.last();
            let (l, r) = (g.block(vec![]), g.block(vec![]));
            g.branch(b, x, Arg::Const(k), [(l, vec![]), (r, vec![])]);
            let v = g.value(INT);
            g.block(vec![v]);
            let m = g.last();
            g.end(l, End::Jump(to(m, vec![Arg::Const(k * 3)])));
            g.end(r, End::Jump(to(m, vec![if with { x } else { Q }])));
            x = Arg::Value(v);
        }
        g.compare(&format!("branches one behind the other {with}"), x);
    }
    // Each within the one before.
    let mut g = Large::new();
    let mut open = Vec::new();
    for k in 0..of(4_000) as u64 {
        let b = g.last();
        let (l, r) = (g.block(vec![]), g.block(vec![]));
        g.branch(b, P, Arg::Const(k), [(l, vec![]), (r, vec![])]);
        open.push(l);
    }
    let b = g.last();
    let v = g.value(INT);
    let m = g.block(vec![v]);
    g.end(b, End::Jump(to(m, vec![Q])));
    for (l, k) in open.iter().zip(0..) {
        g.end(*l, End::Jump(to(m, vec![Arg::Const(k)])));
    }
    g.compare("branches in each other", Arg::Value(v));
    let mut g = Large::new();
    let ways: Vec<u32> = (0..of(5_000)).map(|_| g.block(vec![])).collect();
    let v = g.value(INT);
    let m = g.block(vec![v]);
    ways.iter().zip(0..).for_each(|(b, k)| g.end(*b, End::Jump(to(m, vec![Arg::Const(k / 2)]))));
    g.end(0, End::Switch { arg: P, edges: ways.iter().map(|b| to(*b, vec![])).collect(), exact: false });
    g.compare("a switch", Arg::Value(v));
    let mut g = Large::new();
    for _ in 0..of(20_000) {
        let b = g.last();
        let c = g.block(vec![]);
        g.end(b, End::Jump(to(c, vec![])));
    }
    g.compare("blocks with nothing in them", P);
}

#[test]
fn many_loops() {
    // One behind the other, and each has some numbers that change.
    for some in [1, 20] {
        let mut g = Large::new();
        let mut x = vec![P; some];
        for _ in 0..of(3_000) / some {
            let b = g.last();
            let v: Vec<Value> = (0..some).map(|_| g.value(INT)).collect();
            let head = g.block(v.clone());
            g.end(b, End::Jump(to(head, x)));
            let body = g.block(vec![]);
            let next: Vec<Arg> = v.iter().map(|v| g.op(Meaning::Whole(Whole::Add), &[Arg::Value(*v), Arg::Const(3)])).collect();
            let out = g.block(vec![]);
            g.end(body, End::Jump(to(head, next)));
            g.branch(head, Arg::Value(v[0]), Q, [(body, vec![]), (out, vec![])]);
            x = v.into_iter().map(Arg::Value).collect();
        }
        g.compare(&format!("loops one behind the other with {some}"), x[0]);
    }
    // Each within the one before.
    for deep in [20, 200, 1_500] {
        let mut g = Large::new();
        let (mut heads, mut x) = (Vec::new(), P);
        for _ in 0..of(deep) {
            let b = g.last();
            let v = g.value(INT);
            let head = g.block(vec![v]);
            g.end(b, End::Jump(to(head, vec![x])));
            let body = g.block(vec![]);
            heads.push((head, body, v));
            x = Arg::Value(v);
        }
        for (head, body, v) in heads.into_iter().rev() {
            let last = g.last();
            let next = g.op(Meaning::Whole(Whole::Add), &[Arg::Value(v), Arg::Const(1)]);
            g.end(last, End::Jump(to(head, vec![next])));
            let out = g.block(vec![]);
            g.branch(head, Arg::Value(v), Q, [(body, vec![]), (out, vec![])]);
        }
        g.compare(&format!("{deep} loops in each other"), P);
    }
}
