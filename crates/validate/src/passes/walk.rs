//! Runs two graphs side by side.
//!
//! The new graph is walked along its dominators, each block once, for all runs that get there. The old one follows: it is run on where the new
//! one needs it to be somewhere. In front of a block with several ways to it, what may differ between them becomes something of which
//! nothing is known, and for each way it is checked that what the new graph passes there is what the old one has there.

use super::bits::Bits;
use super::facts::{Facts, Span};
use super::sem::{Around, Did, Event, Fixed, Sem, What};
use super::shape::{edges, Shape, NO};
use super::terms::{Map, Node, Op, Terms, NONE, ONE, T, ZERO};
use super::{ends_of, Claim, Ends, Hints, Part, Promise, Said, Was};
use crate::{Arg, Does, End, Function, Inst, Value};
use std::collections::HashSet;

/// Why the walk ends.
pub(super) enum Stop {
    /// The graphs differ, or nobody can say that they do not.
    Differs(String),
    /// Something that was taken for the same on all ways to a block is not: once more from the start.
    Again,
}

type Result<X> = std::result::Result<X, Stop>;

fn differs<X>(message: impl Into<String>) -> Result<X> {
    Err(Stop::Differs(message.into()))
}

/// The most steps of the old graph for one step of the new one, and for a look ahead.
const STEPS: usize = 20_000;
const AHEAD: usize = 2_000;
/// The most of all: so many, and more for each instruction of both. Of the programs in this repository no function needed more than 118,000.
const STEPS_AT_LEAST: usize = 64_000;
const STEPS_FOR_EACH: usize = 20;
/// How many bytes are there in every program: the runtime keeps its own words there.
const FIRST: u64 = 4096;
/// The bytes of the widest access.
const WIDEST: u8 = 32;
/// A list of so many places is looked through.
const FEW: usize = 64;
/// How many bytes the memory of a program may have.
const SIZES: Ends = (0, i64::MAX);
/// How often a way of the old graph may split until it is where the new one is.
const SPLITS: u32 = 24;
/// How many questions within two terms are tried both ways to see that they are the same.
const CASES: u32 = 4;
/// So many of the last questions that were answered are compared bit by bit with one of the old graph.
const LAST: usize = 4;
/// So many steps of the old graph are tried to get to the place of a new block with one way to it.
const KEEP_UP: usize = 60;

/// Where the old graph is, and what both find there.
#[derive(Clone, Copy)]
struct Here {
    at: (u32, u32),
    /// It has gone on to another block since the new graph was at a place that it knows.
    moved: bool,
    /// By an edge that leads back.
    back: bool,
    old: T,
    new: T,
    size: T,
    own: T,
}

/// How far each of the lists is, to go back there.
#[derive(Clone, Copy)]
struct Mark {
    cur: usize,
    facts: usize,
    good: usize,
    ran: usize,
}

enum Step {
    On,
    /// The next instruction of the old graph can be seen from outside.
    Event(Did),
    /// Where it goes is not known.
    Split,
    End,
}

/// What the old graph has where the new one gets to a block with several ways to it.
struct Arrival {
    /// The blocks of the old graph that have run since the one that dominates this one.
    chain: Vec<u32>,
    values: Vec<(Value, T)>,
    /// What the new one passes.
    args: Vec<T>,
    here: Here,
}

/// What was said of such a block.
struct Kept {
    /// Those of the old graph that change in a loop, most likely.
    varies: Vec<Value>,
    values: Vec<(Value, Known)>,
    memory: Option<T>,
    size: Option<T>,
    own: Option<T>,
}

/// What was said of a value.
#[derive(Clone, Copy)]
enum Known {
    /// It is this.
    Is(T),
    /// It has this name, which others may have, too: they are the same then.
    Named(T),
    Nothing,
}

enum Task {
    Block(u32),
    /// The edge of this number of a block, from where the block has left everything.
    Edge(u32, u32, Here),
    /// A block with several ways to it, once all of them but those of its loops are known.
    Join(u32, Here),
    Undo(Mark),
}

pub(super) struct Walk<'a> {
    pub(super) t: Terms,
    facts: Facts,
    fixed: Fixed,
    said: &'a Said,
    old: &'a Function,
    new: &'a Function,
    hints: &'a Hints,
    claims: &'a Map<Value, Claim>,
    old_shape: &'a Shape,
    new_shape: &'a Shape,
    meets: &'a [u32],
    /// The block that each value is of.
    old_home: Vec<u32>,
    new_home: Vec<u32>,
    /// What each parameter of the old graph gets whenever its block is not entered from behind, if that is one thing.
    begins: Vec<Option<Arg>>,
    /// The parameters of loops that never change in them, of both graphs.
    steady: [HashSet<Value>; 2],
    /// The values of the old graph now, and those of the new one, which have one term each.
    cur: Vec<T>,
    val: Vec<T>,
    cur_log: Vec<(Value, T)>,
    /// For each block of the old graph how deep in the new one it ran last.
    ran: Vec<u32>,
    ran_log: Vec<(u32, u32)>,
    /// Bytes that were read or written: how far behind a term, and how many.
    good: Map<T, Vec<(u64, u8)>>,
    good_log: Vec<(T, u64, Option<u8>)>,
    /// The most bytes at each of these places, for looking them up where a list is long.
    widest: Map<(T, u64), u8>,
    /// Terms as they are with what is known, for this state of it.
    reduced: Map<T, T>,
    reduced_for: (usize, u64),
    depth: u32,
    here: Here,
    arrivals: Vec<Vec<Arrival>>,
    kept: Vec<Option<Kept>>,
    /// What is known to differ between the ways to a block of the new graph: values of the old one, or its memory, size and own word.
    /// Those with the same number may still be the same as each other.
    apart: &'a mut Map<(u32, Value), Value>,
    /// Something new is in it, so all of this has to be done once more.
    again: bool,
    /// Where the new graph is, for messages.
    place: (u32, u32),
    /// The check of the new graph that the old one may have on some of its ways only, and whether it had it.
    check: Option<([T; 2], bool)>,
    bits: Bits<'static>,
    pub(super) steps: usize,
    /// How many ways of a branch are only tried here, one within another.
    trying: u32,
    /// Something is wrong, and what is known where it is has been looked at.
    wrong: bool,
    most_steps: usize,
    pub(super) broken: Vec<Promise>,
    /// What it was told, each with the least end, in the order of their numbers in `facts`.
    told: Vec<Promise>,
}

/// In `apart`, in the place of a value.
const MEMORY: Value = u32::MAX;
const SIZE: Value = u32::MAX - 1;
const OWN: Value = u32::MAX - 2;
/// The value is not what an instruction of the new graph makes of the parameters.
const MADE: Value = 1 << 31;
/// The parameter of the new graph does not lie where it is said.
const LEAST: Value = 1 << 30;
const GREATEST: Value = 3 << 29;
/// It is not what was claimed.
const CLAIM: Value = 1 << 29;
/// The value is one of the new graph.
const NEW: Value = 1 << 28;
/// That the old value of a parameter with a float of 32 bits has no more than these.
const SINGLE: Value = 3 << 28;
/// All of these may be the same.
const ANY: Value = u32::MAX;

pub(super) struct Both<'a> {
    pub(super) said: &'a Said,
    pub(super) old: &'a Function,
    pub(super) new: &'a Function,
    pub(super) hints: &'a Hints,
    pub(super) claims: &'a Map<Value, Claim>,
    pub(super) old_shape: &'a Shape,
    pub(super) new_shape: &'a Shape,
    pub(super) meets: &'a [u32],
}

/// The parameters of loops that each turn passes on as they are, also through parameters of blocks within the loop.
fn steady(f: &Function, shape: &Shape) -> HashSet<Value> {
    // What the parameters of other blocks are, if that is one value.
    let mut is: Map<Value, Value> = Map::default();
    let root = |is: &Map<Value, Value>, a: &Arg| match a {
        Arg::Value(v) => Some(is.get(v).copied().unwrap_or(*v)),
        Arg::Const(_) => None,
    };
    let mut passed: Map<Value, Option<Value>> = Map::default();
    let mut heads = Vec::new();
    for b in &shape.order {
        let params = &f.blocks[*b as usize].params;
        if shape.into[*b as usize] == shape.front[*b as usize] {
            for p in params {
                if let Some(Some(v)) = passed.get(p) {
                    is.insert(*p, *v);
                }
            }
        } else {
            heads.extend(params.iter().copied());
        }
        for e in edges(&f.blocks[*b as usize].end) {
            if shape.dominates(e.to, *b) {
                for (p, a) in f.blocks[e.to as usize].params.iter().zip(&e.args) {
                    if root(&is, a) != Some(*p) {
                        heads.retain(|h| h != p);
                    }
                }
                continue;
            }
            for (p, a) in f.blocks[e.to as usize].params.iter().zip(&e.args) {
                let a = root(&is, a);
                passed.entry(*p).and_modify(|k| *k = k.filter(|k| Some(*k) == a)).or_insert(a);
            }
        }
    }
    heads.into_iter().collect()
}

fn begins(f: &Function, shape: &Shape) -> Vec<Option<Arg>> {
    let mut known: Vec<Option<Option<Arg>>> = vec![None; f.words.len()];
    for b in &shape.order {
        for e in edges(&f.blocks[*b as usize].end).iter().filter(|e| !shape.dominates(e.to, *b)) {
            for (p, a) in f.blocks[e.to as usize].params.iter().zip(&e.args) {
                let known = &mut known[*p as usize];
                *known = Some(known.map_or(Some(*a), |k| k.filter(|k| k == a)));
            }
        }
    }
    known.into_iter().map(Option::flatten).collect()
}

fn homes(f: &Function) -> Vec<u32> {
    let mut home = vec![NO; f.words.len()];
    for (block, b) in f.blocks.iter().zip(0..) {
        let all = block.params.iter().chain(block.insts.iter().flat_map(|i| i.results.iter()));
        all.for_each(|v| home[*v as usize] = b);
    }
    f.params.iter().for_each(|v| home[*v as usize] = 0);
    home
}

impl<'a> Walk<'a> {
    pub(super) fn new(both: &Both<'a>, apart: &'a mut Map<(u32, Value), Value>) -> Walk<'a> {
        let Both { said, old, new, hints, claims, old_shape, new_shape, meets } = *both;
        let mut t = Terms::new();
        let secret = std::array::from_fn(|_| t.leaf());
        let fixed = Fixed { secret, held: t.leaf() };
        let memory = t.leaf();
        let here = Here { at: (0, 0), moved: true, back: false, old: memory, new: memory, size: t.leaf(), own: t.leaf() };
        let mut w = Walk {
            facts: Facts::default(),
            fixed,
            said,
            old,
            new,
            hints,
            claims,
            old_shape,
            new_shape,
            meets,
            old_home: homes(old),
            new_home: homes(new),
            begins: begins(old, old_shape),
            steady: [steady(old, old_shape), steady(new, new_shape)],
            cur: vec![NONE; old.words.len()],
            val: vec![NONE; new.words.len()],
            cur_log: Vec::new(),
            ran: vec![0; old.blocks.len()],
            ran_log: Vec::new(),
            good: Map::default(),
            good_log: Vec::new(),
            widest: Map::default(),
            reduced: Map::default(),
            reduced_for: (0, 0),
            depth: 1,
            here,
            arrivals: new.blocks.iter().map(|_| Vec::new()).collect(),
            kept: new.blocks.iter().map(|_| None).collect(),
            apart,
            again: false,
            place: (0, 0),
            check: None,
            bits: Bits::default(),
            steps: 0,
            trying: 0,
            wrong: false,
            most_steps: STEPS_AT_LEAST + STEPS_FOR_EACH * (old.insts() + new.insts()),
            broken: Vec::new(),
            told: Vec::new(),
            t,
        };
        for (k, (p, q)) in old.params.iter().zip(&new.params).enumerate() {
            let x = w.t.leaf();
            if let Some(ends) = said.params.get(k) {
                w.is_promised(x, *ends, Promise::Param(said.own, k as u32, super::End::Least));
            }
            w.cur[*p as usize] = x;
            w.val[*q as usize] = x;
        }
        w.lies(w.here.size, SIZES);
        w
    }

    /// From here on `x` is taken to lie there. `false`: it does not.
    fn lies(&mut self, x: T, (lo, hi): Ends) -> bool {
        let (base, k) = self.t.split(x);
        self.facts.is_in(&mut self.t, base, Span { lo: (lo as u64).wrapping_sub(k), more: hi.wrapping_sub(lo) as u64 })
    }

    /// The same for a new value, because of a promise.
    fn is_promised(&mut self, x: T, ends: Ends, by: Promise) {
        if ends == super::ANYWHERE {
            return;
        }
        let possible = self.lies(x, ends);
        let number = self.told.iter().position(|p| *p == by).unwrap_or_else(|| {
            self.told.push(by);
            self.told.len() - 1
        });
        self.facts.is_promised(&self.t, x, number, !possible);
    }

    /// The promises that anything here depends on, each with the least end.
    pub(super) fn used(&self) -> Vec<Promise> {
        self.told.iter().zip(self.facts.used()).filter(|(_, used)| *used).map(|(p, _)| *p).collect()
    }

    /// Whether it surely does.
    fn has_to_lie(&self, x: T, (lo, hi): Ends) -> bool {
        self.facts.span(&self.t, x).within(Span { lo: lo as u64, more: hi.wrapping_sub(lo) as u64 })
    }

    /// Notes those that may not, of those for which something is said: nobody may take that for granted then.
    fn promises(&mut self, all: &[T], ends: &[Ends], what: impl Fn(u32, super::End) -> Promise) {
        for ((x, e), k) in all.iter().zip(ends).zip(0..) {
            for (end, e) in ends_of(*e) {
                if !self.broken.contains(&what(k, end)) && !self.has_to_lie(*x, e) {
                    self.broken.push(what(k, end));
                }
            }
        }
    }

    /// The block and the instruction that the new graph is at.
    pub(super) fn place(&self) -> (u32, u32) {
        self.place
    }

    // -----------------------------------------------------------------------------------
    // Going back

    fn mark(&self) -> Mark {
        Mark { cur: self.cur_log.len(), facts: self.facts.mark(), good: self.good_log.len(), ran: self.ran_log.len() }
    }

    fn undo(&mut self, m: Mark) {
        for (v, t) in self.cur_log.drain(m.cur..).rev() {
            self.cur[v as usize] = t;
        }
        for (b, d) in self.ran_log.drain(m.ran..).rev() {
            self.ran[b as usize] = d;
        }
        for (base, k, before) in self.good_log.drain(m.good..).rev() {
            self.good.get_mut(&base).and_then(Vec::pop);
            match before {
                Some(n) => self.widest.insert((base, k), n),
                None => self.widest.remove(&(base, k)),
            };
        }
        self.facts.undo(m.facts);
    }

    fn set(&mut self, v: Value, t: T) {
        self.cur_log.push((v, self.cur[v as usize]));
        self.cur[v as usize] = t;
        if let Some(ends) = self.hints.loads.get(&v) {
            self.lies(t, *ends);
        }
    }

    fn runs(&mut self, b: u32, depth: u32) {
        self.ran_log.push((b, self.ran[b as usize]));
        self.ran[b as usize] = depth;
    }

    fn is_good(&mut self, at: T, n: u8) {
        let (base, k) = self.t.split(at);
        self.good.entry(base).or_default().push((k, n));
        let before = self.widest.get(&(base, k)).copied();
        self.widest.insert((base, k), n.max(before.unwrap_or(0)));
        self.good_log.push((base, k, before));
    }

    /// Whether one access had all of these bytes.
    fn is_within(&self, base: T, k: u64, n: u8) -> bool {
        let Some(all) = self.good.get(&base) else { return false };
        if all.len() <= FEW {
            return all.iter().any(|(from, m)| *m >= n && k.wrapping_sub(*from) <= (m - n).into());
        }
        (0..=WIDEST.saturating_sub(n)).any(|d| self.widest.get(&(base, k.wrapping_sub(d.into()))).is_some_and(|m| *m >= n + d))
    }

    fn has_good(&self, at: T, n: u8) -> bool {
        let (base, k) = self.t.split(at);
        // The first page is in every program.
        if base == ZERO && k <= FIRST - u64::from(n) {
            return true;
        }
        if self.is_within(base, k, n) {
            return true;
        }
        // Or in two parts.
        self.good.contains_key(&base)
            && n > 1
            && self.has_half(base, k, n / 2)
            && self.has_half(base, k.wrapping_add((n / 2).into()), n / 2)
    }

    fn has_half(&self, base: T, k: u64, n: u8) -> bool {
        self.is_within(base, k, n) || n > 1 && self.has_half(base, k, n / 2) && self.has_half(base, k.wrapping_add((n / 2).into()), n / 2)
    }

    /// `x` in the form that it has with all that is known here.
    fn reduce(&mut self, x: T) -> T {
        let state = self.facts.state();
        if self.reduced_for != state {
            self.reduced.clear();
            self.reduced_for = state;
        }
        self.facts.reduce(&mut self.t, x, &mut self.reduced)
    }

    /// The same with what is known here of all of these addresses.
    fn has_same_good(&mut self, at: T, n: u8) -> bool {
        let (base, k) = self.t.split(at);
        let base = self.reduce(base);
        let at = self.t.plus(base, k);
        if self.has_good(at, n) {
            return true;
        }
        let mut all: Vec<T> = self.good.iter().filter(|(_, all)| !all.is_empty()).map(|(b, _)| *b).collect();
        all.sort_unstable();
        let (base, k) = self.t.split(at);
        all.into_iter().any(|b| {
            let c = self.reduce(b);
            let (c, j) = self.t.split(c);
            let fits = |(from, m): &(u64, u8)| *m >= n && k.wrapping_sub(from.wrapping_add(j)) <= u64::from(m - n);
            c == base && self.good[&b].iter().any(fits)
        })
    }

    // -----------------------------------------------------------------------------------
    // The same

    /// How the second list differs from the first one.
    fn unlike(&mut self, old: &[T], new: &[T]) -> String {
        let first = (0..new.len().min(old.len())).find(|k| !self.same(old[*k], new[*k]));
        first.map_or_else(|| "another number of values".into(), |k| self.t.unlike(old[k], new[k]))
    }

    /// Whether both are the same number in all runs that get here.
    fn same(&mut self, a: T, b: T) -> bool {
        a == b || self.same_in(a, b, CASES)
    }

    fn same_in(&mut self, a: T, b: T, cases: u32) -> bool {
        let (a, b) = (self.reduce(a), self.reduce(b));
        if a == b {
            return true;
        }
        if a == NONE || b == NONE {
            return false;
        }
        if self.bits.same(&mut self.t, a, b) || cases == CASES && Bits::with(&self.facts).same(&mut self.t, a, b) {
            return true;
        }
        // One of two pairs is made word by word.
        if let (Node::Op(Op::Pair, x), y) | (y, Node::Op(Op::Pair, x)) = (self.t.node(a), self.t.node(b)) {
            let _ = y;
            let whole = if matches!(self.t.node(a), Node::Op(Op::Pair, y) if y == x) { b } else { a };
            return [0, 1].iter().all(|k| {
                let y = self.t.word(whole, *k);
                self.same_in(x[usize::from(*k)], y, cases)
            });
        }
        let Some(cases) = cases.checked_sub(1) else { return false };
        let Some(q) = self.question(a).or_else(|| self.question(b)) else { return false };
        [true, false].iter().all(|holds| {
            let m = self.facts.mark();
            let here = self.facts.assume(&mut self.t, q, *holds);
            let same = !here || self.same_in(a, b, cases);
            self.facts.undo(m);
            same
        })
    }

    /// A question that a term has a choice by.
    fn question(&self, t: T) -> Option<T> {
        // First those that others ask about: which of two is less can be told of numbers, and not of a choice.
        let mut found = self.chosen_by(t);
        while let Some(inner) = found.and_then(|q| self.chosen_by(q)) {
            found = Some(inner);
        }
        found.or_else(|| self.asked(t))
    }

    fn chosen_by(&self, t: T) -> Option<T> {
        let mut stack = vec![t];
        let mut left = 200;
        while let Some(t) = stack.pop() {
            left -= 1;
            if left == 0 {
                return None;
            }
            match self.t.node(t) {
                Node::Op(Op::Choose, [q, ..]) => return Some(q),
                Node::Op(_, args) => stack.extend(args.into_iter().filter(|a| *a != NONE)),
                Node::Off(x, _) | Node::In(x, ..) | Node::Load(_, x, _) => stack.push(x),
                Node::Plus(rest, x, _) => stack.extend([x, rest]),
                Node::Const(_) | Node::Leaf(_) | Node::Store(..) => {}
            }
        }
        None
    }

    /// One that is a number.
    fn asked(&self, t: T) -> Option<T> {
        let mut stack = vec![t];
        while let Some(t) = stack.pop() {
            match self.t.node(t) {
                Node::In(..) => return Some(t),
                Node::Op(Op::Less | Op::Below | Op::LessF | Op::LessOrEqualF | Op::Equal, _) => return Some(t),
                Node::Op(_, args) => stack.extend(args.into_iter().filter(|a| *a != NONE)),
                Node::Off(x, _) | Node::Load(_, x, _) => stack.push(x),
                Node::Plus(rest, x, _) => stack.extend([x, rest]),
                Node::Const(_) | Node::Leaf(_) | Node::Store(..) => {}
            }
        }
        None
    }

    /// Whether both graphs have left the same in the memory. Then what one of them reads there is what the other one does.
    fn same_memory(&mut self) -> bool {
        let same = self.have_left_the_same();
        if same {
            let (old, new) = (self.here.old, self.here.new);
            self.facts.same_memory(old, new);
            (self.here.old, self.here.new) = (old.min(new), old.min(new));
        }
        same
    }

    fn have_left_the_same(&mut self) -> bool {
        let (a, b) = (self.here.old, self.here.new);
        if a == b {
            return true;
        }
        let list = |me: &Walk, mut m: T| {
            let mut all = Vec::new();
            while let Node::Store(before, ..) = me.t.node(m) {
                all.push(m);
                m = before;
            }
            all.push(m);
            all
        };
        let (x, y) = (list(self, a), list(self, b));
        // What both have in front is the same.
        let common = x.iter().rev().zip(y.iter().rev()).take_while(|(x, y)| x == y).count();
        if common == 0 {
            return false;
        }
        let base = x[x.len() - common];
        // The others again, with what is known here.
        let again = |me: &mut Walk, all: &[T]| {
            let mut m = base;
            for s in all[..all.len() - common].iter().rev() {
                let Node::Store(_, at, n, val) = me.t.node(*s) else { return None };
                let (at, val) = (me.reduce(at), me.reduce(val));
                m = me.t.store(m, at, n, val);
            }
            Some(m)
        };
        let (Some(a), Some(b)) = (again(self, &x), again(self, &y)) else { return false };
        if a == b {
            return true;
        }
        // Then one by one.
        let (x, y) = (list(self, a), list(self, b));
        x.len() == y.len()
            && x.iter().zip(&y).all(|(x, y)| match (self.t.node(*x), self.t.node(*y)) {
                _ if x == y => true,
                (Node::Store(_, at, n, val), Node::Store(_, to, m, other)) => n == m && self.same(at, to) && self.same(val, other),
                _ => false,
            })
    }

    // -----------------------------------------------------------------------------------
    // The old graph

    fn sem(&mut self, old: bool, i: &Inst) -> Result<Did> {
        let around = Around { memory: if old { self.here.old } else { self.here.new }, size: self.here.size, own: self.here.own };
        let (f, values) = if old { (self.old, &self.cur) } else { (self.new, &self.val) };
        let facts = &self.facts;
        let mut sem = Sem { t: &mut self.t, wide: &f.words, fixed: &self.fixed, around, apart: &|t, a, b| facts.apart(t, a, b) };
        sem.run(f, i, values).map_err(Stop::Differs)
    }

    fn arg(&mut self, old: bool, a: &Arg) -> Result<T> {
        match a {
            Arg::Const(k) => Ok(self.t.constant(*k)),
            Arg::Value(v) => match if old { &self.cur } else { &self.val }.get(*v as usize).copied().unwrap_or(NONE) {
                NONE => differs(format!("value {v} is not known here")),
                t => Ok(t),
            },
        }
    }

    /// The question of each edge of a branch, `NONE` for a jump.
    fn questions(&mut self, old: bool, end: &End) -> Result<Vec<T>> {
        Ok(match end {
            End::Branch { args, test, real, .. } => {
                let (a, b) = (self.arg(old, &args[0])?, self.arg(old, &args[1])?);
                let around = Around { memory: ZERO, size: ZERO, own: ZERO };
                let mut sem = Sem { t: &mut self.t, wide: &[], fixed: &self.fixed, around, apart: &|_, _, _| false };
                let holds = match (test, real) {
                    (Some(test), _) => sem.test(*test, a, b),
                    (_, Some(asks)) => sem.asks(*asks, a, b),
                    _ => return differs("nobody says what a branch asks"),
                };
                let not = self.t.not(holds);
                vec![holds, not]
            }
            End::Switch { arg, edges, .. } => {
                let x = self.arg(old, arg)?;
                let last = edges.len() - 1;
                (0..edges.len())
                    .map(|k| {
                        if k == last {
                            self.t.inside(x, last as u64, (last as u64).wrapping_neg())
                        } else {
                            self.t.inside(x, k as u64, 1)
                        }
                    })
                    .collect()
            }
            End::Jump(_) => vec![ONE],
            End::Ret(_) | End::Tail(..) | End::Exit(_) => Vec::new(),
        })
    }

    /// Goes along an edge of the old graph.
    fn take(&mut self, k: usize) -> Result<()> {
        let old = self.old;
        let e = &edges(&old.blocks[self.here.at.0 as usize].end)[k];
        let to = &old.blocks[e.to as usize];
        let mut args = Vec::with_capacity(e.args.len());
        for a in &e.args {
            args.push(self.arg(true, a)?);
        }
        for (p, a) in to.params.iter().zip(args) {
            self.set(*p, a);
        }
        self.runs(e.to, self.depth);
        self.here.back = self.old_shape.back(self.here.at.0, e.to);
        self.here.at = (e.to, 0);
        self.here.moved = true;
        Ok(())
    }

    /// One instruction, or one edge.
    fn step(&mut self) -> Result<Step> {
        self.steps += 1;
        if self.steps > self.most_steps {
            return differs("there are too many ways in the graph as it was");
        }
        let old = self.old;
        let (b, i) = self.here.at;
        let block = &old.blocks[b as usize];
        // What it defines now is newer than what it had when it was entered.
        if self.ran[b as usize] != self.depth {
            self.runs(b, self.depth);
        }
        if let Some(inst) = block.insts.get(i as usize) {
            let did = self.sem(true, inst)?;
            if let Some(e) = &did.event {
                if e.what != What::Unless || self.facts.decide(&self.t, e.args[0]) != Some(true) {
                    return Ok(Step::Event(did));
                }
            }
            self.commit(true, inst, &did);
            self.here.at.1 += 1;
            return Ok(Step::On);
        }
        if edges(&block.end).is_empty() {
            return Ok(Step::End);
        }
        let all = self.questions(true, &block.end)?;
        if let Some(k) = all.iter().position(|q| self.facts.decide(&self.t, *q) == Some(true)) {
            self.take(k)?;
            return Ok(Step::On);
        }
        // That takes as long as many steps.
        self.steps += 20;
        Ok(if self.goes_on(&all)? { Step::On } else { Step::Split })
    }

    /// Takes the edge whose question holds with all that is known here.
    fn goes_on(&mut self, all: &[T]) -> Result<bool> {
        for (k, q) in all.iter().enumerate() {
            let q = self.reduce(*q);
            if q == ONE || self.facts.decide(&self.t, q) == Some(true) {
                self.take(k)?;
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// The last thing to try where the old graph splits: what was assumed before may say more with what is known since.
    fn renewed(&mut self) -> Result<bool> {
        self.steps += self.facts.assumed();
        self.same_memory();
        if !self.facts.renew(&mut self.t) {
            // No run gets here, so any way will do.
            self.take(0)?;
            return Ok(true);
        }
        let old = self.old;
        let all = self.questions(true, &old.blocks[self.here.at.0 as usize].end)?;
        if self.goes_on(&all)? {
            return Ok(true);
        }
        // One of them may be what was assumed last, in other words.
        self.steps += 20;
        let last: Vec<T> = self.facts.last(LAST).into_iter().map(|(q, holds)| if holds { q } else { self.t.not(q) }).collect();
        let mut bits = Bits::with(&self.facts);
        let known = all.iter().position(|q| last.iter().any(|t| bits.same(&mut self.t, *q, *t)));
        if let Some(k) = known {
            self.take(k)?;
        }
        Ok(known.is_some())
    }

    /// What was wrong does not matter if no run gets to where it started from.
    fn unless_impossible(&mut self, from: Mark, wrong: Stop) -> Result<()> {
        if matches!(wrong, Stop::Differs(_)) {
            // What is known since then may be true on one way only, if that was only a try or a way inside of another one.
            let within = std::mem::replace(&mut self.wrong, true);
            if self.trying > 0 || within {
                self.undo(from);
            }
            self.trying = 0;
            if !self.facts.renew(&mut self.t) {
                self.wrong = false;
                return Ok(());
            }
        }
        Err(wrong)
    }

    /// What an instruction did, without its event.
    fn commit(&mut self, old: bool, i: &Inst, did: &Did) {
        if old {
            if let Some((at, n)) = did.reads {
                self.is_good(at, n);
            }
            if let Some(by) = did.divides_by {
                let zero = self.t.same(by, ZERO);
                // If it is, nothing gets here.
                let _ = self.facts.assume(&mut self.t, zero, false);
            }
        }
        for (at, n, val) in did.writes.iter() {
            let m = if old { self.here.old } else { self.here.new };
            let m = self.t.store(m, *at, *n, *val);
            if old {
                self.here.old = m;
                self.is_good(*at, *n);
            } else {
                self.here.new = m;
            }
        }
        for (v, t) in i.results.iter().zip(did.results.iter()).filter(|(_, t)| **t != NONE) {
            // It is a quotient only for the numbers that are possible here.
            let t = self.facts.quotient(&mut self.t, *t);
            if old {
                self.set(*v, t);
            } else {
                self.val[*v as usize] = t;
            }
        }
    }

    /// Runs both sides of a branch to where they meet, and has the values there as choices. `false`: that cannot be done.
    fn merge(&mut self, not_through: u32, left: &mut usize) -> Result<bool> {
        self.trying += 1;
        let merged = self.merge_ways(not_through, left)?;
        self.trying -= 1;
        Ok(merged)
    }

    fn merge_ways(&mut self, not_through: u32, left: &mut usize) -> Result<bool> {
        let old = self.old;
        let b = self.here.at.0;
        let to = self.meets[b as usize];
        if to == NO || to == not_through {
            return Ok(false);
        }
        let all = self.questions(true, &old.blocks[b as usize].end)?;
        if all.len() > 8 {
            return Ok(false);
        }
        let start = self.here;
        let check = self.check;
        let mut found: Vec<(T, Vec<T>, Here)> = Vec::new();
        // Whether each way had the check of the new graph, or does not need it.
        let mut had = Vec::new();
        for (k, q) in all.iter().enumerate() {
            let m = self.mark();
            self.here = start;
            if !self.facts.assume(&mut self.t, *q, true) {
                self.undo(m);
                continue;
            }
            self.take(k)?;
            self.check = check;
            let mut fits = true;
            while self.here.at != (to, 0) {
                *left = left.saturating_sub(1);
                if *left == 0 || self.here.at == (not_through, 0) {
                    fits = false;
                    break;
                }
                match self.step()? {
                    Step::On => {}
                    Step::Split if self.merge(not_through, left)? => {}
                    Step::Event(did) if self.is_check(&did) => {}
                    _ => {
                        fits = false;
                        break;
                    }
                }
            }
            if fits && self.here.old != start.old && !found.is_empty() && found.iter().any(|f| f.2.old != self.here.old) {
                fits = false;
            }
            let values = old.blocks[to as usize].params.iter().map(|p| self.cur[*p as usize]).collect();
            let here = self.here;
            if let Some(([q, _], done)) = self.check {
                had.push((done, done || fits && self.same(q, ONE)));
            }
            self.undo(m);
            self.check = check;
            if !fits {
                self.here = start;
                return Ok(false);
            }
            found.push((*q, values, here));
        }
        // On a way that does not need it nothing may depend on it, either.
        let some = had.iter().any(|(done, _)| *done);
        if found.windows(2).any(|w| w[0].2.old != w[1].2.old) || some && !had.iter().all(|(_, fits)| *fits) {
            self.here = start;
            return Ok(false);
        }
        self.check = check.map(|(c, _)| (c, some));
        let Some((_, mut values, here)) = found.pop() else {
            self.here = start;
            return Ok(false);
        };
        while let Some((q, others, _)) = found.pop() {
            for (x, y) in values.iter_mut().zip(others) {
                *x = self.t.choose(q, y, *x);
            }
        }
        for (p, x) in old.blocks[to as usize].params.iter().zip(values) {
            self.set(*p, x);
        }
        self.runs(to, self.depth);
        self.here = here;
        Ok(true)
    }

    /// Whether an event of the old graph is the check that the new one has. Then it is behind it.
    fn is_check(&mut self, did: &Did) -> bool {
        let (Some(([q, text], false)), Some(e)) = (self.check, &did.event) else { return false };
        if e.what != What::Unless || !self.same(e.args[0], q) || !self.same(e.args[1], text) {
            return false;
        }
        let old = self.old;
        let was = &old.blocks[self.here.at.0 as usize].insts[self.here.at.1 as usize];
        let holds = self.facts.assume(&mut self.t, e.args[0], true);
        if holds {
            self.commit(true, was, did);
            self.here.at.1 += 1;
            self.check = Some(([q, text], true));
        }
        holds
    }

    /// Runs to the next event or the end of the function, or until some way had the check.
    fn next(&mut self) -> Result<Step> {
        let mut left = STEPS;
        loop {
            left -= 1;
            if left == 0 {
                return differs("the graph as it was goes on without end");
            }
            match self.step()? {
                Step::On => {}
                Step::Split => {
                    if self.merge(NO, &mut left)? || self.renewed()? {
                        if matches!(self.check, Some((_, true))) {
                            return Ok(Step::On);
                        }
                    } else {
                        let asks = self.questions(true, &self.old.blocks[self.here.at.0 as usize].end)?;
                        let asks = self.t.show_all(&asks);
                        return differs(format!("where the graph as it was goes from block {} is not known here: {asks}", self.here.at.0));
                    }
                }
                other => return Ok(other),
            }
        }
    }

    /// Whether the old graph surely gets to something for which `holds` before anything can be seen from outside.
    /// `holds` is asked at each step, and `at_end` where it cannot go on.
    fn ahead(&mut self, holds: &dyn Fn(&Walk) -> bool, at_end: &dyn Fn(&mut Walk) -> bool) -> Result<bool> {
        self.trying += 1;
        let found = self.finds(holds, at_end)?;
        self.trying -= 1;
        Ok(found)
    }

    fn finds(&mut self, holds: &dyn Fn(&Walk) -> bool, at_end: &dyn Fn(&mut Walk) -> bool) -> Result<bool> {
        if holds(self) || at_end(self) {
            return Ok(true);
        }
        let (m, start) = (self.mark(), self.here);
        let mut left = AHEAD;
        let mut found = false;
        while left > 1 && !found {
            left -= 1;
            match self.step()? {
                Step::On => {}
                Step::Split if self.merge(NO, &mut left)? || self.renewed()? => {}
                _ => break,
            }
            found = holds(self);
        }
        let found = found || at_end(self);
        // The next one to ask mostly asks for what comes next: it finds it here, and does not go all the way once more.
        if found && self.good_log.len() > m.good {
            for _ in left..AHEAD {
                if !matches!(self.step()?, Step::On) {
                    break;
                }
            }
        }
        // What the old graph surely reads or writes from here on is good here, too, and stays known.
        self.undo(Mark { good: self.good_log.len(), ..m });
        self.here = start;
        Ok(found)
    }

    // -----------------------------------------------------------------------------------
    // The new graph

    /// `false`: the program always ends there.
    fn new_inst(&mut self, i: &Inst) -> Result<bool> {
        let did = self.sem(false, i)?;
        if let Some((a, b)) = did.small {
            let low = |me: &Walk, x: T| me.facts.span(&me.t, x).unsigned().1 < 1 << 32;
            if !low(self, a) || !low(self, b) {
                return differs("a division takes for granted that its operands have 32 bits");
            }
        }
        if let Some((at, n)) = did.reads {
            if !self.ahead(&|me| me.has_good(at, n), &|me| me.has_same_good(at, n))? {
                return differs(format!("it reads {n} bytes that were not read there before, at {}", self.t.show(at)));
            }
        }
        if let Some(e) = &did.event {
            let known = e.what == What::Unless && self.facts.decide(&self.t, e.args[0]) == Some(true);
            if !known && !self.event(i, e)? {
                return Ok(false);
            }
        }
        if let Some(by) = did.divides_by {
            let zero = self.t.same(by, ZERO);
            if !self.ahead(&|me| me.facts.decide(&me.t, zero) == Some(false), &|_| false)? {
                return differs(format!("it divides by {}, which may be 0", self.t.show(by)));
            }
        }
        for (at, n, val) in did.writes.iter() {
            // What does not show in the memory has to be good by itself.
            if self.t.store(self.here.new, *at, *n, *val) == self.here.new
                && !self.ahead(&|me| me.has_good(*at, *n), &|me| me.has_same_good(*at, *n))?
            {
                return differs("it writes where nothing was written before");
            }
        }
        self.commit(false, i, &did);
        Ok(true)
    }

    /// The same event has to be the next one of the old graph.
    fn event(&mut self, i: &Inst, e: &Event) -> Result<bool> {
        let (before, from) = (self.mark(), self.here);
        loop {
            self.check = (e.what == What::Unless).then(|| ([e.args[0], e.args[1]], false));
            let step = self.next();
            self.check = None;
            let did = match step? {
                Step::Event(did) => did,
                // Some ways had it, and the others need none.
                Step::On => return Ok(self.facts.assume(&mut self.t, e.args[0], true)),
                _ => return differs(format!("{:?} was not there before", e.what)),
            };
            let old = self.old;
            let was = &old.blocks[self.here.at.0 as usize].insts[self.here.at.1 as usize];
            let Some(o) = did.event.clone() else { return differs("an event is missing") };
            let alike =
                o.what == e.what && o.args.len() == e.args.len() && o.args.iter().zip(e.args.iter()).all(|(a, b)| self.same(*a, *b));
            if !alike && o.what == What::ReadShared {
                // Nobody has to look at it: if the new graph uses what comes out, that is not known there.
                let x = self.t.leaf();
                self.set(was.results[0], x);
                self.here.at.1 += 1;
                continue;
            }
            if !alike {
                if o.what != e.what || o.args.len() != e.args.len() {
                    return differs(format!("{:?} comes before {:?}", e.what, o.what));
                }
                let how = self.unlike(&o.args, &e.args);
                return differs(format!("{:?} is given {how}", e.what));
            }
            if e.what == What::Unless {
                // One that the old graph has in a loop, and the new one in front of it: it gets there without anything else that can be seen, so what
                // it asks holds from here on. It still has to go into the loop.
                let (shape, at) = (self.old_shape, self.here.at.0);
                if shape.loops(at).next().is_some_and(|h| !shape.loops(from.at.0).any(|k| k == h)) {
                    self.undo(before);
                    self.here = from;
                    return Ok(self.facts.assume(&mut self.t, e.args[0], true));
                }
                if !self.facts.assume(&mut self.t, o.args[0], true) {
                    return Ok(false);
                }
            } else if !self.same_memory() {
                return differs(format!("there it leaves in the memory {}", self.t.unlike(self.here.old, self.here.new)));
            }
            let said = self.said;
            let known = match e.what {
                What::Call(f) => said.calls.iter().find(|(g, ..)| *g == f),
                _ => None,
            };
            if let Some((g, params, _)) = known {
                self.promises(&e.args, params, |k, end| Promise::Param(*g, k, end));
            }
            self.commit(true, was, &did);
            for (k, (a, b)) in was.results.iter().zip(i.results.iter()).filter(|_| e.what != What::Unless).enumerate() {
                let x = self.t.leaf();
                self.set(*a, x);
                self.val[*b as usize] = x;
                if let Some((g, ends)) = known.and_then(|(g, _, results)| Some((*g, results.get(k)?))) {
                    self.is_promised(x, *ends, Promise::Result(g, k as u32, super::End::Least));
                }
            }
            self.here.at.1 += 1;
            let touches = match e.what {
                What::Unless | What::ReadShared => return Ok(true),
                What::WriteShared => (true, false),
                What::Call(_) | What::Routine(_) => {
                    self.here.own = self.t.leaf();
                    (was.touches.memory | i.touches.memory, was.touches.size | i.touches.size)
                }
            };
            if touches.0 {
                let m = self.t.leaf();
                (self.here.old, self.here.new) = (m, m);
            }
            if touches.1 {
                self.here.size = self.t.leaf();
                self.lies(self.here.size, SIZES);
            }
            return Ok(true);
        }
    }

    /// The function returns or ends the program.
    fn end(&mut self, end: &End) -> Result<()> {
        let step = self.next()?;
        let old = self.old;
        let was = &old.blocks[self.here.at.0 as usize].end;
        let list = |me: &mut Walk, old: bool, all: &[Arg]| all.iter().map(|a| me.arg(old, a)).collect::<Result<Vec<T>>>();
        match (end, step) {
            (End::Ret(vals), Step::End) => {
                let End::Ret(before) = was else { return differs("the function did not return here") };
                let (a, b) = (list(self, true, before)?, list(self, false, vals)?);
                if a.len() != b.len() || !a.iter().zip(&b).all(|(a, b)| self.same(*a, *b)) {
                    return differs(format!("it returns {}", self.unlike(&a, &b)));
                }
                let said = self.said;
                self.promises(&a, &said.results, |k, end| Promise::Result(said.own, k, end));
                if !self.same_memory() {
                    return differs(format!("it leaves in the memory {}", self.t.unlike(self.here.old, self.here.new)));
                }
                Ok(())
            }
            (End::Exit(v), Step::End) => {
                let End::Exit(before) = was else { return differs("the program did not end here") };
                let (a, b) = (self.arg(true, before)?, self.arg(false, v)?);
                if self.same(a, b) {
                    Ok(())
                } else {
                    differs("it ends the program with another status")
                }
            }
            (End::Tail(f, args), Step::Event(did)) => {
                let args = list(self, false, args)?;
                let was = &old.blocks[self.here.at.0 as usize].insts[self.here.at.1 as usize];
                let Some(e) = &did.event else { return differs("an event is missing") };
                if e.what != What::Call(*f) || e.args.len() != args.len() || !e.args.iter().zip(&args).all(|(a, b)| self.same(*a, *b)) {
                    return differs("the last call of the function is another one");
                }
                if !self.same_memory() {
                    return differs("what is in the memory at the last call is not the same");
                }
                let said = self.said;
                let known = said.calls.iter().find(|(g, ..)| g == f);
                if let Some((g, params, _)) = known {
                    self.promises(&args, params, |k, end| Promise::Param(*g, k, end));
                }
                let mut given = Vec::new();
                for (k, v) in was.results.iter().enumerate() {
                    let x = self.t.leaf();
                    if let Some((g, ends)) = known.and_then(|(g, _, results)| Some((*g, results.get(k)?))) {
                        self.is_promised(x, *ends, Promise::Result(g, k as u32, super::End::Least));
                    }
                    self.set(*v, x);
                    given.push(x);
                }
                // Whatever it did to the memory, nothing else may happen to that.
                let m = self.t.leaf();
                self.here = Here { at: (self.here.at.0, self.here.at.1 + 1), old: m, new: m, ..self.here };
                let Step::End = self.next()? else { return differs("something was done behind the last call") };
                let End::Ret(before) = &old.blocks[self.here.at.0 as usize].end else { return differs("the function did not return here") };
                let before = list(self, true, before)?;
                if self.here.old != m || before != given {
                    return differs("it did not return what the last call gives");
                }
                self.promises(&given, &said.results, |k, end| Promise::Result(said.own, k, end));
                Ok(())
            }
            _ => differs("the function did not end here"),
        }
    }

    // -----------------------------------------------------------------------------------
    // Blocks

    pub(super) fn run(&mut self) -> Result<()> {
        match self.walk() {
            Ok(()) if self.again => Err(Stop::Again),
            // It may be that only because of something that turned out to be wrong, or because of a guess that is.
            Err(Stop::Differs(_)) if self.again || self.guesses() => Err(Stop::Again),
            other => other,
        }
    }

    /// Takes back what was guessed of the values that change in loops. `false`: there is nothing left.
    fn guesses(&mut self) -> bool {
        let mut some = false;
        for (kept, n) in self.kept.iter().zip(0..).filter(|(_, n)| self.hints.loops[*n as usize]) {
            for (v, said) in kept.iter().flat_map(|k| &k.values) {
                if matches!(said, Known::Is(_)) && kept.iter().any(|k| k.varies.contains(v)) && !self.apart.contains_key(&(n, *v)) {
                    self.apart.insert((n, *v), *v);
                    some = true;
                }
            }
        }
        some
    }

    fn walk(&mut self) -> Result<()> {
        let mut tasks = vec![Task::Block(0)];
        self.runs(0, 1);
        while let Some(task) = tasks.pop() {
            match task {
                Task::Undo(m) => self.undo(m),
                Task::Block(b) => self.block(b, &mut tasks)?,
                Task::Edge(b, k, here) => self.edge(b, k as usize, here, &mut tasks)?,
                Task::Join(b, here) => self.join(b, here, &mut tasks)?,
            }
        }
        Ok(())
    }

    fn block(&mut self, b: u32, tasks: &mut Vec<Task>) -> Result<()> {
        let new = self.new;
        let block = &new.blocks[b as usize];
        self.depth = 2 * self.new_shape.depth[b as usize] + 2;
        for (k, i) in block.insts.iter().enumerate() {
            self.place = (b, k as u32);
            let m = self.mark();
            match self.new_inst(i) {
                Ok(true) => {}
                Ok(false) => return Ok(()),
                Err(e) => return self.unless_impossible(m, e),
            }
        }
        self.place = (b, block.insts.len() as u32);
        let count = edges(&block.end).len();
        if count == 0 {
            let m = self.mark();
            return self.end(&block.end).or_else(|e| self.unless_impossible(m, e));
        }
        let shape = self.new_shape;
        let joins = self.hints.children.of(b).iter().filter(|c| shape.into[**c as usize] > 1);
        // The last one is done first.
        let mut all: Vec<Task> = joins.map(|c| Task::Join(*c, self.here)).collect();
        all.sort_by_key(|t| {
            if let Task::Join(c, _) = t {
                std::cmp::Reverse(shape.place[*c as usize])
            } else {
                unreachable!("they are joins")
            }
        });
        tasks.extend(all);
        tasks.extend((0..count as u32).rev().map(|k| Task::Edge(b, k, self.here)));
        Ok(())
    }

    fn edge(&mut self, b: u32, k: usize, here: Here, tasks: &mut Vec<Task>) -> Result<()> {
        let new = self.new;
        let block = &new.blocks[b as usize];
        self.place = (b, block.insts.len() as u32);
        let e = &edges(&block.end)[k];
        let m = self.mark();
        self.here = here;
        self.depth = 2 * self.new_shape.depth[b as usize] + 3;
        let q = self.questions(false, &block.end)?[k];
        if !self.facts.assume(&mut self.t, q, true) {
            self.undo(m);
            return Ok(());
        }
        let mut args = Vec::with_capacity(e.args.len());
        for a in &e.args {
            args.push(self.arg(false, a)?);
        }
        if self.new_shape.into[e.to as usize] == 1 {
            for (p, a) in new.blocks[e.to as usize].params.iter().zip(args) {
                self.val[*p as usize] = a;
            }
            self.keep_up(e.to)?;
            tasks.push(Task::Undo(m));
            tasks.push(Task::Block(e.to));
            return Ok(());
        }
        let back = self.new_shape.back(b, e.to);
        let Some(to) = self.hints.at(self.old, e.to) else { return differs(format!("nobody says what block {} was", e.to)) };
        // From in front of a block to that block nothing has to happen, and within one no edge.
        let in_front = |b: u32| matches!(self.hints.was(b), Was::Before(o) | Was::Entry(o) if o == to.0);
        let first = here.moved || in_front(e.to) || in_front(b);
        self.here.moved = to.1 > 0 || !back && here.at == to && first;
        self.go(to, e.to, &args, SPLITS)?;
        self.undo(m);
        Ok(())
    }

    /// Runs the old graph to where the new one is, if nothing has to happen and to be decided on the way. Otherwise each block behind this one
    /// would have to do it.
    fn keep_up(&mut self, new: u32) -> Result<()> {
        let to = match self.hints.was(new) {
            Was::Block(o) if self.old_shape.into[o as usize] == 1 => (o, 0),
            _ => return Ok(()),
        };
        let start = self.here;
        let m = self.mark();
        for _ in 0..KEEP_UP {
            if self.here.at == to {
                return Ok(());
            }
            let (b, i) = self.here.at;
            let block = &self.old.blocks[b as usize];
            if i as usize == block.insts.len() && edges(&block.end).len() > 1 {
                let all = self.questions(true, &block.end)?;
                if !all.iter().any(|q| self.facts.decide(&self.t, *q) == Some(true)) {
                    break;
                }
            }
            let Step::On = self.step()? else { break };
        }
        self.undo(m);
        self.here = start;
        Ok(())
    }

    /// Runs the old graph until it is at the start of `to`, on each of its ways.
    fn go(&mut self, to: (u32, u32), new: u32, args: &[T], splits: u32) -> Result<()> {
        let m = self.mark();
        self.go_all(to, new, args, splits).or_else(|e| self.unless_impossible(m, e))
    }

    fn go_all(&mut self, to: (u32, u32), new: u32, args: &[T], splits: u32) -> Result<()> {
        let mut left = STEPS;
        loop {
            // Where a loop is entered is not where it goes on.
            let turn = self.here.back && self.hints.was(new) == Was::Entry(to.0);
            if self.here.moved && self.here.at == to && !turn {
                return self.arrive(to, new, args);
            }
            left = left.saturating_sub(1);
            if left == 0 {
                return differs("the graph as it was does not get there");
            }
            match self.step()? {
                Step::On => {}
                Step::Event(did) => {
                    let old = self.old;
                    let was = &old.blocks[self.here.at.0 as usize].insts[self.here.at.1 as usize];
                    match did.event {
                        Some(Event { what: What::ReadShared, .. }) => {
                            let x = self.t.leaf();
                            self.set(was.results[0], x);
                            self.here.at.1 += 1;
                        }
                        Some(e) => return differs(format!("{:?} is gone, which was in block {}", e.what, self.here.at.0)),
                        None => return differs("an event is missing"),
                    }
                }
                Step::End => return differs(format!("the function ended in block {}", self.here.at.0)),
                Step::Split => {
                    if self.merge(to.0, &mut left)? || self.renewed()? {
                        continue;
                    }
                    let Some(splits) = splits.checked_sub(1) else { return differs("there are too many ways in the graph as it was") };
                    let old = self.old;
                    let start = self.here;
                    let all = self.questions(true, &old.blocks[start.at.0 as usize].end)?;
                    for (k, q) in all.iter().enumerate() {
                        let m = self.mark();
                        self.here = start;
                        if self.facts.assume(&mut self.t, *q, true) {
                            self.take(k)?;
                            self.go(to, new, args, splits)?;
                        }
                        self.undo(m);
                    }
                    return Ok(());
                }
            }
        }
    }

    /// The claim for a parameter of a block of the new graph: that it is the value of that name, if nothing else is said.
    fn claim(&self, n: u32, q: Value, o: u32) -> Option<Claim> {
        if self.apart.contains_key(&(n, q | CLAIM)) {
            return None;
        }
        if let Some(c) = self.claims.get(&q) {
            return if self.stands(c, n, o) { Some(c.clone()) } else { None };
        }
        self.old.blocks[o as usize].params.contains(&q).then_some(Claim::Same(q))
    }

    /// Whether all that a claim names is known in front of these blocks, and is there what it was last.
    fn stands(&self, c: &Claim, n: u32, o: u32) -> bool {
        let old = |v: Value| self.old_home.get(v as usize).is_some_and(|b| *b != NO && *b != o && self.old_shape.dominates(*b, o));
        let in_front = |v: Value| old(v) || self.old.blocks[o as usize].params.contains(&v);
        let new = |v: Value| self.new_home.get(v as usize).is_some_and(|b| *b != NO && *b != n && self.new_shape.dominates(*b, n));
        match c {
            // One of the block itself may be computed already.
            Claim::Same(v) => {
                let end = self.hints.at(self.old, n).map_or(0, |(_, end)| end as usize);
                in_front(*v) || self.old.blocks[o as usize].insts[..end].iter().any(|i| i.results.contains(v))
            }
            Claim::Sum(parts, _) | Claim::Load(parts, ..) => parts.iter().all(|(p, _)| match p {
                Part::Old(v) => in_front(*v),
                Part::New(v) => new(*v),
            }),
            Claim::Pair(both) => both.iter().all(|c| match c {
                Claim::Same(v) => in_front(*v),
                c => self.stands(c, n, o),
            }),
            Claim::Short(v) => in_front(*v),
        }
    }

    /// What it says, with the values that the old graph has now.
    fn claimed(&mut self, c: &Claim) -> Result<T> {
        let sum = |me: &mut Walk, parts: &[(Part, u64)], k: u64| {
            let mut x = me.t.constant(k);
            for (p, by) in parts {
                let y = match p {
                    Part::Old(v) => me.arg(true, &Arg::Value(*v))?,
                    Part::New(v) => me.arg(false, &Arg::Value(*v))?,
                };
                x = me.t.add_times(x, y, *by);
            }
            Ok(x)
        };
        Ok(match c {
            Claim::Same(v) => self.arg(true, &Arg::Value(*v))?,
            Claim::Sum(parts, k) => sum(self, parts, *k)?,
            Claim::Load(parts, k, n) => {
                let at = sum(self, parts, *k)?;
                let facts = &self.facts;
                self.t.load(self.here.old, at, *n, &|t, a, b| facts.apart(t, a, b))
            }
            Claim::Pair(both) => {
                let (a, b) = (self.claimed(&both[0])?, self.claimed(&both[1])?);
                self.t.pair(a, b)
            }
            Claim::Short(v) => {
                let x = self.arg(true, &Arg::Value(*v))?;
                self.t.short(x)
            }
        })
    }

    /// The parameters of `o` that the new block computes of its own ones: these are the instructions that do.
    fn made(&self, o: u32, n: u32) -> Vec<Value> {
        let block = &self.new.blocks[n as usize];
        let known = |p: &Value| block.params.iter().any(|q| matches!(self.claim(n, *q, o), Some(Claim::Same(v)) if v == *p));
        let made = |p: &Value| block.insts.iter().any(|i| i.results.contains(p));
        self.old.blocks[o as usize].params.iter().copied().filter(|p| !known(p) && made(p)).collect()
    }

    /// The value of `v` in the new block `n`, if its parameters are these.
    fn made_of(&mut self, n: u32, v: Value, args: &[T]) -> Result<Option<T>> {
        let new = self.new;
        let block = &new.blocks[n as usize];
        let saved: Vec<(Value, T)> = block.params.iter().map(|p| (*p, self.val[*p as usize])).collect();
        block.params.iter().zip(args).for_each(|(p, a)| self.val[*p as usize] = *a);
        let mut also = Vec::new();
        let mut found = None;
        for i in &block.insts {
            let pure =
                matches!(i.does, Does::Compute | Does::Copy | Does::Const(_)) && i.memory == crate::Memory::Nothing && i.stops.is_none();
            if !pure || i.args.iter().any(|a| matches!(a, Arg::Value(v) if self.val[*v as usize] == NONE)) {
                continue;
            }
            let did = self.sem(false, i)?;
            if did.event.is_some() || did.divides_by.is_some() {
                continue;
            }
            for (r, t) in i.results.iter().zip(did.results.iter()) {
                also.push((*r, self.val[*r as usize]));
                self.val[*r as usize] = *t;
                if *r == v {
                    found = Some(*t);
                }
            }
            if found.is_some() {
                break;
            }
        }
        also.into_iter().rev().chain(saved).for_each(|(v, t)| self.val[v as usize] = t);
        Ok(found)
    }

    /// The old graph is at the start of `o`, as the new one is at `n`, to which it passes `args`.
    fn arrive(&mut self, (o, end): (u32, u32), n: u32, args: &[T]) -> Result<()> {
        let (old, new) = (self.old, self.new);
        if !self.same_memory() {
            return differs(format!("in front of block {n} it leaves in the memory {}", self.t.unlike(self.here.old, self.here.new)));
        }
        let mut wrong = Vec::new();
        for (q, a) in new.blocks[n as usize].params.iter().zip(args) {
            let Some(c) = self.claim(n, *q, o) else { continue };
            let is = self.claimed(&c)?;
            if !self.same(is, *a) {
                wrong.push(*q | CLAIM);
            }
            if let Claim::Short(v) = c {
                if !self.t.is_single(self.cur[v as usize]) {
                    wrong.push(*q | SINGLE);
                }
            }
        }
        for (q, a) in new.blocks[n as usize].params.iter().zip(args) {
            // What cannot be shown to lie there is not said of it.
            let (lo, hi) = self.range(n, *q);
            for (end, ends) in [(LEAST, (lo, i64::MAX)), (GREATEST, (i64::MIN, hi))] {
                if ends != super::ANYWHERE && !self.has_to_lie(*a, ends) {
                    wrong.push(*q | end);
                }
            }
        }
        for v in self.made(o, n) {
            if self.apart.contains_key(&(n, v | MADE)) {
                continue;
            }
            let made = self.made_of(n, v, args)?;
            let is = self.cur[v as usize];
            if !made.is_some_and(|m| self.same(m, is)) {
                wrong.push(v | MADE);
            }
        }
        // No run may come this way at all. Then nothing has to hold for it.
        if !wrong.is_empty() && !self.facts.renew(&mut self.t) {
            return Ok(());
        }
        // What has changed since the block that dominates this one.
        let since = 2 * self.new_shape.depth[self.new_shape.above[n as usize] as usize] + 2;
        let (mut values, mut chain) = (Vec::new(), Vec::new());
        let mut at = o;
        while at != NO && (at == o || self.ran[at as usize] > since) {
            let block = &old.blocks[at as usize];
            chain.push(at);
            values.extend(block.params.iter().map(|p| (*p, self.cur[*p as usize])));
            {
                let insts = if at == o { &block.insts[..end as usize] } else { &block.insts[..] };
                values.extend(insts.iter().flat_map(|i| i.results.iter()).map(|v| (*v, self.cur[*v as usize])));
            }
            at = self.old_shape.above[at as usize];
        }
        let Some(kept) = self.kept[n as usize].take() else {
            self.differ(n, &wrong);
            self.arrivals[n as usize].push(Arrival { chain, values, args: args.to_vec(), here: self.here });
            return Ok(());
        };
        // It was there already. All that was said of it has to hold for this way, too. What does not is sorted by what it is now: those that
        // are the same here may be on all ways.
        let mut changed = false;
        let mut now: Vec<(Value, T)> = Vec::new();
        let mut names: Map<T, T> = Map::default();
        for (v, t) in &values {
            if !kept.values.iter().any(|(w, _)| w == v) {
                changed = true;
                now.push((*v, *t));
            }
        }
        for (v, said) in &kept.values {
            let is = if v & NEW == 0 {
                self.cur[*v as usize]
            } else {
                new.blocks[n as usize].params.iter().position(|q| q | NEW == *v).map_or(NONE, |k| args[k])
            };
            match said {
                Known::Is(t) if self.same(is, *t) => {}
                Known::Is(_) => {
                    changed = true;
                    now.push((*v, is));
                }
                Known::Named(x) => {
                    changed |= *names.entry(*x).or_insert(is) != is;
                    now.push((*v, is));
                }
                Known::Nothing => {}
            }
        }
        if changed {
            let mut classes: Map<(Option<Value>, T), Value> = Map::default();
            for (v, is) in now {
                let was = self.apart.get(&(n, v)).copied();
                let class = if is == NONE { v } else { *classes.entry((was, is)).or_insert(v) };
                self.apart.insert((n, v), class);
            }
            self.again = true;
        }
        for (what, said, is) in [(MEMORY, kept.memory, self.here.new), (SIZE, kept.size, self.here.size), (OWN, kept.own, self.here.own)] {
            if said.is_some_and(|m| m != is) {
                self.again = true;
                self.apart.insert((n, what), 0);
            }
        }
        self.kept[n as usize] = Some(kept);
        self.differ(n, &wrong);
        Ok(())
    }

    /// Where a parameter of the block `n` lies, each end if it held so far.
    fn range(&self, n: u32, q: Value) -> Ends {
        let of = |q: &Value| self.hints.ranges.get(q).copied();
        // One of the old graph under another name lies where that one does.
        let said = of(&q).or_else(|| if let Claim::Same(v) = self.claims.get(&q)? { of(v) } else { None });
        let (lo, hi) = said.unwrap_or(super::ANYWHERE);
        let held = |end| !self.apart.contains_key(&(n, q | end));
        (if held(LEAST) { lo } else { i64::MIN }, if held(GREATEST) { hi } else { i64::MAX })
    }

    /// These were taken for true at the block `n`. If something else was wrong, too, then maybe only because of that.
    fn differ(&mut self, n: u32, wrong: &[Value]) {
        if self.again || wrong.is_empty() {
            return;
        }
        for what in wrong {
            self.apart.insert((n, *what), 0);
        }
        // If the block was not there yet, nothing depends on it.
        self.again = self.kept[n as usize].is_some();
    }

    /// A block with several ways to it.
    fn join(&mut self, n: u32, here: Here, tasks: &mut Vec<Task>) -> Result<()> {
        let arrivals = std::mem::take(&mut self.arrivals[n as usize]);
        if arrivals.is_empty() {
            return Ok(());
        }
        let (old, new) = (self.old, self.new);
        let Some((o, end)) = self.hints.at(old, n) else { return differs("nobody says what this block was") };
        self.place = (n, 0);
        let m = self.mark();
        tasks.push(Task::Undo(m));
        self.here = here;
        self.depth = 2 * self.new_shape.depth[n as usize] + 2;
        // The blocks of the old graph whose values are others now.
        let looped = self.hints.loops[n as usize];
        // All loops that begin on the way from there are the one of this block.
        let head = self.old_shape.loops(o).take_while(|h| looped && !self.old_shape.loops(here.at.0).any(|k| k == *h)).last();
        // The way may have gone into it before: then it is one of which this block has a parameter.
        let inner = || {
            let mut parts = Vec::new();
            for q in &new.blocks[n as usize].params {
                match self.claims.get(q) {
                    Some(Claim::Same(v)) => parts.push(*v),
                    Some(Claim::Sum(all, _) | Claim::Load(all, ..)) => {
                        parts.extend(all.iter().filter_map(|(p, _)| if let Part::Old(v) = p { Some(*v) } else { None }))
                    }
                    _ => {}
                }
            }
            let of = |h: &u32| old.blocks[*h as usize].params.iter().any(|p| parts.contains(p));
            self.old_shape.loops(o).find(of).or(self.old_shape.loops(o).next())
        };
        let head = if looped { head.or_else(inner) } else { None }.unwrap_or(NO);
        let mut chain = vec![o];
        let mut at = o;
        let mut inside = head != NO;
        while at != 0 {
            inside &= at != head;
            at = self.old_shape.above[at as usize];
            let ran = arrivals.iter().any(|a| a.chain.contains(&at)) || self.of_block(at).any(|v| self.apart.contains_key(&(n, v)));
            if !inside && !ran {
                break;
            }
            chain.push(at);
        }
        chain.reverse();
        let params = &new.blocks[n as usize].params;
        // In a loop the parameters of its blocks are seldom what they were at first. Nothing is known of the ways that lead back.
        let inside: Vec<u32> = chain.iter().copied().skip_while(|b| *b != head).collect();
        let params_of = |b: &u32| old.blocks[*b as usize].params.iter().map(|p| (*b, *p)).collect::<Vec<_>>();
        let varies: Vec<Value> = (inside.iter().flat_map(params_of))
            .filter(|(b, p)| *b == head || !matches!(self.begins[*p as usize], Some(Arg::Const(_))))
            .map(|(_, p)| p)
            .filter(|p| !self.steady[0].contains(p))
            .collect();
        let new_ones = params.iter().filter(|q| looped && !self.steady[1].contains(q)).map(|q| q | NEW);
        let varies = varies.into_iter().chain(new_ones).collect();
        let mut kept = Kept { values: Vec::new(), varies, memory: None, size: None, own: None };
        // What a value of the old graph is on each of the ways.
        let ways = |me: &Walk, v: Value| -> Vec<T> {
            arrivals.iter().map(|a| a.values.iter().find(|(w, _)| *w == v).map_or(me.cur[v as usize], |(_, t)| *t)).collect()
        };
        // Those that are the same on each way have one name.
        let mut names: Map<(Vec<T>, Value), T> = Map::default();
        let mut say = |me: &mut Walk, v: Value, ways: Vec<T>, guess: bool| -> Known {
            let class = me.apart.get(&(n, v)).copied();
            let first = ways[0];
            if class.is_none() && guess && first != NONE && ways.iter().all(|t| *t == first) {
                return Known::Is(first);
            }
            if ways.contains(&NONE) || looped && class.is_none() {
                return Known::Named(me.t.leaf());
            }
            Known::Named(*names.entry((ways, class.unwrap_or(ANY))).or_insert_with(|| me.t.leaf()))
        };
        let of = |said: &Known| match said {
            Known::Is(t) | Known::Named(t) => *t,
            Known::Nothing => NONE,
        };
        // Parameters that are a value of the old graph.
        let mut same: Vec<(Value, Known)> = Vec::new();
        for (k, q) in params.iter().enumerate() {
            let claim = self.claim(n, *q, o);
            // A short one gets its value from that of the old graph, which has a name of its own as well.
            let short = matches!(claim, Some(Claim::Short(_)));
            let said = match claim {
                Some(Claim::Same(v) | Claim::Short(v)) => match same.iter().find(|(w, _)| *w == v) {
                    Some((_, said)) => *said,
                    None => {
                        // It has been checked that both are the same. One that is not known on all ways is not looked for.
                        let known = arrivals.iter().all(|a| a.values.iter().any(|(w, _)| *w == v));
                        if short && !known {
                            self.val[*q as usize] = NONE;
                            continue;
                        }
                        let all = if known { ways(self, v) } else { arrivals.iter().map(|a| a.args[k]).collect() };
                        // Nobody passes what never changes.
                        let changes = inside.iter().any(|b| self.of_block(*b).any(|w| w == v));
                        let said = say(self, v, all, !changes);
                        same.push((v, said));
                        said
                    }
                },
                Some(_) => Known::Nothing,
                None => {
                    let said = say(self, *q | NEW, arrivals.iter().map(|a| a.args[k]).collect(), true);
                    kept.values.push((*q | NEW, said));
                    said
                }
            };
            self.val[*q as usize] = if short { NONE } else { of(&said) };
        }
        // Then such a value, made longer again, is what it was.
        let singles: Vec<Value> = (params.iter().filter(|q| !self.apart.contains_key(&(n, *q | SINGLE))))
            .filter_map(|q| if let Some(Claim::Short(v)) = self.claim(n, *q, o) { Some(v) } else { None })
            .collect();
        let made = self.made(o, n);
        let mut late = Vec::new();
        let mut reached = true;
        for (k, b) in chain.iter().enumerate() {
            let block = &old.blocks[*b as usize];
            self.runs(*b, self.depth);
            for p in &block.params {
                let said = if let Some((_, said)) = same.iter().find(|(w, _)| w == p) {
                    *said
                } else if *b == o && made.contains(p) && !self.apart.contains_key(&(n, *p | MADE)) {
                    late.push(*p);
                    Known::Nothing
                } else {
                    let all = ways(self, *p);
                    // It may be what it was when its block was entered.
                    let first = match self.begins[*p as usize] {
                        Some(Arg::Value(w))
                            if *b != head && inside.contains(b) && !self.apart.contains_key(&(n, *p)) && all == ways(self, w) =>
                        {
                            Some(kept.values.iter().find(|(v, _)| *v == w).map_or(Known::Is(self.cur[w as usize]), |(_, said)| *said))
                        }
                        _ => None,
                    };
                    match first {
                        Some(said @ (Known::Is(_) | Known::Named(_))) => said,
                        _ => say(self, *p, all, true),
                    }
                };
                kept.values.push((*p, said));
                if let (Known::Named(x), true) = (said, singles.contains(p)) {
                    self.t.has_single(x);
                }
                self.set(*p, of(&said));
            }
            for i in if *b == o { &block.insts[..end as usize] } else { &block.insts[..] } {
                let known = i.results.iter().all(|r| same.iter().any(|(w, _)| w == r));
                if !known
                    && matches!(i.does, Does::Compute | Does::Copy | Does::Const(_) | Does::Secret(_) | Does::Held(_))
                    && i.stops.is_none()
                {
                    // What it finds outside of its arguments was that of the time when it ran.
                    let pure = matches!(i.memory, crate::Memory::Nothing | crate::Memory::Address(_));
                    if pure {
                        let did = self.sem(true, i)?;
                        self.commit(true, i, &did);
                        i.results.iter().for_each(|r| kept.values.push((*r, Known::Nothing)));
                        continue;
                    }
                }
                for r in i.results.iter() {
                    let said = if let Some((_, said)) = same.iter().find(|(w, _)| w == r) {
                        *said
                    } else {
                        let all = ways(self, *r);
                        say(self, *r, all, true)
                    };
                    kept.values.push((*r, said));
                    if let (Known::Named(x), true) = (said, singles.contains(r)) {
                        self.t.has_single(x);
                    }
                    self.set(*r, of(&said));
                }
                // It ran, so what it accesses is good.
                self.again(i)?;
            }
            // The branch that leads to the next one of these blocks.
            let Some(next) = chain.get(k + 1) else { break };
            let mut ways = edges(&block.end)
                .iter()
                .enumerate()
                .filter(|(_, e)| self.old_shape.front[e.to as usize] == 1 && self.old_shape.dominates(e.to, *next));
            if let (Some((k, _)), None) = (ways.next(), ways.next()) {
                let q = self.questions(true, &block.end)?[k];
                reached &= self.facts.assume(&mut self.t, q, true);
            }
        }
        // The memory and what belongs to it.
        let writes = looped && self.hints.writes[n as usize];
        let one = |me: &mut Walk, what: Value, of: &dyn Fn(&Here) -> T, changes: bool| {
            let first = of(&arrivals[0].here);
            if !changes && !me.apart.contains_key(&(n, what)) && arrivals.iter().all(|a| of(&a.here) == first) {
                (first, Some(first))
            } else {
                (me.t.leaf(), None)
            }
        };
        let (memory, said) = one(self, MEMORY, &|h| h.new, writes);
        kept.memory = said;
        let (size, said) = one(self, SIZE, &|h| h.size, false);
        kept.size = said;
        self.lies(size, SIZES);
        let (own, said) = one(self, OWN, &|h| h.own, false);
        kept.own = said;
        self.here = Here { at: (o, end), moved: false, back: false, old: memory, new: memory, size, own };
        for q in params {
            if self.val[*q as usize] == NONE {
                self.val[*q as usize] = match self.claim(n, *q, o) {
                    Some(c) => self.claimed(&c)?,
                    None => return differs("a parameter is not known"),
                };
            }
        }
        for q in params {
            let ends = self.range(n, *q);
            if ends != super::ANYWHERE {
                self.lies(self.val[*q as usize], ends);
            }
        }
        for p in late {
            let args: Vec<T> = params.iter().map(|q| self.val[*q as usize]).collect();
            if let Some(x) = self.made_of(n, p, &args)? {
                self.set(p, x);
            }
        }
        self.kept[n as usize] = Some(kept);
        if reached {
            tasks.push(Task::Block(n));
        }
        Ok(())
    }

    /// The values that a block of the old graph defines.
    fn of_block(&self, b: u32) -> impl Iterator<Item = Value> + 'a {
        let block = &self.old.blocks[b as usize];
        block.params.iter().copied().chain(block.insts.iter().flat_map(|i| i.results.iter().copied()))
    }

    /// An instruction of the old graph that has run, with the values of that time, which are those of now.
    fn again(&mut self, i: &Inst) -> Result<()> {
        if let crate::Memory::Access(_) = i.memory {
            let did = self.sem(true, i)?;
            if let Some((at, n)) = did.reads {
                self.is_good(at, n);
            }
            did.writes.iter().for_each(|(at, n, _)| self.is_good(*at, *n));
        }
        Ok(())
    }
}
