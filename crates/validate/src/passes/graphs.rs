//! Random graphs, changed at random: what the checker takes for the same is run, and has to do the same.
//!
//! Most changes are wrong, and a few are what passes do: a block that is there twice, one that is split, a loop that is entered elsewhere. The
//! hints are right, or lies. `VOW_GRAPHS=300000` tries so many graphs, from number `VOW_GRAPHS_FROM` on, in place of a few thousand.

use super::numbers::{tidy_all, Bytes};
use super::rules::Dice;
use super::{check, compare, settle, Claim, Ends, Part, Passed, Said, Was};
use crate::meaning::{Asks, Gives, Lane, LaneOp, Like, Meaning, Whole, Words};
use crate::{Access, Arg, Block, Does, Edge, End, Extend, Function, Inst, Is, Memory, Stop, Test, Touches, Value, Word};
use std::collections::BTreeMap;
use vow_core::workers::Workers;

pub(super) fn inst(does: Does, meaning: Meaning, args: &[Arg], results: &[Value]) -> Inst {
    Inst {
        does,
        args: args.iter().copied().collect(),
        results: results.iter().copied().collect(),
        compares: false,
        loose: 0,
        count: None,
        word: None,
        same: None,
        beside: 0,
        test: None,
        memory: Memory::Nothing,
        is: None,
        stops: None,
        steps: &[],
        words: &[],
        meaning,
        touches: Touches::default(),
    }
}

/// How many words a value has, and which floats are in it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Kind {
    pub(super) words: usize,
    pub(super) like: Like,
}

pub(super) const INT: Kind = Kind { words: 1, like: Like::Bits };
pub(super) const REAL: Kind = Kind { words: 1, like: Like::Double };
pub(super) const SHORT: Kind = Kind { words: 1, like: Like::Short };
pub(super) const PARAMS: [Kind; 5] = [INT, INT, INT, INT, REAL];

/// A function, and what each of its values is.
#[derive(Clone, Debug)]
struct Graph {
    f: Function,
    kinds: Vec<Kind>,
}

/// What the operands of an instruction are, and what it gives.
pub(super) fn kinds(meaning: Meaning, sizes: &[usize], words: usize) -> (Vec<Kind>, Kind) {
    use LaneOp::{Less, LessOrSame, Narrow, OfInt, Splat, WidenHigh, WidenLow};
    let of = |k: usize| match meaning {
        Meaning::Real(_) | Meaning::RealOne(_) | Meaning::ToInt | Meaning::Shorten | Meaning::Pick { .. } => Like::Double,
        Meaning::PairReal(_) | Meaning::PairOne(_) | Meaning::Ask(Asks::Real { .. }) => Like::Double,
        Meaning::Choose(Asks::Real { .. }, _) if k < 2 => Like::Double,
        Meaning::Short(_) | Meaning::ShortOne(_) | Meaning::ShortPick { .. } | Meaning::Lengthen | Meaning::Zip => Like::Short,
        Meaning::Lanes { op: Splat, lane: Lane::F32 | Lane::F64, .. } | Meaning::Lanes { op: Narrow, lane: Lane::F32, .. } => Like::Double,
        Meaning::Lanes { op: WidenLow | WidenHigh, lane: Lane::F64, .. } => Like::Single,
        Meaning::Lanes { op: OfInt, .. } => Like::Bits,
        Meaning::Lanes { op, lane, .. } if op.computes() || matches!(op, LaneOp::Same | Less | LessOrSame) => match lane {
            Lane::F32 => Like::Single,
            Lane::F64 => Like::Double,
            _ => Like::Bits,
        },
        _ => Like::Bits,
    };
    let like = if let Meaning::Pick { .. } = meaning { Like::Double } else { meaning.like() };
    (sizes.iter().enumerate().map(|(k, n)| Kind { words: *n, like: of(k) }).collect(), Kind { words, like })
}

pub(super) const WHOLES: [Whole; 11] = [
    Whole::Add,
    Whole::Sub,
    Whole::Mul,
    Whole::And,
    Whole::Or,
    Whole::Xor,
    Whole::Shl,
    Whole::ShrU,
    Whole::ShrS,
    Whole::Rotate,
    Whole::Rotate32,
];
const IS: [Is; 10] = super::every::ALL_IS;

/// Builds a graph.
struct Maker<'a> {
    g: Graph,
    d: Dice,
    /// How many branches and loops there may still be.
    fuel: usize,
    /// Those of whole numbers, which most of a program is, and all others.
    meanings: &'a [(Meaning, Vec<usize>, usize)],
    /// The functions that it may call: this one and the next ones.
    calls: u32,
}

impl Maker<'_> {
    fn of<X: Copy>(&mut self, all: &[X]) -> X {
        all[self.d.below(all.len())]
    }

    fn fresh(&mut self, kind: Kind) -> Value {
        self.g.f.words.push(kind.words as u8);
        self.g.kinds.push(kind);
        self.g.f.words.len() as Value - 1
    }

    fn block(&mut self, params: Vec<Value>) -> u32 {
        self.g.f.blocks.push(Block { params, insts: Vec::new(), end: End::Exit(Arg::Const(0)) });
        self.g.f.blocks.len() as u32 - 1
    }

    fn put(&mut self, b: u32, i: Inst) {
        self.g.f.blocks[b as usize].insts.push(i);
    }

    /// One of the values that are there, mostly of the last ones, or a constant.
    fn arg(&mut self, have: &[Value], b: u32, kind: Kind) -> Arg {
        let all: Vec<Value> = have.iter().copied().filter(|v| self.g.kinds[*v as usize] == kind).collect();
        if all.is_empty() || self.d.below(5) == 0 {
            let x = match kind.like {
                Like::Bits => self.d.number(),
                Like::Double => self.d.float(),
                _ => tidy_all(Like::Short, [(f64::from_bits(self.d.float()) as f32).to_bits().into(), 0, 0, 0])[0],
            };
            if kind.words == 1 {
                return Arg::Const(x);
            }
            // A vector is a constant, or it is read from the memory.
            let v = self.fresh(kind);
            if kind.words == 2 {
                let y = if self.d.below(2) == 0 { x } else { 0 };
                let x = if kind.like == Like::Single { x | x << 32 } else { x };
                self.put(b, inst(Does::Const([x, y]), Meaning::Elsewhere, &[], &[v]));
            } else {
                let a = self.access(have, b, 32, false);
                self.put(b, loads(a, Meaning::Elsewhere, v));
            }
            return Arg::Value(v);
        }
        let n = if self.d.below(3) == 0 { all.len() } else { all.len().min(6) };
        Arg::Value(all[all.len() - 1 - self.d.below(n)])
    }

    /// Near the first two parameters, so that addresses are the same now and then.
    fn access(&mut self, have: &[Value], b: u32, bytes: u16, store: bool) -> Access {
        let base = Arg::Value(self.d.below(2) as Value);
        let (mut index, mut shift) = (Arg::Const(0), 0);
        if self.d.below(3) == 0 {
            let (x, v) = (self.arg(have, b, INT), self.fresh(INT));
            self.put(b, inst(Does::Compute, Meaning::Whole(Whole::And), &[x, Arg::Const(7)], &[v]));
            (index, shift) = (Arg::Value(v), self.d.below(4) as u8);
        }
        let disp = self.of(&[0, 0, 8, 8, 4, 16, 1, 24, -8]);
        let extend = if bytes >= 8 || store { Extend::Whole } else { self.of(&[Extend::Zero, Extend::Sign]) };
        Access { base, index, shift, disp, bytes, extend, load: !store, store, value: None, shared: false }
    }

    fn insts(&mut self, have: &mut Vec<Value>, b: u32, n: usize) {
        for _ in 0..n {
            self.one(have, b);
        }
    }

    fn one(&mut self, have: &mut Vec<Value>, b: u32) {
        let mut new = None;
        match self.d.below(40) {
            0..=10 => {
                let (x, y) = (self.arg(have, b, INT), self.arg(have, b, INT));
                let (op, v) = (self.of(&WHOLES), self.fresh(INT));
                self.put(b, inst(Does::Compute, Meaning::Whole(op), &[x, y], &[v]));
                new = Some(v);
            }
            11..=13 => {
                let args: Vec<Arg> = (0..4).map(|_| self.arg(have, b, INT)).collect();
                let asks = Asks::Whole(Test { and: self.d.below(5) == 0, is: self.of(&IS), made: false });
                let v = self.fresh(INT);
                let i = if self.d.below(3) == 0 {
                    inst(Does::Compute, Meaning::Choose(asks, crate::meaning::Other::Same), &args, &[v])
                } else {
                    inst(Does::Compute, Meaning::Ask(asks), &args[..2], &[v])
                };
                self.put(b, i);
                new = Some(v);
            }
            14..=23 => {
                // Anything else that an instruction may compute.
                let (meaning, sizes, words) = self.meanings[self.d.below(self.meanings.len())].clone();
                let (from, to) = kinds(meaning, &sizes, words);
                let mut args: Vec<Arg> = from.iter().map(|k| self.arg(have, b, *k)).collect();
                if let Meaning::Divide { .. } = meaning {
                    if self.d.below(2) == 0 {
                        args[1] = Arg::Const(self.d.number().max(1));
                    }
                }
                let v = self.fresh(to);
                self.put(b, inst(Does::Compute, meaning, &args, &[v]));
                new = Some(v);
            }
            24 => {
                // Two numbers as a value of two words, and one of those again.
                let have_two: Vec<Value> = have.iter().copied().filter(|v| self.g.kinds[*v as usize].words == 2).collect();
                let of = if self.d.below(2) == 0 { INT } else { REAL };
                let (i, v) = match have_two.last() {
                    Some(x) if self.d.below(2) == 0 => {
                        let like = if self.g.kinds[*x as usize].like == Like::Double { Like::Double } else { Like::Bits };
                        let v = self.fresh(Kind { words: 1, like });
                        let mut i = inst(Does::Compute, Meaning::Elsewhere, &[Arg::Value(*x)], &[v]);
                        i.words = if self.d.below(2) == 0 { &[(0, 0)] } else { &[(0, 1)] };
                        (i, v)
                    }
                    _ => {
                        let args = [self.arg(have, b, of), self.arg(have, b, of)];
                        let v = self.fresh(Kind { words: 2, like: of.like });
                        let mut i = inst(Does::Compute, Meaning::Elsewhere, &args, &[v]);
                        i.words = &[(0, 0), (1, 0)];
                        (i, v)
                    }
                };
                self.put(b, i);
                new = Some(v);
            }
            25..=28 => {
                let (bytes, kind, meaning) = self.of(&WORDS);
                let (a, v) = (self.access(have, b, bytes, false), self.fresh(kind));
                self.put(b, loads(a, meaning, v));
                new = Some(v);
            }
            29..=32 => {
                let (bytes, mut kind, mut meaning) = self.of(&WORDS);
                if meaning == Meaning::LoadSingle {
                    (kind, meaning) = (REAL, Meaning::StoreSingle);
                } else {
                    meaning = Meaning::Elsewhere;
                }
                let (a, x) = (self.access(have, b, bytes, true), self.arg(have, b, kind));
                self.put(b, stores(a, meaning, x));
            }
            33 => {
                // A number in the memory and another one, into the same place.
                let (mut a, x) = (self.access(have, b, 8, true), self.arg(have, b, INT));
                a.load = true;
                let op = self.of(&WHOLES[..6]);
                self.put(b, stores(a, Meaning::Whole(op), x));
            }
            34 => {
                let (x, y) = (self.arg(have, b, INT), self.arg(have, b, INT));
                let (op, v) = (self.of(&WHOLES[..3]), self.fresh(INT));
                let mut i = inst(Does::Effect, Meaning::Whole(op), &[x, y], &[v]);
                i.stops = Some(Stop { text: 7, differs: false, steps: &[] });
                self.put(b, i);
                new = Some(v);
            }
            35 => {
                let x = self.arg(have, b, INT);
                let mut i = inst(Does::Effect, Meaning::Elsewhere, &[x], &[]);
                i.memory = Memory::Below(self.of(&[Word::Size, Word::Size7]));
                self.put(b, i);
            }
            36 => {
                let v = self.fresh(INT);
                let mut i = inst(Does::Compute, Meaning::Elsewhere, &[], &[v]);
                i.memory = Memory::Runtime(self.of(&[Word::Size, Word::Size7, Word::Own]));
                self.put(b, i);
                new = Some(v);
            }
            37 => {
                // A word that threads share.
                let store = self.d.below(2) == 0;
                let mut a = self.access(have, b, 8, store);
                (a.index, a.shift, a.shared) = (Arg::Const(0), 0, true);
                if store {
                    let x = self.arg(have, b, INT);
                    self.put(b, stores(a, Meaning::Elsewhere, x));
                } else {
                    let v = self.fresh(INT);
                    self.put(b, loads(a, Meaning::Elsewhere, v));
                    new = Some(v);
                }
            }
            _ => {
                let mut args: Vec<Arg> = PARAMS.iter().map(|k| self.arg(have, b, *k)).collect();
                // The next function has addresses for the first two, too.
                args[..2].iter_mut().enumerate().for_each(|(k, a)| *a = Arg::Value(k as Value));
                if self.d.below(2) == 0 {
                    args[2] = Arg::Const(self.d.below(9) as u64);
                }
                let v = self.fresh(INT);
                let f = self.calls + 1 + self.d.below(3) as u32;
                let mut i = inst(Does::Call(f), Meaning::Elsewhere, &args, &[v]);
                i.touches = Touches { memory: self.d.below(2) == 0, size: self.d.below(6) == 0 };
                self.put(b, i);
                new = Some(v);
            }
        }
        have.extend(new);
    }

    fn branch(&mut self, have: &[Value], b: u32, x: Edge, y: Edge) -> End {
        let args = vec![self.arg(have, b, INT), self.arg(have, b, INT)];
        End::Branch {
            args,
            edges: [x, y],
            known: None,
            test: Some(Test { and: self.d.below(6) == 0, is: self.of(&IS), made: false }),
            real: None,
        }
    }

    fn end(&mut self, b: u32, end: End) {
        self.g.f.blocks[b as usize].end = end;
    }

    /// Some instructions, branches and loops. Gives the block that goes on.
    fn body(&mut self, have: &mut Vec<Value>, mut b: u32, deep: usize) -> u32 {
        for _ in 0..1 + self.d.below(3) {
            let n = self.d.below(6);
            self.insts(have, b, n);
            if deep == 0 || self.fuel == 0 {
                continue;
            }
            self.fuel -= 1;
            match self.d.below(4) {
                2 => b = self.switch(have, b),
                0 => {
                    let (x, y) = (self.block(vec![]), self.block(vec![]));
                    let end = self.branch(have, b, to(x, vec![]), to(y, vec![]));
                    self.end(b, end);
                    let (mut one, mut other) = (have.clone(), have.clone());
                    let (x, y) = (self.body(&mut one, x, deep - 1), self.body(&mut other, y, deep - 1));
                    if self.d.below(6) == 0 {
                        let all = self.results(&one, x);
                        self.end(x, End::Ret(all));
                        (b, *have) = (y, other);
                        continue;
                    }
                    let kind = self.of(&[INT, INT, INT, REAL, Kind { words: 2, like: Like::Bits }]);
                    let p = self.fresh(kind);
                    let meet = self.block(vec![p]);
                    for (from, have) in [(x, one), (y, other)] {
                        let a = self.arg(&have, from, kind);
                        self.end(from, End::Jump(to(meet, vec![a])));
                    }
                    have.push(p);
                    b = meet;
                }
                1 => b = self.a_loop(have, b, deep),
                _ => {}
            }
        }
        b
    }

    /// A jump table for the lowest two bits of a number, or for some of what they can be.
    fn switch(&mut self, have: &mut Vec<Value>, b: u32) -> u32 {
        let (x, low, p) = (self.arg(have, b, INT), self.fresh(INT), self.fresh(INT));
        self.put(b, inst(Does::Compute, Meaning::Whole(Whole::And), &[x, Arg::Const(3)], &[low]));
        have.push(low);
        let meet = self.block(vec![p]);
        let edges: Vec<Edge> = (0..1 + self.d.below(4))
            .map(|_| {
                let (side, mut have) = (self.block(vec![]), have.clone());
                let n = self.d.below(3);
                self.insts(&mut have, side, n);
                let a = self.arg(&have, side, INT);
                self.end(side, End::Jump(to(meet, vec![a])));
                to(side, vec![])
            })
            .collect();
        let exact = edges.len() == 4 && self.d.below(2) == 0;
        self.end(b, End::Switch { arg: Arg::Value(low), edges, exact });
        have.push(p);
        meet
    }

    /// A loop that counts up to a small number. Now and then it is entered in the middle, too.
    fn a_loop(&mut self, have: &mut Vec<Value>, b: u32, deep: usize) -> u32 {
        let (i, s) = (self.fresh(INT), self.fresh(INT));
        let start = self.arg(have, b, INT);
        let most = Arg::Const(1 + self.d.below(5) as u64);
        let most = if self.d.below(2) == 0 {
            most
        } else {
            let (x, v) = (self.arg(have, b, INT), self.fresh(INT));
            self.put(b, inst(Does::Compute, Meaning::Whole(Whole::And), &[x, Arg::Const(3)], &[v]));
            Arg::Value(v)
        };
        let head = self.block(vec![i, s]);
        let (again, out) = (self.block(vec![]), self.block(vec![]));
        let first = to(head, vec![Arg::Const(0), start]);
        // The second entrance: into a block behind the first one of the loop.
        if self.d.below(8) == 0 {
            let p = self.fresh(INT);
            let middle = self.block(vec![p]);
            let j = self.fresh(INT);
            let x = self.arg(have, b, INT);
            let end = self.branch(have, b, first, to(middle, vec![x]));
            self.end(b, end);
            let mut inside = have.clone();
            inside.extend([i, s]);
            let n = self.d.below(3);
            self.insts(&mut inside, head, n);
            let x = self.arg(&inside, head, INT);
            self.end(head, End::Jump(to(middle, vec![x])));
            let mut inside = have.clone();
            inside.push(p);
            let n = 1 + self.d.below(3);
            self.insts(&mut inside, middle, n);
            // It ends after some turns only if what is counted goes around with it.
            self.put(middle, inst(Does::Compute, Meaning::Whole(Whole::ShrU), &[Arg::Value(p), Arg::Const(13)], &[j]));
            let test = Some(Test { and: false, is: Is::Same, made: false });
            let back = to(head, vec![Arg::Value(j), Arg::Value(j)]);
            self.end(
                middle,
                End::Branch { args: vec![Arg::Value(j), Arg::Const(0)], edges: [to(out, vec![]), back], known: None, test, real: None },
            );
            self.end(again, End::Exit(Arg::Const(3)));
            have.push(p);
            return out;
        }
        self.end(b, End::Jump(first));
        let mut inside = have.clone();
        inside.extend([i, s]);
        let n = self.d.below(3);
        self.insts(&mut inside, head, n);
        let test = Some(Test { and: false, is: Is::Less, made: false });
        let end =
            End::Branch { args: vec![Arg::Value(i), most], edges: [to(again, vec![]), to(out, vec![])], known: None, test, real: None };
        self.end(head, end);
        *have = inside.clone();
        let last = self.body(&mut inside, again, deep - 1);
        let (next, x) = (self.fresh(INT), self.arg(&inside, last, INT));
        self.put(last, inst(Does::Compute, Meaning::Whole(Whole::Add), &[Arg::Value(i), Arg::Const(1)], &[next]));
        self.end(last, End::Jump(to(head, vec![Arg::Value(next), x])));
        out
    }

    fn results(&mut self, have: &[Value], b: u32) -> Vec<Arg> {
        vec![self.arg(have, b, INT)]
    }
}

/// How many bytes a load reads, what comes out of it, and what it computes.
const WORDS: [(u16, Kind, Meaning); 11] = [
    (8, INT, Meaning::Elsewhere),
    (8, INT, Meaning::Elsewhere),
    (4, INT, Meaning::Elsewhere),
    (2, INT, Meaning::Elsewhere),
    (1, INT, Meaning::Elsewhere),
    (8, REAL, Meaning::Elsewhere),
    (4, REAL, Meaning::LoadSingle),
    (4, SHORT, Meaning::LoadShort),
    (16, Kind { words: 2, like: Like::Bits }, Meaning::Elsewhere),
    (16, Kind { words: 2, like: Like::Single }, Meaning::Elsewhere),
    (32, Kind { words: 4, like: Like::Bits }, Meaning::Elsewhere),
];

pub(super) fn to(to: u32, args: Vec<Arg>) -> Edge {
    Edge { to, args }
}

pub(super) fn loads(mut a: Access, meaning: Meaning, v: Value) -> Inst {
    if meaning != Meaning::Elsewhere {
        a.extend = Extend::Whole;
    }
    let mut i = inst(Does::Compute, meaning, &[a.base, a.index], &[v]);
    i.memory = Memory::Access(Box::new(a));
    i
}

pub(super) fn stores(mut a: Access, meaning: Meaning, x: Arg) -> Inst {
    a.value = Some(x);
    let mut i = inst(Does::Effect, meaning, &[a.base, a.index, x], &[]);
    i.memory = Memory::Access(Box::new(a));
    i
}

/// The function with this number of a program.
fn make(seed: u64, number: u32, meanings: &[(Meaning, Vec<usize>, usize)]) -> Graph {
    let f = Function { name: String::new(), words: Vec::new(), params: Vec::new(), blocks: Vec::new() };
    let d = Dice((seed ^ u64::from(number) << 40).wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1);
    let mut m = Maker { g: Graph { f, kinds: Vec::new() }, d, fuel: 4, meanings, calls: number };
    let mut have: Vec<Value> = PARAMS.iter().map(|k| m.fresh(*k)).collect();
    m.g.f.params = have.clone();
    let (b, deep) = (m.block(vec![]), m.d.below(3));
    let last = m.body(&mut have, b, deep);
    let all = m.results(&have, last);
    m.end(last, End::Ret(all));
    m.g
}

// ---------------------------------------------------------------------------------------
// What a program does

#[derive(Clone, Debug, PartialEq)]
enum Seen {
    /// A call of a function that is not here, and what it finds in the memory.
    Call(u32, Vec<Words>, Bytes),
    Shared(u64, Option<u64>),
    Stop(u64),
    Exit(u64),
    Ret(Vec<Words>, Bytes),
    /// It has read a NaN that is not the one of this machine. From here on that would be a number and no longer these bytes, and whether they
    /// are written back to where they were would show. So nothing is asked of a run in which one of both graphs does this.
    OtherNan,
    /// These do not happen in the graphs from which others are made, or else nothing is asked of those.
    Fault(String),
    Long,
}

struct Run<'a> {
    program: &'a [Graph],
    memory: Bytes,
    size: u64,
    seen: Vec<Seen>,
    steps: usize,
    most: usize,
    /// Changes with each call.
    own: u64,
    /// The least and the greatest number that each parameter and each result has been.
    ends: BTreeMap<(u32, bool, usize), Ends>,
}

const SIZE: u64 = 1 << 16;
const STEPS: usize = 6000;

impl Run<'_> {
    fn stop<X>(&mut self, end: Seen) -> Option<X> {
        self.seen.push(end);
        None
    }

    fn note(&mut self, f: u32, results: bool, all: &[Words]) {
        for (k, x) in all.iter().enumerate() {
            let x = x[0] as i64;
            self.ends.entry((f, results, k)).and_modify(|e| *e = (e.0.min(x), e.1.max(x))).or_insert((x, x));
        }
    }

    /// What nobody knows before. Reads that others may leave out make no difference.
    fn some(&self, args: &[Words]) -> u64 {
        let before = self.seen.iter().filter(|s| !matches!(s, Seen::Shared(_, None))).count();
        let h = (before as u64 + 1).wrapping_mul(0x1234_5678_9abc_def1);
        let h = args.iter().fold(h, |h, x| h.rotate_left(9).wrapping_mul(31) ^ x[0]);
        match h % 4 {
            0 => h >> 7,
            1 => h % 9,
            2 => (h % 9).wrapping_neg(),
            _ => (1u64 << 63).wrapping_sub(h % 3),
        }
    }

    fn call(&mut self, number: u32, args: &[Words], touches: Touches) -> Option<Vec<Words>> {
        self.own += 1;
        let Some(g) = self.program.get(number as usize) else {
            let result = self.some(args);
            self.seen.push(Seen::Call(number, args.to_vec(), self.memory.clone()));
            if touches.memory {
                self.memory.write(4096 + 8 * (result % 6), 8, result.rotate_left(20));
            }
            self.size += if touches.size { 65536 } else { 0 };
            return Some(vec![[result, 0, 0, 0]]);
        };
        self.note(number, false, args);
        let results = self.function(g, args)?;
        self.note(number, true, &results);
        Some(results)
    }

    /// The results, or `None`: the program has come to an end.
    fn function(&mut self, g: &Graph, args: &[Words]) -> Option<Vec<Words>> {
        let mut values: Vec<Words> = vec![[0; 4]; g.kinds.len()];
        g.f.params.iter().zip(args).for_each(|(p, x)| values[*p as usize] = *x);
        let mut b = 0;
        loop {
            let block = &g.f.blocks[b as usize];
            for i in &block.insts {
                self.step()?;
                let all = self.inst(i, &values)?;
                for (v, x) in i.results.iter().zip(all) {
                    let same = tidy_all(g.kinds[*v as usize].like, x);
                    if same != x && matches!(&i.memory, Memory::Access(_)) {
                        return self.stop(Seen::OtherNan);
                    }
                    values[*v as usize] = same;
                }
            }
            self.step()?;
            let of = |a: &Arg| value(a, &values);
            let e = match &block.end {
                End::Jump(e) => e,
                End::Branch { args, edges, test: Some(test), .. } => {
                    let holds = Asks::Whole(*test).holds(of(&args[0])[0], of(&args[1])[0]);
                    &edges[usize::from(!holds)]
                }
                End::Switch { arg, edges, exact } => {
                    let (x, last) = (of(arg)[0], edges.len() - 1);
                    if *exact && x > last as u64 {
                        return self.stop(Seen::Fault(format!("the table of block {b} has no edge for {x}")));
                    }
                    &edges[usize::try_from(x).map_or(last, |x| x.min(last))]
                }
                End::Ret(all) => return Some(all.iter().map(of).collect()),
                End::Exit(a) => return self.stop(Seen::Exit(of(a)[0])),
                other => panic!("no graph here ends in {other:?}"),
            };
            let args: Vec<Words> = e.args.iter().map(of).collect();
            let params = &g.f.blocks[e.to as usize].params;
            params.iter().zip(args).for_each(|(p, x)| values[*p as usize] = tidy_all(g.kinds[*p as usize].like, x));
            b = e.to;
        }
    }

    fn step(&mut self) -> Option<()> {
        self.steps += 1;
        if self.steps > self.most {
            return self.stop(Seen::Long);
        }
        Some(())
    }

    fn inst(&mut self, i: &Inst, values: &[Words]) -> Option<Vec<Words>> {
        let args: Vec<Words> = i.args.iter().map(|a| value(a, values)).collect();
        let one = |x: u64| Some(vec![[x, 0, 0, 0]]);
        match (&i.memory, i.does) {
            (Memory::Below(word), _) => {
                let below = args[0][0] < if *word == Word::Size { self.size } else { self.size - 7 };
                if below {
                    Some(vec![])
                } else {
                    self.stop(Seen::Stop(0))
                }
            }
            (Memory::Runtime(word), _) => one(match word {
                Word::Size => self.size,
                Word::Size7 => self.size - 7,
                Word::Own => self.own,
            }),
            (Memory::Access(a), _) => {
                let [base, index] = [a.base, a.index].map(|x| value(&x, values)[0]);
                let (at, n) = (base.wrapping_add(index << a.shift).wrapping_add(a.disp as u64), u64::from(a.bytes));
                if at > self.size - n {
                    return self.stop(Seen::Fault(format!("{n} bytes at {at:#x}")));
                }
                if a.shared {
                    let x = a.value.map(|x| value(&x, values)[0]);
                    self.seen.push(Seen::Shared(at, x));
                    match x {
                        Some(x) => self.memory.write(at, 8, x),
                        None => return one(self.some(&[[at, 0, 0, 0]])),
                    }
                    // Another thread writes, too.
                    return Some(vec![]);
                }
                let word = |k: u64| self.memory.read(at + 8 * k, (n - 8 * k).min(8) as u8);
                let mut was: Words = std::array::from_fn(|k| if 8 * k as u64 >= n { 0 } else { word(k as u64) });
                if a.extend == Extend::Sign {
                    let up = 64 - 8 * n;
                    was[0] = ((was[0] << up) as i64 >> up) as u64;
                }
                if !a.store {
                    return match i.meaning {
                        Meaning::LoadSingle => one(f64::from(f32::from_bits(was[0] as u32)).to_bits()),
                        _ => Some(vec![was]),
                    };
                }
                let x = args[args.len() - 1];
                let x = match i.meaning {
                    Meaning::StoreSingle => tidy_all(Like::Short, [(f64::from_bits(x[0]) as f32).to_bits().into(), 0, 0, 0]),
                    Meaning::Whole(_) => match i.meaning.gives(&[was, x, [0; 4], [0; 4]], false) {
                        Gives::Value(x) => x,
                        other => panic!("{:?} gives {other:?}", i.meaning),
                    },
                    _ => x,
                };
                (0..n.div_ceil(8)).for_each(|k| self.memory.write(at + 8 * k, (n - 8 * k).min(8) as u8, x[k as usize]));
                Some(vec![])
            }
            (_, Does::Call(f)) => self.call(f, &args, i.touches),
            (_, Does::Copy) => Some(vec![args[0]]),
            (_, Does::Const(k)) => Some(vec![[k[0], k[1], 0, 0]]),
            _ if i.meaning == Meaning::Elsewhere => {
                let mut x = [0; 4];
                i.words.iter().zip(&mut x).for_each(|((arg, word), x)| *x = args[usize::from(*arg)][usize::from(*word)]);
                Some(vec![x])
            }
            _ => {
                let mut x = [[0; 4]; 4];
                args.iter().zip(&mut x).for_each(|(a, x)| *x = *a);
                match i.meaning.gives(&x, i.stops.is_some()) {
                    Gives::Value(x) => Some(vec![x]),
                    Gives::End => self.stop(Seen::Stop(i.stops.as_ref().map_or(1, |s| s.text))),
                    // Of 0 any number of zeros is right, and it is the same one each time. A division stops the machine.
                    Gives::Anything if matches!(i.meaning, Meaning::ZerosBelow { .. }) => one(0x1234_5678_9abc_def1),
                    Gives::Anything => self.stop(Seen::Fault(format!("{:?} of {x:x?}", i.meaning))),
                }
            }
        }
    }
}

fn value(a: &Arg, values: &[Words]) -> Words {
    match a {
        Arg::Const(k) => [*k, 0, 0, 0],
        Arg::Value(v) => values[*v as usize],
    }
}

fn run<'a>(program: &'a [Graph], args: &[Words], most: usize) -> Run<'a> {
    let mut r = Run { program, memory: Bytes::default(), size: SIZE, seen: Vec::new(), steps: 0, most, own: 7, ends: BTreeMap::new() };
    if let Some(all) = r.call(0, args, Touches::default()) {
        let memory = r.memory.clone();
        r.seen.push(Seen::Ret(all, memory));
    }
    r
}

fn inputs(d: &mut Dice) -> Vec<Words> {
    let a = 4096 + 8 * d.below(5) as u64;
    let b = match d.below(6) {
        0 => a,
        1 => a + 8,
        2 => a + 4,
        3 => a - 8,
        4 => SIZE - 16,
        _ => 4096 + d.below(64) as u64,
    };
    [a, b, d.number(), d.number(), d.float()].into_iter().map(|x| [x, 0, 0, 0]).collect()
}

/// Inputs for which both do not do the same, and what they do. Nothing is asked where the old one does what it never should.
fn unlike(old: &[Graph], new: &[Graph], d: &mut Dice) -> Option<String> {
    (0..24).find_map(|_| {
        let x = inputs(d);
        // The new one may have blocks on its edges, and more instructions for the same.
        let (a, b) = (run(old, &x, STEPS).seen, run(new, &x, 4 * STEPS).seen);
        if [&a, &b].iter().any(|seen| seen.last() == Some(&Seen::OtherNan)) {
            return None;
        }
        if matches!(a.last(), Some(Seen::Fault(_) | Seen::Long)) {
            return None;
        }
        let mut next = b.iter().peekable();
        for was in &a {
            if next.peek() == Some(&was) {
                next.next();
            } else if !matches!(was, Seen::Shared(_, None)) {
                // A read of a shared word may be left out, and no other one may be there.
                return Some(format!("for {x:x?} it does {:?} and not {was:?}", next.peek()));
            }
        }
        next.next().map(|more| format!("for {x:x?} it does {more:?}, too"))
    })
}

// ---------------------------------------------------------------------------------------
// Changes

/// The new graph with what is said of it.
struct New {
    g: Graph,
    was: Vec<Was>,
    claims: Vec<(Value, Claim)>,
}

impl New {
    fn of(old: &Graph) -> New {
        New { g: old.clone(), was: (0..old.f.blocks.len() as u32).map(Was::Block).collect(), claims: Vec::new() }
    }

    /// A value with the same words.
    fn like(&self, d: &mut Dice, kind: Kind) -> Option<Value> {
        let all: Vec<Value> = (0..self.g.kinds.len() as Value).filter(|v| self.g.kinds[*v as usize] == kind).collect();
        (!all.is_empty()).then(|| all[d.below(all.len())])
    }

    fn other(&self, d: &mut Dice, a: Arg, words: usize) -> Arg {
        let number = |d: &mut Dice, k: u64| match d.below(5) {
            0 => k.wrapping_add(1),
            1 => k.wrapping_sub(1),
            2 => k.wrapping_neg(),
            3 => k ^ 1 << d.below(64),
            _ => d.number(),
        };
        match a {
            Arg::Const(k) => Arg::Const(number(d, k)),
            Arg::Value(v) => match self.g.kinds[v as usize] {
                INT if d.below(5) == 0 && words == 1 => Arg::Const(d.number()),
                kind => self.like(d, kind).map_or(a, Arg::Value),
            },
        }
    }

    /// Changes something. `None`: there was nothing of the kind.
    fn change(&mut self, d: &mut Dice) -> Option<&'static str> {
        let n = self.g.f.blocks.len();
        let b = d.below(n);
        let len = self.g.f.blocks[b].insts.len();
        let k = d.below(len.max(1));
        let is = |d: &mut Dice| IS[d.below(IS.len())];
        match d.below(19) {
            0 | 1 if len > 0 => {
                let i = &self.g.f.blocks[b].insts[k];
                let mut args: Vec<Arg> = i.args.iter().copied().collect();
                if args.is_empty() {
                    return None;
                }
                let j = d.below(args.len());
                args[j] = self.other(d, args[j], 1);
                let i = &mut self.g.f.blocks[b].insts[k];
                if let Memory::Access(a) = &mut i.memory {
                    (a.base, a.index) = (args[0], args[1]);
                    a.value = a.value.map(|_| args[args.len() - 1]);
                }
                i.args = args.into_iter().collect();
                Some("another operand")
            }
            2 | 3 if len > 0 => {
                let i = &mut self.g.f.blocks[b].insts[k];
                match &mut i.meaning {
                    Meaning::Whole(op) => *op = WHOLES[d.below(if i.stops.is_some() { 3 } else { 6 })],
                    Meaning::Ask(Asks::Whole(t)) | Meaning::Choose(Asks::Whole(t), _) => t.is = is(d),
                    Meaning::Ask(Asks::Real { not, .. }) => *not = !*not,
                    Meaning::Divide { rest, .. } | Meaning::Extract { signed: rest, .. } | Meaning::High { signed: rest } => *rest = !*rest,
                    Meaning::Pick { more } | Meaning::Product { less: more } | Meaning::ShortPick { more } => *more = !*more,
                    Meaning::HighOf(k) => *k += 1,
                    Meaning::Shifted { not, .. } => *not = !*not,
                    Meaning::PairShift(_, by) => *by = (*by + 1) & 63,
                    Meaning::Lanes { op, lane, .. } => {
                        // One with the same operands.
                        const ALIKE: [LaneOp; 6] = [LaneOp::Add, LaneOp::Sub, LaneOp::Mul, LaneOp::Min, LaneOp::Max, LaneOp::Less];
                        let real = matches!(lane, Lane::F32 | Lane::F64);
                        if !ALIKE.contains(op) || real && *op == LaneOp::Less {
                            return None;
                        }
                        *op = ALIKE[d.below(5)];
                    }
                    Meaning::Real(op) | Meaning::Short(op) | Meaning::PairReal(op) => *op = super::rules::REALS[d.below(6)],
                    Meaning::RealOne(op) | Meaning::PairOne(op) => *op = super::rules::ONES[d.below(8)],
                    _ => return None,
                }
                Some("another operation")
            }
            4 if len > 1 => {
                let k = d.below(len - 1);
                self.g.f.blocks[b].insts.swap(k, k + 1);
                Some("another order")
            }
            5 | 6 if len > 0 => {
                let i = self.g.f.blocks[b].insts.remove(k);
                let c = d.below(n);
                let at = d.below(self.g.f.blocks[c].insts.len() + 1);
                self.g.f.blocks[c].insts.insert(at, i);
                Some("moved to another block")
            }
            7 if len > 0 => {
                self.g.f.blocks[b].insts.remove(k);
                Some("left out")
            }
            8 if len > 0 => {
                let mut i = self.g.f.blocks[b].insts[k].clone();
                let new: Vec<Value> = i.results.iter().map(|v| self.fresh(self.g.kinds[*v as usize])).collect::<Vec<_>>();
                i.results = new.into_iter().collect();
                let at = d.below(len + 1);
                self.g.f.blocks[b].insts.insert(at, i);
                Some("done twice")
            }
            9 => match &mut self.g.f.blocks[b].end {
                End::Branch { test: Some(t), edges, .. } => {
                    if d.below(3) == 0 {
                        edges.swap(0, 1);
                    } else {
                        t.is = is(d);
                    }
                    Some("another branch")
                }
                End::Switch { edges, exact, arg: _ } => {
                    let (x, y) = (d.below(edges.len()), d.below(edges.len()));
                    match d.below(3) {
                        0 => edges.swap(x, y),
                        1 => *exact = !*exact,
                        _ if edges.len() > 1 => _ = edges.pop(),
                        _ => return None,
                    }
                    Some("another jump table")
                }
                _ => None,
            },
            10 => {
                let mut end = self.g.f.blocks[b].end.clone();
                let all: &mut Vec<Arg> = match &mut end {
                    End::Jump(e) => &mut e.args,
                    End::Branch { args, .. } | End::Ret(args) => args,
                    _ => return None,
                };
                let at = d.below(all.len().max(1));
                let a = all.get_mut(at)?;
                *a = self.other(d, *a, 1);
                self.g.f.blocks[b].end = end;
                Some("another value at the end")
            }
            11 if n > 1 => {
                let c = 1 + d.below(n - 1);
                let params = self.g.f.blocks[c].params.clone();
                let args: Option<Vec<Arg>> = params.iter().map(|p| self.like(d, self.g.kinds[*p as usize]).map(Arg::Value)).collect();
                let e = to(c as u32, args?);
                match &mut self.g.f.blocks[b].end {
                    End::Jump(old) => *old = e,
                    End::Branch { edges, .. } => edges[d.below(2)] = e,
                    End::Switch { edges, .. } => {
                        let k = d.below(edges.len());
                        edges[k] = e;
                    }
                    _ => return None,
                }
                Some("an edge to another block")
            }
            12 if len > 0 => {
                let Memory::Access(a) = &mut self.g.f.blocks[b].insts[k].memory else { return None };
                a.disp += [1, 8, -8, 4][d.below(4)];
                Some("another address")
            }
            // One value for another one that is computed in the same way, which is right only if it is there.
            13 if len > 0 => {
                let i = self.g.f.blocks[b].insts[k].clone();
                let (Does::Compute, Some(v)) = (i.does, i.results.first()) else { return None };
                let all = self.g.f.blocks.iter().flat_map(|b| &b.insts);
                let same = |o: &&Inst| {
                    o.does == i.does && o.meaning == i.meaning && o.args == i.args && o.memory == i.memory && o.results != i.results
                };
                let same: Vec<Value> = all.filter(same).filter(|o| o.words == i.words).filter_map(|o| o.results.first().copied()).collect();
                if same.is_empty() {
                    return None;
                }
                let like = same[d.below(same.len())];
                if self.g.kinds[like as usize] != self.g.kinds[*v as usize] {
                    return None;
                }
                self.g.f.blocks[b].insts[k] = inst(Does::Copy, Meaning::Elsewhere, &[Arg::Value(like)], &[*v]);
                Some("the same value of another place")
            }
            // A branch that is decided.
            14 => {
                let edges = match &self.g.f.blocks[b].end {
                    End::Branch { edges, .. } => &edges[..],
                    End::Switch { edges, .. } => edges,
                    _ => return None,
                };
                let e = edges[d.below(edges.len())].clone();
                self.g.f.blocks[b].end = End::Jump(e);
                Some("a branch that is decided")
            }
            15 | 16 => self.twice(d),
            17 => self.split(d),
            _ => self.in_front(d),
        }
    }

    fn fresh(&mut self, kind: Kind) -> Value {
        self.g.f.words.push(kind.words as u8);
        self.g.kinds.push(kind);
        self.g.f.words.len() as Value - 1
    }

    /// One edge of some block, and where it is.
    fn edge(&mut self, d: &mut Dice) -> Option<&mut Edge> {
        let b = d.below(self.g.f.blocks.len());
        match &mut self.g.f.blocks[b].end {
            End::Jump(e) => Some(e),
            End::Branch { edges, .. } => Some(&mut edges[d.below(2)]),
            End::Switch { edges, .. } => {
                let k = d.below(edges.len());
                Some(&mut edges[k])
            }
            _ => None,
        }
    }

    /// A block is there twice, and an edge leads to the second one: so loops are unrolled and peeled, and jumps are threaded.
    fn twice(&mut self, d: &mut Dice) -> Option<&'static str> {
        let b = self.edge(d)?.to;
        let mut new = self.g.f.blocks[b as usize].clone();
        let mut names = BTreeMap::new();
        let all: Vec<Value> = new.params.iter().chain(new.insts.iter().flat_map(|i| i.results.iter())).copied().collect();
        for v in all {
            names.insert(v, self.fresh(self.g.kinds[v as usize]));
        }
        let name = |a: &mut Arg| {
            if let Arg::Value(v) = a {
                *v = names.get(v).copied().unwrap_or(*v);
            }
        };
        for p in &mut new.params {
            self.claims.push((names[p], Claim::Same(*p)));
            *p = names[p];
        }
        for i in &mut new.insts {
            i.results = i.results.iter().map(|v| names[v]).collect();
        }
        each_arg(&mut new, &name);
        let c = self.g.f.blocks.len() as u32;
        self.g.f.blocks.push(new);
        self.was.push(self.was[b as usize]);
        // Mostly an edge to the block itself, else a loop is only entered twice.
        for _ in 0..20 {
            let e = self.edge(d)?;
            if e.to == b {
                e.to = c;
                return Some("a block that is there twice");
            }
        }
        None
    }

    fn split(&mut self, d: &mut Dice) -> Option<&'static str> {
        let b = d.below(self.g.f.blocks.len());
        let all = &self.g.f.blocks[b].insts;
        let at: Vec<usize> = (0..all.len()).filter(|k| !all[*k].results.is_empty()).collect();
        let k = *at.get(d.below(at.len().max(1)))?;
        let v = self.g.f.blocks[b].insts[k].results[0];
        let rest = self.g.f.blocks[b].insts.split_off(k + 1);
        let c = self.g.f.blocks.len() as u32;
        let end = std::mem::replace(&mut self.g.f.blocks[b].end, End::Jump(to(c, vec![])));
        self.g.f.blocks.push(Block { params: vec![], insts: rest, end });
        self.was.push(Was::Behind(v));
        Some("a block that is split")
    }

    fn in_front(&mut self, d: &mut Dice) -> Option<&'static str> {
        let c = self.g.f.blocks.len() as u32;
        let e = self.edge(d)?;
        let old = std::mem::replace(e, to(c, vec![]));
        self.was.push(if d.below(2) == 0 { Was::Before(old.to) } else { Was::Entry(old.to) });
        self.g.f.blocks.push(Block { params: vec![], insts: vec![], end: End::Jump(old) });
        Some("a block on an edge")
    }

    fn changes(&mut self, d: &mut Dice) -> Vec<&'static str> {
        let some = 1 + d.below(3);
        let mut all = Vec::new();
        for _ in 0..40 {
            all.extend(self.change(d));
            if all.len() == some {
                break;
            }
        }
        all
    }

    /// What is said of it. Of each third one some of it is not so.
    fn said(&self, old: &Graph, own: u32, d: &mut Dice) -> Said {
        let mut said = Said { was: self.was.clone(), claims: self.claims.clone(), own, ..Said::default() };
        if d.below(3) > 0 {
            return said;
        }
        let (blocks, values) = (old.f.blocks.len(), old.f.words.len());
        for w in &mut said.was {
            if d.below(6) == 0 {
                let b = d.below(blocks) as u32;
                *w = [Was::Nothing, Was::Block(b), Was::Before(b), Was::Entry(b), Was::Behind(d.below(values) as Value)][d.below(5)];
            }
        }
        for p in self.g.f.blocks.iter().flat_map(|b| &b.params) {
            if d.below(4) == 0 {
                let c = d.below(20) as i64;
                said.ranges.push((*p, [(0, 10), (0, i64::MAX), (i64::MIN, 0), (-5, c), (c, c + 3)][d.below(5)]));
            }
            if d.below(6) == 0 {
                let v = Part::Old(d.below(values) as Value);
                let all =
                    [Claim::Sum(vec![(v, 1)], d.number()), Claim::Sum(vec![(v, d.number())], 0), Claim::Same(d.below(values) as Value)];
                said.claims.push((*p, all[d.below(3)].clone()));
            }
        }
        said
    }
}

fn each_arg(b: &mut Block, f: &dyn Fn(&mut Arg)) {
    for i in &mut b.insts {
        let mut all: Vec<Arg> = i.args.iter().copied().collect();
        all.iter_mut().for_each(f);
        i.args = all.into_iter().collect();
        if let Memory::Access(a) = &mut i.memory {
            [&mut a.base, &mut a.index].into_iter().chain(&mut a.value).for_each(f);
        }
    }
    match &mut b.end {
        End::Jump(e) => e.args.iter_mut().for_each(f),
        End::Branch { args, edges, .. } => args.iter_mut().chain(edges.iter_mut().flat_map(|e| &mut e.args)).for_each(f),
        End::Ret(all) | End::Tail(_, all) => all.iter_mut().for_each(f),
        End::Switch { arg, edges, .. } => std::iter::once(arg).chain(edges.iter_mut().flat_map(|e| &mut e.args)).for_each(f),
        End::Exit(arg) => f(arg),
    }
}

// ---------------------------------------------------------------------------------------
// The tests

pub(super) fn number(name: &str) -> Option<u64> {
    std::env::var(name).ok()?.parse().ok()
}

fn seeds(few: u64) -> std::ops::Range<u64> {
    let from = number("VOW_GRAPHS_FROM").unwrap_or(1);
    from..from + number("VOW_GRAPHS").unwrap_or(few)
}

/// Whether there are as many of them as without `VOW_GRAPHS`: of a few nobody can say how many pass.
fn are_many(few: u64) -> bool {
    number("VOW_GRAPHS").is_none_or(|n| n >= few)
}

fn text(g: &Graph) -> String {
    let block = |(k, b): (usize, &Block)| {
        let inst = |i: &Inst| {
            let access = match &i.memory {
                Memory::Access(a) => {
                    format!("{} bytes at {:?} + {:?} << {} + {} {:?}", a.bytes, a.base, a.index, a.shift, a.disp, a.extend)
                }
                other => format!("{other:?}"),
            };
            format!("  {:?} = {:?} {:?} {:?} {access} {:?} {:?}\n", i.results, i.does, i.meaning, i.args, i.words, i.stops)
        };
        let insts: String = b.insts.iter().map(inst).collect();
        format!("{k} {:?}:\n{insts}  {:?}\n", b.params, b.end)
    };
    g.f.blocks.iter().enumerate().map(block).collect()
}

/// A graph is the same as itself, and what is taken for the same after a change does the same.
#[test]
fn what_is_accepted_does_the_same() {
    let meanings = super::every::meanings();
    let (mut accepted, mut refused, mut by) = (0, 0, BTreeMap::<&str, usize>::new());
    for seed in seeds(3000) {
        let old = make(seed, 0, &meanings);
        let mut d = Dice(seed.wrapping_mul(0xd134_2543_de82_ef95) | 1);
        let itself = New::of(&old);
        let same = check(&old.f, &itself.g.f, &Said { was: itself.was, ..Said::default() }, false);
        assert!(same.is_ok(), "seed {seed}: it is not what it is: {same:?}\n{}", text(&old));
        for _ in 0..8 {
            let mut new = New::of(&old);
            let how = new.changes(&mut d);
            let said = new.said(&old, 0, &mut d);
            if check(&old.f, &new.g.f, &said, false).is_err() {
                refused += 1;
                continue;
            }
            accepted += 1;
            how.iter().for_each(|h| *by.entry(h).or_default() += 1);
            if let Some(wrong) = unlike(std::slice::from_ref(&old), std::slice::from_ref(&new.g), &mut d) {
                panic!("seed {seed}: {how:?} is accepted, and {wrong}\n{said:?}\nold\n{}new\n{}", text(&old), text(&new.g));
            }
        }
    }
    println!("{accepted} accepted, {refused} refused: {by:?}");
    assert!(accepted > refused / 5 || !are_many(3000), "{accepted} accepted and {refused} refused");
}

/// Calls say what the function that they call does to the memory, and a few say less than that.
fn say_what_is_touched(all: &mut [Graph], d: &mut Dice) {
    let mut does = vec![Touches::default(); all.len()];
    for k in (0..all.len()).rev() {
        for i in all[k].f.blocks.iter_mut().flat_map(|b| &mut b.insts) {
            if let Does::Call(f) = i.does {
                let all = does.get(f as usize).copied().unwrap_or(Touches { memory: true, size: true });
                i.touches = if d.below(40) == 0 { Touches { memory: false, ..all } } else { all };
                does[k] = does[k].and(all);
            }
            does[k].memory |= matches!(&i.memory, Memory::Access(a) if a.store);
        }
    }
}

/// Three functions that call each other, each of which takes for granted between which numbers its parameters and the results of the others lie.
/// What is said of these numbers was seen in some runs, and may not be so in others.
#[test]
fn what_is_accepted_does_the_same_with_what_functions_promise_each_other() {
    let meanings = super::every::meanings();
    let (mut accepted, mut refused) = (0, 0);
    for seed in seeds(1500) {
        let mut old: Vec<Graph> = (0..3).map(|k| make(seed, k, &meanings)).collect();
        let mut d = Dice(seed.wrapping_mul(0xd134_2543_de82_ef95) | 1);
        say_what_is_touched(&mut old, &mut d);
        let mut ends: BTreeMap<(u32, bool, usize), Ends> = BTreeMap::new();
        for _ in 0..12 {
            for (k, (lo, hi)) in run(&old, &inputs(&mut d), STEPS).ends {
                ends.entry(k).and_modify(|e| *e = (e.0.min(lo), e.1.max(hi))).or_insert((lo, hi));
            }
        }
        for _ in 0..4 {
            // One end of some is not said, and one of some others is not so.
            let mut of = |f: u32, results: bool, n: usize| -> Vec<Ends> {
                (0..n)
                    .map(|k| {
                        let (lo, hi) = ends.get(&(f, results, k)).copied().unwrap_or((0, 9));
                        let lo = [lo, lo, lo.saturating_sub(3), i64::MIN, i64::MIN][d.below(5)];
                        let hi = [hi, hi, hi.saturating_add(3), i64::MAX, if d.below(8) == 0 { hi.saturating_sub(1).max(lo) } else { hi }]
                            [d.below(5)];
                        (lo, hi)
                    })
                    .collect()
            };
            let told: Vec<(Vec<Ends>, Vec<Ends>)> = (0..3).map(|f| (of(f, false, PARAMS.len() - 1), of(f, true, 1))).collect();
            let (mut new, mut all, mut how): (_, Vec<Passed>, _) = (old.clone(), Vec::new(), Vec::new());
            let mut wrong = false;
            for (k, g) in old.iter().enumerate() {
                let mut n = New::of(g);
                if d.below(3) == 0 {
                    how.push((k, n.changes(&mut d)));
                }
                let mut said = n.said(g, k as u32, &mut d);
                (said.params, said.results) = told[k].clone();
                said.calls = (k + 1..3).map(|f| (f as u32, told[f].0.clone(), told[f].1.clone())).collect();
                match compare(g.f.clone(), n.g.f.clone(), said) {
                    Ok(passed) => all.push(passed),
                    Err(_) => wrong = true,
                }
                new[k] = n.g;
            }
            if wrong || settle(&mut all, &[0], Workers(1)).is_err() {
                refused += 1;
                continue;
            }
            accepted += 1;
            if let Some(wrong) = unlike(&old, &new, &mut d) {
                let all: String = old.iter().zip(&new).map(|(o, n)| format!("old\n{}new\n{}", text(o), text(n))).collect();
                panic!("seed {seed}: {how:?} is accepted, and {wrong}\n{told:?}\n{all}");
            }
        }
    }
    println!("{accepted} accepted, {refused} refused");
    assert!(accepted > refused / 5 || !are_many(1500), "{accepted} accepted and {refused} refused");
}

/// What is no graph of a function is refused, and nothing stops the checker.
#[test]
fn what_is_broken_is_refused() {
    let meanings = super::every::meanings();
    let nothing = Function { name: String::new(), words: Vec::new(), params: Vec::new(), blocks: Vec::new() };
    assert!(check(&nothing, &nothing, &Said::default(), false).is_err());
    let (mut passed, mut refused) = (0, 0);
    for seed in seeds(3000) {
        let old = make(seed, 0, &meanings);
        let mut d = Dice(seed.wrapping_mul(0x9fb2_1c65_1e98_df25) | 1);
        for _ in 0..4 {
            let mut new = New::of(&old);
            _ = new.changes(&mut d);
            let mut said = new.said(&old, 0, &mut d);
            let mut graphs = [old.f.clone(), new.g.f];
            for _ in 0..1 + d.below(3) {
                break_it(&mut graphs[d.below(4).min(1)], &mut d);
            }
            if d.below(4) == 0 {
                said.was.truncate(d.below(4));
                said.claims.push((d.below(200) as Value, Claim::Same(d.below(200) as Value)));
                said.ranges.push((d.below(200) as Value, (5, 3)));
            }
            let is_ok = compare(graphs[0].clone(), graphs[1].clone(), said).is_ok();
            let broken = graphs.each_ref().map(is_no_graph);
            assert!(!is_ok || broken == [None, None], "seed {seed}: {broken:?} is accepted");
            passed += usize::from(is_ok);
            refused += usize::from(broken != [None, None]);
        }
    }
    println!("{passed} are the same, and {refused} are no graphs");
    assert!(refused > 100 || !are_many(3000));
}

/// What is wrong with a graph whatever it is compared with, in a block that can be reached.
fn is_no_graph(f: &Function) -> Option<String> {
    let (mut seen, mut next) = (vec![false; f.blocks.len()], vec![0u32]);
    while let Some(b) = next.pop() {
        let Some(block) = f.blocks.get(b as usize) else { return Some(format!("there is no block {b}")) };
        if std::mem::replace(&mut seen[b as usize], true) {
            continue;
        }
        let edges: &[Edge] = match &block.end {
            End::Jump(e) => std::slice::from_ref(e),
            End::Branch { edges, .. } => edges,
            End::Switch { edges, .. } if edges.is_empty() => return Some(format!("the table of block {b} is empty")),
            End::Switch { edges, .. } => edges,
            End::Ret(_) | End::Tail(..) | End::Exit(_) => &[],
        };
        for e in edges {
            if f.blocks.get(e.to as usize).is_some_and(|to| to.params.len() != e.args.len()) {
                return Some(format!("block {b} gives {} values to block {}", e.args.len(), e.to));
            }
            next.push(e.to);
        }
        let made = std::cell::Cell::new(None);
        let known = |v: Value| {
            if v as usize >= f.words.len() {
                made.set(Some(v));
            }
        };
        block.params.iter().chain(block.insts.iter().flat_map(|i| i.results.iter())).for_each(|v| known(*v));
        each_arg(&mut block.clone(), &|a| {
            if let Arg::Value(v) = a {
                known(*v);
            }
        });
        if let Some(v) = made.get() {
            return Some(format!("there is no value {v}, and block {b} has it"));
        }
    }
    None
}

fn break_it(f: &mut Function, d: &mut Dice) {
    let (n, values) = (f.blocks.len(), f.words.len());
    if n == 0 {
        return;
    }
    let b = d.below(n);
    let count = f.blocks[b].insts.len().max(1);
    let (k, any) = (d.below(count), d.below(values + 3) as Value);
    let block = &mut f.blocks[b];
    match d.below(16) {
        0 => block.params.push(any),
        1 => _ = block.params.pop(),
        2 => f.blocks.truncate(b),
        3 => f.words.truncate(any as usize),
        4 => f.params.push(any),
        5 => _ = f.params.pop(),
        6 => block.end = End::Switch { arg: Arg::Value(any), edges: Vec::new(), exact: d.below(2) == 0 },
        7 => block.end = End::Jump(to(d.below(n + 2) as u32, Vec::new())),
        8 => block.end = End::Tail(any, vec![Arg::Value(any)]),
        9 => block.end = End::Ret(Vec::new()),
        10 => block.end = End::Switch { arg: Arg::Value(any), edges: (0..3).map(|k| to(k, Vec::new())).collect(), exact: false },
        11 => each_arg(block, &|a| *a = Arg::Value(any)),
        12 => f.words.iter_mut().for_each(|w| *w = 1),
        kind => {
            let Some(i) = block.insts.get_mut(k) else { return };
            match kind {
                13 => i.args = i.args.iter().skip(1).copied().collect(),
                14 => i.results = i.results.iter().copied().chain([any]).collect(),
                _ => i.results = Vec::new().into_iter().collect(),
            }
        }
    }
}
