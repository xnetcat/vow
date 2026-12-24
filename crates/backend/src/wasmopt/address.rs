//! What is known about addresses, so that few of them need a test.
//!
//! An access that did not trap says that its address was inside the memory. All addresses
//! with the same `base + (index << shift)`, a *sum*, differ by constants, so the first access
//! on every path tells about the others ([`Known`]). The `i32` it used serves them too, with
//! another offset: it is their *anchor*.
//!
//! # Loops
//!
//! Let an access run in every turn of a loop, at an address that moves by at most [`STEP`]
//! from turn to turn. In every turn but the first, the address is then at most
//! that far from one inside the memory, which is not far enough to come back into it when it
//! is cut to 32 bits ([`GUARD`]). So only the first address needs a test, and that is done in
//! front of the loop. The program may end or do something else before it comes to the access,
//! so the test must not stop it. Instead it changes the part of the address that the loop
//! does not change, so that the first access is at [`NOWHERE`] and traps if it is reached;
//! and there is no second turn without the first. This is the `carried` form of an address.

use super::{GUARD, LAST};
use crate::mir::{BinOp, Cfg, Fun, Inst, Map, Op, B, NONE, V};
use crate::range::{bin, Range};
use std::cell::RefCell;

/// How far an address may move in one turn of a loop.
const STEP: i64 = GUARD / 2;
/// An address behind the memory.
pub(super) const NOWHERE: i64 = (1 << 32) - GUARD;
/// The most instructions that are repeated to find an address in front of a loop.
const MAX_REPEATED: u32 = 8;

/// `base`, `index` and `shift` of an address.
pub(super) type Sum = (Op, Op, u8);

/// What is known of a sum, as an `i64`.
#[derive(Clone, Copy, Debug)]
pub(super) struct Known {
    pub(super) lo: i64,
    pub(super) hi: i64,
    /// An `i32` that is equal to the sum plus this displacement, which is a number of 32 bits
    /// without a sign; and the number of the stretch of code between calls it is in.
    pub(super) anchor: Option<(u32, i64, u32)>,
}

pub(super) struct Addresses<'a> {
    f: &'a Fun,
    cfg: &'a Cfg,
    /// Where each value is defined.
    home: Vec<B>,
    /// The operation that defines it, if it may be a part of an address.
    made: Vec<Option<(BinOp, Op, Op)>>,
    known: Map<Sum, Known>,
    /// For a sum and a displacement, what takes the place of the part the loop does not
    /// change (an `i32`).
    carried: Map<(Sum, i64), (Part, u32)>,
    undo: Vec<Undo>,
    /// The stretch at hand, and the number of the last one. An address that is needed again
    /// behind a call is computed again: it would have to be saved in the call's way, which
    /// engines do where it is computed, even if the call is seldom made.
    stretch: u32,
    stretches: u32,
}

enum Undo {
    Known(Sum, Option<Known>),
    Carried((Sum, i64), Option<(Part, u32)>),
    Stretch(u32),
}

/// The part of a sum that carries the test in front of a loop.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Part {
    Base,
    Index,
    /// Neither: one more term.
    More,
}

/// An access in a loop whose first address is to be tested in front of it.
pub(super) struct First {
    pub(super) sum: Sum,
    pub(super) disp: i64,
    pub(super) part: Part,
    /// How to compute its base and its index there, each from what comes before it.
    pub(super) steps: Vec<Step>,
    pub(super) base: usize,
    pub(super) index: usize,
}

#[derive(Clone, Copy, Debug)]
pub(super) enum Step {
    Take(Op),
    Make(BinOp, usize, usize),
}

/// What a turn of a loop adds to a value, modulo 2^64: from the first number to the second.
type Move = (i64, i64);

/// What a loop does to a value.
struct Turn<'a> {
    l: u32,
    params: &'a [V],
    /// What a turn adds to each parameter.
    steps: Vec<Option<Move>>,
    /// The arguments with which the loop starts.
    args: &'a [Op],
}

/// Whether this displacement is one of those that are looked at here, which can be added to
/// one another and to addresses.
pub(super) fn near(disp: i64) -> bool {
    disp.unsigned_abs() < 1 << 40
}

fn add(a: Move, b: Option<Move>) -> Option<Move> {
    let b = b?;
    let sum = (a.0 + b.0, a.1 + b.1);
    (near(sum.0) && near(sum.1)).then_some(sum)
}

fn times(a: Move, n: i64) -> Option<Move> {
    let (x, y) = (a.0.checked_mul(n)?, a.1.checked_mul(n)?);
    (near(x) && near(y)).then_some((x.min(y), x.max(y)))
}

/// From the least of them to the greatest, if all are known.
fn all(moves: impl Iterator<Item = Option<Move>>) -> Option<Move> {
    moves.reduce(|a, b| {
        let (a, b) = (a?, b?);
        Some((a.0.min(b.0), a.1.max(b.1)))
    })?
}

impl<'a> Addresses<'a> {
    pub(super) fn new(f: &'a Fun, cfg: &'a Cfg) -> Addresses<'a> {
        let mut home = vec![0; f.nv as usize];
        let mut made = vec![None; f.nv as usize];
        for (b, block) in f.blocks.iter().enumerate() {
            block.params.iter().for_each(|p| home[*p as usize] = b as B);
            for i in &block.insts {
                i.defs(|v| home[v as usize] = b as B);
                if let Inst::Bin { op, dst, a, b } = i {
                    made[*dst as usize] = Some((*op, *a, *b));
                }
            }
        }
        Addresses { f, cfg, home, made, known: Map::default(), carried: Map::default(), undo: Vec::new(), stretch: 0, stretches: 0 }
    }

    /// Everything learnt from here on is forgotten when this mark is passed to `close`.
    pub(super) fn open(&self) -> usize {
        self.undo.len()
    }

    pub(super) fn close(&mut self, mark: usize) {
        for u in self.undo.drain(mark..).rev() {
            match u {
                Undo::Known(s, Some(k)) => drop(self.known.insert(s, k)),
                Undo::Known(s, None) => drop(self.known.remove(&s)),
                Undo::Carried(s, Some(p)) => drop(self.carried.insert(s, p)),
                Undo::Carried(s, None) => drop(self.carried.remove(&s)),
                Undo::Stretch(n) => self.stretch = n,
            }
        }
    }

    /// The program calls something here.
    pub(super) fn call(&mut self) {
        self.undo.push(Undo::Stretch(self.stretch));
        self.stretches += 1;
        self.stretch = self.stretches;
    }

    pub(super) fn stretch(&self) -> u32 {
        self.stretch
    }

    pub(super) fn known(&self, s: &Sum) -> Option<Known> {
        let k = self.known.get(s)?;
        Some(Known { anchor: k.anchor.filter(|a| a.2 == self.stretch), ..*k })
    }

    pub(super) fn carried(&self, s: &Sum, disp: i64) -> Option<(Part, u32)> {
        self.carried.get(&(*s, disp)).copied()
    }

    pub(super) fn learn(&mut self, s: Sum, k: Known) {
        let old = self.known.insert(s, k);
        self.undo.push(Undo::Known(s, old));
    }

    pub(super) fn carry(&mut self, a: &First, by: u32) {
        let key = (a.sum, a.disp);
        let old = self.carried.insert(key, (a.part, by));
        self.undo.push(Undo::Carried(key, old));
    }

    /// Looks at the loop with header `h`, if it is one, for accesses that run in every turn.
    /// Learns what is known of their addresses, given the intervals `at` of values in front of
    /// the loop. Returns the accesses that need a test there, and the block to do it in.
    pub(super) fn enter(&mut self, h: B, root: impl Fn(Op) -> Op, at: impl Fn(Op) -> Range) -> Option<(B, Vec<First>)> {
        let (f, cfg) = (self.f, self.cfg);
        let l = cfg.loop_of[h as usize];
        if l == NONE || cfg.loops[l as usize].header != h {
            return None;
        }
        let (mut back, mut front) = (Vec::new(), Vec::new());
        cfg.preds[h as usize].iter().for_each(|b| if cfg.dominates(h, *b) { back.push(*b) } else { front.push(*b) });
        let [front] = front[..] else { return None };
        let params = &f.blocks[h as usize].params[..];
        let args = &f.blocks[front as usize].term.edges().find(|e| e.to == h)?.args[..];
        let again = || back.iter().flat_map(|b| f.blocks[*b as usize].term.edges()).filter(|e| e.to == h);
        let steps = (0..params.len()).map(|k| all(again().map(|e| self.step(e.args[k], params[k], l, &root, 3)))).collect();
        let turn = Turn { l, params, steps, args };

        // The blocks that run in every turn, last first.
        let mut b = *back.first()?;
        while !back.iter().all(|c| cfg.dominates(b, *c)) {
            b = cfg.idom[b as usize];
        }
        let mut always = vec![b];
        while b != h {
            b = cfg.idom[b as usize];
            always.push(b);
        }
        let mut seen: Vec<Sum> = Vec::new();
        let mut firsts = Vec::new();
        let safe = |r: (i128, i128)| r.0 >= -i128::from(GUARD) && r.1 < 1 << 32;
        for i in always.iter().rev().flat_map(|b| &f.blocks[*b as usize].insts) {
            let Some((addr, _)) = i.access() else { continue };
            let sum = (root(addr.base), root(addr.index), addr.shift);
            if seen.contains(&sum) || !near(addr.disp) {
                continue;
            }
            seen.push(sum);
            let (Some(base), Some(index)) = (self.moves(sum.0, &turn, &root), self.moves(sum.1, &turn, &root)) else { continue };
            let Some(step) = add(base, times(index, 1 << addr.shift)) else { continue };
            if step.0 < -STEP || step.1 > STEP {
                continue;
            }
            let range = |first: bool| {
                let (b, i) = (self.interval(sum.0, &turn, &root, &at, first)?, self.interval(sum.1, &turn, &root, &at, first)?);
                let part = |b: i64, i: i64| i128::from(b) + (i128::from(i) << addr.shift) + i128::from(addr.disp);
                Some((part(b.lo, i.lo), part(b.hi, i.hi)))
            };
            // Known without looking at the loop.
            if range(false).is_some_and(safe) {
                continue;
            }
            match range(true) {
                Some(r) if safe(r) => {
                    let (lo, hi) = ((r.0 as i64).min(step.0), (r.1 as i64).max(LAST + step.1));
                    self.learn(sum, Known { lo: lo - addr.disp, hi: hi - addr.disp, anchor: None });
                }
                Some(_) => {
                    let part = match sum {
                        (Op::V(_), _, _) if base == (0, 0) => Part::Base,
                        (_, Op::V(_), 0) if index == (0, 0) => Part::Index,
                        (_, Op::I(_), _) | (Op::I(_), _, _) => Part::More,
                        _ => continue,
                    };
                    let steps = RefCell::new(Vec::new());
                    let add = |s: Step| {
                        steps.borrow_mut().push(s);
                        Some(steps.borrow().len() - 1)
                    };
                    let write = |o: Op| {
                        let param = |k: usize| add(Step::Take(turn.args[k]));
                        self.fold(o, &turn, &root, &mut MAX_REPEATED.clone(), &|o| add(Step::Take(o)), &param, &|op, a, b, _| {
                            add(Step::Make(op, a, b))
                        })
                    };
                    let (Some(base), Some(index)) = (write(sum.0), write(sum.1)) else { continue };
                    firsts.push(First { sum, disp: addr.disp, part, steps: steps.into_inner(), base, index });
                }
                None => {}
            }
        }
        Some((front, firsts))
    }

    /// What `o`, the argument for the next turn of loop `l`, is more than the parameter `p`.
    /// Looks through `depth` blocks that are reached in more than one way.
    fn step(&self, o: Op, p: V, l: u32, root: &impl Fn(Op) -> Op, depth: u32) -> Option<Move> {
        let (mut o, mut more) = (root(o), 0i64);
        loop {
            let Op::V(v) = o else { return None };
            if v == p {
                return near(more).then_some((more, more));
            }
            if let Some((BinOp::Add, a, Op::I(n))) = self.made[v as usize] {
                more = more.wrapping_add(n);
                o = root(a);
                continue;
            }
            let b = self.home[v as usize];
            let k = self.f.blocks[b as usize].params.iter().position(|q| *q == v)?;
            // The header of a loop inside would lead round in circles.
            if depth == 0 || !self.cfg.in_loop(b, l) || self.cfg.loops[self.cfg.loop_of[b as usize] as usize].header == b {
                return None;
            }
            let from = self.cfg.preds[b as usize].iter().flat_map(|q| self.f.blocks[*q as usize].term.edges()).filter(|e| e.to == b);
            return add(all(from.map(|e| self.step(e.args[k], p, l, root, depth - 1)))?, Some((more, more)));
        }
    }

    /// The number that `o` grows by from one turn of the loop to the next.
    fn moves(&self, o: Op, turn: &Turn, root: &impl Fn(Op) -> Op) -> Option<Move> {
        let still = |_| Some((0, 0));
        self.fold(o, turn, root, &mut MAX_REPEATED.clone(), &still, &|k| turn.steps[k], &|op, a, b, by| match (op, by) {
            _ if a == (0, 0) && b == (0, 0) => Some((0, 0)),
            (BinOp::Add, _) => add(a, Some(b)),
            (BinOp::Sub, _) => add(a, times(b, -1)),
            (BinOp::Mul, Some(n)) => times(a, n),
            (BinOp::Shl, Some(n)) => times(a, 1i64.checked_shl(n as u32)?),
            _ => None,
        })
    }

    /// The interval of `o` in the first turn of the loop, or in any.
    fn interval(&self, o: Op, turn: &Turn, root: &impl Fn(Op) -> Op, at: &impl Fn(Op) -> Range, first: bool) -> Option<Range> {
        let param = |k: usize| Some(at(if first { turn.args[k] } else { Op::V(turn.params[k]) }));
        self.fold(o, turn, root, &mut MAX_REPEATED.clone(), &|o| Some(at(o)), &param, &|op, a, b, _| Some(bin(op, a, b)))
    }

    /// Computes something about `o` from what it is made of in the loop: values from outside,
    /// parameters (by position), and operations, of which `make` also gets the second operand
    /// if it is a constant. `None` for anything else, or if it takes more than `left`
    /// operations.
    #[allow(clippy::too_many_arguments)]
    fn fold<T>(
        &self,
        o: Op,
        turn: &Turn,
        root: &impl Fn(Op) -> Op,
        left: &mut u32,
        outside: &impl Fn(Op) -> Option<T>,
        param: &impl Fn(usize) -> Option<T>,
        make: &impl Fn(BinOp, T, T, Option<i64>) -> Option<T>,
    ) -> Option<T> {
        let o = root(o);
        let Op::V(v) = o else { return outside(o) };
        if !self.cfg.in_loop(self.home[v as usize], turn.l) {
            return outside(o);
        }
        if let Some(k) = turn.params.iter().position(|p| *p == v) {
            return param(k);
        }
        let (op, a, b) = self.made[v as usize]?;
        *left = left.checked_sub(1)?;
        let x = self.fold(a, turn, root, left, outside, param, make)?;
        let y = self.fold(b, turn, root, left, outside, param, make)?;
        let by = match root(b) {
            Op::I(n) => Some(n),
            Op::V(_) | Op::F(_) => None,
        };
        make(op, x, y, by)
    }
}
