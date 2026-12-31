//! Floats of 32 bits in registers.
//!
//! The IR has one kind of float, of 64 bits. An `f32` of the library is one that rounding to 32 bits leaves as it is, and an operation
//! on two of them is the one on 64 bits and then [`FUnOp::Narrow`]. Done like that, each step of a sum waits for an addition and two
//! conversions. Here the values for which that is known are kept with 32 bits, in the lowest quarter of the same registers
//! ([`Inst::Single`], [`Elem::Single`]), and what works on 64 bits gets a value made longer.
//!
//! Which values those are does not come from a type but from the graph: what `Narrow` or a load of 32 bits gives, a constant that has the
//! same value as an `f32`, the smaller or larger one of two such values, and a parameter of a block that gets nothing else.
//!
//! **Why the results are the same.** Let `x` and `y` be numbers of 24 digits. The operation on 32 bits rounds the exact result once,
//! `Narrow(x op y)` first to 53 digits and then to 24. They could differ only if the first rounding gave a number in the middle between two
//! neighbours of 24 digits, or their border to infinity, and the exact result was not that number.
//!
//! - A product has at most 48 digits and an exponent far inside of what 64 bits hold, so the first step does not round at all.
//! - A sum or a difference with at most 53 digits is not rounded by the first step either. If it has more, the smaller number is less
//!   than a sixteenth of the last place of the larger one, which has 24 digits itself and so is far from every middle.
//! - A quotient: let `m` be a middle, a number of 25 digits. `x - m y` is not 0 and a multiple of the last places of `x` and of `m y`, which has at
//!   most 49 digits. So `x / y` and `m` differ by more than one part in 2^49, and the first step moves it by at most one in 2^53. The same
//!   holds where the result has fewer digits because it is below 2^-126, since then `m` has fewer as well.
//! - A square root: `x - m^2` is not 0, `m^2` has at most 50 digits, and the root moves by half of that part. No root of an `f32` is below 2^-126.
//!
//! This is the case for one operation only. `x * y + z` with one `Narrow` at its end rounds an intermediate result to 53 digits, and
//! stays as it is: no operand of its sum is a value of 32 bits. (S. A. Figueroa, "When is double rounding innocuous?", 1995,
//! has the general case: `p` digits are enough from `2 * 24 + 2` on.)
//!
//! A sign that changes or goes, and the smaller or larger one of two values, round nothing. A NaN may have any bits (`mir.rs`), and is one in both
//! widths: the conversions keep the upper bits of it and `ToBits` is followed by a choice of the bits that the language promises.

use crate::float;
use crate::mir::{min_max, Block, Cfg, Class, Elem, FBinOp, FUnOp, Fun, Inst, Op, B, NONE, V};

/// What an [`Inst::Single`] does. Operands and results are the lowest 32 bits of registers for floats, whose other bits mean
/// nothing, unless it says something else.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) enum SingleOp {
    /// The results of [`Inst::FBin`] for these.
    Bin(FBinOp),
    /// `a < b ? a : b`, or with `true` `a > b ? a : b`, as [`min_max`] knows it.
    Pick(bool),
    /// `Sqrt`, `Abs` or `Neg`
    Un(FUnOp),
    /// The nearest one to an `f64`.
    Shorten,
    /// The `f64` of the same value.
    Lengthen,
    /// Both numbers, `a` in the lowest 32 bits and `b` in the next: 64 bits that count (`slp/short.rs`).
    Zip,
}

impl SingleOp {
    /// Whether the operands can be exchanged. Only the bits of a NaN can depend on the order.
    pub(crate) fn commutes(self) -> bool {
        matches!(self, SingleOp::Bin(op) if op.commutes())
    }

    /// Whether there is a second operand. If not, it is `F(0)`.
    pub(crate) fn two(self) -> bool {
        matches!(self, SingleOp::Bin(_) | SingleOp::Pick(_) | SingleOp::Zip)
    }

    /// Whether the code reads an operand after it wrote the result.
    pub(crate) fn twice(self) -> bool {
        matches!(self, SingleOp::Bin(FBinOp::Min | FBinOp::Max))
    }
}

/// How often what is known of parameters goes around. A graph that needs more stays as it is.
const ROUNDS: usize = 32;

/// The bits of `k` as an `f32`, if it is one.
fn exact(k: u64) -> Option<u64> {
    let short = float::to_f32(k);
    (float::from_f32(short) == k).then_some(short.into())
}

struct Values {
    /// Where each value is defined by an instruction.
    def: Vec<(B, u32)>,
    /// Whether it is an `f32` for sure.
    is: Vec<bool>,
    /// Whether it is kept as one.
    kept: Vec<bool>,
}

impl Values {
    fn inst<'a>(&self, blocks: &'a [Block], o: Op) -> Option<&'a Inst> {
        let Op::V(v) = o else { return None };
        let (b, k) = self.def[v as usize];
        blocks.get(b as usize).map(|b| &b.insts[k as usize])
    }

    fn all(&self, ops: &[Op]) -> bool {
        ops.iter().all(|o| match o {
            Op::V(v) => self.is[*v as usize],
            Op::F(k) => exact(*k).is_some(),
            Op::I(_) => false,
        })
    }

    /// The operation on 32 bits that gives `o` rounded to them, if there is one, with its operands of 64 bits.
    fn rounded(&self, blocks: &[Block], o: Op) -> Option<(SingleOp, Op, Op)> {
        let (op, a, b) = match *self.inst(blocks, o)? {
            Inst::FBin { op, a, b, .. } => (SingleOp::Bin(op), a, b),
            Inst::FUn { op: op @ (FUnOp::Sqrt | FUnOp::Abs | FUnOp::Neg), a, .. } => (SingleOp::Un(op), a, Op::F(0)),
            _ => return None,
        };
        self.all(&[a, b]).then_some((op, a, b))
    }

    fn pick(&self, i: &Inst) -> Option<(SingleOp, Op, Op)> {
        let Inst::Select { cond, t, f, .. } = i else { return None };
        min_max(*cond, *t, *f).map(|(op, a, b)| (SingleOp::Pick(op == FBinOp::Max), a, b))
    }

    /// `false`: too much to look at.
    fn find(&mut self, f: &Fun, args: &[(V, Op)]) -> bool {
        // The choices in the order in which they depend on each other cannot be told here, so they go around with the parameters.
        let picks: Vec<(V, Op, Op)> = f
            .blocks
            .iter()
            .flat_map(|b| &b.insts)
            .filter_map(|i| self.pick(i).and_then(|(_, a, b)| Some((i.dst()?, a, b))))
            .filter(|(v, ..)| f.class(*v) == Class::Float)
            .collect();
        picks.iter().for_each(|(v, ..)| self.is[*v as usize] = true);
        let mut settled = false;
        for _ in 0..ROUNDS {
            settled = true;
            for (p, a) in args {
                if self.is[*p as usize] && !self.all(&[*a]) {
                    (self.is[*p as usize], settled) = (false, false);
                }
            }
            for (v, a, b) in &picks {
                if self.is[*v as usize] && !self.all(&[*a, *b]) {
                    (self.is[*v as usize], settled) = (false, false);
                }
            }
            if settled {
                break;
            }
        }
        if !settled {
            return false;
        }
        // Kept is what an operation on 32 bits needs, and what goes into that by a parameter or a choice.
        let mut work: Vec<Op> = Vec::new();
        for i in f.blocks.iter().flat_map(|b| &b.insts) {
            let of = match i {
                Inst::FUn { op: FUnOp::Narrow, a, .. } => *a,
                Inst::StoreAs { elem: Elem::F32, val, .. } => {
                    work.push(*val);
                    *val
                }
                _ => continue,
            };
            if let Some((_, a, b)) = self.rounded(&f.blocks, of) {
                work.extend([a, b]);
            }
        }
        let mut into: Vec<Vec<Op>> = vec![Vec::new(); f.nv as usize];
        for (p, a) in args {
            into[*p as usize].push(*a);
        }
        picks.iter().for_each(|(v, a, b)| into[*v as usize].extend([*a, *b]));
        while let Some(o) = work.pop() {
            if let Op::V(v) = o {
                if self.is[v as usize] && !std::mem::replace(&mut self.kept[v as usize], true) {
                    work.append(&mut into[v as usize]);
                }
            }
        }
        true
    }

    fn short(&self, o: Op) -> Op {
        match o {
            Op::F(k) => Op::F(exact(k).expect("looked at before")),
            o => o,
        }
    }

    fn keeps(&self, o: Op) -> bool {
        matches!(o, Op::V(v) if self.kept.get(v as usize) == Some(&true))
    }
}

/// `true`: something changed, and there may be instructions that nothing needs.
pub(crate) fn run(f: &mut Fun) -> bool {
    let rounds = |i: &Inst| matches!(i, Inst::FUn { op: FUnOp::Narrow, .. } | Inst::StoreAs { elem: Elem::F32, .. });
    if !f.blocks.iter().any(|b| b.insts.iter().any(rounds)) {
        return false;
    }
    let n = f.nv as usize;
    let mut values = Values { def: vec![(NONE, 0); n], is: vec![false; n], kept: vec![false; n] };
    for (b, block) in f.blocks.iter().enumerate() {
        for p in block.params.iter().filter(|p| f.class(**p) == Class::Float) {
            values.is[*p as usize] = true;
        }
        for (k, i) in block.insts.iter().enumerate() {
            if let Some(d) = i.dst() {
                values.def[d as usize] = (b as B, k as u32);
                values.is[d as usize] = match i {
                    Inst::FUn { op: FUnOp::Narrow, .. } | Inst::LoadAs { elem: Elem::F32, .. } => true,
                    Inst::FConst { bits, .. } => exact(*bits).is_some(),
                    _ => false,
                };
            }
        }
    }
    let mut args: Vec<(V, Op)> = Vec::new();
    for e in f.blocks.iter().flat_map(|b| b.term.edges()) {
        args.extend(
            f.blocks[e.to as usize].params.iter().copied().zip(e.args.iter().copied()).filter(|(p, _)| f.class(*p) == Class::Float),
        );
    }
    if !values.find(f, &args) || !values.kept.contains(&true) {
        return false;
    }
    rewrite(f, &values);
    true
}

/// A value of 64 bits for each kept one that something asks for.
struct Long<'a> {
    values: &'a Values,
    cfg: &'a Cfg,
    home: Vec<B>,
    /// The one behind the definition.
    of: Vec<V>,
    /// Those of the block being written: code with fewer loops around it than the definition has its own.
    here: Vec<(V, V)>,
}

fn lengthen(dst: V, v: V) -> Inst {
    Inst::Single { op: SingleOp::Lengthen, dst, a: Op::V(v), b: Op::F(0) }
}

impl Long<'_> {
    /// `o` with 64 bits, for what is about to be written behind `insts` in block `b`.
    fn whole(&mut self, f: &mut Fun, b: B, insts: &mut Vec<Inst>, o: &mut Op) {
        let Op::V(v) = *o else { return };
        if !self.values.keeps(*o) {
            return;
        }
        if self.cfg.depth[b as usize] >= self.cfg.depth[self.home[v as usize] as usize] {
            let l = &mut self.of[v as usize];
            if *l == NONE {
                *l = f.fresh_of(Class::Float);
            }
            *o = Op::V(*l);
            return;
        }
        let known = self.here.iter().find(|(of, _)| *of == v).map(|(_, l)| *l);
        *o = Op::V(known.unwrap_or_else(|| {
            let l = f.fresh_of(Class::Float);
            insts.push(lengthen(l, v));
            self.here.push((v, l));
            l
        }));
    }
}

fn rewrite(f: &mut Fun, values: &Values) {
    let cfg = Cfg::new(f);
    let before = std::mem::take(&mut f.blocks);
    let mut home = vec![0; values.kept.len()];
    for (b, block) in before.iter().enumerate() {
        block.params.iter().for_each(|p| home[*p as usize] = b as B);
        block.insts.iter().for_each(|i| i.defs(|v| home[v as usize] = b as B));
    }
    let mut long = Long { values, cfg: &cfg, of: vec![NONE; home.len()], home, here: Vec::new() };
    for (b, block) in before.iter().enumerate() {
        let b = b as B;
        long.here.clear();
        let mut insts: Vec<Inst> = Vec::with_capacity(block.insts.len() + 4);
        for i in &block.insts {
            let keeps = i.dst().is_some_and(|d| values.keeps(Op::V(d)));
            let mut single = |f: &mut Fun, (op, a, b): (SingleOp, Op, Op), dst: Option<V>| {
                let dst = dst.unwrap_or_else(|| f.fresh_of(Class::Float));
                insts.push(Inst::Single { op, dst, a: values.short(a), b: if op.two() { values.short(b) } else { b } });
                dst
            };
            match i {
                Inst::FUn { op: FUnOp::Narrow, dst, a } => {
                    if let Some(op) = values.rounded(&before, *a) {
                        let short = single(f, op, keeps.then_some(*dst));
                        if !keeps {
                            insts.push(lengthen(*dst, short));
                        }
                        continue;
                    }
                }
                Inst::StoreAs { elem: Elem::F32, addr, val } => {
                    let val = match values.rounded(&before, *val) {
                        _ if values.keeps(*val) => Some(*val),
                        Some(op) => Some(Op::V(single(f, op, None))),
                        None => None,
                    };
                    if let Some(val) = val {
                        insts.push(Inst::StoreAs { elem: Elem::Single, addr: *addr, val });
                        continue;
                    }
                }
                Inst::LoadAs { elem: Elem::F32, dst, addr } if keeps => {
                    insts.push(Inst::LoadAs { elem: Elem::Single, dst: *dst, addr: *addr });
                    continue;
                }
                Inst::FConst { dst, bits } if keeps => {
                    insts.push(Inst::FConst { dst: *dst, bits: exact(*bits).expect("looked at before") });
                    continue;
                }
                Inst::Select { dst, .. } if keeps => {
                    single(f, values.pick(i).expect("the only choice between floats"), Some(*dst));
                    continue;
                }
                _ => {}
            }
            let mut i = i.clone();
            i.ops_mut(|o| long.whole(f, b, &mut insts, o));
            // What is left is a number of 64 bits, made shorter.
            if let (true, Inst::FUn { op: FUnOp::Narrow, dst, a }) = (keeps, &i) {
                i = Inst::Single { op: SingleOp::Shorten, dst: *dst, a: *a, b: Op::F(0) };
            }
            insts.push(i);
        }
        let mut term = block.term.clone();
        // An argument of a parameter with 32 bits stays one.
        let given: Vec<bool> = term.edges().flat_map(|e| &before[e.to as usize].params).map(|p| values.keeps(Op::V(*p))).collect();
        let at = std::cell::Cell::new(0);
        let own = {
            let mut n = 0;
            term.own_ops(|_, _| n += 1);
            n
        };
        term.ops_mut(|o| {
            let k = at.replace(at.get() + 1);
            if k >= own && given[k - own] {
                *o = values.short(*o);
            } else {
                long.whole(f, b, &mut insts, o);
            }
        });
        f.blocks.push(Block { params: block.params.clone(), insts, term, rare: block.rare, was: block.was });
    }
    for p in before.iter().flat_map(|b| &b.params).filter(|p| values.keeps(Op::V(**p))) {
        f.is_short(*p);
    }
    // Behind the definitions, now that all uses are known.
    for block in &mut f.blocks {
        let made = |v: V| long.of.get(v as usize).copied().filter(|l| *l != NONE);
        if !block.params.iter().copied().chain(block.insts.iter().filter_map(Inst::dst)).any(|v| made(v).is_some()) {
            continue;
        }
        let old = std::mem::take(&mut block.insts);
        block.insts.extend(block.params.iter().filter_map(|p| made(*p).map(|l| lengthen(l, *p))));
        for i in old {
            let d = i.dst();
            block.insts.push(i);
            block.insts.extend(d.and_then(|v| made(v).map(|l| lengthen(l, v))));
        }
    }
}
