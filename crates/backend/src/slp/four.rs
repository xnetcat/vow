//! Four numbers at a time: what `slp.rs` does with numbers is done once more with the pairs that it
//! made, for a processor with registers of 32 bytes (AVX2 on x86-64). A group is then two pairs that one
//! instruction can compute, a register for four numbers is of class [`Class::Quad`], and the
//! instructions are those of `simd/lanewise.rs`. How groups are found, what they may not do and why the
//! results are the same is as there.
//!
//! The function that this is done to gets a second body (`x86opt.rs`); the one with pairs stays for
//! processors without AVX2. The second one has to clear the upper halves of the registers now and then
//! (`x86opt/upper.rs`), and the first one asks for the processor. So all groups together have to save more than
//! that, or there is no second body.

use super::*;
use crate::simd::lanewise::{Act, Lanewise};
use vow_ir::{Lanes, SimdOp};

/// What asking for the processor costs, and what one instruction that clears the upper halves does.
const ASK: i64 = 4;
const CLEAR: i64 = 2;

/// The groups of pairs in `f`, if they are worth a second body. `funcs` is the number of functions.
pub(crate) fn plan(f: &Fun, funcs: usize) -> Option<Plan> {
    let mut pairs =
        f.blocks.iter().flat_map(|b| &b.insts).filter(|i| matches!(i, Inst::Wide { .. } | Inst::StoreAs { elem: Elem::Pair, .. }));
    if pairs.nth(1).is_none() {
        return None;
    }
    let cfg = Cfg::new(f);
    let mut s = Slp::new(f, &cfg, funcs, false);
    s.four = true;
    s.seeds();
    let mut used = vec![false; f.blocks.len()];
    s.groups.iter().filter(|g| g.active).for_each(|g| used[g.block as usize] = true);
    // As `x86opt/upper.rs`, but for blocks that a value only passes through.
    let mut clears = ASK * s.freq[0] as i64;
    for (b, block) in f.blocks.iter().enumerate().filter(|(b, _)| used[*b]) {
        let calls = block.insts.iter().filter(|i| matches!(i, Inst::Call { .. } | Inst::Rt { .. } | Inst::Vector { .. })).count();
        let ends = !matches!(block.term, Term::Jmp(_) | Term::Br { .. } | Term::Switch { .. });
        clears += CLEAR * (calls as i64 + i64::from(ends)) * s.freq[b] as i64;
        for e in block.term.edges().filter(|e| !used[e.to as usize]) {
            clears += CLEAR * s.freq[b].min(s.freq[e.to as usize]) as i64;
        }
    }
    if s.groups.iter().all(|g| !g.active) || -s.sum <= clears {
        return None;
    }
    Some(s.result())
}

/// As [`super::cost`]: an instruction for 32 bytes takes about what one for 16 does. A division takes up to twice as
/// long on older processors.
pub(super) fn cost(kind: Kind) -> i64 {
    match kind {
        Kind::Phi => 0,
        Kind::Op(WideOp::Float(FBinOp::Div)) => 6,
        Kind::Op(WideOp::Unary(FUnOp::Sqrt)) => 7,
        Kind::Op(WideOp::Float(FBinOp::Min | FBinOp::Max)) => 8,
        _ => 2,
    }
}

impl Slp<'_> {
    /// The constant in a pair.
    pub(super) fn constant(&self, o: Op) -> Option<(u64, u64)> {
        let Op::V(v) = o else { return None };
        match self.inst(v) {
            Some((_, _, Inst::Wide { op: WideOp::Const(x, y), .. })) => Some((*x, *y)),
            _ => None,
        }
    }

    /// What makes a group of these two instructions, and what it takes.
    pub(super) fn group_of_pairs(&self, i: &Inst, j: &Inst) -> Option<(Kind, Vec<Pair>)> {
        match (i, j) {
            (Inst::LoadAs { elem: Elem::Pair, addr: p, .. }, Inst::LoadAs { elem: Elem::Pair, addr: q, .. }) => {
                (Addr { disp: p.disp.checked_add(16)?, ..*p } == *q).then(|| (Kind::Load, Vec::new()))
            }
            (Inst::Wide { op, a: p, b: q, .. }, Inst::Wide { op: o, a: r, b: s, .. }) if op == o => match op {
                WideOp::Float(_) | WideOp::Int(_) => Some((Kind::Op(*op), self.matched([*p, *q], [*r, *s], op.commutes()))),
                WideOp::Unary(_) | WideOp::Shift(..) => Some((Kind::Op(*op), vec![[*p, *r]])),
                _ => None,
            },
            _ => None,
        }
    }
}

/// `op` with vectors of 32 bytes.
fn lanes(act: SimdOp, lanes: Lanes, dst: V, a: Op, b: Op) -> Inst {
    Inst::Lanes { op: Lanewise::ir(act, lanes, true), dst, args: [a, b, Op::I(0)] }
}

fn repeat(dst: V, x: u64, y: u64) -> Inst {
    Inst::Lanes {
        op: Lanewise { act: Act::Repeat, lanes: Lanes::I64, wide: true },
        dst,
        args: [Op::I(x as i64), Op::I(y as i64), Op::I(0)],
    }
}

impl Writer {
    /// The register with these two pairs, which are not a group: `known` has how those are made that
    /// are constants or one number twice.
    pub(super) fn take_pairs(&mut self, f: &mut Fun, pair: Pair) -> Op {
        let dst = Writer::fresh(f, true);
        let how = |o: Op| if let Op::V(v) = o { self.known.get(&v) } else { None };
        let inst = match (how(pair[0]), how(pair[1])) {
            (Some(Inst::Wide { op: WideOp::Const(x, y), .. }), Some(Inst::Wide { op: WideOp::Const(z, w), .. })) if (x, y) == (z, w) => {
                repeat(dst, *x, *y)
            }
            (Some(Inst::Wide { op: WideOp::Splat(class), a, .. }), _) if pair[0] == pair[1] => {
                lanes(SimdOp::Splat, if *class == Class::Float { Lanes::F64 } else { Lanes::I64 }, dst, *a, Op::I(0))
            }
            _ => lanes(SimdOp::Join, Lanes::U8, dst, pair[0], pair[1]),
        };
        self.out.push(inst);
        Op::V(dst)
    }

    /// Lane `k` of a group: one of its pairs.
    pub(super) fn half(dst: V, k: u8, of: V) -> Inst {
        lanes(if k == 0 { SimdOp::Low } else { SimdOp::High }, Lanes::U8, dst, Op::V(of), Op::I(0))
    }

    /// The instruction for `op` on 32 bytes.
    pub(super) fn on_four(&mut self, f: &mut Fun, op: WideOp, dst: V, a: Op, b: Op) -> Inst {
        let (act, on) = match op {
            WideOp::Float(op) => {
                let act = match op {
                    FBinOp::Add => SimdOp::Add,
                    FBinOp::Sub => SimdOp::Sub,
                    FBinOp::Mul => SimdOp::Mul,
                    FBinOp::Div => SimdOp::Div,
                    FBinOp::Min => SimdOp::Min,
                    FBinOp::Max => SimdOp::Max,
                };
                (act, Lanes::F64)
            }
            WideOp::Unary(FUnOp::Sqrt) => (SimdOp::Sqrt, Lanes::F64),
            WideOp::Unary(op) => {
                let sign = 1 << 63;
                let (act, bits) = if op == FUnOp::Neg { (SimdOp::Xor, sign) } else { (SimdOp::And, !sign) };
                let mask = Writer::fresh(f, true);
                self.out.push(repeat(mask, bits, bits));
                return lanes(act, Lanes::I64, dst, a, Op::V(mask));
            }
            WideOp::Int(op) => {
                let act = match op {
                    BinOp::Add => SimdOp::Add,
                    BinOp::Sub => SimdOp::Sub,
                    BinOp::And => SimdOp::And,
                    BinOp::Or => SimdOp::Or,
                    BinOp::Xor => SimdOp::Xor,
                    _ => unreachable!("not made for pairs"),
                };
                (act, Lanes::I64)
            }
            WideOp::Shift(op, by) => {
                let act = if op == BinOp::Shl { SimdOp::Shl } else { SimdOp::ShrU };
                return lanes(act, Lanes::I64, dst, a, Op::I(by.into()));
            }
            _ => unreachable!("not in a group"),
        };
        lanes(act, on, dst, a, b)
    }
}
