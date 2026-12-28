//! "Vectors" of two general registers, for loops over numbers of 64 bits that NEON does not help
//! ([`Isa::Words`](super::Isa)): it has no product of such numbers.
//!
//! What is gained is what the vector loop knows: that its accesses do not get in each
//! other's way. So `ldp` and `stp` move two numbers at once, and a round is several turns with one jump. Of
//! an operation both lanes are computed one after the other, by the same instructions as in the scalar loop.
//!
//! [`arm`](super::arm) has all that is around the operations. A register is a number of one of
//! [`PAIRS`]. The caller expects to find its values there, so a kernel saves those that it uses.

use super::arm::{operands, Gen, Placed};
use super::{Lane, Reg, Version, Vi, Vop};
use crate::a64::{self, Cc, Else, Logic, Mem, Shift, Step, X16};
use crate::mir::Elem;

/// The registers of both lanes.
pub(super) const PAIRS: [(u8, u8); 5] = [(19, 20), (21, 22), (23, 24), (25, 26), (27, 15)];
/// Their numbers.
pub(super) const REGS: [u8; 5] = [0, 1, 2, 3, 4];

/// Whether every operation of `v` is one of those here.
pub(super) fn known(v: &Version) -> bool {
    let has = |i: &Vi| match i.op {
        Vop::Copy | Vop::Const(_) | Vop::Mul64 | Vop::MulAdd | Vop::And | Vop::Or | Vop::Xor | Vop::AndNot => true,
        Vop::Swap | Vop::ShrBytes(8) | Vop::Blend | Vop::Load(8 | 16) | Vop::Store(16) => true,
        Vop::Splat(l, _) | Vop::SoFar(l, _) | Vop::LoadLane(l, _) | Vop::LoadExtend { to: l, .. } => l == Lane::W8,
        Vop::Best { lane, signed, .. } => signed && lane == Lane::W8,
        Vop::Add(l) | Vop::Sub(l) | Vop::Shl(l, _) | Vop::ShrU(l, _) | Vop::ShrS(l, _) => l == Lane::W8,
        Vop::Eq(l) | Vop::Greater(l) | Vop::GreaterU(l) => l == Lane::W8,
        Vop::Out(o) => o.lane == Lane::W8,
        _ => false,
    };
    v.setup.iter().chain(&v.body).chain(&v.finish).all(has)
}

/// What an operation costs, in instructions.
pub(super) fn cost(op: Vop) -> u32 {
    match op {
        Vop::Load(_) | Vop::Store(_) | Vop::LoadLane(..) => 1,
        Vop::Eq(_) | Vop::Greater(_) | Vop::GreaterU(_) | Vop::Best { .. } | Vop::Blend => 4,
        _ => 2,
    }
}

/// Makes a product and a sum one instruction. These are integers: nothing is rounded.
pub(super) fn join(v: &mut Version) {
    let mut read = vec![0; v.regs as usize];
    v.body.iter().chain(&v.finish).flat_map(operands).chain(v.carried.iter().copied()).for_each(|r| read[r as usize] += 1);
    let product = |v: &Version, r: Reg| {
        let i = v.body.iter().find(|i| i.dst == r && i.op == Vop::Mul64)?;
        // What the loop changes in place may be another number where the sum is.
        (read[r as usize] == 1 && !v.carried.contains(&i.a) && !v.carried.contains(&i.b)).then_some((i.a, i.b))
    };
    for p in 0..v.body.len() {
        let i = v.body[p];
        if i.op == Vop::Add(Lane::W8) && i.a != i.b {
            let found = product(v, i.b).map(|m| (m, i.a)).or_else(|| product(v, i.a).map(|m| (m, i.b)));
            if let Some(((a, b), c)) = found {
                v.body[p] = Vi { op: Vop::MulAdd, a, b, c, ..i };
            }
        }
    }
}

impl Gen<'_> {
    /// Loads or stores one number.
    fn word(&mut self, load: bool, m: Mem, t: u8, p: u8, k: i64) {
        if a64::offset(m, k) {
            self.asm.put(a64::access(load, m, t, p, k));
        } else {
            self.asm.add_imm(X16, p, k);
            self.asm.put(a64::access(load, m, t, X16, 0));
        }
    }

    pub(super) fn words(&mut self, i: &Placed) {
        let of = |r: u8| PAIRS.get(r as usize).map_or([0; 2], |p| [p.0, p.1]);
        let [d, a, b, c] = [i.d, i.a, i.b, i.c].map(of);
        let at = i.mem.map(|m| self.place(m));
        // The first lane of the result is written before the second ones of the operands are read:
        // they are never in the same register.
        let mut lanes = |f: &dyn Fn(u8, u8, u8, u8) -> Vec<u32>| (0..2).for_each(|k| self.asm.puts(f(d[k], a[k], b[k], c[k])));
        let logic = |op: Logic, not: bool, d: u8, n: u8, m: u8| vec![a64::logic(op, not, d, n, m, Shift::Lsl, 0)];
        let shift = |s: Shift, k: u8, d: u8, n: u8| vec![if k == 0 { a64::mov(d, n) } else { a64::shift_imm(s, d, n, k) }];
        let mask = |cc: Cc, d: u8, n: u8, m: u8| vec![a64::cmp(n, m), a64::select(Else::Inv, d, a64::ZR, a64::ZR, cc.negate())];
        match i.op {
            Vop::Copy => lanes(&|d, a, _, _| if d == a { vec![] } else { vec![a64::mov(d, a)] }),
            Vop::Add(_) => lanes(&|d, a, b, _| vec![a64::add(d, a, b)]),
            Vop::Sub(_) => lanes(&|d, a, b, _| vec![a64::sub(d, a, b)]),
            Vop::Mul64 => lanes(&|d, a, b, _| vec![a64::madd(false, d, a, b, a64::ZR)]),
            Vop::MulAdd => lanes(&|d, a, b, c| vec![a64::madd(false, d, a, b, c)]),
            Vop::And => lanes(&|d, a, b, _| logic(Logic::And, false, d, a, b)),
            Vop::Or => lanes(&|d, a, b, _| logic(Logic::Orr, false, d, a, b)),
            Vop::Xor => lanes(&|d, a, b, _| logic(Logic::Eor, false, d, a, b)),
            Vop::AndNot => lanes(&|d, a, b, _| logic(Logic::And, true, d, b, a)),
            Vop::Shl(_, k) => lanes(&|d, a, _, _| shift(Shift::Lsl, k, d, a)),
            Vop::ShrU(_, k) => lanes(&|d, a, _, _| shift(Shift::Lsr, k, d, a)),
            Vop::ShrS(_, k) => lanes(&|d, a, _, _| shift(Shift::Asr, k, d, a)),
            Vop::Eq(_) => lanes(&|d, a, b, _| mask(Cc::Eq, d, a, b)),
            Vop::Greater(_) => lanes(&|d, a, b, _| mask(Cc::Gt, d, a, b)),
            Vop::GreaterU(_) => lanes(&|d, a, b, _| mask(Cc::Hi, d, a, b)),
            Vop::Best { max, .. } => {
                let cc = if max { Cc::Gt } else { Cc::Lt };
                lanes(&|d, a, b, _| vec![a64::cmp(a, b), a64::select(Else::Same, d, a, b, cc)]);
            }
            // `b` where `c` is all ones, else `a`.
            Vop::Blend => lanes(&|d, a, b, c| vec![a64::cmp_imm(c, 0), a64::select(Else::Same, d, b, a, Cc::Ne)]),
            Vop::Const(k) => {
                let [low, high, ..] = self.v.consts[k as usize];
                self.asm.mov_imm(d[0], low as i64);
                self.asm.mov_imm(d[1], high as i64);
            }
            Vop::Splat(_, k) => {
                let from = self.grown(k);
                self.asm.puts(d.map(|d| a64::mov(d, from)));
            }
            Vop::SoFar(_, k) => {
                let from = self.reduction(k);
                self.asm.puts(d.map(|d| a64::mov(d, from)));
            }
            Vop::Swap => self.asm.puts([a64::mov(X16, a[0]), a64::mov(d[0], a[1]), a64::mov(d[1], X16)]),
            // Nobody looks at the other lane.
            Vop::ShrBytes(_) => self.asm.put(a64::mov(d[0], a[1])),
            Vop::Load(16) | Vop::Store(16) => {
                let (p, k) = at.expect("an access");
                let (load, [r, s]) = if i.op == Vop::Load(16) { (true, d) } else { (false, a) };
                if a64::pair_offset(k) {
                    self.asm.put(a64::pair(load, r, s, p, k, Step::None));
                } else {
                    self.asm.add_imm(X16, p, k);
                    self.asm.put(a64::pair(load, r, s, X16, 0, Step::None));
                }
            }
            Vop::Load(_) => {
                let (p, k) = at.expect("a load");
                self.word(true, Mem::X, d[0], p, k);
            }
            Vop::LoadLane(_, n) => {
                let (p, k) = at.expect("a load");
                if d[0] != a[0] {
                    self.asm.put(a64::mov(d[0], a[0]));
                }
                self.word(true, Mem::X, d[usize::from(n)], p, k);
            }
            Vop::LoadExtend { from, signed, .. } => {
                let (p, k) = at.expect("a load");
                let (elem, bytes) = match (from, signed) {
                    (Lane::W1, false) => (Elem::U8, 1),
                    (Lane::W1, true) => (Elem::I8, 1),
                    (Lane::W2, false) => (Elem::U16, 2),
                    (Lane::W2, true) => (Elem::I16, 2),
                    (Lane::W4, false) => (Elem::U32, 4),
                    (Lane::W4, true) => (Elem::I32, 4),
                    (Lane::W8, _) => (Elem::Word, 8),
                };
                let m = crate::a64low::mem(elem, crate::mir::Class::Int, true);
                self.word(true, m, d[0], p, k);
                self.word(true, m, d[1], p, k + bytes);
            }
            Vop::Out(o) => {
                self.asm.put(a64::mov(X16, a[0]));
                let to = self.reduction(o.reduction);
                self.combine(to, o.op);
            }
            other => unreachable!("the planner asked `known` about {other:?}"),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::super::{Isa, NO};
    use super::*;

    /// `r2 = r0 * r1; r0 = r0 + r3 if it changes; r4 = r4 + r2`
    fn joined(changes: bool) -> bool {
        let vi = |op, dst, a, b| Vi { op, dst, a, b, c: NO, mem: None };
        let mut body = vec![vi(Vop::Mul64, 2, 0, 1), vi(Vop::Add(Lane::W8), 4, 4, 2)];
        let mut carried = vec![4];
        if changes {
            body.insert(1, vi(Vop::Add(Lane::W8), 0, 0, 3));
            carried.push(0);
        }
        let mut v = Version {
            isa: Isa::Words,
            turns: 2,
            setup: vec![],
            body,
            finish: vec![],
            flush: vec![],
            clear: vec![],
            rounds: 0,
            regs: 5,
            consts: vec![],
            carried,
        };
        join(&mut v);
        v.body.iter().any(|i| i.op == Vop::MulAdd)
    }

    #[test]
    fn a_product_is_not_computed_after_its_operands_changed() {
        assert!(joined(false));
        assert!(!joined(true));
    }
}
