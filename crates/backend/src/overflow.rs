//! `AddOrStop` and its like for WebAssembly, which has no overflow flag: made of other operations, for the plain emitter before
//! it sees the program ([`by_tests`]), and in the optimiser once it has taken away the tests that always hold
//! ([`write_out`]).

use vow_ir::{Expr, Func, FuncId, LocalId, PrimOp, Program, Ty};

use crate::mir::{BinOp, Cc, Cond, Edge, Fun, Inst, Map, Op, Term, B};
use crate::range::Range;
use crate::wide::replaced;

/// `program` with these operations replaced by calls of functions that do without, or `None` when there is none. The
/// optimiser puts the short ones where they are called.
pub(crate) fn by_tests(program: &Program) -> Option<Program> {
    let first = program.funcs.len() as u32;
    let instead = |op: PrimOp| match op {
        PrimOp::AddOrStop => Some(FuncId(first)),
        PrimOp::SubOrStop => Some(FuncId(first + 1)),
        PrimOp::MulOrStop => Some(FuncId(first + 2)),
        _ => None,
    };
    let mut p = replaced(program, instead)?;
    p.funcs.extend([add(), sub(), mul(FuncId(first + 3)), product_fits()]);
    Some(p)
}

const A: u32 = 0;
const B: u32 = 1;
const TEXT: u32 = 2;
const RESULT: u32 = 3;
const STOPPED: u32 = 4;

fn local(n: u32) -> Expr {
    Expr::Local(LocalId(n))
}

fn prim(op: PrimOp, a: Expr, b: Expr) -> Expr {
    Expr::Prim { op, args: vec![a, b] }
}

fn if_(cond: Expr, then: Expr, els: Expr, result: Ty) -> Expr {
    Expr::If { cond: Box::new(cond), then: Box::new(then), els: Box::new(els), result }
}

/// `let r = op(a, b); if fits { } else { abort(134 + 256 * text) }; r`
fn or_stop(name: &str, op: PrimOp, fits: Expr) -> Func {
    let code = prim(PrimOp::Or, prim(PrimOp::Shl, local(TEXT), Expr::Int(8)), Expr::Int(134));
    let stop = Expr::Prim { op: PrimOp::Abort, args: vec![code] };
    let tested = Expr::Let { local: LocalId(STOPPED), val: Box::new(if_(fits, Expr::Unit, stop, Ty::Unit)), body: Box::new(local(RESULT)) };
    let body = Expr::Let { local: LocalId(RESULT), val: Box::new(prim(op, local(A), local(B))), body: Box::new(tested) };
    Func { name: name.into(), params: 3, locals: vec![Ty::I64, Ty::I64, Ty::I64, Ty::I64, Ty::Unit], ret: Ty::I64, body }
}

fn xor(a: u32, b: u32) -> Expr {
    prim(PrimOp::Xor, local(a), local(b))
}

/// Neither operand has another sign than the sum, or one has.
fn add() -> Func {
    let signs = prim(PrimOp::And, xor(A, RESULT), xor(B, RESULT));
    or_stop("add_or_stop", PrimOp::Add, prim(PrimOp::Le, Expr::Int(0), signs))
}

/// `a` has the sign of `b` or that of the difference.
fn sub() -> Func {
    let signs = prim(PrimOp::And, xor(A, B), xor(A, RESULT));
    or_stop("sub_or_stop", PrimOp::Sub, prim(PrimOp::Le, Expr::Int(0), signs))
}

/// The product of numbers of 32 bits with a sign fits. For the others `slow` looks closer.
fn mul(slow: FuncId) -> Func {
    let up = |n| prim(PrimOp::Add, local(n), Expr::Int(1 << 31));
    let high = prim(PrimOp::ShrU, prim(PrimOp::Or, up(A), up(B)), Expr::Int(32));
    let closer = Expr::Call { func: slow, args: vec![local(A), local(B)] };
    let fits = if_(prim(PrimOp::Eq, high, Expr::Int(0)), Expr::Bool(true), closer, Ty::Bool);
    or_stop("mul_or_stop", PrimOp::Mul, fits)
}

/// Whether `a * b` is an `I64`. If a product modulo 2^64 divided by `a` is `b`, it differs from the exact one by less than
/// `|a|`, which is at most 2^63, and so not at all. Only `-1 * i64::MIN` is another matter: that division wraps, too.
fn product_fits() -> Func {
    let divided = prim(PrimOp::Eq, prim(PrimOp::Div, prim(PrimOp::Mul, local(A), local(B)), local(A)), local(B));
    let negated = prim(PrimOp::Lt, Expr::Int(i64::MIN), local(B));
    let is = |k| prim(PrimOp::Eq, local(A), Expr::Int(k));
    let body = if_(is(0), Expr::Bool(true), if_(is(-1), negated, divided, Ty::Bool), Ty::Bool);
    Func { name: "product_fits".into(), params: 2, locals: vec![Ty::I64; 2], ret: Ty::Bool, body }
}

/// Puts a branch in place of the test `k` of block `b`, whose operands lie in these intervals. `stops` has the blocks that end the
/// program, by their text.
pub(crate) fn write_out(f: &mut Fun, (b, k): (B, usize), (x, y): (Range, Range), stops: &mut Map<i64, B>) {
    let mut tail = f.blocks[b as usize].insts.split_off(k);
    let Inst::Fits { op, a, b: c, text } = tail.remove(0) else { unreachable!("the caller found a test here") };
    let stop = *stops.entry(text).or_insert_with(|| {
        let stop = f.add_block(vec![], vec![], Term::Exit(Op::I(134 + (text << 8))));
        f.blocks[stop as usize].rare = true;
        stop
    });
    let old = std::mem::replace(&mut f.blocks[b as usize].term, Term::Exit(Op::I(0)));
    let after = f.add_block(vec![], tail, old);
    let to = |to: B| Edge { to, args: vec![] };
    let mut bin = |op: BinOp, a: Op, c: Op| {
        let dst = f.fresh();
        (dst, Inst::Bin { op, dst, a, b: c })
    };
    let (mut insts, cond) = match (op, a, c) {
        // The numbers for which it fits are an interval.
        (_, a, Op::I(k)) => {
            let (lo, hi) = fitting(op, k);
            if lo <= x.lo {
                (vec![], Cond::cmp(Cc::Le, a, Op::I(hi)))
            } else if x.hi <= hi {
                (vec![], Cond::cmp(Cc::Le, Op::I(lo), a))
            } else {
                let (v, up) = bin(BinOp::Sub, a, Op::I(lo));
                (vec![up], Cond::cmp(Cc::ULe, Op::V(v), Op::I(hi.wrapping_sub(lo))))
            }
        }
        (BinOp::Add | BinOp::Sub, a, c) => {
            let (sum, i) = bin(op, a, c);
            let (sum, up) = (Op::V(sum), op == BinOp::Add);
            if y.lo >= 0 {
                // It moves one way only.
                (vec![i], if up { Cond::cmp(Cc::Le, a, sum) } else { Cond::cmp(Cc::Le, sum, a) })
            } else if y.hi <= 0 {
                (vec![i], if up { Cond::cmp(Cc::Le, sum, a) } else { Cond::cmp(Cc::Le, a, sum) })
            } else if up && x.lo >= 0 {
                (vec![i], Cond::cmp(Cc::Le, c, sum))
            } else {
                // The signs of `add` and `sub` below.
                let (p, i1) = bin(BinOp::Xor, a, if up { sum } else { c });
                let (q, i2) = bin(BinOp::Xor, if up { c } else { a }, sum);
                let (r, i3) = bin(BinOp::And, Op::V(p), Op::V(q));
                (vec![i, i1, i2, i3], Cond::cmp(Cc::Le, Op::I(0), Op::V(r)))
            }
        }
        (_, a, c) => {
            // As `mul` and `product_fits` below.
            let small = |r: Range| i64::from(i32::MIN) <= r.lo && r.hi <= i64::from(i32::MAX);
            let up = 1 << 31;
            let (product, i) = bin(BinOp::Mul, a, c);
            let product = Op::V(product);
            let (quotient, minus) = (f.fresh(), a);
            let divided = Inst::Div { rem: false, dst: quotient, a: product, b: a };
            let last = f.add_block(vec![], vec![], Term::Br { cond: Cond::cmp(Cc::E, minus, Op::I(-1)), t: to(stop), f: to(after) });
            let lowest = f.add_block(vec![], vec![], Term::Br { cond: Cond::cmp(Cc::E, c, Op::I(i64::MIN)), t: to(last), f: to(after) });
            let slow =
                f.add_block(vec![], vec![divided], Term::Br { cond: Cond::cmp(Cc::E, Op::V(quotient), c), t: to(lowest), f: to(stop) });
            let nonzero = f.add_block(vec![], vec![], Term::Br { cond: Cond::cmp(Cc::E, a, Op::I(0)), t: to(after), f: to(slow) });
            for b in [last, lowest, slow, nonzero] {
                f.blocks[b as usize].rare = true;
            }
            let mut bin = |op: BinOp, a: Op, c: Op| {
                let dst = f.fresh();
                (Op::V(dst), Inst::Bin { op, dst, a, b: c })
            };
            // Whether one that may be larger, or both, have 32 bits.
            let (sum, insts) = match (small(x), small(y)) {
                (true, _) => {
                    let (v, i1) = bin(BinOp::Add, c, Op::I(up));
                    (v, vec![i, i1])
                }
                (_, true) => {
                    let (v, i1) = bin(BinOp::Add, a, Op::I(up));
                    (v, vec![i, i1])
                }
                _ => {
                    let (v, i1) = bin(BinOp::Add, a, Op::I(up));
                    let (w, i2) = bin(BinOp::Add, c, Op::I(up));
                    let (u, i3) = bin(BinOp::Or, v, w);
                    (u, vec![i, i1, i2, i3])
                }
            };
            f.blocks[b as usize].insts.extend(insts);
            f.blocks[b as usize].term = Term::Br { cond: Cond::cmp(Cc::ULe, sum, Op::I(u32::MAX.into())), t: to(after), f: to(nonzero) };
            return;
        }
    };
    f.blocks[b as usize].insts.append(&mut insts);
    f.blocks[b as usize].term = Term::Br { cond, t: to(after), f: to(stop) };
}

/// The smallest and the largest `a` for which `op(a, k)` is an `i64`.
fn fitting(op: BinOp, k: i64) -> (i64, i64) {
    let (min, max) = (i128::from(i64::MIN), i128::from(i64::MAX));
    let k = i128::from(k);
    let (lo, hi) = match op {
        BinOp::Add => (min - k, max - k),
        BinOp::Sub => (min + k, max + k),
        _ if k == 0 => (min, max),
        // Rounded towards zero, which is inside.
        _ if k > 0 => (min / k, max / k),
        _ => (max / k, min / k),
    };
    (lo.max(min) as i64, hi.min(max) as i64)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn numbers_that_fit_with_a_constant() {
        let near = |x: i64| [x.checked_sub(1), Some(x), x.checked_add(1)].into_iter().flatten();
        let numbers: Vec<i64> = [i64::MIN, -(1 << 32), -10, -1, 0, 1, 3, 10, 1 << 32, i64::MAX].into_iter().flat_map(near).collect();
        type Exact = fn(i64, i64) -> Option<i64>;
        let ops: [(BinOp, Exact); 3] = [(BinOp::Add, i64::checked_add), (BinOp::Sub, i64::checked_sub), (BinOp::Mul, i64::checked_mul)];
        for (op, exact) in ops {
            for &k in &numbers {
                let (lo, hi) = fitting(op, k);
                for a in numbers.iter().copied().chain(near(lo)).chain(near(hi)) {
                    assert_eq!((lo..=hi).contains(&a), exact(a, k).is_some(), "{a} {op:?} {k}: {lo} to {hi}");
                }
            }
        }
    }
}
