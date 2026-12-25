//! `AddOrStop` and its like for WebAssembly, which has no overflow flag: made of other operations here, before
//! either emitter sees the program.

use vow_ir::{Expr, Func, FuncId, LocalId, PrimOp, Program, Ty};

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
