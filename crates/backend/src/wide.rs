//! The high half of a product, `PrimOp::MulHigh`, and the quotient of a number twice as wide, `PrimOp::DivWide`. x86-64 has an instruction for
//! each. For WebAssembly the first is made of products of halves here, before either emitter sees the program. The second is only made here, of a
//! function of the library, and only for x86-64.

use vow_ir::{Expr, Func, FuncId, LocalId, PrimOp, Program, Ty};

/// The high 64 bits of the 128-bit product of two numbers without sign.
pub(crate) fn mul_high(a: i64, b: i64) -> i64 {
    ((u128::from(a as u64) * u128::from(b as u64)) >> 64) as i64
}

/// The function of the library (`std/u64.vow`) for which x86-64 has an instruction.
const DIVISION: &str = "u64.quotient";

/// The quotient of a number of 128 bits, without sign, if it has at most 64.
pub(crate) fn div_wide(high: i64, low: i64, by: i64) -> Option<i64> {
    let n = u128::from(high as u64) << 64 | u128::from(low as u64);
    Some(u64::try_from(n.checked_div(u128::from(by as u64))?).ok()? as i64)
}

/// `program` for x86-64: [`DIVISION`] is that instruction and no longer its body in Vow, about which the proofs are. `None` if the program does
/// not have it. The instruction ends the program where the quotient does not fit, which `where u64.lt(high, d)` of the function excludes.
pub(crate) fn by_instruction(program: &Program) -> Option<Program> {
    let words = |f: &Func| f.params == 3 && f.ret == Ty::I64 && f.locals.iter().take(3).all(|t| *t == Ty::I64);
    let at = program.funcs.iter().position(|f| f.name == DIVISION && words(f))?;
    let mut p = program.clone();
    p.funcs[at].locals.truncate(3);
    p.funcs[at].body = Expr::Prim { op: PrimOp::DivWide, args: (0..3).map(|n| Expr::Local(LocalId(n))).collect() };
    Some(p)
}

/// `program` with every `MulHigh` replaced by a call of a function that does without, or `None`
/// when there is none.
pub(crate) fn in_halves(program: &Program) -> Option<Program> {
    let func = FuncId(program.funcs.len() as u32);
    let mut p = replaced(program, |op| (op == PrimOp::MulHigh).then_some(func))?;
    p.funcs.push(by_halves());
    Some(p)
}

/// `program` with calls of the functions that `instead` names in place of these operations, or `None` if there are none.
pub(crate) fn replaced(program: &Program, instead: impl Fn(PrimOp) -> Option<FuncId>) -> Option<Program> {
    let mut p = program.clone();
    let mut found = false;
    for f in &mut p.funcs {
        let mut todo = vec![&mut f.body];
        while let Some(e) = todo.pop() {
            if let Expr::Prim { op, args } = e {
                if let Some(func) = instead(*op) {
                    let args = std::mem::take(args);
                    *e = Expr::Call { func, args };
                    found = true;
                }
            }
            match e {
                Expr::Local(_) | Expr::Int(_) | Expr::Bool(_) | Expr::Unit | Expr::F64(_) => {}
                Expr::Let { val, body, .. } => todo.extend([&mut **val, &mut **body]),
                Expr::Call { args, .. }
                | Expr::CallImport { args, .. }
                | Expr::Prim { args, .. }
                | Expr::Ctor { args, .. }
                | Expr::Spawn { args, .. } => todo.extend(args),
                Expr::If { cond, then, els, .. } => todo.extend([&mut **cond, &mut **then, &mut **els]),
                Expr::Match { scrut, arms, .. } => {
                    todo.push(scrut);
                    todo.extend(arms.iter_mut().map(|a| &mut a.body));
                }
                Expr::Par { calls, body } => {
                    todo.extend(calls.iter_mut().flat_map(|c| &mut c.args));
                    todo.push(body);
                }
            }
        }
    }
    found.then_some(p)
}

/// `mul_high` as a function. With `a = a1 * 2^32 + a0` and `b` alike, no sum below reaches 2^64.
fn by_halves() -> Func {
    fn local(n: u32) -> Expr {
        Expr::Local(LocalId(n))
    }
    fn prim(op: PrimOp, a: Expr, b: Expr) -> Expr {
        Expr::Prim { op, args: vec![a, b] }
    }
    let low = |e| prim(PrimOp::And, e, Expr::Int(0xffff_ffff));
    let high = |e| prim(PrimOp::ShrU, e, Expr::Int(32));
    let mul = |a, b| prim(PrimOp::Mul, local(a), local(b));
    let add = |a, b| prim(PrimOp::Add, a, b);
    const A0: u32 = 2;
    const A1: u32 = 3;
    const B0: u32 = 4;
    const B1: u32 = 5;
    const MIDDLE: u32 = 6;
    let steps = [
        (A0, low(local(0))),
        (A1, high(local(0))),
        (B0, low(local(1))),
        (B1, high(local(1))),
        (MIDDLE, add(mul(A1, B0), high(mul(A0, B0)))),
    ];
    let other = add(mul(A0, B1), low(local(MIDDLE)));
    let result = add(add(mul(A1, B1), high(local(MIDDLE))), high(other));
    let body =
        steps.into_iter().rev().fold(result, |body, (n, val)| Expr::Let { local: LocalId(n), val: Box::new(val), body: Box::new(body) });
    Func { name: "mul_high".into(), params: 2, locals: vec![Ty::I64; 7], ret: Ty::I64, body }
}
