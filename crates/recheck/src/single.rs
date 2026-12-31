//! `f32` (docs/FLOATS.md) in the text of a statement: `0.5` where one stands is `f32.of(0.5)` in the core term, and the operators that end with
//! a dot are the functions of `f32` when their first operand is one, or the second one behind a number.

use vow_core::builtins::{F64_ADD, F64_DIV, F64_EQ, F64_LE, F64_LT, F64_MUL, F64_SUB};
use vow_core::{Term, TermRef};

use crate::env::{app, global, spine};
use crate::read::Expr;

pub(crate) const SINGLE: &str = "f32";
const NEAREST: &str = "f32.of";

/// The function of `f32` where `name` is that of `f64` which an operator stands for.
pub(crate) fn single(name: &str) -> Option<&'static str> {
    Some(match name {
        F64_ADD => "f32.add",
        F64_SUB => "f32.sub",
        F64_MUL => "f32.mul",
        F64_DIV => "f32.div",
        F64_EQ => "f32.eq",
        F64_LT => "f32.lt",
        F64_LE => "f32.le",
        _ => return None,
    })
}

/// Whether the text `e` is a number with a point, `0.5` or `-0.5`.
pub(crate) fn is_float(e: &Expr) -> bool {
    match e {
        Expr::Float(..) => true,
        Expr::Minus(of) => matches!(**of, Expr::Float(..)),
        _ => false,
    }
}

/// Whether the first end of `e` is one. As the first operand it has the type of the second.
pub(crate) fn begins_with_float(e: &Expr) -> bool {
    match e {
        Expr::If { yes, .. } => begins_with_float(yes),
        Expr::Match { arms, .. } => arms.first().is_some_and(|a| begins_with_float(&a.body)),
        Expr::Let { body, .. } => begins_with_float(body),
        _ => is_float(e),
    }
}

/// Whether `t` is the number `x` as an `f64`, `Some(false)`, or as an `f32`, `Some(true)`.
pub(crate) fn float_of(t: &TermRef, x: f64) -> Option<bool> {
    let is = |t: &TermRef| matches!(&**t, Term::Float { bits, .. } if *bits == x.to_bits());
    if is(t) {
        return Some(false);
    }
    let (head, args) = spine(t);
    let nearest = matches!(&*head, Term::Global { name, .. } if **name == *NEAREST);
    (nearest && matches!(args.as_slice(), [of] if is(of))).then_some(true)
}

/// The literal `t` as one of the type `of`, when that is `f32`.
pub(crate) fn single_of(t: TermRef, of: &str) -> TermRef {
    if of == SINGLE && matches!(*t, Term::Float { .. }) {
        app(global(NEAREST), t)
    } else {
        t
    }
}
