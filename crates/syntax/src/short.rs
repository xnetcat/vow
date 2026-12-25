//! Forms that stand for others (docs/LANGUAGE.md 3.8): what each is in full. The parser keeps them as
//! [`Short`], and [`crate::implied`], which knows the names in scope, calls this. Names with `%`
//! cannot occur in a program, so a variable made here is never one of a program.

use crate::ast::*;
use crate::codes;
use vow_core::{Diag, Span};

/// The value before an `in`, when it is not a name or a number.
pub const TESTED: &str = "%tested";

fn name(n: &str, span: Span) -> Expr {
    Expr { kind: ExprKind::Name(n.to_string()), span }
}

/// A variable or a number: to have it twice computes nothing twice.
pub fn is_simple(e: &Expr) -> bool {
    matches!(e.kind, ExprKind::Name(_) | ExprKind::Int(_))
}

/// `value` with a name for `rest`, which can mention it more than once.
fn named(value: Expr, like: &str, span: Span, rest: impl FnOnce(&Expr) -> Expr) -> Expr {
    if is_simple(&value) {
        return rest(&value);
    }
    let of = value.span;
    let tail = Box::new(rest(&name(like, of)));
    let first = Stmt::Let { ghost: false, name: Ident { name: like.to_string(), span: of }, ty: None, val: value, span: of };
    Expr { kind: ExprKind::Block(Block { stmts: vec![first], tail }), span }
}

/// Whether `a == b` is a comparison of numbers whatever the types of names are.
pub fn is_number(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Int(_) | ExprKind::Neg { .. } => true,
        ExprKind::Binary { ops, .. } => ops.iter().all(|(op, _)| op.level() != Level::Comparison),
        _ => false,
    }
}

fn compare(op: BinOp, at: Span, a: Expr, b: Expr, span: Span) -> Expr {
    Expr { kind: ExprKind::Binary { ops: vec![(op, at)], operands: vec![a, b] }, span }
}

/// `value in within` at `span`, whose `in` is at `at`: comparisons joined by `&&` or `||`.
pub fn is_in(value: Expr, at: Span, within: Within, span: Span, diags: &mut Vec<Diag>) -> Expr {
    match within {
        Within::Range { lo, hi, closed } => {
            if let (ExprKind::Int(a), ExprKind::Int(b)) = (&lo.kind, &hi.kind) {
                if a > b || (a == b && !closed) {
                    let dots = if closed { "..=" } else { ".." };
                    let message = format!("no number is in this range: expected a first number below the last, found `{a}{dots}{b}`");
                    let d = Diag::new(codes::EMPTY_SET, lo.span.to(hi.span), message);
                    diags.push(if a == b { d.note("hint: `..=` includes the last number") } else { d });
                }
            }
            let below = if closed { BinOp::Le } else { BinOp::Lt };
            named(value, TESTED, span, |x| {
                let operands = vec![compare(BinOp::Le, at, lo, x.clone(), span), compare(below, at, x.clone(), hi, span)];
                Expr { kind: ExprKind::Logic { and: true, ops: vec![at], operands }, span }
            })
        }
        Within::Bytes(bytes, set) => {
            if bytes.is_empty() {
                diags.push(Diag::new(codes::EMPTY_SET, set, "no byte is in this string: expected at least one, found none"));
            }
            if let Some(b) = bytes.iter().find(|b| **b > 127) {
                diags.push(
                    Diag::new(
                        codes::EMPTY_SET,
                        set,
                        format!("the string after `in` is a set of bytes: expected ASCII characters, found the byte {b}"),
                    )
                    .note("a character outside ASCII has several bytes, and none of them is the character"),
                );
            }
            named(value, TESTED, span, |x| {
                let mut tests: Vec<Expr> = bytes
                    .iter()
                    .map(|b| compare(BinOp::Eq, at, x.clone(), Expr { kind: ExprKind::Int(i64::from(*b)), span: set }, span))
                    .collect();
                match tests.len() {
                    0 => Expr { kind: ExprKind::Bool(false), span },
                    1 => tests.remove(0),
                    n => Expr { kind: ExprKind::Logic { and: false, ops: vec![at; n - 1], operands: tests }, span },
                }
            })
        }
    }
}
