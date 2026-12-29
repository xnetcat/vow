//! `i64.add_fits(a, b)`, `i64.add_or_stop(a, b)` and `i64.add_must_fit(a, b)`, and the same of `sub` and `mul` (docs/LANGUAGE.md 5.13).
//!
//! `let h = i64.add_must_fit(a, b); .. i64.add_exact(a, b, h) ..`, which the kernel writes for a sum in a proc, computes the sum once:
//! the test is an `AddOrStop`, whose result stands for the sum behind it ([`Tested`]).

use vow_core::builtins::OVERFLOWING;
use vow_core::{Arith, Mult, Span, Term, TermRef};
use vow_ir::{Expr, LocalId, PrimOp, Ty};

use crate::rt::{self, int, prim};
use crate::term::{key, shift, spine};
use crate::{ArgPos, Cx, LResult, Lowerer};

/// What is computed besides the sum itself.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Form {
    /// Whether it fits.
    Fits(Arith),
    /// The end of the program if it does not.
    OrStop(Arith),
}

/// What a variable stands for besides the proof that a sum fits.
#[derive(Clone)]
pub(crate) struct Tested {
    op: Arith,
    /// The operands, in the scope of the variables before it.
    args: [TermRef; 2],
    sum: LocalId,
}

impl Tested {
    /// The local with the sum.
    pub(crate) fn sum(&self) -> LocalId {
        self.sum
    }
}

/// The operation that `name` tests, if it is `i64.add_must_fit` or its like.
pub(crate) fn must_fit(name: &str) -> Option<Arith> {
    OVERFLOWING.iter().find(|o| o.must_fit == name).map(|o| o.op)
}

pub(crate) fn overflowing(name: &str) -> Option<Form> {
    OVERFLOWING.iter().find_map(|o| match name {
        n if n == o.fits => Some(Form::Fits(o.op)),
        n if n == o.or_stop => Some(Form::OrStop(o.op)),
        _ => None,
    })
}

/// The type of the numbers that the function `name` computes with. `u64.no_sum` and the like of `std/u64.vow` and `std/i128.vow`
/// end the program with a sum that is no `i64`, where one of their own type does not fit.
fn whole(name: &str) -> &'static str {
    match name.split_once(".no_") {
        Some(("u64", _)) => "a `u64`",
        Some(("i128", _)) => "an `i128`",
        _ => "an `i64`",
    }
}

impl Lowerer<'_> {
    /// The sum of `val`, if that is a call of `i64.add_must_fit` or its like, and what a variable for its result stands for.
    pub(crate) fn lower_tested(&mut self, cx: &mut Cx, val: &TermRef) -> LResult<Option<(Expr, Tested)>> {
        let (head, args) = spine(val);
        let (Term::Global { name, .. }, [a, b]) = (&**head, args.as_slice()) else { return Ok(None) };
        let Some(op) = must_fit(name) else { return Ok(None) };
        let span = cx.span_or(val.span());
        let sum = self.lower_overflowing(cx, Form::OrStop(op), &[a, b], span)?;
        Ok(Some((sum, Tested { op, args: [(*a).clone(), (*b).clone()], sum: cx.fresh(Ty::I64) })))
    }

    /// The local with the value of `i64.add_exact(a, b, h)` where `h` is a variable for the result of `i64.add_must_fit(a, b)`. The
    /// operands are compared, since a proof about one sum of known numbers proves that every other one fits, too. They are not
    /// computed again, so they may not do anything else.
    pub(crate) fn tested_sum(&self, cx: &Cx, name: &str, args: &[&TermRef]) -> Option<LocalId> {
        let op = OVERFLOWING.iter().find(|o| o.exact == name)?.op;
        let [a, b, proof] = args else { return None };
        let Term::Var { idx, .. } = &***proof else { return None };
        let level = cx.entries.len().checked_sub(1 + *idx as usize)?;
        let known = cx.entries[level].tested.as_ref()?;
        let up = *idx + 1;
        let same = |x: &TermRef, y: &TermRef| key(x) == key(&shift(y, up)) && !self.has_effect(cx, x, false);
        (known.op == op && same(a, &known.args[0]) && same(b, &known.args[1])).then_some(known.sum)
    }

    pub(crate) fn lower_overflowing(&mut self, cx: &mut Cx, form: Form, args: &[&TermRef], span: Span) -> LResult<Expr> {
        let args: Vec<_> = args.iter().map(|a| (*a, ArgPos::of(Mult::Many, Some(Ty::I64)))).collect();
        match form {
            Form::OrStop(op) => {
                let (op, what) = match op {
                    Arith::Add => (PrimOp::AddOrStop, "sum"),
                    Arith::Sub => (PrimOp::SubOrStop, "difference"),
                    Arith::Mul => (PrimOp::MulOrStop, "product"),
                };
                let at = self.at.map_or(String::new(), |at| format!("{}: ", at.place(span)));
                let text = format!("{at}the {what} does not fit into {}\n", whole(&cx.name));
                // So that a line that is added above moves nothing in the memory, which would make other code: numbers of
                // up to seven digits together take the same room.
                let digits = at.trim_end_matches(": ").rsplit(':').take(2).map(str::len).sum::<usize>();
                let text = self.fns.static_str_for(text.as_bytes(), text.len() + 7_usize.saturating_sub(digits));
                self.with_args(cx, &args, false, |_, _, mut args| {
                    args.push(text);
                    Ok(Expr::Prim { op, args })
                })
            }
            // Each operand is used more than once.
            Form::Fits(op) => self.with_args(cx, &args, true, |_, _, args| Ok(fits(op, args[0].clone(), args[1].clone()))),
        }
    }
}

/// Whether the exact result is an `I64`, of numbers that are locals.
fn fits(op: Arith, a: Expr, b: Expr) -> Expr {
    let xor = |a: &Expr, b: &Expr| prim(PrimOp::Xor, vec![a.clone(), b.clone()]);
    let both = |x, y| prim(PrimOp::Le, vec![int(0), prim(PrimOp::And, vec![x, y])]);
    match op {
        // An operand has the sign of the sum.
        Arith::Add => {
            let sum = rt::add(a.clone(), b.clone());
            both(xor(&a, &sum), xor(&b, &sum))
        }
        // The first has the sign of the second, or of the difference.
        Arith::Sub => both(xor(&a, &b), xor(&a, &rt::sub(a.clone(), b.clone()))),
        // The high half of the product is nothing but the sign of the low one. `MulHigh` takes numbers without sign: each
        // that is negative counts as 2^64 more, which is the other one too much in the high half.
        Arith::Mul => {
            let sign = |x: &Expr| prim(PrimOp::ShrS, vec![x.clone(), int(63)]);
            let more = |x: &Expr, y: &Expr| prim(PrimOp::And, vec![sign(x), y.clone()]);
            let high = prim(PrimOp::MulHigh, vec![a.clone(), b.clone()]);
            let high = rt::sub(rt::sub(high, more(&a, &b)), more(&b, &a));
            prim(PrimOp::Eq, vec![high, sign(&rt::mul(a, b))])
        }
    }
}
