//! `+. -. *. /. ==. <. <=.` for two `f32`, and `0.5` where one is expected (docs/FLOATS.md).
//!
//! `f32` is a data type of the library. The parser writes these operators as the functions of `f64`. They are replaced here when
//! an operand has the type `f32`: `a +. b` is `f32.add(a, b)`, and `0.5` is `f32.of(0.5)`. What comes out is checked like a call from the
//! source, by both checkers.

use std::rc::Rc;

use vow_core::builtins::{F64, F64_ADD, F64_DIV, F64_EQ, F64_LE, F64_LT, F64_MUL, F64_SUB};
use vow_core::rewrite::Slot;
use vow_core::{Span, Term, TermRef};

use crate::check::{Checker, Ctx, Mode, Pos, R};
use crate::operators::{operand, place_of, Before};
use crate::term_util::{mk, spine};
use crate::value::{is_hole, Head, Val, V};

pub(crate) const F32: &str = "f32";
pub(crate) const OF: &str = "f32.of";
pub(crate) const EXACT: &str = "f32.exact";

/// The operators of `f64` with the function that each is for `f32`.
const OPERATORS: &[(&str, &str)] = &[
    (F64_ADD, "f32.add"),
    (F64_SUB, "f32.sub"),
    (F64_MUL, "f32.mul"),
    (F64_DIV, "f32.div"),
    (F64_EQ, "f32.eq"),
    (F64_LT, "f32.lt"),
    (F64_LE, "f32.le"),
];

pub(crate) fn is_single(ty: &V) -> bool {
    matches!(&**ty, Val::Neu(Head::Global(n), args) if &**n == F32 && args.is_empty())
}

fn is_double(ty: &V) -> bool {
    matches!(&**ty, Val::Neu(Head::Global(n), args) if &**n == F64 && args.is_empty())
}

/// Whether the call `t` was written as an operator, with `head` behind an operand, and not as `f64.add(a, b)`, which is for `f64` alone.
fn is_operator(t: Span, head: Span) -> bool {
    t.start < head.start || t == head
}

/// The function of `f32` for the operator that `t` calls, the name of that, and its operands.
fn operands(t: &Term) -> Option<(&'static str, &TermRef, [&TermRef; 2])> {
    let Term::App { fun, arg: b, span } = t else { return None };
    let Term::App { fun: head, arg: a, .. } = &**fun else { return None };
    let Term::Global { name, span: at } = &**head else { return None };
    if !is_operator(*span, *at) {
        return None;
    }
    let (_, f) = OPERATORS.iter().find(|(n, _)| *n == &**name)?;
    Some((f, head, [a, b]))
}

/// Whether the first end of `t` is a number with a point: that has the type of the other operand.
fn begins_with_float(t: &Term) -> bool {
    match t {
        Term::Float { .. } => true,
        Term::Match { arms, .. } => arms.first().is_some_and(|a| begins_with_float(&a.body)),
        Term::Let { body, .. } => begins_with_float(body),
        _ => false,
    }
}

impl Checker<'_> {
    /// The number with the bits `bits` as one of the type `goal`, when this is `f32` or a refinement of it.
    #[inline(never)]
    pub(crate) fn single_literal(
        &mut self,
        ctx: &mut Ctx,
        (bits, span): (u64, Span),
        goal: &V,
        mode: Mode,
        pos: Pos,
    ) -> Option<R<TermRef>> {
        if is_double(goal) || !is_single(&self.unrefined(goal)) {
            return None;
        }
        let call = Rc::new(Term::App { fun: mk(Term::Global { name: OF.into(), span }), arg: mk(Term::Float { bits, span }), span });
        self.find(span, Slot::Refines, |_| (format!("{OF}("), false));
        self.find(span, Slot::Refined, |_| (")".into(), false));
        Some(self.check_term(ctx, &call, goal, mode, pos))
    }

    /// Whether `t` is an operator of `f64` that may be one of `f32`. Most programs have no `f32`.
    pub(crate) fn may_be_single(&self, t: &Term) -> bool {
        operands(t).is_some() && self.ev.g.get(F32).is_some()
    }

    /// The type of `t`, for which [`Checker::may_be_single`] holds. The first operand says for which type it is, and the second one
    /// where the first begins with a number. Each is elaborated once.
    #[inline(never)]
    pub(crate) fn infer_single(&mut self, ctx: &mut Ctx, t: &Term, goal: Option<V>, mode: Mode, pos: Pos) -> R<(TermRef, V)> {
        let Some((f, head, [a, b])) = operands(t) else { return self.infer_ready(ctx, t, goal, (Vec::new(), Vec::new()), mode, pos) };
        let second = begins_with_float(a) && !begins_with_float(b);
        let of = if second { b } else { a };
        let before = Before { errors: self.diags.len(), converted: self.converted.len(), uses: self.proc_uses, depth: ctx.depth() };
        let Ok((e, ty)) = self.infer(ctx, of, mode, place_of(of)) else {
            return self.as_number(ctx, before, |me, ctx| me.infer_ready(ctx, t, goal, (Vec::new(), Vec::new()), mode, pos));
        };
        let (e, ty) = self.look_through(ctx, (e, ty), &|_, ty| is_single(ty) || is_double(ty), of.span(), mode, Pos::Place)?;
        if is_hole(&ty) {
            return Err(());
        }
        let place = |ready| if second { vec![None, Some(ready)] } else { vec![Some(ready)] };
        if !is_single(&ty) {
            // What is no number at all is an error of the call.
            let ready = if is_double(&ty) { place(operand(e, &ty)) } else { Vec::new() };
            return self.infer_ready(ctx, t, goal, (Vec::new(), ready), mode, pos);
        }
        let span = head.span();
        let call = [a, b]
            .into_iter()
            .fold(mk(Term::Global { name: f.into(), span }), |fun, arg| Rc::new(Term::App { fun, arg: (*arg).clone(), span: t.span() }));
        debug_assert_eq!(spine(&call).1.len(), 2);
        self.infer_ready(ctx, &call, None, (Vec::new(), place(operand(e, &ty))), mode, pos)
    }
}
