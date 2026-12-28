//! `5` where a `u64` or an `i128` is expected (docs/LANGUAGE.md 5.13): the constructor of the type with the number in it.
//!
//! A comparison with a number, `x == 5` or `x > 5`, is one of the type of `x`.
//!
//! Both are data types of the library. What comes out is `u64.of_bits(5)` or `i128.of_words(0, 5)`, which is checked like one
//! from the source, by both checkers.

use std::rc::Rc;

use vow_core::builtins::{I64_EQ, I64_LE, I64_LT};
use vow_core::rewrite::Slot;
use vow_core::{Diag, Span, Term, TermRef};

use crate::check::{Checker, Ctx, Mode, Pos, R};
use crate::codes::E_MISMATCH;
use crate::operators::{is_number, operand, place_of, Before};
use crate::term_util::mk;
use crate::value::{Head, Val, V};

pub(crate) const U64: &str = "u64";
pub(crate) const I128: &str = "i128";

/// `u64` or `i128`, when `ty` is one of them.
fn wide(ty: &V) -> Option<&'static str> {
    let Val::Neu(Head::Global(n), args) = &**ty else { return None };
    [U64, I128].into_iter().find(|w| **n == **w && args.is_empty())
}

/// The text up to the number, and the call for `value` at `span` as one of the type `of`.
fn made(of: &'static str, value: i64, span: Span) -> (String, TermRef) {
    let int = |value| mk(Term::Int { value, span });
    let (make, before, start) = match of {
        U64 => ("u64.of_bits", Vec::new(), "u64.of_bits(".to_string()),
        _ => ("i128.of_words", vec![int(value >> 63)], format!("i128.of_words({}, ", value >> 63)),
    };
    let args = before.into_iter().chain([int(value)]);
    (start, args.fold(mk(Term::Global { name: make.into(), span }), |fun, arg| Rc::new(Term::App { fun, arg, span })))
}

/// The two sides of a comparison that the parser took for one of numbers, and which of them says for which type it is.
fn sides(t: &Term) -> Option<Sides<'_>> {
    let Term::App { fun, arg: b, span } = t else { return None };
    let Term::App { fun: head, arg: a, .. } = &**fun else { return None };
    let Term::Global { name, .. } = &**head else { return None };
    let (equal, first) = (&**name == I64_EQ, literal(a));
    // The first operand of `<` is looked at by [`Checker::infer_operator`].
    let ours = equal || (first.is_some() && (&**name == I64_LT || &**name == I64_LE));
    (ours && !(first.is_some() && literal(b).is_some())).then_some(Sides { head, a, b, first, equal, span: *span })
}

struct Sides<'t> {
    head: &'t TermRef,
    a: &'t TermRef,
    b: &'t TermRef,
    /// The first one, when it is a literal: then the second one says it.
    first: Option<(i64, Span)>,
    equal: bool,
    span: Span,
}

fn literal(t: &Term) -> Option<(i64, Span)> {
    if let Term::Int { value, span } = t {
        Some((*value, *span))
    } else {
        None
    }
}

impl Checker<'_> {
    /// The number `value` at `span` as one of the type `goal`, when this is `u64` or `i128`.
    #[inline(never)]
    pub(crate) fn wide_literal(&mut self, ctx: &mut Ctx, (value, span): (i64, Span), goal: &V, mode: Mode, pos: Pos) -> Option<R<TermRef>> {
        // Also for a refinement of one of them, whose condition is proved then.
        let of = if is_number(goal) { None } else { wide(&self.unrefined(goal)) }?;
        if self.negative(of, value, span) {
            return Some(Err(()));
        }
        let (start, call) = made(of, value, span);
        self.find(span, Slot::Refines, |_| (start, false));
        self.find(span, Slot::Refined, |_| (")".into(), false));
        Some(self.check_term(ctx, &call, goal, mode, pos))
    }

    fn negative(&mut self, of: &str, value: i64, span: Span) -> bool {
        let no = of == U64 && value < 0;
        if no {
            let d = Diag::new(E_MISMATCH, span, format!("{value} is no `u64`"));
            self.diags.push(d.note("a `u64` is one of 0 to 18446744073709551615"));
        }
        no
    }

    /// Whether `t` is a comparison with a number whose other side may be a `u64` or an `i128`.
    pub(crate) fn may_be_wide(&self, ctx: &Ctx, t: &Term) -> bool {
        sides(t).is_some_and(|s| self.may_have_instance(ctx, if s.first.is_some() { s.b } else { s.a }, 0))
    }

    /// The operand has none of the two types. It is taken out of a refinement, or what is wrong is said as for numbers: `s == 'a'` with a
    /// `Str`. After an error that stays nothing is looked at twice: it could be in an operand of an operand.
    fn no_wide(&mut self, ctx: &mut Ctx, before: Before, plain: impl FnOnce(&mut Self, &mut Ctx) -> R<(TermRef, V)>) -> R<(TermRef, V)> {
        if self.no_number {
            return Err(());
        }
        self.diags.truncate(before.errors);
        self.converted.truncate(before.converted);
        self.proc_uses = before.uses;
        ctx.pop(ctx.depth() - before.depth);
        let r = plain(self, ctx);
        self.no_number |= r.is_err();
        r
    }

    /// The type of `t`, for which [`Checker::may_be_wide`] holds: `x == 5`, `5 == x`, `x > 5` and `5 < x`. The parser writes them as
    /// comparisons of `i64`, and so they stay unless the side that is no literal has one of the two types.
    #[inline(never)]
    pub(crate) fn infer_wide(&mut self, ctx: &mut Ctx, t: &Term, goal: Option<V>, mode: Mode, pos: Pos) -> R<(TermRef, V)> {
        let plain = |me: &mut Self, ctx: &mut Ctx, goal, given, ready| me.infer_ready(ctx, t, goal, (given, ready), mode, pos);
        let Some(s) = sides(t) else { return plain(self, ctx, goal, Vec::new(), Vec::new()) };
        let of = if s.first.is_some() { s.b } else { s.a };
        let before = Before { errors: self.diags.len(), converted: self.converted.len(), uses: self.proc_uses, depth: ctx.depth() };
        let Ok((e, ty)) = self.infer(ctx, of, mode, place_of(of)) else {
            return self.no_wide(ctx, before, |me, ctx| plain(me, ctx, goal, Vec::new(), Vec::new()));
        };
        let base = wide(&self.unrefined(&ty));
        let (Some(base), Some((value, span))) = (base, s.first) else {
            if base.is_some() {
                return self.equal_to(ctx, ([s.a, s.b], (e, ty)), s.span, mode, pos);
            }
            if s.first.is_none() && is_number(&self.unrefined(&ty)) {
                return plain(self, ctx, goal, vec![(e, ty)], Vec::new());
            }
            if is_number(&ty) {
                return plain(self, ctx, goal, Vec::new(), vec![None, Some(operand(e, &ty))]);
            }
            return self.no_wide(ctx, before, |me, ctx| plain(me, ctx, goal, Vec::new(), Vec::new()));
        };
        self.converted.truncate(before.converted);
        self.proc_uses = before.uses;
        if self.negative(base, value, span) {
            return Err(());
        }
        let (start, first) = made(base, value, span);
        self.find(span, Slot::Refines, |_| (start, false));
        self.find(span, Slot::Refined, |_| (")".into(), false));
        if s.equal {
            let found = self.infer(ctx, &first, mode, Pos::Other)?;
            return self.equal_to(ctx, ([&first, s.b], found), s.span, mode, pos);
        }
        let call = mk(Term::App { fun: s.head.clone(), arg: first, span: s.span });
        let call = mk(Term::App { fun: call, arg: s.b.clone(), span: s.span });
        self.infer_operator(ctx, &call, goal, mode, pos)
    }
}
