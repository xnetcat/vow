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
use crate::operators::{is_number, operand, place_of, Before, ORDER};
use crate::term_util::mk;
use crate::value::{Head, Val, V};

pub(crate) const U64: &str = "u64";
pub(crate) const I128: &str = "i128";

/// `u64` or `i128`, when `ty` is one of them.
pub(crate) fn wide(ty: &V) -> Option<&'static str> {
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

/// A comparison that the parser took for one of numbers, and in which one side is a number that says no type: that has the type of the other.
struct Sides<'t> {
    head: &'t TermRef,
    a: &'t TermRef,
    b: &'t TermRef,
    /// Whether it is `a`.
    first: bool,
    equal: bool,
    span: Span,
}

fn sides(t: &Term) -> Option<Sides<'_>> {
    let Term::App { fun, arg: b, span } = t else { return None };
    let Term::App { fun: head, arg: a, .. } = &**fun else { return None };
    let Term::Global { name, .. } = &**head else { return None };
    let equal = &**name == I64_EQ;
    if !equal && &**name != I64_LT && &**name != I64_LE {
        return None;
    }
    let is_number = |t: &Term| matches!(t, Term::Int { .. });
    // Where both begin with a number, one that is more than that says the type: another arm of it can.
    let first = begins_with_number(a) && (!begins_with_number(b) || is_number(a));
    // `a < 5` is looked at by [`Checker::infer_operator`].
    ((equal || first) && !(is_number(a) && is_number(b))).then_some(Sides { head, a, b, first, equal, span: *span })
}

/// Whether the first end of `t` is a number: alone that would make it an `i64`.
pub(crate) fn begins_with_number(t: &Term) -> bool {
    match t {
        Term::Int { .. } => true,
        Term::Match { arms, .. } => arms.first().is_some_and(|a| begins_with_number(&a.body)),
        Term::Let { body, .. } => begins_with_number(body),
        _ => false,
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

    /// Whether the program has one of the two types. Most have none.
    fn has_wide(&self) -> bool {
        [U64, I128].iter().any(|of| self.ev.g.get(of).is_some())
    }

    /// Whether `t` is a comparison with a number whose other side may be a `u64` or an `i128`.
    pub(crate) fn may_be_wide(&self, ctx: &Ctx, t: &Term) -> bool {
        self.has_wide() && sides(t).is_some_and(|s| self.may_have_instance(ctx, if s.first { s.b } else { s.a }, 0))
    }

    /// What makes a value of the type `expected` of the number that is there.
    pub(crate) fn widens(&self, expected: &V, actual: &V) -> Option<String> {
        let of = wide(&self.unrefined(expected)).filter(|_| is_number(&self.unrefined(actual)))?;
        let (one, when) = if of == U64 { ("a", " that is not negative") } else { ("an", "") };
        Some(format!("hint: `{of}.of(n)` makes {one} `{of}` of an `i64`{when}"))
    }

    /// Adds to the last error what helps when a `match` got the type `i64` from the arm for `ctor`, which is a number, and another arm is a
    /// `u64` or an `i128`.
    pub(crate) fn note_first_arm(&mut self, ctor: &str) {
        let Some(d) = self.diags.last_mut().filter(|d| d.code == E_MISMATCH && d.notes.iter().any(|n| n == "expected: i64")) else {
            return;
        };
        let Some(of) = d.notes.iter().find_map(|n| [U64, I128].into_iter().find(|of| n.strip_prefix("actual: ") == Some(of))) else {
            return;
        };
        let of_first = if matches!(ctor, "true" | "false") {
            "the first branch".into()
        } else {
            format!("the arm for `{ctor}`, the first constructor,")
        };
        d.notes.push(format!(
            "hint: {of_first} is a number, which alone is an `i64`; write `{of}.of(n)` there, or say the type, as in `let x: {of} = ..`"
        ));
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
    /// comparisons of `i64`, and so they stay unless the side that says a type has one of the two. Each side is elaborated once.
    #[inline(never)]
    pub(crate) fn infer_wide(&mut self, ctx: &mut Ctx, t: &Term, goal: Option<V>, mode: Mode, pos: Pos) -> R<(TermRef, V)> {
        let plain = |me: &mut Self, ctx: &mut Ctx, goal, given, ready| me.infer_ready(ctx, t, goal, (given, ready), mode, pos);
        let Some(s) = sides(t) else { return plain(self, ctx, goal, Vec::new(), Vec::new()) };
        let of = if s.first { s.b } else { s.a };
        let before = Before { errors: self.diags.len(), converted: self.converted.len(), uses: self.proc_uses, depth: ctx.depth() };
        let Ok((e, ty)) = self.infer(ctx, of, mode, place_of(of)) else {
            return self.no_wide(ctx, before, |me, ctx| plain(me, ctx, goal, Vec::new(), Vec::new()));
        };
        let base = self.unrefined(&ty);
        if wide(&base).is_none() {
            if !s.first && is_number(&base) {
                return plain(self, ctx, goal, vec![(e, ty)], Vec::new());
            }
            if is_number(&base) {
                let (e, _) = self.look_through(ctx, (e, ty), &|_, ty| is_number(ty), s.b.span(), mode, Pos::Place)?;
                return plain(self, ctx, goal, Vec::new(), vec![None, Some(operand(e, &base))]);
            }
            return self.no_wide(ctx, before, |me, ctx| plain(me, ctx, goal, Vec::new(), Vec::new()));
        }
        if !s.first {
            return self.equal_to(ctx, ([s.a, s.b], vec![(e, ty)]), s.span, mode, pos);
        }
        let number = self.check_term(ctx, s.a, &base, mode, Pos::Other)?;
        let (e, _) = self.look_through(ctx, (e, ty), &|_, ty| wide(ty).is_some(), s.b.span(), mode, Pos::Place)?;
        if s.equal {
            return self.equal_to(ctx, ([s.a, s.b], vec![(number, base.clone()), (e, base)]), s.span, mode, pos);
        }
        let operands = [(s.a.clone(), Some(operand(number, &base))), (s.b.clone(), Some(operand(e, &base)))];
        self.by_member(ctx, (t, s.head), (&base, ORDER), operands, (mode, pos), false)
    }

    /// `a == b` when `a` is an `if` or `match` whose first end is a number, and `b` may say another type. `None` if it is not that. Both are
    /// elaborated once.
    #[inline(never)]
    pub(crate) fn equal_to_number(
        &mut self,
        ctx: &mut Ctx,
        [a, b]: [&TermRef; 2],
        span: Span,
        mode: Mode,
        pos: Pos,
    ) -> Option<R<(TermRef, V)>> {
        let applies = self.has_wide() && begins_with_number(a) && !begins_with_number(b) && self.may_have_instance(ctx, b, 0);
        applies.then(|| {
            let (e, ty) = self.infer(ctx, b, mode, place_of(b))?;
            let base = self.unrefined(&ty);
            let first = if wide(&base).is_some() {
                (self.check_term(ctx, a, &base, mode, Pos::Other)?, base.clone())
            } else {
                self.infer(ctx, a, mode, place_of(a))?
            };
            let second = if wide(&base).is_some() || is_number(&base) {
                self.look_through(ctx, (e, ty), &|_, ty| wide(ty).is_some() || is_number(ty), b.span(), mode, Pos::Place)?
            } else {
                (e, ty)
            };
            self.equal_to(ctx, ([a, b], vec![first, second]), span, mode, pos)
        })
    }
}
