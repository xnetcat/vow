//! The rules of docs/LANGUAGE.md on places (7.3, 7.5) and on passing functions (5.5),
//! from that text.
//!
//! What a borrowed part may be used for is a rule of ownership (own.rs). Here: that no
//! linear value is produced by a projection outside place position, and that the mark on a
//! `match` that says whether it borrows agrees with what it looks at.

use vow_core::{Diag, Mult, Span, Term, TermRef};

use crate::check::{Checker, Mode, Pos};
use crate::codes::*;
use crate::env::Kind;
use crate::machine::{Ctx, R};

fn err<T>(code: &'static str, span: Span, msg: String) -> R<T> {
    Err(Diag::new(code, span, msg))
}

impl Checker<'_> {
    /// The number of parameters of the function at the head `h`, if its result is a part of its arguments, `-> ref T`. A constant is one
    /// without parameters: a part of the program.
    fn projection_arity(&self, h: &Term) -> Option<usize> {
        let Term::Global { name, .. } = h else { return None };
        let g = self.m.g.get(&**name)?;
        match g.kind {
            Kind::Fn { constant: true, .. } => Some(0),
            Kind::Fn { arity, .. } | Kind::Proc { arity, .. } | Kind::BuiltinFn { arity } if g.lends.is_some() => Some(arity),
            _ => None,
        }
    }

    /// A call of `h` with `nargs` arguments and the result type `ty` at run time: when `h` is
    /// a projection, the call is complete, and its result is linear only in place position.
    pub(crate) fn projection_use(&mut self, ctx: &mut Ctx, h: &Term, nargs: usize, ty: &TermRef, span: Span, pos: Pos) -> R<()> {
        let Some(arity) = self.projection_arity(h) else { return Ok(()) };
        if nargs != arity {
            return err(E_PROJECTION, span, format!("a projection with {nargs} of its {arity} arguments at run time"));
        }
        if !pos.lends() && !self.copyable(ctx, ty)? {
            return err(E_PROJECTION, span, "a projection of linear type outside place position".to_string());
        }
        Ok(())
    }

    /// Whether the match on `scrut` with the mark `borrow` borrows exactly when it must: a
    /// borrowed variable, a projection and a field of such a place are not owned, so a match
    /// on them borrows; an owned variable may be matched on either way; anything else is a
    /// value that the match takes. (Of a block or a new value of a data type only `own.rs` says whether it is a view.)
    pub(crate) fn borrow_mark(&self, ctx: &Ctx, scrut: &Term, borrow: bool, span: Span) -> R<()> {
        let mut t = scrut;
        let (place, owned) = loop {
            match t {
                Term::Var { idx, .. } => {
                    let m = ctx.get(*idx).map(|e| e.mult);
                    // A field of an owned variable is a place because its match is marked.
                    break (m == Some(Mult::Ref) || !std::ptr::eq(t, scrut), m == Some(Mult::Linear));
                }
                Term::Match { scrut: inner, eq_name: None, arms, borrow: true, .. } => {
                    let [a] = arms.as_slice() else { break (false, true) };
                    if !matches!(&*a.body, Term::Var { idx, .. } if (*idx as usize) < a.binders.len()) {
                        break (false, true);
                    }
                    t = inner;
                }
                Term::Global { .. } | Term::App { .. } => {
                    let mut h = t;
                    while let Term::App { fun, .. } = h {
                        h = fun;
                    }
                    let new = matches!(h, Term::Global { name, .. } if matches!(self.kind(name), Some(Kind::Ctor { .. })));
                    break (self.projection_arity(h).is_some(), new);
                }
                Term::Let { .. } | Term::Match { .. } | Term::Loop { .. } => break (false, true),
                _ => break (false, false),
            }
        };
        if place && !borrow {
            return err(E_BORROW_MARK, span, "a match on a place that is not marked as borrowing".to_string());
        }
        if borrow && !place && !owned {
            return err(E_BORROW_MARK, span, "a match marked as borrowing that does not look at a place".to_string());
        }
        Ok(())
    }

    /// Whether a function of type `ty` may stand where `goal`, a function type, is expected
    /// although the two are not definitionally equal: only `ref` marks differ, each on a
    /// parameter whose type may be copied, or in ghost code.
    pub(crate) fn ref_marks_only(&mut self, ctx: &mut Ctx, ty: &TermRef, goal: &TermRef, mode: Mode) -> R<bool> {
        let a = self.m.whnf(ctx, ty)?;
        let b = self.m.whnf(ctx, goal)?;
        let (Term::Pi { mult: m1, dom: d1, cod: c1, .. }, Term::Pi { mult: m2, name, dom: d2, cod: c2, .. }) = (&*a, &*b) else {
            return self.m.conv(ctx, &a, &b);
        };
        if (*m1 == Mult::Ghost) != (*m2 == Mult::Ghost) || !self.m.conv(ctx, d1, d2)? {
            return Ok(false);
        }
        if (*m1 == Mult::Ref) != (*m2 == Mult::Ref) && mode == Mode::Runtime && !self.copyable(ctx, d2)? {
            return Ok(false);
        }
        ctx.push(name.clone(), d2.clone(), *m2);
        let r = self.ref_marks_only(ctx, c1, c2, mode);
        ctx.pop(1);
        r
    }
}
