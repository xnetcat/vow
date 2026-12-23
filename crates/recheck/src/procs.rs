//! The rules of docs/v2/types.md, section 6, on functions with effects as arguments, from
//! that text. `proc(B)` is a constant applied to a type; the two rules here are the only
//! ones that know it, and both need runtime mode in the body of a proc.

use vow_core::builtins::PROC;
use vow_core::{Diag, Mult, Span, Term, TermRef};

use crate::check::{Checker, Mode, Pos};
use crate::codes::*;
use crate::machine::{Ctx, R};

fn err<T>(code: &'static str, span: Span, msg: &str) -> R<T> {
    Err(Diag::new(code, span, msg))
}

/// `B` when `t`, in weak-head normal form, is `proc(B)`.
pub(crate) fn effect_of(t: &Term) -> Option<&TermRef> {
    let Term::App { fun, arg, .. } = t else { return None };
    matches!(&**fun, Term::Global { name, .. } if &**name == PROC).then_some(arg)
}

/// Whether `t` is written as `proc(B)` or as a function type with that result. The kernel
/// writes the types of runtime binders out this far. A type that only computes to one is
/// not seen here; mentioning a variable of such a type is harmless, because calling it is
/// decided by its normal form ([`Checker::effect_call`]).
fn written_effect(t: &Term) -> bool {
    let mut t = t;
    while let Term::Pi { cod, .. } = t {
        t = cod;
    }
    effect_of(t).is_some()
}

impl Checker<'_> {
    fn effects_allowed(&self, mode: Mode, span: Span) -> R<()> {
        if mode == Mode::Ghost {
            return err(E_PROC_IN_GHOST, span, "a value of a proc type in ghost code");
        }
        if !self.in_proc {
            return err(E_PROC_IN_FN, span, "a value of a proc type in the body of a fn");
        }
        Ok(())
    }

    /// A variable whose declared type is `ty`.
    pub(crate) fn effect_variable(&mut self, ty: &Term, mode: Mode, span: Span) -> R<()> {
        if written_effect(ty) {
            self.effects_allowed(mode, span)?;
            self.effects += 1;
        }
        Ok(())
    }

    /// The type of `t`, a call of a variable whose result type is `ty` after the arguments
    /// given: that of the effect when `t` stands where a proc may be called.
    pub(crate) fn effect_call(&mut self, ctx: &mut Ctx, t: &Term, ty: TermRef, mode: Mode, pos: Pos) -> R<TermRef> {
        let mut w = self.m.whnf(ctx, &ty)?;
        let result = effect_of(&w).cloned();
        let base = ctx.len();
        // A partial call: are there parameters left before the effect?
        while let Term::Pi { name, dom, cod, .. } = &*w.clone() {
            ctx.push(name.clone(), dom.clone(), Mult::Ghost);
            w = self.m.whnf(ctx, cod)?;
        }
        ctx.pop(ctx.len() - base);
        if effect_of(&w).is_none() {
            return Ok(ty);
        }
        self.effects_allowed(mode, t.span())?;
        match result {
            Some(b) if pos == Pos::Stmt => {
                self.effects += 1;
                Ok(b)
            }
            _ => err(E_PROC_PLACEMENT, t.span(), "a call of a proc parameter that is partial or not in a statement position"),
        }
    }

    /// Checks the body of a lambda, in the scope of its parameter, when the expected type
    /// `cod` of the body is an effect. Returns whether it was one.
    pub(crate) fn effect_body(&mut self, ctx: &mut Ctx, body: &TermRef, cod: &TermRef, mode: Mode, span: Span) -> R<bool> {
        let w = self.m.whnf(ctx, cod)?;
        let Some(b) = effect_of(&w) else { return Ok(false) };
        self.effects_allowed(mode, span)?;
        self.effects += 1;
        // The loops around the lambda are not around its body.
        let loops = std::mem::take(&mut self.loops);
        let r = self.check(ctx, body, b, Mode::Runtime, Pos::Stmt);
        self.loops = loops;
        r.map(|()| true)
    }
}
