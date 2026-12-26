//! `compile fn lemma(x: T) -> Eq(R, f(x), g(x)) { .. }` (LANGUAGE.md 5.15): programs call `g` where `f` is called.
//!
//! The lemma is checked as any other. What is looked at here is that its statement has this form, so that it is about each call of `f`
//! there can be, and that `g` can stand where `f` stands: both are functions with a body, of the same type, whose arguments are
//! passed in the same way. That no other lemma replaces `f`, and that `g` does not need `f`, is a question about
//! the whole program, which `vow_lower` answers.

use vow_core::{Decl, Diag, FnDecl, FnKind};

use crate::codes::E_COMPILE;
use crate::{Budget, Checker, Ctx, Env};

impl Env {
    /// Whether `f`, whose statement and proof are right, may say `compile`.
    pub(crate) fn check_compile(&self, f: &FnDecl) -> Result<(), Vec<Diag>> {
        if !f.compile {
            return Ok(());
        }
        let at = f.ret.span().to(f.ret.span());
        let refuse = |message: String, note: &str| Err(vec![Diag::new(E_COMPILE, at, message).note(note)]);
        let Some((from, to)) = f.replaces() else {
            let message = format!("`{}` says `compile`, but its statement does not say which function to call for which other", f.name);
            return refuse(message, "expected `Eq(T, f(a, b), g(a, b))`, where `a, b` are all parameters of the lemma in their order");
        };
        if from == to {
            return refuse(format!("`{}` replaces `{from}` with itself", f.name), "the second function is the one that programs call");
        }
        let function = |name: &str| match self.decl(name) {
            Some(Decl::Fn(d)) if d.kind == FnKind::Total && !d.constant && !self.is_derived(name) => Some(d),
            _ => None,
        };
        let (Some(a), Some(b)) = (function(&from), function(&to)) else {
            let which = if function(&from).is_none() { &from } else { &to };
            return refuse(format!("`{which}` is not a function with a body"), "`compile` replaces one `fn` with another");
        };
        let passed = |d: &FnDecl| d.params.iter().map(|p| p.mult).collect::<Vec<_>>();
        let ck = Checker::with_budget(&self.globals, false, Budget::new(crate::STEP_LIMIT));
        let same = match (self.globals.get(&from), self.globals.get(&to)) {
            (Some(x), Some(y)) => ck.conv(&Ctx::default(), &x.ty, &y.ty),
            _ => false,
        };
        if passed(a) != passed(b) || a.lends != b.lends || a.params.len() != f.params.len() || !same {
            let message = format!("`{from}` and `{to}` have not the same type, or do not take their arguments in the same way");
            return refuse(message, "both need the same parameters, with `ghost` and `ref` at the same places, and the same result");
        }
        Ok(())
    }
}
