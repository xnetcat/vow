//! `compile fn lemma(x: T) -> Eq(R, f(x), g(x)) { .. }` (LANGUAGE.md 5.15): programs call `g` where `f` is called.
//!
//! The lemma is checked as any other. What is looked at here is that its statement has this form, so that it is about each call of `f`
//! there can be, and that `g` can stand where `f` stands: both are functions with a body, of the same type, whose arguments are
//! passed in the same way, and `f` asks of its callers what `g` needs (`FnDecl::assumes`). That no other lemma replaces `f`, and that `g`
//! does not need `f`, is a question about the whole program, which `vow_lower` answers.

use std::rc::Rc;

use vow_core::{Assumed, Decl, Diag, Does, FnDecl, FnKind, Limit, Name, NoFunction, Term, TermRef};

use crate::codes::E_COMPILE;
use crate::kept::{follows, forbids};
use crate::pretty::{render, unrefined};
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
            if let Some((from, to, ty)) = self.refined_results(f) {
                let message =
                    format!("`{}` says `compile`, and its statement is about the values inside of the results of type `{ty}`", f.name);
                let call = |g: &str| format!("{g}({})", f.params.iter().map(|p| &*p.name).collect::<Vec<_>>().join(", "));
                return refuse(
                    message,
                    &format!("the type in `Eq` has to be that of the results: `Eq({ty}, {}, {})`", call(&from), call(&to)),
                );
            }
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
        // Callers of `from` are asked only for what `from` assumes.
        let asked = |w: &Assumed| a.assumes.iter().any(|h| h.param == w.param && h.what >= w.what);
        if let Some(w) = b.assumes.iter().find(|w| !asked(w)) {
            let param = b.params.get(w.param as usize).map_or("_", |p| &p.name);
            let what = if w.what == NoFunction::Itself { "is no function type" } else { "has no function in it" };
            let message =
                format!("`{to}` is right only where `{param}` {what} (7.2, rule 9), and callers of `{from}` are not asked for that");
            return refuse(
                message,
                &format!("change `{to}` so that it does not need this, or write both for the type that they are used with"),
            );
        }
        // And only for what `from` may not be given.
        let said = |w: &Limit| a.limits.iter().any(|h| h.param == w.param && forbids(h.not, w.not) && follows(h.with, w.with));
        if let Some(w) = b.limits.iter().find(|w| !said(w)) {
            let message = match (b.params.get(w.param as usize).map(|p| &p.name), w.not.does) {
                (None, _) => format!("`{to}` gives a function that keeps what it is given"),
                (Some(p), Does::Keep | Does::Give) => format!("`{to}` gives `{p}` a function that borrows"),
                (Some(p), Does::Hand) => format!("`{to}` gives `{p}` one function that borrows and one that keeps"),
                (Some(p), _) => format!("`{to}` may keep the function given for `{p}`"),
            };
            return refuse(
                format!("{message} (7.2, rule 9), and callers of `{from}` are not asked for that"),
                &format!("change `{to}` so that it only calls the function, or takes what it keeps as a value"),
            );
        }
        Ok(())
    }

    /// `f`, `g` and the type `S` of their results if the statement is `Eq(T, f(x), g(x))` where `S` is a refinement of `T`.
    fn refined_results(&self, f: &FnDecl) -> Option<(Name, Name, String)> {
        let Term::Eq { ty, lhs, rhs, span } = &*f.ret else { return None };
        let whole = |t: &TermRef| {
            let mut t: &Term = unrefined(t)?;
            while let Some(next) = unrefined(t) {
                t = next;
            }
            Some(Rc::new(t.clone()))
        };
        let ret = Rc::new(Term::Eq { ty: ty.clone(), lhs: whole(lhs)?, rhs: whole(rhs)?, span: *span });
        let (from, to) = FnDecl { ret, ..f.clone() }.replaces()?;
        let result = |name: &str| match self.decl(name) {
            Some(Decl::Fn(d)) => Some(render(&d.ret, &f.params.iter().map(|p| p.name.clone()).collect::<Vec<_>>())),
            _ => None,
        };
        let ty = result(&from)?;
        (result(&to)? == ty).then_some((from, to, ty))
    }
}
