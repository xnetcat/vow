//! Rule 9 of LANGUAGE.md 7.2 where only the types show that it is broken: the result of a call is
//! a function, which might keep an argument, or what is called has no name (a block, the result of
//! another call, a field), so that `vow-linear` does not see how it passes its arguments. A result whose type
//! may still become a function type counts as one (hidden.rs).

use vow_core::{Decl, Diag, Link, Mult, NoFunction, Span, Term};
use vow_linear::codes::E_CAPTURED;

use crate::check::{Checker, Ctx};
use crate::globals::Kind;
use crate::value::{vvar, Val, V};

const KEEPS: &str = "the result of this call is a function, which might keep this argument";
const WRITE_IT_AFTER: &str = "let the call give a value that is no function, and write the function that uses it after the call";
const MAY_KEEP: &str = "the result of this call may be a function, which might keep this argument";

/// Builtins with a result of a type `T` that they do not know, which cannot give a function that holds one of their arguments. They read
/// what was put in before, and a function that borrows is refused where it is put in. What is in no list may do everything.
const READS_WHAT_WAS_PUT_IN: [&str; 3] = ["Array.get", "arc.at", "vec.at"];

/// An argument at run time for a parameter that owns or borrows.
pub(crate) struct Given {
    /// Its number in the call.
    pub index: usize,
    pub mult: Mult,
    /// The type of the parameter for it.
    pub ty: V,
    pub span: Span,
}

impl Checker<'_> {
    /// Whether `t`, an argument or the value of a `let` that was checked, is a function that borrows a variable of `ctx`: a lambda that uses
    /// one when it runs, or a name of such a function.
    pub(crate) fn borrows_around(&self, ctx: &Ctx, t: &Term) -> bool {
        match t {
            Term::Var { idx, .. } => ctx.depth().checked_sub(*idx as usize + 1).is_some_and(|l| ctx.borrowing.contains(&l)),
            Term::Lam { .. } => self.uses_borrowed(ctx, t),
            _ => false,
        }
    }

    /// Checks the call of what gets functions that borrow, at `borrowing`: its result, of the type `result`, is there
    /// for longer than the call, so it must have no place for one of them.
    pub(crate) fn no_result_keeps(&mut self, ctx: &Ctx, borrowing: &[Span], result: &V) {
        let Some(span) = borrowing.first() else { return };
        if !self.assume(ctx, result, NoFunction::Inside, *span) {
            let d = Diag::new(E_CAPTURED, *span, "the result of this call may keep this function, which borrows a variable")
                .note(format!("result: {}", self.show(ctx, result)))
                .note(format!(
                    "hint: {}",
                    self.what_else(ctx, result, NoFunction::Inside).unwrap_or(
                        "a function that borrows is there for the call that it is given to; call it there and return what it gives"
                    )
                ));
            self.ownership(d);
        }
    }

    /// How many arguments the declaration `head` has, if it is one that has them.
    fn parameters_of(&self, head: &Term) -> Option<usize> {
        let Term::Global { name, .. } = head else { return None };
        match &self.ev.g.get(name)?.kind {
            Kind::Fn { arity, .. } | Kind::Proc { arity, .. } => Some(*arity),
            Kind::Ctor { params, fields, .. } => Some(params + fields),
            Kind::Builtin(op) => Some(op.arity()),
            _ => None,
        }
    }

    /// Whether `head` with all its arguments is known to give back no function that holds one of them.
    fn keeps_nothing(&self, head: &Term) -> bool {
        let Term::Global { name, .. } = head else { return false };
        let Some(g) = self.ev.g.get(name) else { return false };
        match (&g.kind, g.decl.as_deref()) {
            (Kind::Fn { .. } | Kind::Proc { .. }, Some(Decl::Extern(e))) => {
                e.link == Link::Builtin && READS_WHAT_WAS_PUT_IN.contains(&&**name)
            }
            (Kind::Fn { .. } | Kind::Proc { .. }, Some(d)) => d.fns().next().is_some(),
            _ => false,
        }
    }

    /// How many arguments the type `ty` of a function shows, up to `most`. `k: (ghost R: Type, a: Str) -> R` shows two, also where its
    /// `R` is the type of a function.
    fn arrows(&self, ctx: &Ctx, ty: &V, most: usize) -> usize {
        let mut ty = ty.clone();
        for i in 0..most {
            let Val::Pi(_, _, _, c) = &*ty.clone() else { return i };
            ty = self.ev.inst(c, vvar(ctx.depth() + i));
        }
        most
    }

    /// Checks the call of `head`, a name of a function that borrows, with `n` arguments. With `proc(n: i64) => fn(m: i64) => ..` for `head`, whose
    /// type is `proc(n: i64) -> (m: i64) -> i64`, the result is the same lambda, which waits for `m`. (`vow-linear` sees it where the type has
    /// more arrows than there are arguments.)
    pub(crate) fn nothing_waits(&mut self, ctx: &Ctx, head: &Term, n: usize, result: &V, span: Span) {
        let Term::Var { idx, .. } = head else { return };
        let l = ctx.depth() - 1 - *idx as usize;
        if ctx.borrowing.contains(&l) && self.arrows(ctx, &ctx.tys[l], n + 1) <= n && self.is_function(ctx, result) {
            let msg = format!("the result of `{}`, which borrows a variable, is a function that borrows it, too", ctx.names[l]);
            self.ownership(Diag::new(E_CAPTURED, span, msg).note(format!("hint: {WRITE_IT_AFTER}")));
        }
    }

    /// Checks the call of `head` with `n` arguments, among them `given`, whose result has the type `result`.
    pub(crate) fn no_function_keeps(&mut self, ctx: &Ctx, head: &Term, n: usize, given: &[Given], result: &V) {
        let given: Vec<&Given> = given.iter().filter(|g| self.is_linear(ctx, &g.ty)).collect();
        let Some(first) = given.first() else { return };
        // How many arguments go to a function that has a name.
        let named = match head {
            Term::Var { idx, .. } if !ctx.functions.contains(&(ctx.depth() - 1 - *idx as usize)) => {
                self.arrows(ctx, &ctx.tys[ctx.depth() - 1 - *idx as usize], n + 1)
            }
            // An axiom says it only with its type.
            Term::Global { name, .. } => {
                self.parameters_of(head).or_else(|| Some(self.arrows(ctx, &self.ev.g.get(name)?.ty, n + 1))).unwrap_or(usize::MAX)
            }
            _ => 0,
        };
        // The partial application of a name, which `vow-linear` refuses.
        if n < named && matches!(**result, Val::Pi(..)) {
            return;
        }
        // A declaration that has all its arguments keeps none of them in what it gives: its own body was checked. Of what has no such
        // body this is known only where somebody has looked at it.
        let function = match self.parameters_of(head) == Some(n) && self.keeps_nothing(head) {
            true => self.is_function(ctx, result),
            false => !self.assume(ctx, result, NoFunction::Itself, first.span),
        };
        let arrow = matches!(**result, Val::Pi(..));
        let why = match function {
            true if arrow && n < named || named == 0 => "a function value can be called any number of times; give it all its arguments",
            true => self.what_else(ctx, result, NoFunction::Itself).unwrap_or(WRITE_IT_AFTER),
            false => "",
        };
        for g in given {
            let (msg, hint) = match (g.mult, function) {
                (_, true) => (if arrow { KEEPS } else { MAY_KEEP }, why),
                (Mult::Ref, _) if g.index >= named => {
                    ("a function without a name borrows this argument", "call a function by its name, or a parameter that stands for it")
                }
                _ => continue,
            };
            self.ownership(Diag::new(E_CAPTURED, g.span, msg).note(format!("hint: {hint}")));
        }
    }
}
