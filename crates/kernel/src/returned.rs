//! Rule 9 of LANGUAGE.md 7.2 where only the types show that it is broken: the result of a call is
//! a function, which might keep an argument, or what is called has no name (a block, the result of
//! another call, a field), so that `vow-linear` does not see how it passes its arguments. A result whose type
//! may still become a function type counts as one (hidden.rs).

use vow_core::{Diag, Mult, Span, Term};
use vow_linear::codes::E_CAPTURED;

use crate::check::{Checker, Ctx};
use crate::globals::Kind;
use crate::term_util::walk;
use crate::value::{Val, V};

const KEEPS: &str = "the result of this call is a function, which might keep this argument";
const MAY_KEEP: &str = "the result of this call may be a function, which might keep this argument";

/// An argument at run time for a parameter that owns or borrows.
pub(crate) struct Given {
    /// Its number in the call.
    pub index: usize,
    pub mult: Mult,
    /// The type of the parameter for it.
    pub ty: V,
    pub span: Span,
}

/// Whether `t`, an argument or the value of a `let`, is a function that borrows a variable of `ctx`: a lambda that
/// mentions one, or a name of such a function.
pub(crate) fn borrows_around(ctx: &Ctx, t: &Term) -> bool {
    let depth = ctx.depth();
    let level = |idx: u32, k: u32| idx.checked_sub(k).and_then(|i| depth.checked_sub(i as usize + 1));
    match t {
        Term::Var { idx, .. } => level(*idx, 0).is_some_and(|l| ctx.borrowing.contains(&l)),
        Term::Lam { .. } => {
            let mut found = false;
            walk(t, 0, &mut |n, k| {
                if let Term::Var { idx, .. } = n {
                    let borrowed = |l: usize| matches!(ctx.mults[l], Mult::Linear | Mult::Ref) || ctx.borrowing.contains(&l);
                    found |= level(*idx, k).is_some_and(borrowed);
                }
            });
            found
        }
        _ => false,
    }
}

impl Checker<'_> {
    /// Checks the call of what gets functions that borrow, at `borrowing`: its result, of the type `result`, is there
    /// for longer than the call, so it must have no place for one of them.
    pub(crate) fn no_result_keeps(&mut self, ctx: &Ctx, (head, n): (&Term, usize), borrowing: &[Span], result: &V) {
        let Some(span) = borrowing.first() else { return };
        if self.has_function(ctx, result, self.parameters_of(head) == Some(n)) {
            let d = Diag::new(E_CAPTURED, *span, "the result of this call may keep this function, which borrows a variable")
                .note(format!("result: {}", self.show(ctx, result)))
                .note("hint: a function that borrows is there for the call that it is given to; call it there and return what it gives");
            match &self.aside {
                Some(aside) => aside.borrow_mut().push(d),
                None => self.diags.push(d),
            }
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

    /// Checks the call of `head` with `n` arguments, among them `given`, whose result has the type `result`.
    pub(crate) fn no_function_keeps(&mut self, ctx: &Ctx, head: &Term, n: usize, given: &[Given], result: &V) {
        // How many arguments go to a function that has a name.
        let named = match head {
            Term::Var { idx, .. } if !ctx.functions.contains(&(ctx.depth() - 1 - *idx as usize)) => usize::MAX,
            Term::Global { .. } => self.parameters_of(head).unwrap_or(usize::MAX),
            _ => 0,
        };
        let function = self.may_be_function(ctx, result, self.parameters_of(head) == Some(n));
        // The partial application of a name, which `vow-linear` refuses.
        if n < named && matches!(**result, Val::Pi(..)) {
            return;
        }
        for g in given {
            let (msg, hint) = match (g.mult, function) {
                (_, true) => (
                    if matches!(**result, Val::Pi(..)) { KEEPS } else { MAY_KEEP },
                    "a function value can be called any number of times; give it all its arguments",
                ),
                (Mult::Ref, _) if g.index >= named => {
                    ("a function without a name borrows this argument", "call a function by its name, or a parameter that stands for it")
                }
                _ => continue,
            };
            if self.is_linear(ctx, &g.ty) {
                let d = Diag::new(E_CAPTURED, g.span, msg).note(format!("hint: {hint}"));
                match &self.aside {
                    Some(aside) => aside.borrow_mut().push(d),
                    None => self.diags.push(d),
                }
            }
        }
    }
}
