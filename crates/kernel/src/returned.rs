//! Rule 9 of LANGUAGE.md 7.2 where only the types show that it is broken: the result of a call is
//! a function, which might keep an argument, or what is called has no name (a block, the result of
//! another call, a field), so that `vow-linear` does not see how it passes its arguments. A result whose type
//! may still become a function type counts as one (hidden.rs).

use vow_core::{Diag, Mult, Span, Term};
use vow_linear::codes::E_CAPTURED;

use crate::check::{Checker, Ctx};
use crate::globals::Kind;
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

impl Checker<'_> {
    /// Checks the call of `head` with `n` arguments, among them `given`, whose result has the type `result`.
    pub(crate) fn no_function_keeps(&mut self, ctx: &Ctx, head: &Term, n: usize, given: &[Given], result: &V) {
        // How many arguments go to a function that has a name.
        let named = match head {
            Term::Var { idx, .. } if !ctx.functions.contains(&(ctx.depth() - 1 - *idx as usize)) => usize::MAX,
            Term::Global { name, .. } => match self.ev.g.get(name).map(|g| &g.kind) {
                Some(Kind::Fn { arity, .. } | Kind::Proc { arity, .. }) => *arity,
                Some(Kind::Ctor { params, fields, .. }) => params + fields,
                Some(Kind::Builtin(op)) => op.arity(),
                _ => usize::MAX,
            },
            _ => 0,
        };
        let function = self.may_be_function(result, ctx.depth());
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
