//! Rule 9 of LANGUAGE.md 7.2 where only the types show that it is broken: the result of a call is
//! a function, which might keep an argument, or what is called has no name (a block, the result of
//! another call, a field), so that `vow-linear` does not see how it passes its arguments. A result whose type
//! may still become a function type counts as one (hidden.rs).

use vow_core::{Decl, Diag, Mult, Name, Span, Term};
use vow_linear::codes::E_CAPTURED;

use crate::check::{Checker, Ctx};
use crate::globals::Kind;
use crate::term_util::walk;
use crate::value::{vvar, Head, Val, V};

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

/// A data type that [`Checker::has_function`] looks into: its arguments are values under `under` variables.
struct Opened {
    data: Name,
    args: Vec<V>,
    under: usize,
}

impl Checker<'_> {
    /// Checks the call of what gets functions that borrow, at `borrowing`: its result, of the type `result`, is there
    /// for longer than the call, so it must have no place for one of them.
    pub(crate) fn no_result_keeps(&mut self, ctx: &Ctx, borrowing: &[Span], result: &V) {
        let Some(span) = borrowing.first() else { return };
        if self.has_function(result, ctx.depth(), &mut Vec::new()) {
            let d = Diag::new(E_CAPTURED, *span, "the result of this call may keep this function, which borrows a variable")
                .note(format!("result: {}", self.show(ctx, result)))
                .note("hint: a function that borrows is there for the call that it is given to; call it there and return what it gives");
            match &self.aside {
                Some(aside) => aside.borrow_mut().push(d),
                None => self.diags.push(d),
            }
        }
    }

    /// Whether a value of the type `v` may have a function in it that is not ghost. (What `fun.Proc` keeps is known
    /// when its instance is made: `kept.rs` in `vow-lower`.) `seen` are the data types that are looked into, with their arguments.
    fn has_function(&self, v: &V, d: usize, seen: &mut Vec<Opened>) -> bool {
        if self.may_be_function(v, d) {
            return true;
        }
        let Val::Neu(Head::Global(name), args) = &**v else { return false };
        if args.iter().any(|a| self.has_function(a, d, seen)) {
            return true;
        }
        let Some(Decl::Data(data)) = self.ev.g.get(name).and_then(|g| g.decl.as_deref()) else { return false };
        if *data.name != **name {
            return false;
        }
        // `A(0)` may have in it what `A(1)` has not. A type that comes again with other arguments is looked into once more, with
        // arguments that nothing is known of. That tells what any others can do to it, so there is no third time, however many
        // there are. (What they are themselves was looked at above.)
        let mut before = seen.iter().filter(|o| o.data == *name);
        let args = match (before.next(), before.next()) {
            (None, _) => args.clone(),
            // A variable is the same at any depth below it.
            (Some(o), None) if !args.iter().zip(&o.args).all(|(a, b)| self.ev.conv(d.max(o.under), a, b)) => {
                (d..d + args.len()).map(vvar).collect()
            }
            _ => return false,
        };
        seen.push(Opened { data: name.clone(), args: args.clone(), under: d + args.len() });
        let d = d + args.len();
        data.ctors.iter().any(|c| {
            let mut env = args.clone();
            c.fields.iter().enumerate().any(|(i, f)| {
                let found = f.mult != Mult::Ghost && self.has_function(&self.ev.eval(&env, &f.ty), d + c.fields.len(), seen);
                env.push(vvar(d + i));
                found
            })
        })
    }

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
