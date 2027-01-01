//! Functions that borrow (docs/LANGUAGE.md 7.2, rule 9) and are kept.
//!
//! A lambda may borrow a variable around it for the call that it is an argument of. The
//! ownership checker sees that call, but not what the function that is called does with its
//! parameter: it may put it into a `fun.Proc` or hand it to a thread, and both last longer than
//! the call. The kernel refuses that from what it knows of each declaration (`kept.rs` there), and so does
//! the second checker. This looks once more, without either: here every function value is known where it is used ([`crate::funcs`]), however it
//! got there, so these two are refused here: the only ways in which a function outlives the call
//! that it was given to. It cannot be stored or returned in another way (E3003), and the
//! branches of a `par let` end before the call does.

use vow_core::{Diag, Mult, Name, Span, Term, TermRef};

use crate::codes::*;
use crate::funcs::FuncVal;
use crate::term::spine;
use crate::{err, Cx, Entry, LResult, Lowerer, Slot};

/// The error for the function made at `span`.
fn kept(cx: &Cx, x: &Name, span: Span, keeper: &str) -> Diag {
    err(E_HOLDER_KEPT, span, format!("this function borrows `{x}`, and {keeper} in `{}` keeps it after the call that it is given to", cx.name))
        .note("nothing says how long it needs what it borrows")
        .note("hint: a function that is kept takes what it needs along as its environment; for what others use too, give it a handle of its own, such as one of a `shared.Cell`")
        .note("hint: what a `provide` gives can only borrow: call from the branches of a `par let`, which end before it does, or start the thread from a proc that needs no service")
}

impl Lowerer<'_> {
    /// Refuses `f` where the function being lowered keeps it: `keeper` does.
    pub(crate) fn may_be_kept(&self, cx: &Cx, f: &FuncVal, span: Span, keeper: &str) -> LResult<()> {
        let template = &self.templates[f.template];
        match &template.borrows {
            Some(x) => Err(kept(cx, x, if template.span == Span::NONE { span } else { template.span }, keeper)),
            None => Ok(()),
        }
    }

    /// The same for the functions that take part in `call`, which a thread runs.
    pub(crate) fn may_be_spawned(&self, cx: &Cx, call: &TermRef, span: Span) -> LResult<()> {
        let (head, args) = spine(call);
        for t in std::iter::once(head).chain(args) {
            match &**t {
                Term::Lam { .. } => {
                    if let Some(x) = self.borrowed_in(cx, t, 0, &mut Vec::new()) {
                        return Err(kept(cx, &x, cx.span_or(t.span()), "`spawn`"));
                    }
                }
                Term::Var { idx, .. } => {
                    if let Some(Slot::Func(f)) = cx.entries.len().checked_sub(1 + *idx as usize).map(|l| &cx.entries[l].slot) {
                        self.may_be_kept(cx, f, span, "`spawn`")?;
                    }
                }
                _ => {}
            }
        }
        Ok(())
    }

    /// The first variable of `cx` that the runtime positions of the lambda `t`, which is in scope
    /// of `k` more binders, borrow. `loops` are the variables of the loops around.
    pub(crate) fn borrowed_in(&self, cx: &Cx, t: &Term, k: u32, loops: &mut Vec<Vec<Mult>>) -> Option<Name> {
        let entry = |idx: u32| -> Option<&Entry> { cx.entries.len().checked_sub(1 + idx.checked_sub(k)? as usize).map(|l| &cx.entries[l]) };
        match t {
            Term::Var { idx, .. } => {
                let e = entry(*idx)?;
                match &e.slot {
                    Slot::Erased => None,
                    Slot::Local(_) => (e.lin || e.lent).then(|| e.name.clone()),
                    Slot::Func(f) => self.templates[f.template].borrows.clone(),
                }
            }
            Term::App { .. } => {
                let mut args = Vec::new();
                let mut head = t;
                while let Term::App { fun, arg, .. } = head {
                    args.push(&**arg);
                    head = fun;
                }
                args.reverse();
                let mults = match head {
                    Term::Global { name, .. } => self.param_mults(name),
                    Term::Var { idx, .. } => match entry(*idx).map(|e| &e.slot) {
                        Some(Slot::Func(f)) => Some(f.ty.params.iter().map(|(m, _)| *m).collect()),
                        _ => None,
                    },
                    _ => None,
                };
                // What is not known counts as used.
                let ghost = |i: usize| mults.as_ref().is_some_and(|m| m.get(i) == Some(&Mult::Ghost));
                let used = args.into_iter().enumerate().filter(|(i, _)| !ghost(*i)).map(|(_, a)| a);
                std::iter::once(head).chain(used).find_map(|t| self.borrowed_in(cx, t, k, loops))
            }
            Term::Lam { body, .. } => self.borrowed_in(cx, body, k + 1, &mut Vec::new()),
            Term::Let { mult, val, body, .. } => {
                let val = if *mult == Mult::Ghost { None } else { self.borrowed_in(cx, val, k, loops) };
                val.or_else(|| self.borrowed_in(cx, body, k + 1, loops))
            }
            Term::Match { scrut, eq_name, arms, .. } => self.borrowed_in(cx, scrut, k, loops).or_else(|| {
                let bound = |n: usize| n as u32 + u32::from(eq_name.is_some());
                arms.iter().find_map(|a| self.borrowed_in(cx, &a.body, k + bound(a.binders.len()), loops))
            }),
            Term::EqElim { base, .. } => self.borrowed_in(cx, base, k, loops),
            Term::Loop { vars, body, .. } => {
                let inits = vars.iter().filter(|v| v.mult != Mult::Ghost).find_map(|v| self.borrowed_in(cx, &v.init, k, loops));
                inits.or_else(|| {
                    loops.push(vars.iter().map(|v| v.mult).collect());
                    let found = self.borrowed_in(cx, body, k + vars.len() as u32, loops);
                    loops.pop();
                    found
                })
            }
            Term::Continue { args, .. } => {
                let mults = loops.last().cloned().unwrap_or_default();
                args.iter().enumerate().filter(|(i, _)| mults.get(*i) != Some(&Mult::Ghost)).find_map(|(_, a)| self.borrowed_in(cx, a, k, loops))
            }
            Term::Break { value, .. } => self.borrowed_in(cx, value, k, loops),
            Term::Field { scrut, .. } => self.borrowed_in(cx, scrut, k, loops),
            Term::Global { .. }
            | Term::Type { .. }
            | Term::Pi { .. }
            | Term::Int { .. }
            | Term::Eq { .. }
            | Term::Refl { .. }
            | Term::Hole { .. }
            | Term::Own { .. }
            | Term::Str { .. }
            | Term::Auto { .. }
            // Nothing that was checked has one.
            | Term::LeftOut { .. }
            | Term::ByType { .. }
            | Term::Float { .. } => None,
        }
    }
}
