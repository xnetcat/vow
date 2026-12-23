//! The marks on a `let` that say when it runs (docs/v2/threads.md), from that text. They are
//! looked at in runtime mode only: in ghost code a mark says nothing.
//!
//! Checked: that a branch and what `spawn` starts are complete calls of a function, that no
//! branch uses the result of an earlier one, and that a spawned call is one of a proc that
//! returns `Unit` and borrows nothing. Not checked: that no branch consumes what another
//! borrows, which is a rule of ownership, and that the function is declared with a body,
//! which lowering asks for.

use vow_core::builtins::UNIT;
use vow_core::{Diag, Mult, Run, Term, TermRef};

use crate::check::Checker;
use crate::codes::*;
use crate::env::Kind;
use crate::machine::{Ctx, R};
use crate::procs::effect_of;

impl Checker<'_> {
    /// Checks the mark of the runtime `let` `t`.
    pub(crate) fn run_mark(&mut self, ctx: &mut Ctx, t: &Term) -> R<()> {
        let Term::Let { mult, ty, val, body, span, run, .. } = t else { return Ok(()) };
        if *run == Run::Here {
            return Ok(());
        }
        let bad = |what: &str| Err(Diag::new(E_RUN_MARK, *span, what));
        if *mult == Mult::Ghost {
            return bad("a ghost `let` marked as running at another time");
        }
        let Some((is_proc, params)) = self.complete_call(ctx, val, 0)? else {
            return bad("what runs at another time is not a complete call of a function");
        };
        if *run == Run::Spawn {
            let unit = matches!(ty.as_deref(), Some(Term::Global { name, .. }) if &**name == UNIT);
            if !is_proc || !unit || params.contains(&Mult::Ref) {
                return bad("what `spawn` starts is not a proc that owns its arguments and returns `Unit`");
            }
            return Ok(());
        }
        // The branches after this one. The last is checked here: it has no mark.
        let mut t = body;
        let mut result = 0;
        loop {
            let Term::Let { mult, val, body, run, .. } = &**t else { return bad("the last branch of a `par let` is missing") };
            if *mult == Mult::Ghost || *run == Run::Spawn {
                return bad("a branch of a `par let` that does not run in it");
            }
            if self.uses(val, result) {
                return bad("a branch of a `par let` uses the result of an earlier one");
            }
            if *run == Run::Here {
                return match self.complete_call(ctx, val, result + 1)? {
                    Some(_) => Ok(()),
                    None => bad("the last branch of a `par let` is not a complete call of a function"),
                };
            }
            t = body;
            result += 1;
        }
    }

    /// Whether `t`, in scope of `ctx` and `more` results, is a call of a function with all its
    /// arguments; if so, whether that is a proc, and how the parameters are passed.
    fn complete_call(&mut self, ctx: &mut Ctx, t: &TermRef, more: u32) -> R<Option<(bool, Vec<Mult>)>> {
        let (head, args) = head_and_args(t);
        let (proc, mut ty) = match head {
            Term::Global { name, .. } => {
                let Some(g) = self.m.g.get(&**name) else { return Ok(None) };
                match g.kind {
                    Kind::Proc { .. } => (true, g.ty.clone()),
                    Kind::Fn { .. } => (false, g.ty.clone()),
                    _ => return Ok(None),
                }
            }
            Term::Var { idx, .. } => {
                let Some(e) = idx.checked_sub(more).and_then(|i| ctx.get(i)) else { return Ok(None) };
                (false, self.m.shift(&e.ty.clone(), idx + 1)?)
            }
            _ => return Ok(None),
        };
        let mut params = Vec::new();
        let mut effect = proc;
        // Only how many arrows there are and what is written on them matters: no argument is
        // substituted.
        while let Term::Pi { mult, cod, .. } = &*ty.clone() {
            params.push(*mult);
            ty = cod.clone();
        }
        effect |= effect_of(&ty).is_some();
        let full = params.len() == args.len() && (!params.is_empty() || matches!(head, Term::Global { .. }));
        Ok(full.then_some((effect, params)))
    }

    /// Whether the variable `k` occurs in `t` where it is needed at run time. An argument of
    /// a function that is a variable counts, whatever it is for.
    fn uses(&self, t: &Term, k: u32) -> bool {
        match t {
            Term::Var { idx, .. } => *idx == k,
            Term::App { .. } => {
                let (head, args) = head_and_args(t);
                let mut mults = Vec::new();
                if let Term::Global { name, .. } = head {
                    let mut ty = self.m.g.get(&**name).map(|g| g.ty.clone());
                    while let Some(Term::Pi { mult, cod, .. }) = ty.as_deref() {
                        mults.push(*mult);
                        ty = Some(cod.clone());
                    }
                }
                self.uses(head, k) || args.iter().enumerate().any(|(i, a)| mults.get(i) != Some(&Mult::Ghost) && self.uses(a, k))
            }
            Term::Lam { body, .. } => self.uses(body, k + 1),
            Term::Let { mult, val, body, .. } => (*mult != Mult::Ghost && self.uses(val, k)) || self.uses(body, k + 1),
            Term::Match { scrut, eq_name, arms, .. } => {
                self.uses(scrut, k)
                    || arms.iter().any(|a| self.uses(&a.body, k + a.binders.len() as u32 + u32::from(eq_name.is_some())))
            }
            Term::EqElim { base, .. } => self.uses(base, k),
            Term::Loop { vars, body, .. } => {
                vars.iter().any(|v| v.mult != Mult::Ghost && self.uses(&v.init, k)) || self.uses(body, k + vars.len() as u32)
            }
            Term::Continue { args, .. } => args.iter().any(|a| self.uses(a, k)),
            Term::Break { value, .. } => self.uses(value, k),
            Term::Field { scrut, .. } => self.uses(scrut, k),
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
            | Term::Float { .. } => false,
        }
    }
}

fn head_and_args(mut t: &Term) -> (&Term, Vec<&Term>) {
    let mut args = Vec::new();
    while let Term::App { fun, arg, .. } = t {
        args.push(&**arg);
        t = fun;
    }
    args.reverse();
    (t, args)
}
