//! What the checker knows at a place in a declaration, for editors and agents (`vow lsp`,
//! `vow query`).
//!
//! [`Env::look`] checks the declaration once more, in a copy of the environment that is dropped
//! afterwards, and notes the smallest term around the place: its goal, its type and the
//! variables in scope. Nothing here takes part in accepting a declaration. While a place is
//! watched, a value that does not check counts as a hole, so that what comes after it is
//! looked at too; that makes no declaration acceptable, because the outcome of the check is
//! thrown away. Every other check has no watch, and then `infer` and `check` are the rules of
//! `check.rs` and nothing else.

use std::cell::{Cell, RefCell};
use std::collections::HashSet;
use std::rc::Rc;

use vow_core::builtins::{BOOL_FALSE, BOOL_TRUE};
use vow_core::rewrite::{Found, Slot};
use vow_core::{Decl, Diag, Mult, Span, Term, TermRef};

use crate::check::{Checker, Ctx, Mode, Pos, R, SHOW_LIMIT, TOO_LARGE};
use crate::codes::E_AUTO_GOAL;
use crate::globals::data_decl;
use crate::passing::Passed;
use crate::pretty::{mult_prefix, render_in, unique_names, written};
use crate::proofs::Proof;
use crate::stack;
use crate::term_util::{mk, spine, walk};
use crate::value::{Budget, Head, Val, V};
use crate::Env;

/// The steps that the question may take whether anything runs at a place ([`Env::refusals`]).
const ASK_LIMIT: u64 = 200_000;

/// A type as it is shown, and the data type it is, if it is one.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Shown {
    pub text: String,
    pub data: Option<String>,
}

/// A variable in scope. Names that occur twice are told apart as in diagnostics.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Variable {
    pub name: String,
    /// The name as the program writes it: `_` without one, and with a `%` before it when only the
    /// compiler gave it.
    pub written: String,
    pub mult: Mult,
    pub ty: Shown,
    /// Whether it proves an equation.
    pub proof: bool,
    /// Whether it says something to who writes the program there. A name that only the compiler
    /// gave cannot be used, and a value without one neither, so they are not listed, and nothing that
    /// is proved of them, unless the goal or the type of a variable is about them.
    pub listed: bool,
}

impl Variable {
    /// Whether the program gave it its name.
    fn is_named(&self) -> bool {
        !matches!(&*self.written, "" | "_") && !self.written.starts_with('%')
    }

    /// Whether it is a proof that has no name.
    pub fn is_fact(&self) -> bool {
        self.proof && matches!(&*self.written, "" | "_")
    }
}

impl std::fmt::Display for Variable {
    /// As the diagnostic of a hole lists it.
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        if self.is_fact() {
            return write!(f, "fact: {}", self.ty.text);
        }
        write!(f, "{}{}: {}", mult_prefix(self.mult), self.name, self.ty.text)
    }
}

/// What the checker knows at a place.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Look {
    /// Where the smallest term around the place is.
    pub span: Span,
    /// What it has to be, when its surroundings say so.
    pub goal: Option<Shown>,
    /// What it is. A path `x.f.g` is three terms at one place, `x`, `x.f` and `x.f.g`: the
    /// types of all of them in this order, as far as they have one.
    pub types: Vec<Shown>,
    /// The variables in scope, outermost first.
    pub scope: Vec<Variable>,
    /// What a `?` at this place does with a failure, as in [`Passed::arms`].
    pub passed: Vec<String>,
}

/// What was found for the things that a declaration leaves out ([`Env::found`]).
pub(crate) type Finds = Rc<RefCell<Vec<Found>>>;

/// What a check whose outcome is thrown away takes notes of.
pub(crate) struct Watch {
    pub notes: Notes,
    /// What each `?` of the declaration stands for.
    pub passed: RefCell<Vec<Passed>>,
}

/// The notes that are only taken if someone asked for them.
pub(crate) enum Notes {
    /// The place looked at and what was seen there so far.
    Place { at: Span, seen: Box<RefCell<Option<Seen>>> },
    /// It is only asked what does not check ([`Env::refusals`]): the steps that the questions took.
    Refusals(Cell<u64>),
    /// What was proved so far (`proofs.rs`).
    Proofs(RefCell<Vec<Proof>>),
}

pub(crate) struct Seen {
    span: Span,
    ctx: Ctx,
    goal: Option<V>,
    types: Vec<V>,
    /// Whether the term is still being checked. An arm can be checked several times, and the
    /// first time counts.
    open: bool,
}

/// How many terms the path `t` consists of.
fn path_length(mut t: &Term) -> usize {
    let mut n = 1;
    while let Term::Field { scrut, .. } = t {
        (t, n) = (scrut, n + 1);
    }
    n
}

impl Watch {
    pub fn new(notes: Notes) -> Watch {
        Watch { notes, passed: RefCell::default() }
    }

    /// Notes that `t` is about to be checked. Whether it is now the smallest term seen.
    fn enter(&self, ctx: &Ctx, t: &Term, goal: Option<&V>) -> bool {
        let Notes::Place { at, seen } = &self.notes else { return false };
        let span = t.span();
        if span.file != at.file || span.start > at.start || span.end < at.end {
            return false;
        }
        let mut seen = seen.borrow_mut();
        if seen.as_ref().is_some_and(|s| s.span.end - s.span.start <= span.end - span.start) {
            return false;
        }
        *seen = Some(Seen { span, ctx: ctx.clone(), goal: goal.cloned(), types: Vec::new(), open: true });
        true
    }

    /// Notes the type of `t`.
    fn typed(&self, t: &Term, ty: &V) {
        let Notes::Place { seen, .. } = &self.notes else { return };
        if let Some(s) = seen.borrow_mut().as_mut().filter(|s| s.open && s.span == t.span()) {
            // Taking a field is checked as a match, whose terms have the same span.
            if s.types.len() + 1 == path_length(t) {
                s.types.push(ty.clone());
            }
        }
    }

    fn leave(&self) {
        let Notes::Place { seen, .. } = &self.notes else { return };
        if let Some(s) = seen.borrow_mut().as_mut() {
            s.open = false;
        }
    }
}

impl Checker<'_> {
    pub fn infer(&mut self, ctx: &mut Ctx, t: &Term, mode: Mode, pos: Pos) -> R<(TermRef, V)> {
        if self.watched() {
            return self.infer_watched(ctx, t, mode, pos);
        }
        self.infer_term(ctx, t, mode, pos)
    }

    pub fn check(&mut self, ctx: &mut Ctx, t: &Term, goal: &V, mode: Mode, pos: Pos) -> R<TermRef> {
        if self.watched() {
            return self.check_watched(ctx, t, goal, mode, pos);
        }
        self.check_term(ctx, t, goal, mode, pos)
    }

    /// Whether a place is watched, in a term of the source: laws are not that.
    pub(crate) fn watched(&self) -> bool {
        matches!(self.ev.budget.watch.as_deref(), Some(Watch { notes: Notes::Place { .. } | Notes::Refusals(_), .. })) && self.in_laws == 0
    }

    /// Whether anything ever runs here, when that is what `goal` asks ([`Env::refusals`]): `Eq(Bool, true, false)` holds only where nothing does.
    /// Each question has a few steps of its own. After a row of `let x = if ..`, each of which doubles the cases, an answer can take all the
    /// steps of the declaration, and then nothing would be known about its other places.
    pub(crate) fn never_runs(&mut self, ctx: &Ctx, goal: &V, span: Span) -> Option<R<TermRef>> {
        let is = |v: &V, name: &str| matches!(&**v, Val::Neu(Head::Global(n), args) if args.is_empty() && **n == *name);
        let Some(Watch { notes: Notes::Refusals(steps), .. }) = self.ev.budget.watch.as_deref() else { return None };
        if !matches!(&**goal, Val::Eq(_, x, y) if is(x, BOOL_TRUE) && is(y, BOOL_FALSE)) {
            return None;
        }
        let budget = Budget::new(ASK_LIMIT);
        let mut own = Checker::with_budget(self.ev.g, false, budget.clone());
        // Nobody reads why it does not hold.
        own.quiet = true;
        let proof = own.auto(ctx, goal, None, span);
        steps.set(steps.get() + budget.used());
        Some(match proof {
            Ok(e) if own.diags.is_empty() && !budget.spent() => Ok(e),
            _ => self.err(E_AUTO_GOAL, span, "something may run here"),
        })
    }

    /// Whether nobody takes notes of what is checked.
    pub(crate) fn unwatched(&self) -> bool {
        self.ev.budget.watch.is_none() && self.ev.budget.finds.is_none()
    }

    fn infer_watched(&mut self, ctx: &mut Ctx, t: &Term, mode: Mode, pos: Pos) -> R<(TermRef, V)> {
        let Some(watch) = self.ev.budget.watch.clone() else { return Err(()) };
        let new = watch.enter(ctx, t, None);
        let r = self.infer_term(ctx, t, mode, pos);
        match &r {
            Ok((_, ty)) => watch.typed(t, ty),
            // Nothing is known of a hole that is called, but its arguments are looked at.
            Err(()) if matches!(t, Term::App { .. }) => {
                if let (Term::Hole { .. }, args) = spine(t) {
                    for (arg, _) in args {
                        let _ = self.infer(ctx, arg, mode, Pos::Other);
                    }
                }
            }
            Err(()) => {}
        }
        if new {
            watch.leave();
        }
        r
    }

    fn check_watched(&mut self, ctx: &mut Ctx, t: &Term, goal: &V, mode: Mode, pos: Pos) -> R<TermRef> {
        let Some(watch) = self.ev.budget.watch.clone() else { return Err(()) };
        let new = watch.enter(ctx, t, Some(goal));
        let r = self.check_term(ctx, t, goal, mode, pos);
        if new {
            watch.leave();
        }
        r
    }

    /// `r`, or a hole for a value that did not check while a place is watched.
    pub(crate) fn or_hole(&self, r: R<TermRef>, span: Span) -> R<TermRef> {
        if r.is_err() && self.watched() {
            return Ok(mk(Term::Hole { span }));
        }
        r
    }

    /// The type of a variable whose value did not check, `ty` if that is written and a type:
    /// what `or_hole` is for a `let`.
    pub(crate) fn type_or_hole(&mut self, ctx: &mut Ctx, ty: Option<&TermRef>, span: Span) -> R<(TermRef, V, Mult)> {
        if !self.watched() {
            return Err(());
        }
        if let Some(Ok((te, sort))) = ty.map(|t| self.check_type(ctx, t)) {
            let mult = self.binder_mult(Mult::Many, sort, false, span)?;
            let tv = self.eval(ctx, &te);
            return Ok((te, tv, mult));
        }
        Ok((mk(Term::Hole { span }), Rc::new(Val::Neu(Head::Hole, Vec::new())), Mult::Many))
    }

    /// The variables in scope where the goal is `goal`: their names made distinct, and their types.
    pub(crate) fn scope(&self, ctx: &Ctx, goal: Option<&V>) -> Vec<Variable> {
        let ctx = &ctx.with_ran();
        // Entry `l` is printed in the scope of the entries before it. The names are made
        // distinct once and the scope grows as the loop goes, so a wide context costs
        // time linear in its size.
        let names = unique_names(&ctx.names);
        let mut scope: Vec<String> = Vec::with_capacity(names.len());
        let mut out: Vec<Variable> = Vec::with_capacity(names.len());
        // The variables that each type mentions, by level.
        let mut about: Vec<Vec<usize>> = Vec::with_capacity(names.len());
        for (l, name) in names.into_iter().enumerate() {
            let ty = self.ev.quote_max(l, &ctx.tys[l], SHOW_LIMIT);
            about.push(ty.as_ref().map(|t| variables(t, l)).unwrap_or_default());
            let ty = ty.map_or_else(|| TOO_LARGE.to_string(), |t| render_in(&t, &mut scope));
            scope.push(name.clone());
            out.push(Variable {
                name,
                written: ctx.names[l].to_string(),
                mult: ctx.mults[l],
                ty: Shown { text: ty, data: self.data_name(&ctx.tys[l]) },
                proof: matches!(&*ctx.tys[l], Val::Eq(..)),
                listed: false,
            });
        }
        // What is about others comes after them.
        let goal = goal.and_then(|g| self.ev.quote_max(out.len(), g, SHOW_LIMIT));
        let mut wanted: HashSet<usize> = goal.map(|g| variables(&g, out.len())).unwrap_or_default().into_iter().collect();
        for l in (0..out.len()).rev() {
            out[l].listed = out[l].is_named() || wanted.contains(&l);
            if out[l].listed {
                wanted.extend(&about[l]);
            }
        }
        for l in 0..out.len() {
            out[l].listed |= out[l].is_fact() && about[l].iter().all(|v| out[*v].listed);
        }
        out
    }

    /// Notes what stands for `slot` at `at`, if somebody asks. An arm can be checked several times;
    /// the first time counts.
    pub(crate) fn find(&self, at: Span, slot: Slot, text: impl FnOnce(&Self) -> (String, bool)) {
        if let Some(finds) = &self.ev.budget.finds {
            let (text, hidden) = text(self);
            finds.borrow_mut().push(Found { at, slot, text, hidden });
        }
    }

    /// `v` for [`Checker::find`].
    pub(crate) fn write(&self, ctx: &Ctx, v: &V) -> (String, bool) {
        self.readable(ctx, v).map_or_else(|| (TOO_LARGE.to_string(), true), |t| written(&t, &ctx.names))
    }

    fn data_name(&self, ty: &V) -> Option<String> {
        let Val::Neu(Head::Global(n), _) = &**ty else { return None };
        self.ev.g.get(n).and_then(data_decl).filter(|d| d.name == *n).map(|_| n.to_string())
    }

    fn shown(&self, ctx: &Ctx, ty: &V) -> Shown {
        Shown { text: self.show(ctx, ty), data: self.data_name(ty) }
    }
}

/// The levels of the variables in `t`, which is in scope of `size` of them.
fn variables(t: &Term, size: usize) -> Vec<usize> {
    let mut out = Vec::new();
    walk(t, 0, &mut |t, depth| {
        if let Term::Var { idx, .. } = t {
            out.extend(idx.checked_sub(depth).and_then(|i| size.checked_sub(1 + i as usize)));
        }
    });
    out
}

impl Env {
    /// What every environment has before the first declaration (`i64`, `i64.add`, `Bool`,
    /// `io.print_i64`): the names, in their order, with their types.
    pub fn primitives() -> Vec<(String, String)> {
        stack::on_big_stack(|| {
            let new = Env::new();
            let ck = Checker::new(&new.globals, false);
            let mut all: Vec<_> = new.globals.iter().map(|(name, g)| (name.to_string(), ck.show(&Ctx::default(), &g.ty))).collect();
            all.sort();
            all
        })
    }

    /// What `decl`, which this environment accepts and does not have yet, leaves out and the
    /// kernel finds (LANGUAGE.md 3.7), as the diagnostics write it. The environment stays as it
    /// is.
    pub fn found(&self, decl: &Decl) -> Vec<Found> {
        stack::on_big_stack(|| {
            let finds = Finds::default();
            let mut env = self.clone();
            env.finds = Some(finds.clone());
            let _ = env.check_decl(decl);
            finds.take()
        })
    }

    /// Everything that is wrong with `decl`, a declaration that this environment does not have yet, also behind the first thing: a value that
    /// does not check counts as a hole. An `auto` with the goal `Eq(Bool, true, false)` asks if anything ever runs there, and gets a few
    /// steps of its own. The environment stays as it is. Also how many steps all that took.
    pub fn refusals(&self, decl: &Decl) -> (Vec<Diag>, u64) {
        stack::on_big_stack(|| {
            let watch = Rc::new(Watch::new(Notes::Refusals(Cell::default())));
            let mut env = self.clone();
            env.watch = Some(watch.clone());
            let wrong = env.check_decl(decl).err().unwrap_or_default();
            let asked = if let Notes::Refusals(steps) = &watch.notes { steps.get() } else { 0 };
            (wrong, env.steps() + asked)
        })
    }

    /// What the checker knows at `at` in `decl`, a declaration that this environment does not
    /// have yet: about the smallest term whose span contains `at`. `None` when no term does, or
    /// the checker did not get there. The environment stays as it is, and whether the
    /// declaration is accepted is not told.
    pub fn look(&self, decl: &Decl, at: Span) -> Option<Look> {
        stack::on_big_stack(|| {
            let watch = Rc::new(Watch::new(Notes::Place { at, seen: Box::default() }));
            let mut env = self.clone();
            env.watch = Some(watch.clone());
            let _ = env.check_decl(decl);
            let Notes::Place { seen, .. } = &watch.notes else { return None };
            let seen = seen.borrow_mut().take()?;
            let ck = Checker::new(&env.globals, false);
            let passed = watch.passed.take().into_iter().find(|p| p.span == at).map_or_else(Vec::new, |p| p.arms);
            Some(Look {
                span: seen.span,
                goal: seen.goal.as_ref().map(|g| ck.shown(&seen.ctx, g)),
                // What frees something has its place at the `?` too, and says nothing about it.
                types: if passed.is_empty() { seen.types.iter().map(|t| ck.shown(&seen.ctx, t)).collect() } else { Vec::new() },
                scope: ck.scope(&seen.ctx, seen.goal.as_ref()),
                passed,
            })
        })
    }

    /// What each `?` in `decl`, a declaration that this environment does not have yet, stands for, in the
    /// order in which they are checked. As with [`Env::look`], whether it is accepted is not told.
    pub fn passed(&self, decl: &Decl) -> Vec<Passed> {
        stack::on_big_stack(|| {
            let watch = Rc::new(Watch::new(Notes::Place { at: Span::NONE, seen: Box::default() }));
            let mut env = self.clone();
            env.watch = Some(watch.clone());
            let _ = env.check_decl(decl);
            watch.passed.take()
        })
    }
}
