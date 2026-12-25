//! Views (LANGUAGE.md 7.5): what a term that is borrowed is a part of.
//!
//! The *anchors* of a view are the variables whose values it is a part of: owned variables, and `ref`
//! parameters. They are collected in a [`Lent`] while the term is walked, for the one who borrows it:
//!
//! - a call has them until it returns; the anchors for the parameters named by its `-> ref T` are those of
//!   its result, too;
//! - the variables of a `let` and of a borrowing match have them for as long as they are in scope: no use of
//!   such a variable comes after an anchor was consumed;
//! - what a function `-> ref T` gives has only the parameters named there;
//! - a `ref` variable of a loop has those of its first value, and its value for the next round no others.
//!
//! Neither a view nor what it is put together from is evaluated in a consuming position. An anchor is in scope
//! for longer than the view: this is asked at the end of every scope.

use vow_core::{Mult, Run, Span, Term};

use crate::codes::*;
use crate::{show, spine, Built, Checker, Step, Task, Use};

/// Who borrows.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum By {
    Call,
    Match,
    Let,
    Result,
    /// A `ref` variable of a loop.
    Round,
}

/// Where a view stands.
#[derive(Clone, Copy)]
pub(crate) struct At {
    /// `Checker::seq` when what borrows it started.
    pub(crate) seq0: u64,
    /// The whole place, for messages.
    pub(crate) span: Span,
    /// Whether the result of the call that borrows it is a part of it, too.
    pub(crate) up: bool,
}

/// What is borrowed so far, for one who borrows.
pub(crate) struct Lent {
    pub(crate) by: By,
    pub(crate) seq0: u64,
    /// The levels, where they are borrowed, and [`At::up`].
    pub(crate) anchors: Vec<(usize, Span, bool)>,
}

/// How the end of a block is evaluated: the value of the whole block.
#[derive(Clone, Copy)]
pub(crate) enum How {
    /// Consumed. The flag says whether it is in tail position of the innermost loop body of the current frame.
    Eval(bool),
    View(At),
}

const LEAVES: &str = "hint: a view can go where all that it is a part of is still there; to give away the value, clone it";

impl How {
    pub(crate) fn of(self, t: &Term) -> Task<'_> {
        match self {
            How::Eval(tail) => Task::Eval(t, tail),
            How::View(at) => Task::View(t, At { span: t.span(), ..at }),
        }
    }
}

impl<'a> Checker<'a> {
    pub(crate) fn lend(&mut self, by: By) -> At {
        self.lent.push(Lent { by, seq0: self.seq, anchors: Vec::new() });
        At { seq0: self.seq, span: Span::NONE, up: true }
    }

    /// The end of what borrows until here: nothing it borrows was consumed since it started.
    pub(crate) fn lent_end(&mut self) -> Vec<(usize, Span, bool)> {
        let Some(Lent { seq0, anchors, .. }) = self.lent.pop() else { return Vec::new() };
        let refs: Vec<(usize, Span)> = anchors.iter().map(|(l, s, _)| (*l, *s)).collect();
        self.call_end(&refs, seq0);
        anchors
    }

    /// Adds `levels` to what is borrowed at `at`, each once: a loop may lend the same in many ways.
    pub(crate) fn anchor(&mut self, levels: impl IntoIterator<Item = usize>, at: At) {
        let Some(lent) = self.lent.last_mut() else { return };
        for l in levels {
            match lent.anchors.iter_mut().find(|(a, ..)| *a == l) {
                Some((_, _, up)) => *up |= at.up,
                None => lent.anchors.push((l, at.span, at.up)),
            }
        }
    }

    /// The variables whose values the variable at `level` is, or is a part of.
    pub(crate) fn anchors(&self, level: usize) -> Vec<usize> {
        let b = &self.binders[level];
        match b.mult {
            Mult::Linear => vec![level],
            Mult::Ref => b.owners.clone(),
            Mult::Ghost | Mult::Many => Vec::new(),
        }
    }

    /// Those of them that are owned by this function: what is borrowed from its caller is there for ever.
    pub(crate) fn owners(&self, level: usize) -> Vec<usize> {
        let mut anchors = self.anchors(level);
        anchors.retain(|l| self.binders[*l].mult == Mult::Linear);
        anchors
    }

    /// Walks `t`, which is borrowed.
    pub(crate) fn view(&mut self, t: &'a Term, at: At) {
        match self.place_step(t) {
            Some(Step::Field(inner)) => return self.tasks.push(Task::View(inner, at)),
            Some(Step::Call) => return self.app(t, Some(at)),
            Some(Step::Ctor(built, params)) => {
                if built == Built::InBlocks {
                    let d = vow_core::Diag::new(E_VIEW_IN_BLOCKS, t.span(), "a view cannot be put together with this constructor")
                        .note("it has a field of its own type, which is put in a block of the heap, and nothing would free that")
                        .note("hint: pass on a part that is there already, or make a type of your own for the view");
                    self.diags.push(d);
                }
                for (a, m) in spine(t).1.into_iter().zip(params).rev() {
                    match m {
                        Mult::Ghost => {}
                        Mult::Many => self.tasks.push(Task::Eval(a, false)),
                        Mult::Linear | Mult::Ref => self.tasks.push(How::View(at).of(a)),
                    }
                }
                return;
            }
            None => {}
        }
        match t {
            Term::Var { idx, span } => {
                self.use_var(*idx, *span, Use::Borrow(at.seq0));
                if let Some(l) = self.level(*idx).filter(|l| self.reachable && !self.binders[*l].quiet) {
                    self.anchor(self.anchors(l), at);
                }
            }
            // Static data: nobody owns it, so there is nothing to consume or keep.
            Term::Str { .. } => {}
            Term::Let { run, .. } if *run != Run::Spawn => self.block(t, How::View(at)),
            Term::Match { .. } | Term::Loop { .. } => self.block(t, How::View(at)),
            _ => {
                let msg = match self.lent.last().map(|l| l.by) {
                    Some(By::Let) => "this new value is bound together with a part of another value, so nothing would free it",
                    Some(By::Result) => "the result is a new value, but `-> ref` promises a part of an argument",
                    _ => "a `ref` argument must be a variable, a field, an element, a view or a string literal",
                };
                let hint = match self.lent.last().map(|l| l.by) {
                    Some(By::Let) => "hint: bind the new value with a `let` of its own before this, or clone the part and own everything",
                    Some(By::Result) => "hint: leave out `ref` to give the caller a value of its own",
                    _ => "hint: bind the value with `let` first, pass the variable as `ref`, and free it afterwards if it is owned",
                };
                self.diags.push(vow_core::Diag::new(E_REF_NOT_VAR, t.span(), msg).note(hint));
                self.tasks.push(Task::Eval(t, false));
            }
        }
    }

    /// Reports what is lent to outside the scope of its owner, when only the outer `keep` binders stay.
    pub(crate) fn anchors_leave(&mut self, keep: usize) {
        let Some(lent) = self.lent.last_mut() else { return };
        let (stay, leave): (Vec<_>, Vec<_>) = lent.anchors.drain(..).partition(|(l, ..)| *l < keep);
        lent.anchors = stay;
        for (level, span, _) in leave {
            self.not_there(level, span, "which ends with this block", LEAVES);
        }
    }

    /// Checks that the value of a `ref` variable in the next round is a part of what the first one is a part of.
    pub(crate) fn next_is_part(&mut self, of: &[usize]) {
        for (level, span, _) in self.lent_end() {
            if !of.contains(&level) {
                let first =
                    "hint: the first value says what a loop variable is a part of in every round; begin with a part of this one, too";
                self.not_there(level, span, "and the first value of this loop variable is not", first);
            }
        }
    }

    /// Checks that the result of a function is a part of the parameters in `of` only.
    pub(crate) fn result_is_part(&mut self, of: &[u32]) {
        for (level, span, _) in self.lent_end() {
            if !of.iter().any(|p| *p as usize == level) {
                self.not_there(level, span, "which `-> ref` does not name", LEAVES);
            }
        }
    }

    fn not_there(&mut self, level: usize, span: Span, why: &str, hint: &str) {
        let b = &self.binders[level];
        if b.quiet {
            return;
        }
        let msg = format!("this is a part of `{}`, {why}", b.name);
        let notes = vec![format!("variable: {}", b.name), format!("declared here: {}", show(b.span)), hint.into()];
        self.report(level, E_VIEW_LEAVES, span, msg, notes);
    }
}
