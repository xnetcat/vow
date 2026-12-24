//! `par let` and `spawn` (docs/THREADS.md, sections 1 and 2): what the marks on a `let`
//! ask for beyond the rules for the `let` itself.
//!
//! The branches of a `par let` are walked in order, like the `let`s they are. What each
//! borrows for its call is remembered with the time; at the end of the last branch none of it
//! may have been consumed since. A result of an earlier branch may not be used while a later
//! one is walked. The parser has reported such a use already (`E2531`), so here it is
//! malformed input.

use vow_core::builtins::PROC;
use vow_core::{FnKind, Mult, Run, Span, Term};

use crate::codes::*;
use crate::holds::Held;
use crate::{show, spine, Checker, Origin, Status, Task};

/// A `par let` whose branches are being walked.
pub(crate) struct Group {
    /// The number of binders in scope before it.
    base: usize,
    /// How many of its results are bound so far.
    bound: usize,
    /// What the branches so far borrow: the level, where, and `Checker::seq` when the
    /// arguments of the branch had been evaluated.
    refs: Vec<(usize, Span, u64)>,
}

/// What is called on its own: whether it is a proc, and how it takes its arguments.
struct Runs {
    kind: FnKind,
    params: Vec<Mult>,
}

impl<'a> Checker<'a> {
    /// The tasks for `t`, a `let` marked [`Run::WithNext`]: the whole group and what follows.
    pub(crate) fn par(&mut self, t: &'a Term, tail: bool) {
        let mut tasks = vec![Task::ParStart];
        let mut spans = Vec::new();
        let mut cur = t;
        let mut last = false;
        while !last {
            let Term::Let { mult, name, ty, val, body, span, run } = cur else {
                return self.internal(cur.span(), "a branch of a `par let` without the one it runs with");
            };
            if *mult == Mult::Ghost || *run == Run::Spawn {
                return self.internal(*span, "a branch of a `par let` that does not run in it");
            }
            last = *run == Run::Here;
            tasks.push(Task::Eval(val, false));
            tasks.push(if last { Task::ParEnd(val) } else { Task::ParBranch(val) });
            tasks.push(Task::LetBind { mult: *mult, name, span: *span, ty: ty.as_deref(), val: val.span() });
            spans.push(*span);
            cur = body;
        }
        tasks.push(Task::Eval(cur, tail));
        tasks.extend(spans.into_iter().rev().map(|span| Task::LetEnd { span }));
        self.tasks.extend(tasks.into_iter().rev());
    }

    pub(crate) fn par_start(&mut self) {
        self.pars.push(Group { base: self.binders.len(), bound: 0, refs: Vec::new() });
    }

    /// What the function values in the call `val`, which was walked last, hold.
    fn held(&self, val: &'a Term) -> Held {
        let (head, args) = spine(val);
        let functions = self.runs(val).is_some_and(|r| self.with_functions(head, &r.params, &args));
        self.ended.clone().filter(|_| functions)
    }

    /// After the arguments of the branch `val` were walked.
    pub(crate) fn par_branch(&mut self, val: &'a Term) {
        let refs = match self.runs(val) {
            Some(r) => self.borrows(val, &r).into_iter().chain(self.held(val).into_iter().flatten()).collect(),
            None => {
                self.not_a_call(val, "a branch of `par let`", "a `fn` or `proc`");
                Vec::new()
            }
        };
        let seq = self.seq;
        let Some(g) = self.pars.last_mut() else { return };
        g.bound += 1;
        g.refs.extend(refs.into_iter().map(|(l, s)| (l, s, seq)));
    }

    /// After the last branch: nothing that an earlier one borrows is gone.
    pub(crate) fn par_end(&mut self, val: &'a Term) {
        self.par_branch(val);
        let Some(g) = self.pars.pop() else { return };
        if !self.reachable {
            return;
        }
        for (level, borrowed, since) in g.refs {
            let Some(b) = self.binders.get(level).filter(|b| !b.quiet) else { continue };
            let Status::Consumed { span, seq } = self.status[level] else { continue };
            if seq < since {
                continue;
            }
            let msg = format!("`{}` is consumed by one branch of a `par let` while another borrows it", b.name);
            let notes = vec![
                format!("variable: {}", b.name),
                format!("borrowed here: {}", show(borrowed)),
                "hint: the branches run at the same time; consume it in a `let` after the `par let`".into(),
            ];
            self.report(level, E_PAR_BORROW_AND_CONSUME, span, msg, notes);
        }
    }

    /// Whether the variable at `level` is the result of an earlier branch of a `par let` one
    /// of whose branches is being walked.
    pub(crate) fn par_result(&self, level: usize) -> bool {
        self.pars.iter().any(|g| (g.base..g.base + g.bound).contains(&level))
    }

    /// Checks `val`, what `spawn` starts.
    pub(crate) fn spawned(&mut self, val: &'a Term) {
        let Some(r) = self.runs(val).filter(|r| r.kind == FnKind::Proc) else {
            return self.not_a_call(val, "what `spawn` starts", "a `proc`");
        };
        let (_, args) = spine(val);
        for (a, _) in args.into_iter().zip(&r.params).filter(|(_, m)| **m == Mult::Ref) {
            self.diags.push(
                vow_core::Diag::new(E_SPAWN_BORROWS, a.span(), "a `ref` parameter of what `spawn` starts")
                    .note("nothing says how long the thread needs what it borrows")
                    .note("hint: give the thread the value, and let it send it back through a channel"),
            );
        }
        if self.held(val).is_some() {
            self.diags.push(
                vow_core::Diag::new(E_SPAWN_BORROWS, val.span(), "what `spawn` starts gets a function that borrows a variable")
                    .note("nothing says how long the thread needs what the function borrows")
                    .note("hint: give the thread a value of its own, such as another handle of a `shared.Cell`"),
            );
        }
    }

    fn not_a_call(&mut self, val: &Term, what: &str, of: &str) {
        let hint = match val {
            // Written like this, or made of a computed argument for a `ref` parameter.
            Term::Let { .. } => {
                "hint: bind what is computed first, such as the argument for a `ref` parameter, in a `let` of its own before this"
            }
            _ => "hint: declare one that does this, and call it here with all its arguments",
        };
        self.diags.push(
            vow_core::Diag::new(
                E_PAR_NOT_A_CALL,
                val.span(),
                format!("{what} must be a call of {of} declared with a body, or of a parameter of function type"),
            )
            .note(hint),
        );
    }

    /// The call `val`, when it is one that can run on its own.
    fn runs(&self, val: &'a Term) -> Option<Runs> {
        let (head, args) = spine(val);
        let r = match head {
            Term::Global { name, .. } => Runs { kind: self.sigs.runs(name)?, params: self.sigs.params(name)? },
            Term::Var { idx, .. } => {
                let mut t = match self.binders[self.level(*idx)?].origin {
                    Origin::Named(t) | Origin::Let(t, _) => t?,
                    Origin::Field(..) => return None,
                };
                let mut params = Vec::new();
                while let Term::Pi { mult, cod, .. } = t {
                    params.push(*mult);
                    t = cod;
                }
                if params.is_empty() {
                    return None;
                }
                let effects = matches!(spine(t).0, Term::Global { name, .. } if &**name == PROC);
                Runs { kind: if effects { FnKind::Proc } else { FnKind::Total }, params }
            }
            _ => return None,
        };
        (r.params.len() == args.len()).then_some(r)
    }

    /// The owned variables that the call `val` borrows while it runs.
    fn borrows(&self, val: &'a Term, r: &Runs) -> Vec<(usize, Span)> {
        let mut cur = val;
        let mut args = Vec::new();
        while let Term::App { fun, arg, .. } = cur {
            args.push(&**arg);
            cur = fun;
        }
        let refs = args.into_iter().rev().zip(&r.params).filter(|(_, m)| **m == Mult::Ref);
        refs.filter_map(|(a, _)| self.root(a).and_then(|(l, s)| Some((self.owner(l)?, s)))).collect()
    }
}
