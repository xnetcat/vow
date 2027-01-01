//! What a check proved, for whoever shows it beside the program (`crates/play`).
//!
//! [`Env::proofs`] checks a declaration once more, in a copy of the environment that is dropped afterwards, as
//! [`Env::look`] does, and takes notes. Nothing here takes part in accepting a declaration, and a check that
//! nobody watches makes no notes: `noting` is false then.

use std::cell::RefCell;
use std::collections::HashMap;
use std::rc::Rc;

use vow_core::builtins::{BOOL, BOOL_FALSE, BOOL_TRUE, I64_EQ, I64_LE, I64_LT};
use vow_core::{Decl, Span, Term};
use vow_linear::Moved;

use crate::check::{Checker, Ctx};
use crate::laws::{Of, Param};
use crate::look::{Notes, Watch};
use crate::pretty::pretty;
use crate::signature::is_of_a_list;
use crate::term_util::{for_children, spine};
use crate::value::{is_hole, Head, Val, V};
use crate::{auto, stack, Env, Sigs};

/// A fact that `auto` proved.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Proof {
    /// The `auto`; the whole call, loop or `continue` for an argument that was left out.
    pub span: Span,
    /// The fact, as diagnostics show a goal.
    pub goal: String,
    /// What it is for, such as "`hi` of `Array.set`". `None` when it is no argument.
    pub by: Option<String>,
}

/// A linear variable that is consumed exactly once, however the program goes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Consumed {
    /// Where it is consumed and what takes it there, as in [`Proof::by`]. `None` for what is not an argument, such as a result.
    pub places: Vec<(Span, Option<String>)>,
    pub name: String,
    pub declared: Span,
}

/// What the check of a declaration proved.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Proofs {
    pub facts: Vec<Proof>,
    /// Without a variable whose value goes into the next one with its name: `let a = f(a);`.
    pub consumed: Vec<Consumed>,
}

impl Proofs {
    /// The same for a declaration that stands `by` bytes further on, in `file`.
    pub fn moved(&self, file: u32, by: i64) -> Proofs {
        let place = |n: u32| u32::try_from(i64::from(n) + by).unwrap_or(0);
        let moved = |s: Span| if s == Span::NONE { s } else { Span { file, start: place(s.start), end: place(s.end) } };
        Proofs {
            facts: self.facts.iter().map(|p| Proof { span: moved(p.span), ..p.clone() }).collect(),
            consumed: self
                .consumed
                .iter()
                .map(|c| Consumed {
                    places: c.places.iter().map(|(s, by)| (moved(*s), by.clone())).collect(),
                    declared: moved(c.declared),
                    ..c.clone()
                })
                .collect(),
        }
    }
}

impl Checker<'_> {
    /// Whether what is proved is noted. The conditions of laws are not in the program.
    pub(crate) fn noting(&self) -> bool {
        matches!(self.ev.budget.watch.as_deref(), Some(Watch { notes: Notes::Proofs(_), .. })) && self.in_laws == 0
    }

    /// The note about `goal`, which `auto` at `span` is about to prove for `argument`, if anybody wants one.
    pub(crate) fn proof(&self, ctx: &Ctx, goal: &V, argument: &Option<Param>, span: Span) -> Option<Proof> {
        // One that is neither written nor an argument is from the term that an earlier check filled in.
        let left_out = span.start == span.end;
        let of_a_list = matches!(argument, Some(Param { of: Of::Call(f), .. }) if is_of_a_list(f));
        if !self.noting() || is_hole(goal) || of_a_list || (left_out && argument.is_none()) {
            return None;
        }
        let by = argument.as_ref().map(|p| match &p.of {
            Of::Call(f) => format!("{} of `{}`", self.called(p), pretty(f, &ctx.names)),
            Of::Start => format!("{} when the loop starts", self.called(p)),
            Of::Next => format!("{} of `continue`", self.called(p)),
        });
        let span = argument.as_ref().filter(|_| left_out).map_or(span, |p| p.whole);
        Some(Proof { span, goal: self.show_fact(ctx, goal), by })
    }

    /// Keeps `proof`. An arm can be checked several times, and the last time counts.
    pub(crate) fn note(&self, proof: Option<Proof>) {
        let (Some(Watch { notes: Notes::Proofs(all), .. }), Some(proof)) = (self.ev.budget.watch.as_deref(), proof) else { return };
        let mut all = all.borrow_mut();
        all.retain(|p| (p.span, &p.by) != (proof.span, &proof.by));
        all.push(proof);
    }

    /// After `t` was checked: if that noted something that is known without its variables, such as `0 <= 12`, which has
    /// computed to `true`, the note gets what is written. `written` is the type of `t` with the variables `env`.
    pub(crate) fn note_written(&self, ctx: &Ctx, t: &Term, env: &[V], written: &Term) {
        let Some(Watch { notes: Notes::Proofs(all), .. }) = self.ev.budget.watch.as_deref().filter(|_| self.noting()) else { return };
        let (Term::Auto { .. }, Term::Eq { ty, lhs, rhs, .. }) = (t, written) else { return };
        if !matches!(&**ty, Term::Global { name, .. } if **name == *BOOL) {
            return;
        }
        let mut all = all.borrow_mut();
        let Some(last) = all.last_mut() else { return };
        if !["true", "false"].iter().any(|v| last.goal == format!("Eq(Bool, {v}, {v})")) {
            return;
        }
        if let Some((lhs, _)) = self.condition_written(ctx, env, lhs) {
            last.goal = format!("Eq(Bool, {lhs}, {})", self.show(ctx, &self.ev.eval(env, rhs)));
        }
    }

    /// The text of a condition made of comparisons, `&&` and `||`, with the values of its variables; and whether it is an
    /// `||`, which needs parentheses in an `&&`.
    fn condition_written(&self, ctx: &Ctx, env: &[V], t: &Term) -> Option<(String, bool)> {
        if let Some((op @ (I64_EQ | I64_LT | I64_LE), a, b)) = auto::binop(t) {
            let unreduced = Rc::new(Val::Neu(Head::Global(op.into()), vec![self.ev.eval(env, a), self.ev.eval(env, b)]));
            return Some((self.show(ctx, &unreduced), false));
        }
        let (first, has_eq, yes, no) = auto::on_bool(t)?;
        // The arms know the first part, by a proof that no comparison names.
        let mut under = env.to_vec();
        if has_eq {
            under.push(Rc::new(Val::Neu(Head::Global(BOOL_TRUE.into()), Vec::new())));
        }
        let is = |t: &Term, value: &str| matches!(t, Term::Global { name, .. } if **name == *value);
        let (first, first_or) = self.condition_written(ctx, env, first)?;
        if is(no, BOOL_FALSE) {
            let (second, second_or) = self.condition_written(ctx, &under, yes)?;
            let inner = |text: String, or: bool| if or { format!("({text})") } else { text };
            Some((format!("{} && {}", inner(first, first_or), inner(second, second_or)), false))
        } else if is(yes, BOOL_TRUE) {
            Some((format!("{first} || {}", self.condition_written(ctx, &under, no)?.0), true))
        } else {
            None
        }
    }
}

impl Env {
    /// What the check of `decl` proves, a declaration that this environment does not have yet and would accept. The
    /// environment stays as it is.
    pub fn proofs(&self, decl: &Decl) -> Proofs {
        stack::on_big_stack(|| {
            let watch = Rc::new(Watch::new(Notes::Proofs(RefCell::default())));
            let mut env = self.clone();
            env.watch = Some(watch.clone());
            let Ok(elab) = env.check_decl(decl) else { return Proofs::default() };
            let Notes::Proofs(facts) = &watch.notes else { return Proofs::default() };
            let consumed = elab.fns().flat_map(|f| {
                let moves = vow_linear::moves(f, &Sigs { env: &env, current: f, seen: crate::scope::Seen::default() });
                consumed(moves, &env.takers(&f.body))
            });
            Proofs { facts: facts.take(), consumed: consumed.collect() }
        })
    }

    /// For each variable that is an argument in `body`: where it is, and of what it is which argument.
    fn takers(&self, body: &Term) -> HashMap<Span, String> {
        let (mut found, mut todo) = (HashMap::new(), vec![body]);
        while let Some(t) = todo.pop() {
            if let (Term::App { .. }, (Term::Global { name, .. }, args)) = (t, spine(t)) {
                let mut ty = self.global_type(name);
                for (arg, _) in args {
                    let Some(Term::Pi { name: param, cod, .. }) = ty.as_deref() else { break };
                    if let Term::Var { span, .. } = &**arg {
                        found.entry(*span).or_insert_with(|| format!("`{param}` of `{name}`"));
                    }
                    ty = Some(cod.clone());
                }
            }
            for_children(t, &mut |c| todo.push(c));
        }
        found
    }
}

/// The variables of `moves`, each with all its places in the order of the text.
fn consumed(moves: Vec<Moved>, takers: &HashMap<Span, String>) -> Vec<Consumed> {
    let inside = |a: Span, b: Span| a.file == b.file && b.start <= a.start && a.end <= b.end;
    // The variables with values: what goes into one with the same name is not at its end there.
    let values: Vec<_> = moves.iter().filter_map(|m| Some((m.name.clone(), m.value?))).collect();
    let mut all: Vec<Consumed> = Vec::new();
    for m in &moves {
        if values.iter().any(|(name, value)| *name == m.name && inside(m.at, *value)) {
            continue;
        }
        let place = (m.at, takers.get(&m.at).cloned());
        match all.iter_mut().find(|c| (c.declared, c.name.as_str()) == (m.declared, &*m.name)) {
            Some(c) if c.places.contains(&place) => {}
            Some(c) => c.places.push(place),
            None => all.push(Consumed { places: vec![place], name: m.name.to_string(), declared: m.declared }),
        }
    }
    for c in &mut all {
        c.places.sort_by_key(|(at, _)| (at.start, at.end));
    }
    all
}
