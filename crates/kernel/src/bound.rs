//! How deep the recursion of a function can go, for `vow check --stack` and the size of stacks.
//!
//! What a function `decreases` is at least 0 at every recursive call and less than it was. So if it is at most `K` wherever
//! the function calls itself, by its `where`s and the conditions around the call, no more than `K + 1` of its calls are active
//! at once. If every recursive call leaves at most two thirds of it, the recursion ends after [`THIRDS`] calls, whatever the
//! numbers are. Both are found by checking the body again, with other questions at the recursive calls.
//!
//! A call of itself that is the last thing a function does is a loop when it is compiled, if it is one of the same instance. The measure is
//! then less for the same activation, so what the other calls leave is less than what that one began with, and they alone say how deep it goes.
//!
//! Members of a group that call each other in a circle (LANGUAGE.md 5.9) have one measure together: it is less at each call around the
//! circle. So the bodies of all that are on it are checked, with the same questions at the calls of all of them, and the answer is how many
//! calls of them are active together. Such a call that comes last may go to another member and come back, so none is taken for a loop.
//!
//! No proof rests on this. A number that is too small would end a program at the guard page of its stack, as a recursion
//! does for which nobody has a number; so the second checker does not repeat it.

use std::cell::Cell;
use std::collections::HashSet;
use std::rc::Rc;

use vow_core::builtins::{BOOL, BOOL_TRUE, I64_LE, I64_LT, I64_SUB};
use vow_core::{Decl, FnDecl, Mult, Name, Span, Term, TermRef};

use crate::check::{Checker, Ctx};
use crate::globals::Kind;
use crate::term_util::for_children;
use crate::value::{vglobal, Budget, Head, Val, STEP_LIMIT, V};
use crate::{check_params, stack, Attempt, Env};

/// The largest measure that is looked for. No machine has the stack for more.
const MOST: i64 = 1 << 40;

/// The most calls when each leaves at most two thirds of a measure below 2^63: that is below 1 after 108 of them, and
/// one more may follow.
const THIRDS: u64 = 110;

/// The most calls of a function that can be active at once, when each is made by the one before it; `None` if nothing says so.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Depth {
    /// When every recursive call takes stack.
    pub all: Option<u64>,
    /// When one that is the last thing the function does takes none.
    pub inner: Option<u64>,
}

/// What is known after some of the recursive calls of a function.
#[derive(Clone, Copy)]
struct Known {
    /// The measure is at most this at each, if there is a bound.
    largest: Option<i64>,
    /// Each leaves at most two thirds of it.
    thirds: bool,
}

impl Known {
    const START: Known = Known { largest: Some(0), thirds: true };

    fn nothing(self) -> bool {
        self.largest.is_none() && !self.thirds
    }

    fn depth(self) -> Option<u64> {
        let counted = self.largest.and_then(|k| u64::try_from(k).ok()?.checked_add(1));
        counted.into_iter().chain(self.thirds.then_some(THIRDS)).min()
    }
}

/// What a check of the body finds out.
pub(crate) struct Deep {
    /// The recursive calls that are the last thing the function does.
    last: HashSet<Span>,
    all: Cell<Known>,
    inner: Cell<Known>,
}

impl Deep {
    fn new(last: HashSet<Span>) -> Rc<Deep> {
        Rc::new(Deep { last, all: Cell::new(Known::START), inner: Cell::new(Known::START) })
    }
}

/// The places of the calls of `f` in `body` that are the last thing it does. One place may stand for several calls, if the
/// text was copied; then it has to be true of all.
fn last_calls(f: &str, body: &Term) -> HashSet<Span> {
    let (mut found, mut others) = (HashSet::new(), HashSet::new());
    sort_calls(f, body, true, &mut |t, is_last| {
        // The parts of a call are calls with fewer arguments.
        (if is_last { &mut found } else { &mut others }).insert((t.span(), args(t)));
    });
    let most = found.iter().map(|(_, n)| *n).max().unwrap_or(0);
    let is_other = |s: &Span| others.contains(&(*s, most));
    found.iter().map(|(s, _)| *s).filter(|s| *s != Span::NONE && !is_other(s)).collect()
}

/// Tells `found` each call of `f` in `t`, and whether it is the last thing that happens; `is_last` says so of `t`. That goes by where the
/// call stands: one term can stand in several places.
fn sort_calls(f: &str, t: &Term, is_last: bool, found: &mut dyn FnMut(&Term, bool)) {
    if matches!(t, Term::App { .. }) && matches!(spine_head(t), Term::Global { name, .. } if **name == *f) {
        found(t, is_last);
    }
    let mut inside = |t: &Term, is_last: bool| sort_calls(f, t, is_last, found);
    match t {
        Term::Let { ty, val, body, .. } => {
            ty.iter().chain([val]).for_each(|t| inside(t, false));
            inside(body, is_last);
        }
        Term::Match { scrut, scrut_ty, motive, arms, .. } => {
            let types = scrut_ty.iter().chain(motive.iter().map(|m| &m.body));
            [scrut].into_iter().chain(types).for_each(|t| inside(t, false));
            arms.iter().for_each(|a| inside(&a.body, is_last));
        }
        t => for_children(t, &mut |t| inside(t, false)),
    }
}

fn spine_head(t: &Term) -> &Term {
    match t {
        Term::App { fun, .. } => spine_head(fun),
        t => t,
    }
}

fn args(t: &Term) -> usize {
    match t {
        Term::App { fun, .. } => 1 + args(fun),
        _ => 0,
    }
}

impl Env {
    /// How deep the recursion of `name` goes, a function that checked. For one that calls others of its group in a circle it is how many calls
    /// of them all are active together at most. Without a measure, of each on the circle, nothing says so.
    pub fn depth(&self, name: &str) -> Depth {
        let deep = match self.decl(name) {
            Some(Decl::Fn(f)) if f.decreases.is_some() => stack::on_big_stack(|| self.deep(f)),
            _ => None,
        };
        deep.unwrap_or(Depth { all: None, inner: None })
    }

    /// The members of its group that `name` is on a circle of calls with, itself among them if it is on one.
    fn circle(&self, name: &str) -> HashSet<&Name> {
        match self.globals.get(name).map(|g| &g.kind) {
            Some(Kind::Proc { group: Some(group), .. } | Kind::Fn { group: Some(group), .. }) => group.circle(name),
            _ => HashSet::new(),
        }
    }

    /// Whether the calls of `a` and `b` lead from each to the other.
    pub fn call_each_other(&self, a: &str, b: &str) -> bool {
        self.circle(a).iter().any(|n| ***n == *b)
    }

    fn deep(&self, f: &FnDecl) -> Option<Depth> {
        let mut others: Vec<&Name> = self.circle(&f.name).into_iter().filter(|n| **n != f.name).collect();
        if others.is_empty() {
            let deep = Deep::new(last_calls(&f.name, &f.body));
            self.look_at(f, Vec::new(), &deep)?;
            return Some(Depth { all: deep.all.get().depth(), inner: deep.inner.get().depth() });
        }
        others.sort();
        let member = |n: &Name| match self.decl(n) {
            Some(Decl::Fn(f)) => Some((f, (f.name.clone(), f.params.len(), f.decreases.clone()?))),
            _ => None,
        };
        let circle = std::iter::once(&f.name).chain(others).map(member).collect::<Option<Vec<_>>>()?;
        let deep = Deep::new(HashSet::new());
        for (f, _) in &circle {
            let others = circle.iter().filter(|(o, _)| o.name != f.name).map(|(_, m)| m.clone()).collect();
            self.look_at(f, others, &deep)?;
        }
        let depth = deep.all.get().depth();
        Some(Depth { all: depth, inner: depth })
    }

    /// Checks the body of `f` again and notes in `deep` what is known at each call of it and of `others`, which are on a circle with it.
    /// `None` if that did not come to an end.
    fn look_at(&self, f: &FnDecl, others: Vec<(Name, usize, TermRef)>, deep: &Rc<Deep>) -> Option<()> {
        let budget = Budget::new(STEP_LIMIT);
        let mut ck = Checker::with_budget(&self.globals, false, budget.clone());
        let mut ctx = Ctx::default();
        check_params(&mut ck, &mut ctx, &f.params, true)?;
        let (ret, _) = ck.check_type(&mut ctx.clone(), &f.ret).ok()?;
        let ret = ck.eval(&ctx, &ret);
        let how = Attempt { quiet: true, deep: Some(deep.clone()), group: others, ..Attempt::new(budget.clone()) };
        self.check_body_with(f, ctx, &ret, None, how).ok()?;
        (!budget.spent()).then_some(())
    }
}

impl Checker<'_> {
    /// Notes in `deep` what is known at the recursive call at `span`, where the measure is `now` and becomes `next`. An error if nothing is
    /// left to find out.
    pub(crate) fn deepened(&self, ctx: &Ctx, deep: &Deep, now: V, next: V, span: Span) -> Result<(), ()> {
        let before = deep.all.get();
        let known = |k: Known| if k.nothing() { k } else { self.known_at(ctx, k, now.clone(), next.clone()) };
        let all = known(before);
        deep.all.set(all);
        if !deep.last.contains(&span) {
            let inner = deep.inner.get();
            let same = (inner.largest, inner.thirds) == (before.largest, before.thirds);
            deep.inner.set(if same { all } else { known(inner) });
        }
        if deep.all.get().nothing() && deep.inner.get().nothing() {
            return Err(());
        }
        Ok(())
    }

    fn known_at(&self, ctx: &Ctx, before: Known, now: V, next: V) -> Known {
        let int = |n: i64| -> V { Rc::new(Val::Int(n)) };
        let op = |op: &str, a: V, b: V| -> V { Rc::new(Val::Neu(Head::Global(op.into()), vec![a, b])) };
        let holds = |f: &str, a: V, b: V| -> V { Rc::new(Val::Eq(vglobal(BOOL), op(f, a, b), vglobal(BOOL_TRUE))) };
        // This much is proved already.
        let mut ctx = ctx.clone();
        ctx.push_var("_".into(), Mult::Ghost, holds(I64_LT, next.clone(), now.clone()));
        ctx.push_var("_".into(), Mult::Ghost, holds(I64_LE, int(0), next.clone()));
        let Known { largest, thirds } = before;
        let at_most = |k: i64| self.proved_shortly(&ctx, &holds(I64_LE, now.clone(), int(k)));
        let largest = largest.filter(|k| at_most(*k)).or_else(|| {
            let mut low = largest?;
            let mut high = MOST;
            if !at_most(high) {
                return None;
            }
            // It is at most `high`, and not known to be at most `low`.
            while high - low > 1 {
                let mid = low + (high - low) / 2;
                *(if at_most(mid) { &mut high } else { &mut low }) = mid;
            }
            Some(high)
        });
        // `3 * next <= 2 * now`, without a number that could be too large.
        let less = op(I64_SUB, now, next.clone());
        let thirds = thirds && self.proved_shortly(&ctx, &holds(I64_LE, op(I64_SUB, next, less.clone()), less));
        Known { largest, thirds }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::term_util::{app, global, mk, var};

    /// A call that stands at the end and in the value of a `let` is one term, and it is not only the last thing that happens. By the
    /// address of the term it would be.
    #[test]
    fn one_term_can_be_the_last_call_and_another_one() {
        let at = |n: u32| Span::new(0, n, n + 1);
        let call = |n: u32| mk(Term::App { fun: global("f"), arg: var(0), span: at(n) });
        let after = |val: &TermRef, body: &TermRef| {
            let (name, val, body) = ("x".into(), val.clone(), body.clone());
            mk(Term::Let { mult: Mult::Many, name, ty: None, val, body, span: Span::NONE, run: Default::default() })
        };
        let last = |t: &TermRef| {
            let mut places: Vec<Span> = last_calls("f", t).into_iter().collect();
            places.sort_by_key(|s| s.start);
            places
        };
        let (one, two) = (call(1), call(2));
        assert_eq!(last(&one), [at(1)]);
        assert_eq!(last(&after(&one, &two)), [at(2)]);
        assert_eq!(last(&after(&one, &one)), []);
        // Written twice it is the same.
        assert_eq!(last(&after(&one, &call(1))), []);
        // An argument of a call is not the last thing, also if the same term is.
        assert_eq!(last(&after(&app(global("g"), one.clone()), &one)), []);
        assert_eq!(last(&after(&global("g"), &after(&global("g"), &one))), [at(1)]);
    }
}
