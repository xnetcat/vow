//! `le: sort.Compare(T) by std.Ord.le` in the parameters of a declaration (docs/LANGUAGE.md 5.14): a call that leaves the
//! argument out takes the function of the instance, or what a function gives whose arguments all follow. The text of the
//! call does not show it, so it is compared with the declaration: the checked term has to have that function there, for the
//! type in the parameter, and no other one.

use vow_core::{Term, TermRef};

use crate::env::spine;
use crate::read::Expr;
use crate::statement::Look;

/// What a call leaves out that takes what an instance has.
pub(crate) struct Left {
    /// How many first arguments, which follow from the others.
    pub first: usize,
    /// How many facts at the end.
    pub facts: usize,
    /// The other places of the parameters with a `by`, each with the name behind it.
    pub by: Vec<(usize, String)>,
}

impl<'p, 's, 'd> Look<'p, 's, 'd>
where
    's: 'p,
{
    /// What the call of `name` with the arguments `given`, one list, leaves out, where that is more than what follows from the
    /// others and the facts. `args` are the arguments of the checked call without those for members.
    pub(crate) fn left_to_instances(&mut self, name: &str, given: &[&'p Expr<'s>], args: &[TermRef]) -> Option<Left> {
        let (params, ..) = self.written(name)?;
        let by: Vec<(usize, String)> = params.iter().enumerate().filter_map(|(i, p)| Some((i, p.by.clone()?))).collect();
        if by.is_empty() || params.len() != args.len() || given.len() >= args.len() {
            return None;
        }
        let is_sort = |e: &Expr| matches!(e, Expr::Type(_) | Expr::Own);
        let starts_with_type = is_sort(&params[0].ty) && given.first().is_some_and(|e| self.same(e, &args[0]));
        let most = self.facts_of(name);
        let first = if starts_with_type { 0 } else { self.follow(name, params.len(), most) };
        let by: Vec<_> = by.into_iter().filter(|(i, _)| *i >= first).collect();
        let facts = params.len().checked_sub(first + by.len() + given.len())?;
        // A type has no parameter that follows, and one that can be left out has to be given in front.
        (!by.is_empty() && facts <= most && (first > 0 || starts_with_type || !is_sort(&params[0].ty))).then_some(Left { first, facts, by })
    }

    /// Whether `args` are the arguments of the call of `name` that leaves out what `left` says and gives `given`, with `names`.
    pub(crate) fn by_instances(
        &mut self,
        name: &str,
        left: &Left,
        (names, given): (&[(usize, &str)], &[&'p Expr<'s>]),
        args: &[TermRef],
    ) -> bool {
        let places: Vec<usize> = (left.first..args.len() - left.facts).filter(|i| left.by.iter().all(|(k, _)| k != i)).collect();
        let Some((params, ..)) = self.written(name) else { return false };
        let (before, wide) = (self.passed, self.wide);
        let same = names.iter().all(|(i, n)| *n != "_" && places.get(*i).is_some_and(|k| params[*k].name == *n))
            && places.len() == given.len()
            && args[args.len() - left.facts..].iter().all(|a| self.proved(a))
            && left.by.iter().all(|(i, what)| self.is_instance(what, &args[*i]))
            && given.iter().zip(&places).all(|(e, i)| self.same(e, &args[*i]));
        // A value was read through a refinement, or a literal is no `i64`: the text does not show the types that are left out.
        if same && left.first > 0 && (self.passed != before || self.wide != wide) {
            self.unsure.push(format!("the type that a call of `{name}` leaves out, which its arguments do not say"));
        }
        same
    }

    /// Whether a call of `name` with `given` arguments, one list, can leave one out that an instance gives. `typed` says that
    /// the first one is seen to be a type. Then none of the first parameters is left out, unless the type is for a later one.
    pub(crate) fn may_leave_to_instance(&self, name: &str, given: usize, typed: bool) -> bool {
        let Some((params, ..)) = self.written(name) else { return false };
        let by = params.iter().filter(|p| p.by.is_some()).count();
        let facts = self.facts_of(name);
        let first = self.follow(name, params.len(), facts);
        let later = params.get(first).is_some_and(|p| matches!(p.ty, Expr::Type(_) | Expr::Own));
        let first = if typed && !later { 0 } else { first };
        by > 0 && given < params.len() && params.len() <= given + first + by + facts
    }

    /// Whether `t` is what the function `what` is for the type that it is about.
    pub(crate) fn is_instance(&mut self, what: &str, t: &TermRef) -> bool {
        if let Term::Lam { dom, .. } = &**t {
            return self.is_member_value(t, dom, what);
        }
        let (head, args) = spine(t);
        matches!(&*head, Term::Global { name, .. } if **name == *what) && self.without_members(what, args).is_some()
    }
}
