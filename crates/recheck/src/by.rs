//! `le: sort.Compare(T) by std.Ord.le` in the parameters of a declaration (docs/LANGUAGE.md 5.14): a call that leaves the
//! argument out takes the function of the instance, or what a function gives whose arguments all follow. The text of the
//! call does not show it, so it is compared with the declaration: the checked term has to have that function there, for the
//! type in the parameter, and no other one.

use vow_core::{Mult, Term, TermRef};

use crate::env::spine;
use crate::interfaces::Made;
use crate::machine::Entry;
use crate::read::Expr;
use crate::shown::Short;
use crate::statement::{at_variable, Look};

/// What a call leaves out that takes what an instance has.
pub(crate) struct Left {
    /// How many first arguments, which follow from the others.
    pub first: usize,
    /// The places of the facts at the end that have no `by`.
    pub facts: Vec<usize>,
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
        // A fact with a `by` is left out as one of those.
        let mut facts: Vec<usize> = (params.len() - most..params.len()).filter(|i| params[*i].by.is_none()).collect();
        let more = facts.len().checked_sub(params.len().checked_sub(first + by.len() + given.len())?);
        // A type has no parameter that follows, and one that can be left out has to be given in front.
        let can = !by.is_empty() && (first > 0 || starts_with_type || !is_sort(&params[0].ty));
        facts.drain(..more.filter(|_| can)?);
        Some(Left { first, facts, by })
    }

    /// Whether `args` are the arguments of the call of `name` that leaves out what `left` says and gives `given`, with `names`.
    pub(crate) fn by_instances(
        &mut self,
        name: &str,
        left: &Left,
        (names, given): (&[(usize, &str)], &[&'p Expr<'s>]),
        (args, wrapped): (&[TermRef], Option<bool>),
    ) -> bool {
        let is_given = |i: &usize| !left.facts.contains(i) && left.by.iter().all(|(k, _)| k != i);
        let places: Vec<usize> = (left.first..args.len()).filter(is_given).collect();
        let Some((params, ..)) = self.written(name) else { return false };
        let (before, wide) = (self.passed, self.wide);
        let same = names.iter().all(|(i, n)| *n != "_" && places.get(*i).is_some_and(|k| params[*k].name == *n))
            && places.len() == given.len()
            && left.facts.iter().all(|i| self.proved(&args[*i]))
            && left.by.iter().all(|(i, what)| self.is_instance(what, &args[*i]))
            && self.first_by((name, left.first, wrapped), (given, &left.by), args)
            && given.iter().zip(&places).all(|(e, i)| self.same(e, &args[*i]));
        // A value was read through a refinement, or a literal is no `i64`: the text does not show the types that are left out.
        if same && left.first > 0 && (self.passed != before || self.wide != wide) {
            self.unsure.push(format!("the type that a call of `{name}` leaves out, which its arguments do not say"));
        }
        same
    }

    /// Whether those of the `first` arguments that a call of `name` leaves out which have a `by` are what the text says: what
    /// another argument shows, and the function of the instance where none does. `args` are those of the checked call without
    /// the ones for members, and `wrapped` is that of [`Short`].
    pub(crate) fn first_by(
        &mut self,
        (name, first, wrapped): (&str, usize, Option<bool>),
        (given, left): (&[&'p Expr<'s>], &[(usize, String)]),
        args: &[TermRef],
    ) -> bool {
        if first == 0 {
            return true;
        }
        // That of an instance has no parameter with a `by`.
        let Some((params, of_data, _)) = self.written(name) else { return matches!(self.all.made(name), Some((Made::Instance(..), _))) };
        let by: Vec<_> = params.iter().take(first).enumerate().filter_map(|(i, p)| Some((i, p.by.clone()?))).collect();
        by.into_iter().all(|(i, what)| {
            // An expected type can say what exists only for proofs. What runs is never read off that.
            // The parameters of a data type are none of what its constructors hold.
            let ghost = params[i].mult == Mult::Ghost || i < of_data;
            // Such a one changes nothing that a body does, and its type was checked. In a statement it is a part of what is said.
            let silent = ghost && self.inside.text.is_some();
            let note = || format!("the function that a call of `{name}` leaves out, which its text does not say");
            // One that is left out, too, shows nothing.
            let mut written = (first..params.len() - self.facts_of(name)).filter(|j| left.iter().all(|(k, _)| k != j));
            if written.any(|j| self.shows(&params[j].ty, params[i].name)) {
                // In the checked call those for members stand between the others.
                let places = self.written_places(name, self.parameters(name).unwrap_or(args.len()));
                let (Some(all), Some(at)) = (places.get(first), places.get(i)) else { return false };
                let by: Vec<usize> = left.iter().filter_map(|(k, _)| places.get(*k).copied()).collect();
                let call = Short { name, first: *all, given, by: &by, core: &args[first..], wrapped };
                let noted = self.unsure.len();
                let same = self.shows_left_out(&call, *at, &args[i], note);
                if silent {
                    self.unsure.truncate(noted);
                }
                return same;
            }
            if silent {
                return true;
            }
            if self.is_instance(&what, &args[i]) {
                return true;
            }
            if ghost {
                self.unsure.push(note());
            }
            ghost
        })
    }

    /// Whether the arguments `last`, facts at the end that a call of `name` leaves out, are proofs, and those for a parameter with a
    /// `by` what that says.
    pub(crate) fn last_facts(&mut self, name: &str, last: &[TermRef]) -> bool {
        let by: Vec<Option<String>> =
            self.written(name).map_or_else(Vec::new, |(params, ..)| params.iter().map(|p| p.by.clone()).collect());
        let from = by.len().saturating_sub(last.len());
        last.iter().enumerate().all(|(i, a)| match by.get(from + i).cloned().flatten() {
            Some(what) => self.is_instance(&what, a),
            None => self.proved(a),
        })
    }

    /// Whether one of the last `n` parameters of `name` has a `by`.
    pub(crate) fn has_by_at_end(&self, name: &str, n: usize) -> bool {
        self.written(name).is_some_and(|(params, ..)| params.iter().rev().take(n).any(|p| p.by.is_some()))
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
        let (head, args) = spine(t);
        if matches!(&*head, Term::Global { name, .. } if **name == *what) {
            return self.without_members(what, args).is_some();
        }
        let Some(of) = self.type_of_instance(what, t) else {
            self.unsure.push(format!("for which type a call takes `{what}`, which is not found in the types of its parameters"));
            return true;
        };
        self.is_member_value(t, &of, what)
    }

    /// The type for which `t` is the member `what`: the part of its type that stands where the member has the type parameter,
    /// `T` in `fn conv(n: i64, ref a: vec.Vec(T)) -> i64`.
    fn type_of_instance(&mut self, what: &str, t: &TermRef) -> Option<TermRef> {
        let n = self.parameters(what)?;
        let first = n.checked_sub(self.all.member(what)?.written().len().checked_sub(1)?)?;
        let (doms, ret) = self.parts_of(what, n)?;
        let mut ty = self.type_of(t)?;
        self.computing(&ty.clone(), None, |_, m, ctx| {
            for (j, part) in doms[first..].iter().chain([&ret]).enumerate() {
                let is_last = j + first == n;
                let whole = m.whnf(ctx, &ty).ok()?;
                let (dom, cod) = match &*whole {
                    _ if is_last => (ty.clone(), None),
                    Term::Pi { dom, cod, .. } => (dom.clone(), Some(cod.clone())),
                    _ => return None,
                };
                let plain = m.whnf(ctx, &dom).ok()?;
                let idx = u32::try_from(j + first - 1).ok()?;
                let found = [&dom, &plain].into_iter().find_map(|ty| at_variable(part, idx, ty, 0));
                if let Some((of, inside)) = found {
                    return m.outside(of, u32::try_from(inside + j).ok()?).ok()?;
                }
                ctx.e.push(Entry { name: "_".into(), ty: dom, mult: Mult::Many, def: None });
                ty = cod?;
            }
            None
        })?
    }
}
