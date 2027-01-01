//! Which members a function of an instance gets (docs/LANGUAGE.md 5.14).
//!
//! The parser gives each function of `instance I(P(A: Own)) where A: I { .. }`, and the default of a member, a
//! parameter for every member that is asked for. Most need few of them, and each that is passed is written out with
//! all that it gets itself, so with two functions that do not use each other the terms would double with each level of
//! a nested type. So such a function is checked as it stands first, which says what it uses, and then without the
//! parameters that it does not use. What is declared is the second one, checked like any other function: that a parameter
//! is not needed is a guess that nothing rests on. If the check fails, the function keeps all.

use std::cell::RefCell;
use std::rc::Rc;

use vow_core::{Decl, Diag, FnDecl, Term, TermRef};

use crate::globals::Globals;
use crate::instances::{asked, instance, is_member_name, mark, short_law};
use crate::term_util::{has_var, map_free, map_terms, mk, spine, walk};
use crate::value::{Budget, STEP_LIMIT};
use crate::{unfold_name, Env};

/// What the parameters of a function are used by.
struct Uses<'a> {
    g: &'a Globals,
    f: &'a FnDecl,
    /// `(a, b)`: when the parameter `a` is needed, `b` is; `None` stands for the function itself.
    uses: Vec<(Option<usize>, usize)>,
    /// The types and members that were looked at for a parameter, and below how many binders: a variable that stands in two places is one
    /// term and can be two variables.
    seen: Vec<(Option<usize>, TermRef, usize, String)>,
    /// There is a type that is no variable and no type with a name: everything could be needed.
    unclear: bool,
}

impl Uses<'_> {
    fn hidden(&self, i: usize) -> bool {
        self.f.params.get(i).is_some_and(|p| asked(&p.name).is_some())
    }

    /// `t` without what calls of the function itself have for members. That is used only if the parameter is, so it is put
    /// into `own`: the number of the parameter, the argument, and the binders around it.
    fn apart(&self, t: &TermRef, depth: usize, own: &RefCell<Vec<(usize, TermRef, usize)>>) -> TermRef {
        map_terms(t, 0, &|t, k| {
            let (Term::Global { name, .. }, args) = spine(t) else { return None };
            if args.is_empty() || *name != self.f.name {
                return None;
            }
            let here = depth + k as usize;
            let mut out = mk(head_of(t).clone());
            for (i, (a, span)) in args.into_iter().enumerate() {
                let arg = if self.hidden(i) {
                    own.borrow_mut().push((i, a.clone(), here));
                    mk(Term::LeftOut { span })
                } else {
                    self.apart(a, here, own)
                };
                out = mk(Term::App { fun: out, arg, span });
            }
            Some(out)
        })
    }

    /// What `t`, below `depth` binders, uses for `by`.
    fn term(&mut self, t: &TermRef, depth: usize, by: Option<usize>) {
        let own = RefCell::default();
        let t = self.apart(t, depth, &own);
        let mut laws = Vec::new();
        let (mut uses, me) = (Vec::new(), &*self);
        walk(&t, 0, &mut |t, k| {
            let here = depth + k as usize;
            match t {
                Term::Var { idx, .. } => uses.extend(here.checked_sub(*idx as usize + 1).filter(|l| me.hidden(*l)).map(|l| (by, l))),
                Term::Field { .. } => {
                    laws.extend(short_law(t).map(|(name, _, args)| (name.clone(), args.into_iter().cloned().collect::<Vec<_>>(), here)));
                }
                _ => {}
            }
        });
        self.uses.extend(uses);
        for (name, args, depth) in laws {
            self.call(&name, &args, depth, by);
        }
        for (i, a, depth) in own.into_inner() {
            self.term(&a, depth, Some(i));
        }
    }

    /// What the function `name` of an instance gets when the parameters of its type are `args`.
    fn call(&mut self, name: &str, args: &[TermRef], depth: usize, by: Option<usize>) {
        let g = self.g;
        let f = g.get(name).and_then(|g| g.decl.as_deref()).and_then(|d| d.fns().find(|f| *f.name == *name));
        let Some(f) = f else {
            self.unclear = true;
            return;
        };
        let (mut args, mut last) = (args.iter(), None);
        for (i, p) in f.params.iter().enumerate() {
            let (Some(member), Some(of)) = (asked(&p.name), last) else {
                last = args.next();
                if last.is_none() {
                    return;
                }
                continue;
            };
            let by = if *f.name == *self.f.name { Some(i) } else { by };
            self.member(of, member, depth, by);
        }
    }

    /// The member `member` of the type `of`.
    fn member(&mut self, of: &TermRef, member: &str, depth: usize, by: Option<usize>) {
        if self.seen.iter().any(|(b, t, d, m)| *b == by && Rc::ptr_eq(t, of) && *d == depth && m == member) {
            return;
        }
        self.seen.push((by, of.clone(), depth, member.to_string()));
        match spine(of) {
            (Term::Var { idx, .. }, args) if args.is_empty() => {
                let params = &self.f.params;
                let level = depth.checked_sub(*idx as usize + 1).filter(|l| *l < params.len());
                let name = level.map(|l| format!("{}.{member}", params[l].name));
                match level.zip(name).and_then(|(l, n)| (l + 1..params.len()).find(|k| *params[*k].name == *n)) {
                    Some(i) => self.uses.push((by, i)),
                    None => self.unclear = true,
                }
            }
            (Term::Global { name, .. }, args) => match instance(self.g, name, member) {
                Some(f) => {
                    let args: Vec<TermRef> = args.into_iter().map(|(a, _)| a.clone()).collect();
                    self.call(&f, &args, depth, by);
                }
                None => self.unclear = true,
            },
            _ => self.unclear = true,
        }
    }
}

/// The parameters for members that `f`, elaborated, does not use. With `proofs` all laws count as used: `auto` finds
/// them by itself.
fn unused(g: &Globals, f: &FnDecl, proofs: bool) -> Vec<usize> {
    let n = f.params.len();
    let mut u = Uses { g, f, uses: Vec::new(), seen: Vec::new(), unclear: false };
    for (i, p) in f.params.iter().enumerate() {
        let by = Some(i).filter(|i| u.hidden(*i));
        u.term(&p.ty, i, by);
        if by.is_some() && proofs && p.mult == vow_core::Mult::Ghost {
            u.uses.push((None, i));
        }
    }
    for t in [Some(&f.ret), Some(&f.body), f.decreases.as_ref()].into_iter().flatten() {
        u.term(t, n, None);
    }
    if u.unclear {
        return Vec::new();
    }
    let mut needed = vec![false; n];
    loop {
        let new = u.uses.iter().find(|(by, i)| !needed[*i] && by.is_none_or(|b| needed[b]));
        let Some((_, i)) = new else { break };
        needed[*i] = true;
    }
    (0..n).filter(|i| u.hidden(*i) && !needed[*i]).collect()
}

/// `f`, as the parser gives it, without the parameters `less`, which nothing in it mentions.
fn without(f: &FnDecl, less: &[usize]) -> FnDecl {
    // In scope of the first `n` parameters.
    let below = |t: &TermRef, n: usize| {
        map_free(t, 0, &|j| {
            let gone = less.iter().filter(|i| **i < n && n - 1 - **i < j as usize).count();
            j - u32::try_from(gone).unwrap_or(0)
        })
    };
    let n = f.params.len();
    let kept = f.params.iter().enumerate().filter(|(i, _)| !less.contains(i));
    FnDecl {
        params: kept.map(|(i, p)| vow_core::Param { ty: below(&p.ty, i), ..p.clone() }).collect(),
        ret: below(&f.ret, n),
        body: below(&f.body, n),
        decreases: f.decreases.as_ref().map(|t| below(t, n)),
        ..f.clone()
    }
}

/// `t` without the marks for members that the function called does not get. `own` is the function that `t` belongs to.
fn call_less(g: &Globals, own: &FnDecl, t: &TermRef) -> TermRef {
    map_terms(t, 0, &|t, _| {
        let (Term::Global { name, .. }, args) = spine(t) else { return None };
        if args.is_empty() || !args.iter().any(|(a, _)| mark(a).is_some()) {
            return None;
        }
        let params = if *name == own.name {
            &own.params
        } else {
            let f = g.get(name)?.decl.as_deref()?.fns().find(|f| f.name == *name)?;
            f.member.as_ref()?;
            &f.params
        };
        let mut params = params.iter().peekable();
        let mut out = mk(head_of(t).clone());
        for (a, span) in args {
            match (mark(a), params.peek()) {
                (Some(member), p) if p.and_then(|p| asked(&p.name)) != Some(&**member) => continue,
                _ => params.next(),
            };
            out = mk(Term::App { fun: out, arg: call_less(g, own, a), span });
        }
        Some(out)
    })
}

fn head_of(mut t: &Term) -> &Term {
    while let Term::App { fun, .. } = t {
        t = fun;
    }
    t
}

/// `decl` with calls that give each function the members that it gets, and no others.
pub(crate) fn marks_that_fit(g: &Globals, decl: &Decl) -> Decl {
    let less = |f: &FnDecl| {
        let t = |t: &TermRef| call_less(g, f, t);
        FnDecl {
            params: f.params.iter().map(|p| vow_core::Param { ty: t(&p.ty), ..p.clone() }).collect(),
            ret: t(&f.ret),
            body: t(&f.body),
            decreases: f.decreases.as_ref().map(t),
            ..f.clone()
        }
    };
    match decl {
        Decl::Fn(f) => Decl::Fn(less(f)),
        Decl::Rec(r) => Decl::Rec(vow_core::RecDecl { first: less(&r.first), rest: r.rest.iter().map(less).collect(), span: r.span }),
        _ => decl.clone(),
    }
}

/// Whether an argument after the first `m` of a call of `name`, the function that stands for a member, has a type that
/// mentions the parameter `k`, one of these.
pub(crate) fn mentions(g: &Globals, name: &str, m: usize, k: usize) -> bool {
    let f = g.get(name).and_then(|g| g.decl.as_deref()).and_then(|d| d.fns().find(|f| *f.name == *name));
    f.is_none_or(|f| f.params.iter().enumerate().skip(m).any(|(i, p)| u32::try_from(i - 1 - k).is_ok_and(|idx| has_var(&p.ty, idx))))
}

/// Whether the type of what `name`, the function that stands for a member, has behind its members mentions the parameter
/// `k`, one of these.
pub(crate) fn in_type(g: &Globals, name: &str, k: usize) -> bool {
    let f = g.get(name).and_then(|g| g.decl.as_deref()).and_then(|d| d.fns().find(|f| *f.name == *name));
    f.is_none_or(|f| {
        let m = 1 + f.params.iter().skip(1).take_while(|p| asked(&p.name).is_some()).count();
        mentions(g, name, m, k) || u32::try_from(f.params.len() - 1 - k).is_ok_and(|idx| has_var(&f.ret, idx))
    })
}

/// Whether `f` is a function whose members are looked at: one of an instance or a default, that gets some.
pub(crate) fn gets_members(f: &FnDecl) -> bool {
    f.member.is_some() && f.params.iter().any(|p| asked(&p.name).is_some_and(is_member_name))
}

impl Env {
    /// [`Env::check_fn`] of a function for which [`gets_members`] holds, with the members that it needs.
    pub(crate) fn check_with_members(&mut self, f: &FnDecl) -> Result<Decl, Vec<Diag>> {
        let lemma = unfold_name(&f.name);
        let taken = self.globals.contains_key(&lemma);
        let forget = |env: &mut Env| {
            env.globals.remove(&f.name);
            if !taken {
                env.globals.remove(&lemma);
                env.derived.remove(&*lemma);
            }
        };
        // Nothing is noted of what may not stay.
        let (watch, finds) = (self.watch.take(), self.finds.take());
        let attempt = |env: &mut Env, f: &FnDecl| {
            env.budget = Budget::watching(STEP_LIMIT, None, None);
            let r = env.check_fn(f);
            r.and_then(|d| env.within_budget(f.span).map(|()| d))
        };
        let mut done = attempt(self, f);
        let mut last = f.clone();
        if let Ok(Decl::Fn(whole)) = &done {
            let mut tries = vec![unused(&self.globals, whole, false), unused(&self.globals, whole, true)];
            tries.dedup();
            tries.retain(|less| !less.is_empty());
            let fewer = tries.iter().find_map(|less| {
                let Decl::Fn(new) = marks_that_fit(&self.globals, &Decl::Fn(without(f, less))) else { return None };
                forget(self);
                attempt(self, &new).ok().map(|d| (d, new))
            });
            if let Some((d, new)) = fewer {
                (done, last) = (Ok(d), new);
            } else if !tries.is_empty() {
                forget(self);
                done = attempt(self, f);
            }
        }
        let watched = watch.is_some() || finds.is_some();
        (self.watch, self.finds) = (watch, finds);
        if watched {
            forget(self);
            self.budget = Budget::watching(STEP_LIMIT, self.watch.clone(), self.finds.clone());
            done = self.check_fn(&last);
        }
        done
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::term_util::{global, var};
    use vow_core::{Ends, FnKind, Mult, Param, Span};

    /// One variable below three binders and below four is two parameters, also if it is one term. Both members are used.
    #[test]
    fn one_term_in_two_places_is_two_variables() {
        let param = |name: &str| Param { name: name.into(), ty: global("T"), mult: Mult::Many, span: Span::NONE };
        let f = FnDecl {
            kind: FnKind::Total,
            name: "f".into(),
            params: ["A", "B", "A.size", "B.size"].map(param).into(),
            ret: global("T"),
            lends: Default::default(),
            body: global("T"),
            export: false,
            compile: false,
            constant: false,
            decreases: None,
            ends: Ends::Unsaid,
            member: None,
            assumes: Vec::new(),
            limits: Vec::new(),
            span: Span::NONE,
        };
        let g = Globals::default();
        let mut u = Uses { g: &g, f: &f, uses: Vec::new(), seen: Vec::new(), unclear: false };
        let of = var(3);
        for depth in [4, 5, 4, 5] {
            u.member(&of, "size", depth, None);
        }
        assert_eq!((u.uses, u.unclear), (vec![(None, 2), (None, 3)], false));
    }
}
