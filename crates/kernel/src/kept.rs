//! Rule 9 of LANGUAGE.md 7.2 for what a function is given and keeps. A function that borrows is there for the call that it is an argument
//! of. Who is called could put it into a `fun.Proc`, hand it to a thread or send it into a channel, and its type does not show that.
//!
//! So each declaration says which functions it may not be given (`FnDecl::limits`), and this finds the least list. It walks through an
//! elaborated body and knows of each function in it whether it *borrows*, whether it *keeps* what it is given, whether it *lends*, which is
//! to give a function that borrows to one that it is given, and whether it *gives on* one that keeps ([`Does`]). Of a parameter nobody knows
//! that here. So what is known of a function is a set of reasons ([`Why`]). Wherever one that borrows or lends could meet one that keeps or
//! gives on, the reasons say for which arguments that would be so, and these go into the list. What a call gives can be what was given to it, and has all that is known of that,
//! as far as its type allows it. What is stored may have none of these, so nothing that is read from somewhere has.
//!
//! docs/internals/hidden.md has the rules and why they are enough.

use std::borrow::Cow;
use std::cell::OnceCell;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::rc::Rc;

use vow_core::{Decl, Diag, Does, FnDecl, Limit, Mult, Name, NoFunction, Not, Nth, Param, Run, Span, Term, TermRef, With};
use vow_linear::codes::E_HOLDER_KEPT;

use crate::check::{Checker, Ctx};
use crate::globals::{Globals, Kind};
use crate::hidden::Claim;
use crate::scope::{self, Ty};
use crate::term_util::{for_children, has_loop, has_var, spine};
use crate::value::{vbad, vvar, Val, V};
use crate::{gave_up, Env};

/// Behind this one the parameters of a function are not told apart, and a parameter for which there are more conditions than that has none.
const MOST: u32 = 64;

/// Parameter `n`, and with `on` all behind it.
pub(crate) fn nth(n: usize, on: bool) -> Nth {
    match u32::try_from(n) {
        Ok(n) if n < MOST => Nth { n, on },
        _ => Nth { n: MOST, on: true },
    }
}

const ANY: Nth = Nth::ANY;

/// Whether one parameter can be meant by both.
fn meets(a: Nth, b: Nth) -> bool {
    a.n == b.n || a.on && a.n < b.n || b.on && b.n < a.n
}

/// Whether `a` means all that `b` does.
pub(crate) fn covers(a: Nth, b: Nth) -> bool {
    a == b || a.on && a.n <= b.n
}

/// Whether what may not be `a` may not be `b` either.
pub(crate) fn forbids(a: Not, b: Not) -> bool {
    a.does == b.does && covers(a.at, b.at) && covers(a.of, b.of)
}

/// Whether `a` is so wherever `b` is.
pub(crate) fn follows(a: Option<With>, b: Option<With>) -> bool {
    match (a, b) {
        (None, _) => true,
        (Some(With::Also(x, a)), Some(With::Also(y, b))) => x == y && forbids(a, b),
        _ => a == b,
    }
}

/// What is left of it for a function that was given its first `k` arguments.
fn behind(a: Nth, k: usize) -> Option<Nth> {
    match (a.n as usize).checked_sub(k) {
        None if !a.on => None,
        n => Some(nth(n.unwrap_or(0), a.on)),
    }
}

/// The same parameter of a function that has `k` more before it.
fn ahead(a: Nth, k: usize) -> Nth {
    nth(a.n as usize + k, a.on)
}

/// How much a function has to take for what may be known of it: one that borrows is any, one that keeps takes a function, one that lends
/// takes one of these, and one that gives on what keeps takes one of these.
const BORROWS: usize = 0;
const KEEPS: usize = 1;
const LENDS: usize = 2;
const GIVES: usize = 3;

fn depth(does: Does) -> usize {
    match does {
        Does::Borrow => BORROWS,
        Does::Keep => KEEPS,
        Does::Lend | Does::Hand => LENDS,
        Does::Give => GIVES,
    }
}

/// Two meet if one of these brings something and the other one keeps it.
fn brings(does: Does) -> bool {
    matches!(does, Does::Borrow | Does::Lend)
}

/// What a function does with its parameter `at` if that may not be `not`.
fn against(not: Not, at: Nth) -> Not {
    match not.does {
        Does::Borrow => Not::keep(at),
        Does::Keep | Does::Give => Not { does: Does::Lend, at, of: not.at },
        Does::Lend => Not { does: Does::Give, at, of: not.at },
        // Only a declaration asks that of a parameter, and never of one that is still to come.
        Does::Hand => Not { does: Does::Give, at, of: ANY },
    }
}

/// Why something is known of a function.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct Why {
    /// If this is so of what is given for the parameter at this level; if there is none, it is so whatever the parameters are.
    given: Option<(usize, Not)>,
    /// And only if the type given for this parameter of the declaration is that of a function.
    only: Option<u32>,
}

const SURE: Why = Why { given: None, only: None };

impl Why {
    fn given(level: usize, not: Not) -> Why {
        Why { given: Some((level, not)), only: None }
    }

    /// The same, if `only` is so too. One condition is enough to know: with fewer it is refused more often, not less.
    fn and(self, only: Option<u32>) -> Why {
        Why { only: self.only.or(only), ..self }
    }

    /// The same, if `other` is so too. If both are of something that is given, this one is enough.
    fn or_else(self, other: Why) -> Why {
        Why { given: self.given.or(other.given), only: self.only.or(other.only) }
    }
}

type Reasons = BTreeSet<Why>;

/// The least of all that are `does`.
fn first_of(does: Does) -> (Not, Why) {
    let least = Nth { n: 0, on: false };
    (Not { does, at: least, of: least }, SURE)
}

/// Which two of the first `n` parameters of a function it brings together: what the first one borrows could be kept by the second one.
#[derive(Clone, Default)]
struct Hands {
    n: usize,
    pairs: BTreeSet<(Nth, Nth, Why)>,
}

/// What is known of a function.
#[derive(Clone, Default)]
struct Known {
    /// What it is and does, but for [`Does::Hand`].
    all: BTreeSet<(Not, Why)>,
    /// `None` if nobody knows. It is not in `all`, because it does not go along with what the function is given to or stored in.
    hands: Option<Hands>,
    /// It is what was given for the parameter at this level, and nothing else.
    me: Option<usize>,
    /// A variable that it borrows, for messages.
    of: Option<Name>,
}

impl Known {
    fn nothing(&self) -> bool {
        self.all.is_empty()
    }

    fn add(&mut self, other: &Known) {
        self.all.extend(&other.all);
        self.me = self.me.filter(|_| self.me == other.me);
        match (&mut self.hands, &other.hands) {
            (Some(a), Some(b)) if a.n == b.n => a.pairs.extend(&b.pairs),
            (a, _) => *a = None,
        }
        if self.of.is_none() {
            self.of.clone_from(&other.of);
        }
    }

    fn all_that(&self, does: Does) -> impl Iterator<Item = &(Not, Why)> {
        self.all.range(first_of(does)..).take_while(move |(n, _)| n.does == does)
    }

    /// Why it is or does `what`.
    fn is(&self, what: Not) -> Reasons {
        let all = self.all_that(what.does).filter(|(n, _)| meets(n.at, what.at) && meets(n.of, what.of));
        all.map(|(_, w)| match w.given {
            // Of this one nobody needs to know more than what is asked.
            Some((l, n)) if self.me == Some(l) && n.of == ANY => Why { given: Some((l, Not { of: what.of, ..n })), ..*w },
            _ => *w,
        })
        .collect()
    }

    /// Why it brings or keeps anything.
    fn any(&self, bringing: bool) -> Reasons {
        self.all.iter().filter(|(n, _)| brings(n.does) == bringing).map(|(_, w)| *w).collect()
    }

    /// Why it brings together what it is given for `i` and for `j`. `None`: it has to be expected. `params`: of the declaration.
    fn together(&self, params: usize, i: Nth, j: Nth) -> Option<Reasons> {
        if let Some(l) = self.me {
            return (l < params).then(|| [Why::given(l, Not { does: Does::Hand, at: i, of: j })].into());
        }
        let hands = self.hands.as_ref().filter(|h| [i, j].iter().all(|p| !p.on && (p.n as usize) < h.n))?;
        Some(hands.pairs.iter().filter(|(a, b, _)| meets(*a, i) && meets(*b, j)).map(|(_, _, w)| *w).collect())
    }

    /// Without what is sure to borrow. That is refused by another rule where it could get to what it was not given to (`vow-linear`,
    /// returned.rs).
    fn unsure(&self) -> Reasons {
        self.all_that(Does::Borrow).map(|(_, b)| *b).filter(|b| *b != SURE).collect()
    }

    /// What something has that took part in this or got it: it can be this one, or one that gives this one to what it is given.
    fn carried(&self) -> BTreeSet<(Not, Why)> {
        let any = |does| Not { does, at: ANY, of: ANY };
        let of = |(n, w): &(Not, Why)| match n.does {
            Does::Borrow => [(Not::BORROW, *w), (any(Does::Lend), *w)],
            Does::Lend => [(any(Does::Lend), *w); 2],
            _ => [(any(Does::Keep), *w), (any(Does::Give), *w)],
        };
        self.all.iter().filter(|a| **a != (Not::BORROW, SURE)).flat_map(of).collect()
    }
}

struct Bound<'a> {
    name: &'a Name,
    mult: Mult,
    ty: Ty<'a>,
    /// The value of a `let` that may be unfolded.
    val: Option<&'a TermRef>,
    known: Rc<Known>,
    /// For which reasons it is a function of each depth, from [`BORROWS`] to [`GIVES`].
    is: [OnceCell<Reasons>; 4],
}

/// A lambda that is walked through.
struct Around {
    /// The level of its first parameter.
    base: usize,
    known: Known,
    /// Which two of its parameters it brings together.
    pairs: BTreeSet<(Nth, Nth, Why)>,
    /// What was looked at by [`Walk::meet_if`] in it.
    met: BTreeSet<(Reasons, Reasons, Reasons)>,
}

/// What was found in one body.
#[derive(Default)]
struct Found {
    limits: BTreeMap<(u32, Not, Option<With>), Span>,
    claims: BTreeMap<u32, Claim>,
    diags: Vec<Diag>,
    /// The declarations that it calls, or gives to others.
    calls: BTreeSet<Name>,
}

/// The lists of the members of a group so far.
type Lists = HashMap<Name, Vec<Limit>>;

/// The arguments of a call, and where each is.
type Args<'s, 'a> = &'s [(&'a TermRef, Span)];

/// The parameters of what is called, each with its type if that is written down.
type Params<'t> = Vec<(Mult, Option<&'t TermRef>)>;

struct Walk<'a, 'g> {
    ck: Checker<'g>,
    lists: &'a Lists,
    scope: Vec<Bound<'a>>,
    /// As much of the scope as somebody asked for.
    ctx: Ctx,
    around: Vec<Around>,
    /// For each loop how its variables are passed, and what is known of its value.
    loops: Vec<(Vec<Mult>, Option<Rc<Known>>)>,
    found: Found,
}

/// What is called.
enum Callee<'e> {
    /// A declaration with a body, and its list.
    Checked(&'e [Param], &'e TermRef, &'e [Limit]),
    /// Something else with these parameters, of which nothing is known.
    Other(Params<'e>),
    /// A type, which does not run.
    Type,
}

/// What has no body keeps the functions that it is given, or could. Only these do not: they call them and are done with them before they
/// return, or give them to a function that was stored, which keeps nothing. (`task.threads` waits for its threads.)
const CALLS: [&str; 3] = ["fun.call", "fun.run", "task.threads"];

/// Variables that stand for what nobody knows are at levels from here on, behind all that are bound.
const UNKNOWN: usize = 1 << 24;

/// Whether what has the type `ty` may be a function, as far as it is written out: one of this depth, so that with
/// [`KEEPS`] it takes a function, or may have more parameters than it shows.
fn may_be_function(g: &Globals, ty: &Term, deep: usize) -> bool {
    match ty {
        Term::Pi { .. } if deep == 0 => true,
        Term::Pi { mult, dom, cod, .. } => {
            let more = if let Term::Pi { .. } = &**cod { may_be_function(g, cod, deep) } else { may_be_function(g, after(cod), BORROWS) };
            more || *mult != Mult::Ghost && may_be_function(g, dom, deep - 1)
        }
        Term::Eq { .. } | Term::Type { .. } | Term::Own { .. } => false,
        _ => match spine(ty).0 {
            Term::Global { name, .. } => match g.get(name) {
                Some(of) => !matches!(
                    (&of.kind, of.decl.as_deref()),
                    (Kind::Data { .. }, _) | (Kind::Opaque, None | Some(Decl::Data(_) | Decl::TypeConst(_)))
                ),
                None => true,
            },
            _ => true,
        },
    }
}

/// How each parameter that the type `ty` shows is passed, with its type, and what comes after them.
fn arrows(mut ty: &Term) -> (Vec<(Mult, Option<&TermRef>)>, &Term) {
    let mut all = Vec::new();
    while let Term::Pi { mult, dom, cod, .. } = ty {
        all.push((*mult, Some(dom)));
        ty = cod;
    }
    (all, ty)
}

impl Found {
    /// Whether this may not be given in any case.
    fn has(&self, (param, not): (usize, Not)) -> bool {
        self.limits.contains_key(&(level(param), not, None))
    }

    fn limit(&mut self, (param, not): (usize, Not), with: Option<With>, at: Span) {
        let key = (level(param), not, with);
        if self.has((param, not)) || self.limits.contains_key(&key) {
            return;
        }
        let before: Vec<_> = self.limits.range((key.0, not, None)..).map(|l| *l.0).take_while(|l| (l.0, l.1) == (key.0, not)).collect();
        if with.is_some() && before.len() < MOST as usize {
            self.limits.insert(key, at);
            return;
        }
        before.iter().for_each(|l| _ = self.limits.remove(l));
        self.limits.insert((key.0, not, None), at);
    }

    /// The list, without what follows from the rest of it.
    fn list(&self) -> Vec<Limit> {
        let of_one = |param: u32| self.limits.range((param, first_of(Does::Borrow).0, None)..).take_while(move |l| l.0 .0 == param);
        let said = |l: &(u32, Not, Option<With>)| of_one(l.0).any(|(m, _)| m != l && forbids(m.1, l.1) && follows(m.2, l.2));
        self.limits
            .iter()
            .filter(|(l, _)| !said(l))
            .map(|((param, not, with), at)| Limit { param: *param, not: *not, with: *with, at: *at })
            .collect()
    }
}

/// The number of a parameter of a declaration.
fn level(l: usize) -> u32 {
    u32::try_from(l).unwrap_or(u32::MAX)
}

impl<'a, 'g> Walk<'a, 'g> {
    // ----- what is in scope -----------------------------------------------------------------

    fn bind(&mut self, name: &'a Name, mult: Mult, ty: Ty<'a>, val: Option<&'a TermRef>, known: Rc<Known>) {
        self.scope.push(Bound { name, mult, ty, val, known, is: Default::default() });
    }

    /// Binds a parameter of the declaration or of a lambda. Of what may be a function it is not known what it is.
    fn parameter(&mut self, name: &'a Name, mult: Mult, ty: &'a TermRef) {
        let (l, g) = (self.scope.len(), self.ck.ev.g);
        let mut known = Known::default();
        if mult != Mult::Ghost && may_be_function(g, ty, BORROWS) {
            let mut may = |not: Not| _ = known.all.insert((not, Why::given(l, not)));
            let of = |does, at| Not { does, at, of: ANY };
            may(Not::BORROW);
            let (params, ret) = arrows(ty);
            for (i, dom) in params.iter().enumerate().filter(|(_, p)| p.0 != Mult::Ghost).filter_map(|(i, p)| Some((nth(i, false), p.1?))) {
                for (does, deep) in [(Does::Keep, BORROWS), (Does::Lend, KEEPS), (Does::Give, LENDS)] {
                    if may_be_function(g, dom, deep) {
                        may(of(does, i));
                    }
                }
            }
            // It may have more that it does not show.
            if may_be_function(g, after(ret), BORROWS) {
                [Does::Keep, Does::Lend, Does::Give].iter().for_each(|does| may(of(*does, nth(params.len(), true))));
            }
            known.me = Some(l);
        }
        self.bind(name, mult, Ty::Written(ty), None, Rc::new(known));
    }

    /// Binds what is read from somewhere. If it is a function, nothing has to be known of it.
    fn read(&mut self, name: &'a Name, mult: Mult, ty: Ty<'a>) {
        self.bind(name, mult, ty, None, Rc::default());
    }

    fn back_to(&mut self, n: usize) {
        self.scope.truncate(n);
        if self.ctx.depth() > n {
            self.ctx.pop(self.ctx.depth() - n);
        }
    }

    /// Gives the first `n` variables to the type checker.
    fn context(&mut self, n: usize) {
        for l in self.ctx.depth()..n {
            let b = &self.scope[l];
            scope::bind(&self.ck, &mut self.ctx, b.name, b.mult, b.ty, b.val.map(|v| &**v));
        }
    }

    /// The reasons for which the variable `l` is a function of this depth.
    fn is(&mut self, l: usize, deep: usize) -> Reasons {
        if self.scope[l].is[deep].get().is_none() {
            self.context(l + 1);
            let why = self.could_be(&self.ctx.tys[l].clone(), deep);
            let _ = self.scope[l].is[deep].set(why);
        }
        self.scope[l].is[deep].get().cloned().unwrap_or_else(sure)
    }

    /// The same for something of the type `ty`.
    fn could_be(&self, ty: &V, deep: usize) -> Reasons {
        let mut ty = ty.clone();
        let Val::Pi(..) = &*ty else { return self.if_function(&ty) };
        if deep == BORROWS {
            return sure();
        }
        let (mut why, mut level) = (Reasons::new(), self.scope.len() + UNKNOWN);
        while let Val::Pi(mult, _, dom, c) = &*ty.clone() {
            if *mult != Mult::Ghost {
                why.extend(self.could_be(dom, deep - 1));
            }
            ty = scope::unmarked(self.ck.ev.inst(c, vvar(level)));
            level += 1;
        }
        // It may have more parameters than one sees.
        why.extend(self.if_function(&ty));
        why
    }

    /// The reasons for which the type `ty` is that of a function.
    fn if_function(&self, ty: &V) -> Reasons {
        match self.ck.needs(&self.ctx, ty, NoFunction::Itself) {
            Some(of) => of.into_iter().map(|t| SURE.and(Some(t))).collect(),
            None => sure(),
        }
    }

    /// The type of `head` and of what it gives for the first `n` of `args`; for more parameters than that it gets variables. With it the
    /// types of the parameters for which `wanted` says so.
    fn types(&mut self, head: &Term, args: Args<'_, 'a>, n: usize, wanted: &dyn Fn(usize) -> bool) -> Option<(V, Vec<(usize, V)>)> {
        let d = self.scope.len();
        self.context(d);
        let ev = &self.ck.ev;
        let mut ty = match head {
            Term::Global { name, .. } => ev.g.get(name)?.ty.clone(),
            Term::Var { idx, .. } => self.ctx.tys.get(d.checked_sub(*idx as usize + 1)?)?.clone(),
            _ => return None,
        };
        let mut all = Vec::new();
        for i in 0..n {
            let Val::Pi(_, _, dom, c) = &*ty.clone() else { return None };
            if wanted(i) {
                all.push((i, dom.clone()));
            }
            let arg = match args.get(i) {
                Some((a, _)) if has_var(&c.body, 0) => ev.eval(&self.ctx.env, a),
                Some(_) => vbad(),
                None => vvar(d + UNKNOWN + i),
            };
            ty = ev.inst(c, arg);
        }
        Some((scope::unmarked(ty), all))
    }

    /// What is known of the global `name`.
    fn callee(&self, name: &str) -> Callee<'a>
    where
        'g: 'a,
    {
        let g: &'g Globals = self.ck.ev.g;
        let Some(global) = g.get(name) else { return Callee::Other(Vec::new()) };
        let other = |ps: &'g [Param]| ps.iter().map(|p| (p.mult, Some(&p.ty))).collect::<Vec<_>>();
        match (&global.kind, global.decl.as_deref()) {
            (Kind::Data { .. } | Kind::Opaque, _) => Callee::Type,
            (Kind::Fn { .. } | Kind::Proc { .. }, Some(Decl::Extern(e))) if CALLS.contains(&name) => {
                Callee::Checked(&e.params, &e.ret, &[])
            }
            (Kind::Fn { .. } | Kind::Proc { .. }, Some(Decl::Extern(e))) => Callee::Other(other(&e.params)),
            (Kind::Fn { .. } | Kind::Proc { .. }, Some(d)) => match d.fns().find(|f| *f.name == *name) {
                Some(f) => Callee::Checked(&f.params, &f.ret, self.lists.get(name).map_or(&f.limits[..], |l| l)),
                None => Callee::Other(Vec::new()),
            },
            (Kind::Ctor { bare, params, .. }, Some(Decl::Data(d))) => {
                let fields = d.ctors.iter().find(|c| c.name == *bare).map_or(&[][..], |c| &c.fields);
                Callee::Other([vec![(Mult::Ghost, None); *params], other(fields)].concat())
            }
            (Kind::Builtin(op), _) => Callee::Other(vec![(Mult::Many, None); op.arity()]),
            _ => Callee::Other(Vec::new()),
        }
    }

    // ----- what meets what ------------------------------------------------------------------

    /// What brings something for the reasons `bs` could be given to what keeps it for the reasons `ks`. `say` is for the message if that is
    /// so whatever the parameters are.
    fn meet(&mut self, bs: &Reasons, ks: &Reasons, at: Span, say: &dyn Fn() -> Diag) {
        self.meet_if(bs, ks, &sure(), at, say);
    }

    /// The same for two that are given to something that brings them together for the reasons `hs`. Each three of these reasons are looked at
    /// on their own, and what one says does not depend on what else there is. So the list is the least one in whatever order this is called.
    fn meet_if(&mut self, bs: &Reasons, ks: &Reasons, hs: &Reasons, at: Span, say: &dyn Fn() -> Diag) {
        if bs.is_empty() || ks.is_empty() || hs.is_empty() {
            return;
        }
        // The same ones come again and again in a lambda that calls something often.
        if bs.len() * ks.len() > 16 && !self.around.is_empty() && self.charge(bs.len() + ks.len() + hs.len()) {
            let all = (bs.clone(), ks.clone(), hs.clone());
            if !self.around.last_mut().is_some_and(|a| a.met.insert(all)) && ![bs, ks, hs].iter().all(|r| r.contains(&SURE)) {
                return;
            }
        }
        let (mut bs, mut ks) = (Cow::Borrowed(bs), Cow::Borrowed(ks));
        for i in (0..self.around.len()).rev() {
            // The innermost lambda of which something is a parameter. Those come last. What brings two together is never one of these.
            let own = Why::given(self.around[i].base, first_of(Does::Borrow).0);
            let (own_b, own_k) = (bs.range(own..).next().is_some(), ks.range(own..).next().is_some());
            if own_b || own_k {
                let (mut b, mut k) = (bs.into_owned(), ks.into_owned());
                let (b_, k_) = (b.split_off(&own), k.split_off(&own));
                self.meet_inside(i, (&b_, &b), (&k_, &k), hs);
                if b.is_empty() || k.is_empty() {
                    return;
                }
                (bs, ks) = (Cow::Owned(b), Cow::Owned(k));
            }
        }
        let mut wrong = false;
        for b in bs.iter() {
            'keeping: for k in ks.iter() {
                for h in hs {
                    if !self.charge(1) {
                        return;
                    }
                    let of_type = k.only.or(b.only).or(h.only);
                    let mut given = [b.given, k.given, h.given].into_iter().flatten();
                    let one = given.next();
                    // The same condition twice is one: something keeps if `f` brings two together, and `f` brings it to another one.
                    match (one, given.find(|g| Some(*g) != one), of_type) {
                        (None, _, None) => wrong = true,
                        (None, _, Some(t)) => _ = self.found.claims.entry(t).or_insert_with(|| Claim::of_type(t, at)),
                        // An entry has two conditions. Without the third one more is refused, not less.
                        (Some(one), Some((l, not)), _) => self.found.limit(one, Some(With::Also(level(l), not)), at),
                        (Some(one), None, _) => self.found.limit(one, of_type.map(With::Type), at),
                    }
                    // Then no other one says more.
                    if b.given.is_some_and(|b| self.found.has(b)) {
                        break 'keeping;
                    }
                }
            }
        }
        if wrong && self.found.diags.last().is_none_or(|d| d.span != at) {
            self.found.diags.push(say());
        }
    }

    /// The same where some are so because of a parameter of the lambda `i` around: then the lambda does something with what it is given.
    /// `own` and `rest`: the reasons that are of its parameters, and the others.
    fn meet_inside(&mut self, i: usize, (own_b, rest_b): (&Reasons, &Reasons), (own_k, rest_k): (&Reasons, &Reasons), hs: &Reasons) {
        let base = self.around[i].base;
        // What counts is only what may not be given for which parameter, and if that is a function of this kind.
        let short = |me: &mut Self, own: &Reasons| {
            me.charge(own.len());
            let all: BTreeSet<_> =
                own.iter().filter_map(|w| w.given.map(|(l, not)| (l, against(not, nth(l - base, false)), not.does, w.only))).collect();
            let with_types = all.into_iter().map(|(l, does, was, only)| {
                let when = if only.is_some() { [SURE.and(only)].into() } else { me.is(l, depth(was)) };
                (l, does, brings(was), when)
            });
            with_types.filter(|w| !w.3.is_empty()).collect::<Vec<_>>()
        };
        let (own_b, own_k) = (short(self, own_b), short(self, own_k));
        let pairs_of = own_b.len() * (rest_k.len() + own_k.len()) + own_k.len() * rest_b.len();
        if !self.charge(pairs_of * hs.len()) {
            return;
        }
        let Around { known, pairs, .. } = &mut self.around[i];
        for (own, rest) in [(&own_b, rest_k), (&own_k, rest_b)] {
            let rest: Reasons = rest.iter().flat_map(|r| hs.iter().map(|h| r.or_else(*h))).collect();
            for (_, does, _, when) in own {
                known.all.extend(rest.iter().flat_map(|r| when.iter().map(|w| (*does, r.and(w.only)))));
            }
        }
        for (l, does, brings_b, when) in &own_b {
            for (m, _, brings_k, when_k) in &own_k {
                let types = when.iter().flat_map(|w| when_k.iter().map(|k| w.only.or(k.only)));
                let why = types.flat_map(|t| hs.iter().map(move |h| SURE.and(t).or_else(*h)));
                let (x, y) = (nth(l - base, false), nth(m - base, false));
                // Who calls it must not give it both. If one parameter is both, or both are of one kind, the first one is enough.
                match (brings_b, brings_k) {
                    (true, false) if l != m => pairs.extend(why.map(|w| (x, y, w))),
                    (false, true) if l != m => pairs.extend(why.map(|w| (y, x, w))),
                    _ => known.all.extend(why.map(|w| (*does, w))),
                }
            }
        }
    }

    /// Takes steps for going through `n` reasons. False if there are none left.
    fn charge(&self, n: usize) -> bool {
        self.ck.ev.budget.charge(n as u64);
        !self.ck.ev.budget.spent()
    }

    /// The variable `l` is used: a lambda around that is inside of its scope borrows what it does.
    fn used(&mut self, l: usize) {
        let b = &self.scope[l];
        let owned = matches!(b.mult, Mult::Linear | Mult::Ref);
        for a in self.around.iter_mut().rev().take_while(|a| l < a.base) {
            a.known.all.extend(b.known.all_that(Does::Borrow));
            if owned {
                a.known.all.insert((Not::BORROW, SURE));
            }
            if a.known.of.is_none() {
                a.known.of = if owned { Some(b.name.clone()) } else { b.known.of.clone() };
            }
        }
    }

    /// The function `f` is stored at `at`. Who reads it knows nothing of it.
    fn stored(&mut self, f: &Known, at: Span) {
        if f.nothing() {
            return;
        }
        self.maybe(&f.unsure(), &sure(), at);
        let wrong = |does: &str| {
            Diag::new(E_HOLDER_KEPT, at, format!("a function that {does} is stored here"))
                .note("nobody who calls it later would know that")
                .note("hint: pass it on as an argument, or call it here")
        };
        let lends = f.all_that(Does::Lend).map(|a| a.1).collect();
        self.meet(&lends, &sure(), at, &|| wrong("gives a function that borrows a variable to what it is given"));
        self.meet(&sure(), &f.any(false), at, &|| wrong("keeps a function that it is given"));
    }

    // ----- terms ----------------------------------------------------------------------------

    /// What is known of the value of `t`. Nothing, if it is no function.
    fn value(&mut self, t: &'a TermRef) -> Rc<Known>
    where
        'g: 'a,
    {
        let (base, mut t) = (self.scope.len(), t);
        while let Term::Let { mult, name, ty, val, body, run, .. } = &**t {
            let known = match (mult, run) {
                (Mult::Ghost, _) => Rc::default(),
                (_, Run::Spawn) => self.call(val, true),
                _ => self.value(val),
            };
            let opaque = *mult != Mult::Ghost && (self.ck.mentions_proc(val) || has_loop(val));
            let ty = ty.as_deref().map_or(Ty::Nothing, Ty::Written);
            self.bind(name, *mult, ty, (!opaque).then_some(val), known);
            t = body;
        }
        let known = match &**t {
            Term::Var { idx, .. } => match self.scope.len().checked_sub(*idx as usize + 1) {
                Some(l) => {
                    self.used(l);
                    self.scope[l].known.clone()
                }
                None => Rc::default(),
            },
            Term::Lam { .. } => self.lambda(t),
            Term::Global { .. } | Term::App { .. } => self.call(t, false),
            // It gives its base, whose type it writes in another way.
            Term::EqElim { base, .. } => self.value(base),
            Term::Match { scrut, scrut_ty, eq_name, arms, .. } => {
                self.store(scrut);
                let (n, mut all) = (self.scope.len(), None);
                for a in arms {
                    for (i, (x, m)) in a.binders.iter().zip(&a.mults).enumerate() {
                        self.read(x, *m, Ty::Field(scrut_ty.as_deref(), &a.ctor, i));
                    }
                    if let Some(h) = eq_name {
                        self.read(h, Mult::Ghost, Ty::Nothing);
                    }
                    let one = self.value(&a.body);
                    self.either(&mut all, one);
                    self.back_to(n);
                }
                all.unwrap_or_default()
            }
            Term::Loop { vars, body, .. } => {
                vars.iter().filter(|v| v.mult != Mult::Ghost).for_each(|v| self.store(&v.init));
                vars.iter().for_each(|v| self.read(&v.name, v.mult, Ty::Written(&v.ty)));
                self.loops.push((vars.iter().map(|v| v.mult).collect(), None));
                self.value(body);
                self.loops.pop().and_then(|l| l.1).unwrap_or_default()
            }
            Term::Continue { args, .. } => {
                let mults = self.loops.last().map(|l| l.0.clone()).unwrap_or_default();
                args.iter().enumerate().filter(|(i, _)| mults.get(*i) != Some(&Mult::Ghost)).for_each(|(_, a)| self.store(a));
                Rc::default()
            }
            Term::Break { value, .. } => {
                let known = self.value(value);
                if let Some((mults, mut all)) = self.loops.pop() {
                    self.either(&mut all, known);
                    self.loops.push((mults, all));
                }
                Rc::default()
            }
            _ => Rc::default(),
        };
        self.back_to(base);
        known
    }

    /// What is known of one that is `all` or `one`.
    fn either(&self, all: &mut Option<Rc<Known>>, one: Rc<Known>) {
        match all {
            Some(all) => {
                self.charge(one.all.len());
                Rc::make_mut(all).add(&one);
            }
            None => *all = Some(one),
        }
    }

    fn store(&mut self, t: &'a TermRef)
    where
        'g: 'a,
    {
        let known = self.value(t);
        self.stored(&known, t.span());
    }

    fn lambda(&mut self, t: &'a TermRef) -> Rc<Known>
    where
        'g: 'a,
    {
        let base = self.scope.len();
        self.around.push(Around { base, known: Known::default(), pairs: BTreeSet::new(), met: BTreeSet::new() });
        let loops = std::mem::take(&mut self.loops);
        let mut body = t;
        while let Term::Lam { mult, name, dom, body: inner, .. } = &**body {
            self.parameter(name, *mult, dom);
            body = inner;
        }
        let n = self.scope.len() - base;
        let gives = self.value(body);
        self.loops = loops;
        self.back_to(base);
        let Some(Around { mut known, pairs, .. }) = self.around.pop() else { return Rc::default() };
        known.hands = Some(Hands { n, pairs });
        // What it gives waits for more, and so does this one. If it was given to this one, who calls it knows that.
        let later = gives.all.iter().filter(|(not, w)| *not != Not::BORROW && w.given.is_none_or(|g| g.0 < base));
        known.all.extend(later.map(|(not, w)| (Not { at: ahead(not.at, n), ..*not }, *w)));
        Rc::new(known)
    }

    /// What `f` and the arguments `given` have in common with the result of the call, which has the type `ty`: it can be one of them, or wait
    /// for more with them.
    fn carried(&mut self, f: &Known, given: &[Rc<Known>], ty: impl FnOnce(&mut Self) -> Option<V>) -> Rc<Known> {
        if f.nothing() && given.iter().all(|g| g.nothing()) {
            return Rc::default();
        }
        let ty = ty(self);
        self.context(self.scope.len());
        let mut known = Known { of: f.of.clone().or_else(|| given.iter().find_map(|k| k.of.clone())), ..Known::default() };
        // `f` waits for what is behind the arguments. One of these can come back with other parameters before its own, or with less of them.
        let n = given.len();
        let own = f.all.iter().filter(|(not, _)| *not != Not::BORROW);
        let mut all: BTreeSet<_> = own.filter_map(|(not, w)| Some((Not { at: behind(not.at, n)?, ..*not }, *w))).collect();
        let borrows = Known { all: f.all_that(Does::Borrow).copied().collect(), ..Known::default() };
        for k in std::iter::once(&borrows).chain(given.iter().map(|g| &**g)) {
            self.charge(k.all.len());
            all.extend(k.carried());
        }
        let mut could: [Option<Reasons>; 4] = Default::default();
        for (not, w) in all {
            let deep = depth(not.does);
            let when = could[deep].get_or_insert_with(|| ty.as_ref().map_or_else(sure, |ty| self.could_be(ty, deep)));
            self.charge(when.len());
            known.all.extend(when.iter().map(|o| (not, w.and(o.only))));
        }
        Rc::new(known)
    }

    /// The call `t`, or a name that is no function, and what is known of what it gives. With `spawned` a thread runs it.
    fn call(&mut self, t: &'a TermRef, spawned: bool) -> Rc<Known>
    where
        'g: 'a,
    {
        let (head, args) = spine(t);
        let Term::Global { name, .. } = head else {
            let known = self.value(head_of(t));
            return self.of_variable(t, known, head, &args, spawned);
        };
        let (params, checked) = match self.callee(name) {
            Callee::Type => return Rc::default(),
            Callee::Other(params) => (params, None),
            Callee::Checked(params, ret, limits) => (params.iter().map(|p| (p.mult, Some(&p.ty))).collect(), Some((ret, limits))),
        };
        if args.len() < params.len() {
            return self.partial(head, &args, &params, checked);
        }
        let Some((ret, limits)) = checked else {
            args.iter()
                .enumerate()
                .filter(|(i, _)| params.get(*i).is_none_or(|p| p.0 != Mult::Ghost))
                .for_each(|(_, (a, _))| self.store(a));
            return Rc::default();
        };
        self.found.calls.insert(name.clone());
        let n = params.len();
        let given: Vec<_> =
            args.iter().zip(&params).map(|((a, _), p)| if p.0 == Mult::Ghost { Rc::default() } else { self.value(a) }).collect();
        for l in limits.iter().filter(|l| (l.param as usize) < n) {
            self.limited(name, l, &args, &given);
        }
        if spawned {
            self.threaded(&given, &args);
        }
        let mut known = Rc::default();
        if may_be_function(self.ck.ev.g, after(ret), 0) {
            known = self.carried(&Known::default(), &given, |me| me.types(head, &args[..n], n, &|_| false).map(|t| t.0));
        }
        let of_result = self.of_result(limits, n, &args);
        if !of_result.nothing() {
            Rc::make_mut(&mut known).add(&of_result);
        }
        if args.len() == n {
            return known;
        }
        let mut f = t;
        for _ in n..args.len() {
            if let Term::App { fun, .. } = &**f {
                f = fun;
            }
        }
        self.of_variable(t, known, f, &args[n..], false)
    }

    /// What the list `limits` of a declaration with `n` parameters says of what it gives.
    fn of_result(&mut self, limits: &[Limit], n: usize, args: Args<'_, 'a>) -> Known {
        let mut known = Known::default();
        for l in limits.iter().filter(|l| l.param as usize == n) {
            let why = match l.with {
                Some(With::Type(w)) if (w as usize) < args.len() => self.given_type(args[w as usize].0),
                _ => sure(),
            };
            known.all.extend(why.iter().map(|w| (l.not, *w)));
        }
        known
    }

    /// A call of `head`, of which nothing is known but `f`. `t` is the whole, for a thread.
    fn of_variable(&mut self, t: &'a TermRef, f: Rc<Known>, head: &'a Term, args: Args<'_, 'a>, spawned: bool) -> Rc<Known>
    where
        'g: 'a,
    {
        // Mostly the type of a variable shows all parameters.
        let written = match head {
            Term::Var { idx, .. } => match self.scope.len().checked_sub(*idx as usize + 1).map(|l| self.scope[l].ty) {
                Some(Ty::Written(ty)) => Some(arrows(ty)).filter(|(ps, _)| ps.len() >= args.len()),
                _ => None,
            },
            _ => None,
        };
        let (mut given, mut ty) = (Vec::with_capacity(args.len()), None);
        match &written {
            Some((params, _)) => {
                for ((a, _), p) in args.iter().zip(params) {
                    given.push(if p.0 == Mult::Ghost { Rc::default() } else { self.value(a) });
                }
            }
            None => {
                self.context(self.scope.len());
                ty = scope::type_of(&self.ck, &mut self.ctx, head);
                for (a, _) in args {
                    let (mult, rest) = match ty.as_deref() {
                        Some(Val::Pi(mult, _, _, c)) => (*mult, Some(c.clone())),
                        _ => (Mult::Many, None),
                    };
                    given.push(if mult == Mult::Ghost { Rc::default() } else { self.value(a) });
                    self.context(self.scope.len());
                    let of = |c: &crate::value::Clo| if has_var(&c.body, 0) { self.ck.eval(&self.ctx, a) } else { vbad() };
                    ty = rest.map(|c| scope::unmarked(self.ck.ev.inst(&c, of(&c))));
                }
            }
        }
        let name = match head {
            Term::Var { idx, .. } => {
                self.scope.len().checked_sub(*idx as usize + 1).map(|l| format!("`{}`", vow_core::shown::name(self.scope[l].name)))
            }
            _ => None,
        };
        let name = name.as_deref().unwrap_or("what is called here");
        // Nobody knows what it does with its arguments. It may give each to each other one.
        for (i, k) in given.iter().enumerate().filter(|(_, k)| !k.nothing()) {
            let at = args[i].0.span();
            let mut met: BTreeMap<Not, Reasons> = BTreeMap::new();
            for (not, w) in &k.all {
                met.entry(against(*not, nth(i, false))).or_default().insert(*w);
            }
            for (does, why) in met {
                self.charge(why.len() + f.all.len());
                let other = f.is(does);
                match does.does {
                    Does::Keep => self.meet(&why, &other, at, &|| kept(k.of.as_deref(), at, name)),
                    Does::Lend => self.meet(&other, &why, at, &|| lends_to(name, at)),
                    _ => self.meet(&why, &other, at, &|| lends_to("this function", at)),
                }
            }
        }
        // It may give each to each other one, if nobody knows that it does not.
        let keeping: Vec<Reasons> = given.iter().map(|k| k.any(false)).collect();
        for (i, k) in given.iter().enumerate().filter(|(_, k)| !k.nothing()) {
            let (bs, at) = (k.any(true), args[i].0.span());
            for (j, ks) in keeping.iter().enumerate().filter(|(j, ks)| *j != i && !ks.is_empty() && !bs.is_empty()) {
                let hands = f.together(self.ck.params, nth(i, false), nth(j, false)).unwrap_or_else(sure);
                self.meet_if(&bs, ks, &hands, at, &|| match k.is(Not::BORROW).is_empty() {
                    false => apart(k.of.as_deref(), at, name),
                    true => lends_to("this function", at).note(PART_THEM),
                });
            }
        }
        if spawned {
            self.threaded(&[vec![f.clone()], given.clone()].concat(), &[vec![(t, t.span())], args.to_vec()].concat());
        }
        match written {
            Some((params, ret)) if params.len() == args.len() && !may_be_function(self.ck.ev.g, after(ret), 0) => Rc::default(),
            Some(_) => self.carried(&f, &given, |me| me.types(head, args, args.len(), &|_| false).map(|t| t.0)),
            None => self.carried(&f, &given, |_| ty),
        }
    }

    /// The name `head` of a function with the parameters `params`, which waits for arguments behind `args`. `checked`: the type of its result
    /// and its list, if it has a body.
    fn partial(&mut self, head: &'a Term, args: Args<'_, 'a>, params: &Params<'a>, checked: Option<(&'a TermRef, &'a [Limit])>) -> Rc<Known>
    where
        'g: 'a,
    {
        let (n, g) = (args.len(), self.ck.ev.g);
        let run = |i: usize| params[i].0 != Mult::Ghost;
        let may = |i: usize, deep| run(i) && params[i].1.is_none_or(|ty| may_be_function(g, ty, deep));
        let mut known = Known::default();
        // What may not be given for a parameter that is still to come, with the type that it depends on.
        let mut waits: BTreeSet<(usize, Not, Option<usize>)> = BTreeSet::new();
        if let (Some((ret, limits)), Term::Global { name, .. }) = (checked, head) {
            self.found.calls.insert(name.clone());
            let given: Vec<_> = args.iter().enumerate().map(|(i, (a, _))| if run(i) { self.value(a) } else { Rc::default() }).collect();
            let mut hands = Hands { n: params.len() - n, ..Hands::default() };
            for l in limits.iter().filter(|l| (l.param as usize) < params.len()) {
                let (mut all, mut of_type) = (vec![(l.param as usize, l.not)], None);
                match l.with {
                    Some(With::Also(w, not)) => all.push((w as usize, not)),
                    // Of a type that is still to come it has to be expected that it is that of a function.
                    Some(With::Type(t)) => of_type = Some(t as usize).filter(|t| *t < n),
                    None => {}
                }
                // Who gives it later is not asked whether that brings two together, so it has to be expected.
                all.retain(|(p, not)| *p < n || not.does != Does::Hand);
                let (here, later): (Vec<_>, Vec<_>) = all.into_iter().partition(|(p, _)| *p < n);
                match (&here[..], &later[..]) {
                    ([], []) => self.meet(&sure(), &sure(), head.span(), &|| given_on(name, head.span())),
                    ([(p, not), also @ ..], []) => {
                        let with = also.first().map(|(w, not)| With::Also(level(*w), *not)).or(of_type.map(|t| With::Type(level(t))));
                        self.limited(name, &Limit { param: level(*p), not: *not, with, at: l.at }, args, &given);
                    }
                    ([(p, has), ..], [(i, not), ..]) => {
                        let why = if *has == Not::BORROW { given[*p].unsure() } else { self.reasons(&given[*p], *has) };
                        known.all.extend(why.iter().map(|w| (against(*not, nth(i - n, false)), *w)));
                    }
                    ([], [(i, a), (k, b)]) if i != k && brings(a.does) != brings(b.does) => {
                        let (x, y) = if brings(a.does) { (i, k) } else { (k, i) };
                        hands.pairs.insert((nth(x - n, false), nth(y - n, false), SURE));
                    }
                    ([], [(i, not), ..]) => _ = waits.insert((*i, *not, of_type)),
                }
            }
            known.hands = Some(hands);
            let of_result = self.of_result(limits, params.len(), args);
            let later = |(not, w): &(Not, Why)| (Not { at: ahead(not.at, params.len() - n), ..*not }, *w);
            known.all.extend(of_result.all.iter().map(later));
            // It has what it was given, and what it gives may be that.
            for k in &given {
                known.all.extend(k.unsure().into_iter().map(|w| (Not::BORROW, w)));
                if may_be_function(g, after(ret), 0) {
                    known.all.extend(k.carried().iter().filter(|(not, _)| *not != Not::BORROW).map(later));
                }
                if known.of.is_none() {
                    known.of.clone_from(&k.of);
                }
            }
        } else {
            args.iter().enumerate().filter(|(i, _)| run(*i)).for_each(|(_, (a, _))| self.store(a));
            let any = |does| Not { does, at: ANY, of: ANY };
            for (i, not) in (n..params.len()).flat_map(|i| [Not::BORROW, Not::keep(ANY), any(Does::Lend), any(Does::Give)].map(|d| (i, d)))
            {
                if may(i, depth(not.does)) {
                    waits.insert((i, not, None));
                }
            }
            known.hands = Some(Hands { n: params.len() - n, ..Hands::default() });
        }
        if waits.is_empty() {
            return Rc::new(known);
        }
        let types = self.types(head, args, params.len(), &|i| waits.iter().any(|k| k.0 == i)).map(|t| t.1);
        for (i, not, of_type) in waits {
            let ty = types.as_ref().and_then(|all| all.iter().find(|(k, _)| *k == i)).map(|t| &t.1);
            let mut why = ty.map_or_else(sure, |ty| self.could_be(ty, depth(not.does)));
            if let (Some(t), true) = (of_type, why.contains(&SURE)) {
                why = self.given_type(args[t].0);
            }
            known.all.extend(why.iter().map(|w| (against(not, nth(i - n, false)), *w)));
        }
        Rc::new(known)
    }

    /// The reasons for which the type `t` is that of a function.
    fn given_type(&mut self, t: &TermRef) -> Reasons {
        // Mostly one sees it without working anything out.
        if !may_be_function(self.ck.ev.g, t, BORROWS) {
            return Reasons::new();
        }
        if let Term::Var { idx, .. } = &**t {
            if let Some(l) = self.scope.len().checked_sub(*idx as usize + 1).filter(|l| *l < self.ck.params) {
                if matches!(self.scope[l].ty, Ty::Written(ty) if matches!(ty, Term::Type { .. } | Term::Own { .. })) {
                    return [SURE.and(Some(level(l)))].into();
                }
            }
        }
        self.context(self.scope.len());
        let v = self.ck.eval(&self.ctx, t);
        self.if_function(&v)
    }

    /// The same as [`Walk::meet`] where that it is so for sure is refused by another rule.
    fn maybe(&mut self, b: &Reasons, k: &Reasons, at: Span) {
        self.meet(b, k, at, &|| Diag::new(crate::codes::E_INTERNAL, at, "a function that is sure to borrow"));
    }

    /// Why `f` is or does `not`.
    fn reasons(&self, f: &Known, not: Not) -> Reasons {
        self.charge(f.all.len());
        if not.does == Does::Hand {
            return f.together(self.ck.params, not.at, not.of).unwrap_or_else(sure);
        }
        f.is(not)
    }

    /// What `l` of the list of `name` says of its arguments.
    fn limited(&mut self, name: &Name, l: &Limit, args: Args<'_, 'a>, given: &[Rc<Known>]) {
        let Some(f) = given.get(l.param as usize).cloned() else { return };
        let at = args[l.param as usize].0.span();
        let (g, lists) = (self.ck.ev.g, self.lists);
        let because = |d: Diag| match where_kept(g, lists, name, l, at.file) {
            Some(note) => d.note(note),
            None => d,
        };
        let is = self.reasons(&f, l.not);
        if is.is_empty() {
            return;
        }
        let also = match l.with {
            None => sure(),
            Some(With::Type(t)) => self.given_type(args[t as usize].0),
            Some(With::Also(w, not)) => given.get(w as usize).map(|g| self.reasons(g, not)).unwrap_or_default(),
        };
        let say = || {
            because(match l.not.does {
                Does::Borrow => kept(f.of.as_deref(), at, &format!("`{name}`")),
                Does::Lend => lends_to("this function", at),
                Does::Keep | Does::Give => lends_to(&format!("`{name}`"), at),
                Does::Hand => brought_together(name, at),
            })
        };
        self.meet(&is, &also, at, &say);
    }

    /// What a thread is given is kept for as long as it runs. That one of them surely borrows is refused by `vow-linear`.
    fn threaded(&mut self, given: &[Rc<Known>], args: Args<'_, 'a>) {
        for (k, (a, _)) in given.iter().zip(args) {
            self.maybe(&k.unsure(), &sure(), a.span());
        }
    }
}

fn sure() -> Reasons {
    [SURE].into()
}

/// What a call of a proc type gives: `B` for `proc(B)`.
fn after(ty: &Term) -> &Term {
    match ty {
        Term::App { fun, arg, .. } if matches!(&**fun, Term::Global { name, .. } if &**name == vow_core::builtins::PROC) => arg,
        _ => ty,
    }
}

fn head_of(t: &TermRef) -> &TermRef {
    let mut t = t;
    while let Term::App { fun, .. } = &**t {
        t = fun;
    }
    t
}

fn kept(of: Option<&str>, at: Span, keeper: &str) -> Diag {
    let what = of.map_or("a variable".to_string(), |x| format!("`{}`", vow_core::shown::name(x)));
    Diag::new(E_HOLDER_KEPT, at, format!("this function borrows {what}, and {keeper} may keep it after the call"))
        .note("nothing says how long it needs what it borrows")
        .note("hint: a function that is kept takes what it needs along as its environment; for what others use too, give it a handle of its own, such as one of a `shared.Cell`")
}

/// What helps where two functions are given to a third one of which nobody knows what it does with them.
const PART_THEM: &str = "hint: it could give the one to the other, and nobody asks a function that a lambda gets whether it does. Offer both with a `service` and `provide`, or call them apart. A declaration that is called with the function itself may do this with a parameter of its own";

fn apart(of: Option<&str>, at: Span, name: &str) -> Diag {
    let what = of.map_or("a variable".to_string(), |x| format!("`{}`", vow_core::shown::name(x)));
    Diag::new(E_HOLDER_KEPT, at, format!("this function borrows {what}, and {name} gets it together with one that keeps what it is given"))
        .note(PART_THEM)
}

fn brought_together(name: &str, at: Span) -> Diag {
    Diag::new(
        E_HOLDER_KEPT,
        at,
        format!("`{name}` gives this function one that borrows and one that keeps, and it could give the first to the second"),
    )
    .note("then what is borrowed would be kept after it is gone")
    .note("hint: give it one in which the one that is kept does not use the one that borrows, and which does not give both together to a function that it read from somewhere or got itself")
}

fn given_on(name: &str, at: Span) -> Diag {
    Diag::new(
        E_HOLDER_KEPT,
        at,
        format!("`{name}` gives its function one that borrows and one that keeps, and who gets `{name}` here could give it any function"),
    )
    .note("hint: call it here, or offer what it gives with a `service` and `provide`")
}

/// Where what `l` forbids to give to `name` is kept in the end, for a message in the file `here`.
fn where_kept(g: &Globals, lists: &Lists, name: &Name, l: &Limit, here: u32) -> Option<String> {
    let list = |name: &Name| {
        let f = g.get(name)?.decl.as_deref()?.fns().find(|f| f.name == *name)?;
        Some((f, lists.get(name).unwrap_or(&f.limits)))
    };
    let (mut name, mut at) = (name.clone(), l.at);
    let mut to = None;
    // Each gives it to the next one. A group can go around.
    for _ in 0..MOST {
        to = list(&name).and_then(|(f, _)| call_around(&f.body, at));
        let Some((next, i)) = to.clone() else { break };
        let Some(m) = list(&next).and_then(|(_, all)| all.iter().find(|m| m.param == level(i))) else { break };
        (name, at) = (next, m.at);
    }
    let place = if at.file == here { format!(" at {}..{}", at.start, at.end) } else { String::new() };
    match to {
        Some((next, _)) => Some(format!("because: `{name}` gives it to `{next}`{place}")),
        None if place.is_empty() => Some(format!("because: of what `{name}` does with it")),
        None => Some(format!("because: of what `{name}` does{place}")),
    }
}

/// The call in `body` of which an argument is at `at`: what is called, and the number of the argument.
pub(crate) fn call_around(body: &TermRef, at: Span) -> Option<(Name, usize)> {
    let mut left: Vec<&Term> = vec![body];
    while let Some(t) = left.pop() {
        if let Term::App { .. } = t {
            let (head, args) = spine(t);
            if let (Term::Global { name, .. }, Some(i)) = (head, args.iter().position(|a| a.0.span() == at)) {
                return Some((name.clone(), i));
            }
        }
        for_children(t, &mut |c| left.push(c));
    }
    None
}

fn lends_to(who: &str, at: Span) -> Diag {
    Diag::new(E_HOLDER_KEPT, at, format!("{who} gives a function that borrows a variable to one that keeps what it is given"))
        .note("nothing says how long that one needs what is borrowed")
        .note("hint: let the function that keeps it take what it needs as a value of its own")
}

impl Env {
    /// Writes into `members`, which are checked and call each other, which functions they may not be given: the least list that is enough.
    /// What their types have to be for that becomes a claim of `hidden.rs`.
    pub(crate) fn settle_limits(&self, members: &mut [FnDecl]) -> Result<(), Vec<Diag>> {
        let mut lists: Lists = members.iter().map(|f| (f.name.clone(), Vec::new())).collect();
        let mut found: Vec<Option<Found>> = members.iter().map(|_| None).collect();
        let mut next: Vec<usize> = (0..members.len()).rev().collect();
        while let Some(i) = next.pop() {
            let f = self.limits_of(&members[i], &lists);
            if self.budget.spent() {
                return Err(gave_up(&self.budget, members[i].span));
            }
            let list = f.list();
            found[i] = Some(f);
            let name = &members[i].name;
            if lists.get(name) != Some(&list) {
                lists.insert(name.clone(), list);
                // Who uses it has to look again.
                for (k, f) in found.iter().enumerate() {
                    if f.as_ref().is_some_and(|f| f.calls.contains(name)) && !next.contains(&k) {
                        next.push(k);
                    }
                }
            }
        }
        let mut diags = Vec::new();
        for (f, found) in members.iter_mut().zip(found) {
            let Some(found) = found else { continue };
            f.limits = lists.remove(&f.name).unwrap_or_default();
            diags.extend(found.diags);
            self.claims.borrow_mut().entry(f.name.clone()).or_default().extend(found.claims.into_values());
        }
        match &self.ownership {
            _ if diags.is_empty() => Ok(()),
            Some(aside) => {
                aside.borrow_mut().extend(diags);
                Ok(())
            }
            None => Err(diags),
        }
    }

    fn limits_of(&self, f: &FnDecl, lists: &Lists) -> Found {
        let mut ck = Checker::with_budget(&self.globals, false, self.budget.clone());
        ck.params = f.params.len();
        let mut w =
            Walk { ck, lists, scope: Vec::new(), ctx: Ctx::default(), around: Vec::new(), loops: Vec::new(), found: Found::default() };
        for p in &f.params {
            w.parameter(&p.name, p.mult, &p.ty);
        }
        // What it gives waits for more. It is as if that was given to this declaration. If it was given to it, who calls it knows that.
        let gives = w.value(&f.body);
        let asked = |why: &Why| why.given.is_some_and(|g| g.1.does != Does::Hand);
        for (not, why) in gives.all.iter().filter(|(not, why)| *not != Not::BORROW && !asked(why)) {
            w.found.limit((f.params.len(), *not), why.only.map(With::Type), f.body.span());
        }
        w.found
    }
}
