//! Rule 9 of LANGUAGE.md 7.2 for what a function is given and keeps. A function that borrows is there for the call that it is an argument
//! of. Who is called could put it into a `fun.Proc`, hand it to a thread or send it into a channel, and its type does not show that.
//!
//! So each declaration says which functions it may not be given (`FnDecl::limits`), and this finds the least list. It walks through an
//! elaborated body and knows of each function in it three things: whether it *borrows*, whether it *lends*, which is to give a function
//! that borrows to one that it is given, and whether it *keeps* what it is given. Of a parameter nobody knows that here. So what is known of
//! a function is a set of reasons ([`Why`]). Wherever one that borrows or lends could meet one that keeps, the reasons say for which
//! arguments that would be so, and these go into the list. What a call gives can be what was given to it, and has all that is known of that,
//! as far as its type allows it. What is stored may have none of the three, so nothing that is read from somewhere has.
//!
//! docs/internals/hidden.md has the rules and why they are enough.

use std::cell::OnceCell;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::rc::Rc;

use vow_core::{Decl, Diag, FnDecl, Limit, Mult, Name, NoFunction, Not, Nth, Param, Run, Span, Term, TermRef, With};
use vow_linear::codes::E_HOLDER_KEPT;

use crate::check::{Checker, Ctx};
use crate::globals::Kind;
use crate::hidden::Claim;
use crate::scope::{self, Ty};
use crate::term_util::{has_loop, has_var, spine};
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

const ANY: Nth = Nth { n: 0, on: true };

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
    match (a, b) {
        (Not::Lend(a), Not::Lend(b)) | (Not::Keep(a), Not::Keep(b)) => covers(a, b),
        _ => a == b,
    }
}

/// Whether `a` is so wherever `b` is.
pub(crate) fn follows(a: Option<With>, b: Option<With>) -> bool {
    match (a, b) {
        (None, _) => true,
        (Some(With::Keeps(x, a)), Some(With::Keeps(y, b))) => x == y && covers(a, b),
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

/// How much a function has to take for what may be known of it: one that borrows is any, one that keeps takes a function, and one that lends
/// takes one of these.
const BORROWS: usize = 0;
const KEEPS: usize = 1;
const LENDS: usize = 2;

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
}

type Reasons = BTreeSet<Why>;

/// For each of its parameters, or for some together.
type Places = BTreeSet<(Nth, Why)>;

/// What is said there of one that `p` can mean.
fn of_place(all: &Places, p: Nth) -> Reasons {
    all.iter().filter(|(q, _)| meets(*q, p)).map(|(_, w)| *w).collect()
}

/// What is known of a function.
#[derive(Clone, Default, PartialEq)]
struct Known {
    borrows: Reasons,
    /// It gives something that borrows, lends or keeps to what it is given for this parameter.
    lends: Places,
    /// It keeps what it is given for this one.
    keeps: Places,
    /// A variable that it borrows, for messages.
    of: Option<Name>,
}

impl Known {
    fn nothing(&self) -> bool {
        self.borrows.is_empty() && self.lends.is_empty() && self.keeps.is_empty()
    }

    fn add(&mut self, other: &Known) {
        self.borrows.extend(&other.borrows);
        self.lends.extend(&other.lends);
        self.keeps.extend(&other.keeps);
        if self.of.is_none() {
            self.of.clone_from(&other.of);
        }
    }

    /// Without what is sure to borrow. That is refused by another rule where it could get to what it was not given to (`vow-linear`,
    /// returned.rs).
    fn unsure(&self) -> Reasons {
        self.borrows.iter().filter(|b| **b != SURE).copied().collect()
    }
}

struct Bound<'a> {
    name: &'a Name,
    mult: Mult,
    ty: Ty<'a>,
    /// The value of a `let` that may be unfolded.
    val: Option<&'a TermRef>,
    known: Rc<Known>,
    /// For which reasons it is a function, one that takes a function, and one that takes one of these.
    is: [OnceCell<Reasons>; 3],
}

/// A lambda that is walked through.
struct Around {
    /// The level of its first parameter.
    base: usize,
    known: Known,
}

/// What was found in one body.
#[derive(Default)]
struct Found {
    limits: BTreeMap<(u32, Not, Option<With>), Span>,
    claims: Vec<Claim>,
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
    loops: Vec<(Vec<Mult>, Known)>,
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
fn may_be_function(g: &crate::globals::Globals, ty: &Term, deep: usize) -> bool {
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
    fn limit(&mut self, param: usize, not: Not, with: Option<With>, at: Span) {
        let param = level(param);
        if self.limits.contains_key(&(param, not, with)) || self.limits.contains_key(&(param, not, None)) {
            return;
        }
        let conditions = self.limits.range((param, not, None)..).take_while(|(l, _)| (l.0, l.1) == (param, not)).count();
        self.limits.insert((param, not, with.filter(|_| conditions < MOST as usize)), at);
    }

    /// The list, without what follows from the rest of it.
    fn list(&self) -> Vec<Limit> {
        let of_one = |param: u32| self.limits.range((param, Not::Borrow, None)..).take_while(move |l| l.0 .0 == param);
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
            known.borrows.insert(Why::given(l, Not::Borrow));
            let (params, ret) = arrows(ty);
            for (i, dom) in params.iter().enumerate().filter(|(_, p)| p.0 != Mult::Ghost).filter_map(|(i, p)| Some((nth(i, false), p.1?))) {
                if may_be_function(g, dom, BORROWS) {
                    known.keeps.insert((i, Why::given(l, Not::Keep(i))));
                }
                if may_be_function(g, dom, KEEPS) {
                    known.lends.insert((i, Why::given(l, Not::Lend(i))));
                }
            }
            // It may have more that it does not show.
            if may_be_function(g, after(ret), BORROWS) {
                let more = nth(params.len(), true);
                known.keeps.insert((more, Why::given(l, Not::Keep(more))));
                known.lends.insert((more, Why::given(l, Not::Lend(more))));
            }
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

    /// The reasons for which the variable `l` is a function of this depth: [`BORROWS`], [`KEEPS`] or [`LENDS`].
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
        let g: &'g crate::globals::Globals = self.ck.ev.g;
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

    /// What borrows or lends for the reasons `b` could be given to what keeps for the reasons `k`. `say` is for the message if that is so
    /// whatever the parameters are.
    fn meet(&mut self, b: &Reasons, k: &Reasons, at: Span, say: &dyn Fn() -> Diag) {
        let mut wrong = false;
        for (b, k) in b.iter().flat_map(|b| k.iter().map(move |k| (*b, *k))) {
            wrong |= self.pair(b, k, at);
        }
        if wrong && self.found.diags.last().is_none_or(|d| d.span != at) {
            self.found.diags.push(say());
        }
    }

    /// One of these pairs. True if it is so in any case.
    fn pair(&mut self, b: Why, k: Why, at: Span) -> bool {
        let (brings, keeps) = (b.given.map(|g| g.0), k.given.map(|g| g.0));
        // Of two conditions one is enough.
        let only = k.only.or(b.only);
        let inner = brings.max(keeps).filter(|l| *l >= self.ck.params);
        if let Some(i) = inner.and_then(|l| self.around.iter().rposition(|a| a.base <= l)) {
            // The innermost lambda of which one of them is a parameter.
            let base = self.around[i].base;
            let own = |w: Why| w.given.filter(|g| g.0 >= base);
            let deep = |not: Not| match not {
                Not::Borrow => BORROWS,
                Not::Keep(_) => KEEPS,
                Not::Lend(_) => LENDS,
            };
            let (x, rest, is_kept) = match (own(b), own(k)) {
                // Who calls it, and does not know what it is, sees to it that none of its arguments brings what another one keeps.
                (Some(x), Some(y)) if x.0 != y.0 => return false,
                (Some(x), own) => (x, k.given.filter(|_| own.is_none()), true),
                (None, Some(y)) => (y, b.given, false),
                (None, None) => return false,
            };
            // It matters only if what is given for the parameter is a function of this kind.
            let when = if only.is_some() { [SURE.and(only)].into() } else { self.is(x.0, deep(x.1)) };
            let known = &mut self.around[i].known;
            let to = if is_kept { &mut known.keeps } else { &mut known.lends };
            to.extend(when.into_iter().map(|w| (nth(x.0 - base, false), Why { given: rest, ..w })));
            return false;
        }
        let of_type = only.map(With::Type);
        match (b.given, k.given, only) {
            (None, None, None) => return true,
            (None, None, Some(t)) => self.found.claims.push(Claim::of_type(t, at)),
            (None, Some((l, not)), _) => self.found.limit(l, not, of_type, at),
            (Some((l, not)), Some((k, Not::Keep(p))), _) => self.found.limit(l, not, Some(With::Keeps(level(k), p)), at),
            (Some((l, not)), _, _) => self.found.limit(l, not, of_type, at),
        }
        false
    }

    /// The variable `l` is used: a lambda around that is inside of its scope borrows what it does.
    fn used(&mut self, l: usize) {
        let b = &self.scope[l];
        let owned = matches!(b.mult, Mult::Linear | Mult::Ref);
        for a in self.around.iter_mut().rev().take_while(|a| l < a.base) {
            a.known.borrows.extend(&b.known.borrows);
            if owned {
                a.known.borrows.insert(SURE);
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
        self.meet(&of_place(&f.lends, ANY), &sure(), at, &|| wrong("gives a function that borrows a variable to what it is given"));
        self.meet(&sure(), &of_place(&f.keeps, ANY), at, &|| wrong("keeps a function that it is given"));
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
                let (n, mut all) = (self.scope.len(), Rc::<Known>::default());
                for a in arms {
                    for (i, (x, m)) in a.binders.iter().zip(&a.mults).enumerate() {
                        self.read(x, *m, Ty::Field(scrut_ty.as_deref(), &a.ctor, i));
                    }
                    if let Some(h) = eq_name {
                        self.read(h, Mult::Ghost, Ty::Nothing);
                    }
                    let one = self.value(&a.body);
                    if !one.nothing() {
                        Rc::make_mut(&mut all).add(&one);
                    }
                    self.back_to(n);
                }
                all
            }
            Term::Loop { vars, body, .. } => {
                vars.iter().filter(|v| v.mult != Mult::Ghost).for_each(|v| self.store(&v.init));
                vars.iter().for_each(|v| self.read(&v.name, v.mult, Ty::Written(&v.ty)));
                self.loops.push((vars.iter().map(|v| v.mult).collect(), Known::default()));
                self.value(body);
                self.loops.pop().map(|l| Rc::new(l.1)).unwrap_or_default()
            }
            Term::Continue { args, .. } => {
                let mults = self.loops.last().map(|l| l.0.clone()).unwrap_or_default();
                args.iter().enumerate().filter(|(i, _)| mults.get(*i) != Some(&Mult::Ghost)).for_each(|(_, a)| self.store(a));
                Rc::default()
            }
            Term::Break { value, .. } => {
                let known = self.value(value);
                if let Some(l) = self.loops.last_mut() {
                    l.1.add(&known);
                }
                Rc::default()
            }
            _ => Rc::default(),
        };
        self.back_to(base);
        known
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
        self.around.push(Around { base, known: Known::default() });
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
        let mut known = self.around.pop().map(|a| a.known).unwrap_or_default();
        // What it gives waits for more, and so does this one. If it was given to this one, who calls it knows that.
        let from_outside = |w: &Why| w.given.is_none_or(|g| g.0 < base);
        known.lends.extend(gives.lends.iter().filter(|l| from_outside(&l.1)).map(|(p, w)| (ahead(*p, n), *w)));
        known.keeps.extend(gives.keeps.iter().filter(|k| from_outside(&k.1)).map(|(p, w)| (ahead(*p, n), *w)));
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
        let could = |deep: usize| ty.as_ref().map_or_else(sure, |ty| self.could_be(ty, deep));
        let also = |w: Why, all: &Reasons| all.iter().map(|o| w.and(o.only)).collect::<Vec<_>>();
        let n = given.len();
        let borrows: Reasons = std::iter::once(f).chain(given.iter().map(|g| &**g)).flat_map(Known::unsure).collect();
        if !borrows.is_empty() {
            let when = could(BORROWS);
            known.borrows = borrows.iter().flat_map(|w| also(*w, &when)).collect();
            // It may give to others what it was given.
            let when = could(LENDS);
            known.lends = borrows.iter().flat_map(|w| also(*w, &when)).map(|w| (ANY, w)).collect();
        }
        // `f` waits for what is behind the arguments. One of these can come back with other parameters before its own, or with less of them.
        let all = |of: fn(&Known) -> &Places| {
            let own = of(f).iter().filter_map(move |(p, w)| Some((behind(*p, n)?, *w)));
            own.chain(given.iter().flat_map(move |g| of(g).iter().map(|(_, w)| (ANY, *w)))).collect::<Places>()
        };
        for (deep, places) in [(LENDS, all(|k| &k.lends)), (KEEPS, all(|k| &k.keeps))] {
            if !places.is_empty() {
                let when = could(deep);
                let to = if deep == LENDS { &mut known.lends } else { &mut known.keeps };
                to.extend(places.iter().flat_map(|(p, w)| also(*w, &when).into_iter().map(|w| (*p, w))));
            }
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
            match l.not {
                Not::Keep(p) => known.keeps.extend(why.iter().map(|w| (p, *w))),
                Not::Lend(p) => known.lends.extend(why.iter().map(|w| (p, *w))),
                Not::Borrow => {}
            }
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
            let (i_, any) = (nth(i, false), of_place(&k.keeps, ANY));
            self.kept(k, &of_place(&f.keeps, i_), at, name);
            self.meet(&of_place(&f.lends, i_), &any, at, &|| lends_to(name, at));
            for (_, other) in given.iter().enumerate().filter(|(j, _)| *j != i) {
                self.kept(k, &of_place(&other.keeps, ANY), at, &format!("another argument of {name}"));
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
        // What it does with each parameter that is still to come: whether it keeps what is given for it, and whether it gives it what borrows.
        let (mut keeping, mut lending) = (Vec::new(), Vec::new());
        if let (Some((ret, limits)), Term::Global { name, .. }) = (checked, head) {
            self.found.calls.insert(name.clone());
            let given: Vec<_> = args.iter().enumerate().map(|(i, (a, _))| if run(i) { self.value(a) } else { Rc::default() }).collect();
            for l in limits.iter().filter(|l| (l.param as usize) < params.len()) {
                let p = l.param as usize;
                // Of a type that is still to come it has to be expected that it is that of a function.
                let with = l.with.filter(|w| !matches!(w, With::Type(t) if *t as usize >= n));
                let of_type = if let Some(With::Type(t)) = with { Some(t as usize) } else { None };
                match with {
                    // It gives what it has to one that is still to come.
                    Some(With::Keeps(w, _)) if p < n && w as usize >= n => {
                        let why = match l.not {
                            Not::Borrow => given[p].unsure(),
                            Not::Lend(q) => of_place(&given[p].lends, q),
                            Not::Keep(_) => Reasons::new(),
                        };
                        known.lends.extend(why.iter().map(|y| (nth(w as usize - n, false), *y)));
                    }
                    _ if p < n => self.limited(name, &Limit { with, ..*l }, args, &given),
                    _ if matches!(l.not, Not::Keep(_)) => lending.push((p, of_type)),
                    Some(With::Keeps(w, q)) if (w as usize) < n => {
                        let why = of_place(&given[w as usize].keeps, q);
                        known.keeps.extend(why.iter().map(|y| (nth(p - n, false), *y)));
                    }
                    // Who calls it sees to it that it gets no such two.
                    Some(With::Keeps(w, _)) if w as usize != p => {}
                    _ => keeping.push((p, of_type)),
                }
            }
            let of_result = self.of_result(limits, params.len(), args);
            let more = params.len() - n;
            known.lends.extend(of_result.lends.iter().map(|(p, w)| (ahead(*p, more), *w)));
            known.keeps.extend(of_result.keeps.iter().map(|(p, w)| (ahead(*p, more), *w)));
            // It has what it was given, and what it gives may be that.
            for k in &given {
                known.borrows.extend(k.unsure());
                if may_be_function(g, after(ret), 0) {
                    known.lends.extend(k.unsure().into_iter().map(|w| (ahead(ANY, more), w)));
                    known.lends.extend(k.lends.iter().map(|(p, w)| (ahead(*p, more), *w)));
                    known.keeps.extend(k.keeps.iter().map(|(p, w)| (ahead(*p, more), *w)));
                }
                if known.of.is_none() {
                    known.of.clone_from(&k.of);
                }
            }
        } else {
            args.iter().enumerate().filter(|(i, _)| run(*i)).for_each(|(_, (a, _))| self.store(a));
            keeping.extend((n..params.len()).filter(|i| may(*i, 0)).map(|i| (i, None)));
            lending.extend((n..params.len()).filter(|i| may(*i, 1)).map(|i| (i, None)));
        }
        if keeping.is_empty() && lending.is_empty() {
            return Rc::new(known);
        }
        let types = self.types(head, args, params.len(), &|i| keeping.iter().chain(&lending).any(|k| k.0 == i)).map(|t| t.1);
        let all = keeping.iter().map(|k| (k, BORROWS)).chain(lending.iter().map(|l| (l, KEEPS)));
        for (&(i, of_type), deep) in all {
            let ty = types.as_ref().and_then(|all| all.iter().find(|(k, _)| *k == i)).map(|t| &t.1);
            let mut why = ty.map_or_else(sure, |ty| self.could_be(ty, deep));
            if let (Some(t), true) = (of_type, why.contains(&SURE)) {
                why = self.given_type(args[t].0);
            }
            let to = if deep == KEEPS { &mut known.lends } else { &mut known.keeps };
            to.extend(why.iter().map(|w| (nth(i - n, false), *w)));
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

    /// `f`, given for something that is called `keeper`, could be kept as `keeps` says.
    fn kept(&mut self, f: &Known, keeps: &Reasons, at: Span, keeper: &str) {
        self.meet(&f.borrows, keeps, at, &|| kept(f.of.as_deref(), at, keeper));
        self.meet(&of_place(&f.lends, ANY), keeps, at, &|| lends_to("this function", at));
    }

    /// The same where that it is so for sure is refused by another rule.
    fn maybe(&mut self, b: &Reasons, k: &Reasons, at: Span) {
        self.meet(b, k, at, &|| Diag::new(crate::codes::E_INTERNAL, at, "a function that is sure to borrow"));
    }

    /// What `l` of the list of `name` says of its arguments.
    fn limited(&mut self, name: &Name, l: &Limit, args: Args<'_, 'a>, given: &[Rc<Known>]) {
        let Some(f) = given.get(l.param as usize).cloned() else { return };
        let at = args[l.param as usize].0.span();
        let because = |d: Diag| if l.at.file == at.file { d.note(format!("because: what is at {}..{}", l.at.start, l.at.end)) } else { d };
        if f.nothing() {
            return;
        }
        let keeps = match l.with {
            None => sure(),
            Some(With::Type(t)) => self.given_type(args[t as usize].0),
            Some(With::Keeps(w, p)) => given.get(w as usize).map(|g| of_place(&g.keeps, p)).unwrap_or_default(),
        };
        match l.not {
            Not::Borrow => self.meet(&f.borrows, &keeps, at, &|| because(kept(f.of.as_deref(), at, &format!("`{name}`")))),
            Not::Lend(p) => self.meet(&of_place(&f.lends, p), &keeps, at, &|| because(lends_to("this function", at))),
            Not::Keep(p) => self.meet(&keeps, &of_place(&f.keeps, p), at, &|| because(lends_to(&format!("`{name}`"), at))),
        }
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
            self.claims.borrow_mut().entry(f.name.clone()).or_default().extend(found.claims);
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
        for (p, why) in gives.keeps.iter().filter(|k| k.1.given.is_none()) {
            w.found.limit(f.params.len(), Not::Keep(*p), why.only.map(With::Type), f.body.span());
        }
        for (p, why) in gives.lends.iter().filter(|l| l.1.given.is_none()) {
            w.found.limit(f.params.len(), Not::Lend(*p), why.only.map(With::Type), f.body.span());
        }
        w.found
    }
}
