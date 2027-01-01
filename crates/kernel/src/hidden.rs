//! Rule 9 of LANGUAGE.md 7.2 where the type of a result is not known: a call that is given a function which borrows, or something that is
//! owned or borrowed, may give back a function that keeps it, and when its type is a `T` the body does not see that.
//!
//! So each body says for which types it is right. Where such a call gives a `T`, a parameter of the declaration, the kernel writes down that
//! a `T` is no function, or has none in it (`FnDecl::assumes`), and wherever the declaration is called the type that is given for `T` is
//! looked at. If that depends on a parameter of the caller, the caller assumes the same of it. A type that is no parameter of a
//! declaration, as one that a lambda is given or that was read from a field, may be a function: nobody looks at what it becomes.
//!
//! Why that is enough is in docs/internals/hidden.md.

use std::collections::HashMap;

use vow_core::builtins::PROC;
use vow_core::{Assumed, Decl, Diag, FnDecl, Mult, Name, NoFunction, Span};
use vow_linear::codes::E_CAPTURED;

use crate::check::{level, Checker, Ctx};
use crate::globals::{Globals, Kind};
use crate::pretty::render;
use crate::value::{vvar, Head, Stuck, StuckArm, Val, V};
use crate::Env;

/// How many nodes of a type a message shows.
const SHOWN: usize = 200;

/// How many parts of a type are looked at. One with more may have a function in it. (Written out a type can have 2^n of them.)
/// The number is in a message of `what_else`, too.
const PARTS: usize = 10_000;

/// The parameters of a declaration that have to be without a function, for a type to be; nothing if it is not, or nobody can say.
type Needs = Option<Vec<u32>>;

/// What the body that is checked assumes because of one place in it.
#[derive(Clone)]
pub(crate) struct Claim {
    /// What it is asked for: what this place wants, or the parameter of a member of the group, of which that is not known yet.
    of: Wants,
    /// What is needed for a type that is no function, and for one that has none in it.
    itself: Needs,
    inside: Needs,
    at: Span,
}

#[derive(Clone)]
enum Wants {
    Known(NoFunction),
    Member(Name, u32),
}

impl Claim {
    /// That the type given for `param` is no function, because of the place `at`.
    pub(crate) fn of_type(param: u32, at: Span) -> Claim {
        Claim { of: Wants::Known(NoFunction::Itself), itself: Some(vec![param]), inside: None, at }
    }
}

/// A variable under those of the context.
struct Under {
    ty: V,
    /// It was read from a field, so that it may be any type.
    any: bool,
}

struct Look<'a, 'g> {
    ck: &'a Checker<'g>,
    ctx: &'a Ctx,
    what: NoFunction,
    /// It is the result of a declaration with all its arguments. None of them is in a function that this gives back: its body was
    /// checked. (But it may be one of them.) So a type that is not known is none that matters.
    whole: bool,
    under: Vec<Under>,
    needs: Vec<u32>,
    /// The data types that are looked into with these arguments.
    open: Vec<(Name, Vec<V>)>,
    parts: usize,
    /// A variable was met that may be any type and is no parameter of the declaration.
    unknown: bool,
}

impl<'a, 'g> Look<'a, 'g> {
    fn new(ck: &'a Checker<'g>, ctx: &'a Ctx, what: NoFunction) -> Look<'a, 'g> {
        Look { ck, ctx, what, whole: false, under: Vec::new(), needs: Vec::new(), open: Vec::new(), parts: 0, unknown: false }
    }

    fn depth(&self) -> usize {
        self.ctx.depth() + self.under.len()
    }

    fn push(&mut self, ty: &V, any: bool) -> V {
        let v = vvar(self.depth());
        self.under.push(Under { ty: ty.clone(), any });
        v
    }

    /// Looks at what `f` does with one more variable of the type `ty`.
    fn with<T>(&mut self, ty: &V, f: impl FnOnce(&mut Self, V) -> T) -> T {
        let v = self.push(ty, false);
        let found = f(self, v);
        self.under.pop();
        found
    }

    fn type_of(&self, l: usize) -> Option<V> {
        match l.checked_sub(self.ctx.depth()) {
            Some(i) => self.under.get(i).map(|u| u.ty.clone()),
            None => self.ctx.tys.get(l).cloned(),
        }
    }

    /// The type of the head `h` of something that is stuck.
    fn type_of_head(&self, h: &Head) -> Option<V> {
        match h {
            Head::Var(l) => self.type_of(*l),
            Head::Global(n) => self.ck.ev.g.get(n).map(|g| g.ty.clone()),
            Head::Match(m) => Some(self.ck.ev.inst(&m.motive, m.scrut.clone())),
            Head::Elim(p) => Some(self.ck.ev.apply(&self.ck.ev.apply(&p[3], p[2].clone()), p[4].clone())),
            _ => None,
        }
    }

    /// Whether what has the type `ty` may be a type, give one, or have one in it: `ty` is in `Type(1)` or above.
    fn has_types(&mut self, ty: &V) -> bool {
        match &**ty {
            Val::Type(_) | Val::Own => true,
            Val::Pi(_, _, a, c) => self.with(a, |me, x| me.has_types(&me.ck.ev.inst(c, x))),
            Val::Neu(Head::Global(n), _) if &**n == PROC => false,
            Val::Neu(h, args) => {
                if let (Head::Global(n), ck) = (h, self.ck) {
                    match ck.ev.g.get(n).map(|g| (&g.kind, g.decl.as_deref())) {
                        Some((Kind::Data { .. }, Some(Decl::Data(d)))) => return level(d.sort) > 0,
                        Some((Kind::Opaque, _)) => return false,
                        _ => {}
                    }
                }
                let mut sort = self.type_of_head(h);
                for a in args {
                    sort = match sort.as_deref() {
                        Some(Val::Pi(_, _, _, c)) => Some(self.ck.ev.inst(c, a.clone())),
                        _ => return true,
                    };
                }
                !matches!(sort.as_deref(), Some(Val::Type(0) | Val::Own))
            }
            _ => false,
        }
    }

    /// Whether the type `v`, or what the function `v` gives, or what the value `v` has in it, is without a function if the `needs` are.
    fn free(&mut self, v: &V) -> bool {
        self.parts += 1;
        match &**v {
            _ if self.parts > PARTS => false,
            Val::Pi(..) => false,
            Val::Lam(_, _, a, c) => self.with(a, |me, x| me.free(&me.ck.ev.inst(c, x))),
            Val::Neu(h, args) => match h {
                Head::Var(l) => self.variable(*l) && self.arguments(h, args),
                // What an arm binds is a part of what is matched on. The code may find out which arm it is.
                Head::Match(m) => {
                    (!self.has_types(&m.scrut_ty) || self.free(&m.scrut))
                        && m.arms.iter().all(|a| self.arm(m, a))
                        && self.arguments(h, args)
                }
                Head::Elim(p) => self.free(&p[5]) && self.arguments(h, args),
                Head::Global(name) if &**name == PROC => args.iter().all(|a| self.free(a)),
                Head::Global(name) => self.global(name, h, args),
                Head::Hole => true,
                _ => false,
            },
            _ => true,
        }
    }

    fn variable(&mut self, l: usize) -> bool {
        let Some(ty) = self.type_of(l) else { return false };
        if let Some(i) = l.checked_sub(self.ctx.depth()) {
            return !self.under[i].any || !self.has_types(&ty);
        }
        if self.whole || !self.has_types(&ty) {
            return true;
        }
        let Some(param) = u32::try_from(l).ok().filter(|_| l < self.ck.params) else {
            self.unknown = true;
            return false;
        };
        if !self.needs.contains(&param) {
            self.needs.push(param);
        }
        true
    }

    /// The arguments of `h` that can be types. `F(A)` may be `A`.
    fn arguments(&mut self, h: &Head, args: &[V]) -> bool {
        if args.is_empty() {
            return true;
        }
        let mut ty = self.type_of_head(h);
        args.iter().all(|a| {
            let next = match ty.as_deref() {
                Some(Val::Pi(_, _, dom, c)) => {
                    if self.has_types(dom) && !self.free(a) {
                        return false;
                    }
                    Some(self.ck.ev.inst(c, a.clone()))
                }
                _ if !self.free(a) => return false,
                _ => None,
            };
            ty = next;
            true
        })
    }

    fn arm(&mut self, m: &Stuck, a: &StuckArm) -> bool {
        let (ck, before) = (self.ck, self.under.len());
        let mut vars = Vec::with_capacity(a.binders.len() + 1);
        if let Val::Neu(Head::Global(data), args) = &*m.scrut_ty {
            if let Some(Decl::Data(data)) = ck.ev.g.get(data).and_then(|g| g.decl.as_deref()) {
                let mut env = args.clone();
                for f in data.ctors.iter().find(|c| c.name == a.ctor).map_or(&[][..], |c| &c.fields) {
                    let v = self.push(&ck.ev.eval(&env, &f.ty), false);
                    env.push(v.clone());
                    vars.push(v);
                }
            }
        }
        while vars.len() < a.binders.len() + usize::from(m.eq_name.is_some()) {
            vars.push(self.push(&m.scrut_ty, false));
        }
        let found = self.free(&ck.ev.inst_n(&a.body, &vars));
        self.under.truncate(before);
        found
    }

    fn global(&mut self, name: &Name, h: &Head, args: &[V]) -> bool {
        let Some(g) = self.ck.ev.g.get(name) else { return false };
        match (&g.kind, g.decl.as_deref()) {
            (Kind::Data { .. } | Kind::Opaque, _) if self.what == NoFunction::Itself => true,
            (Kind::Data { .. }, _) => self.arguments(h, args) && self.fields(name, args),
            (Kind::Opaque | Kind::Ctor { .. }, _) => self.arguments(h, args),
            // A type function that is not unfolded, being recursive.
            (Kind::Fn { .. }, Some(d)) if g.checked => {
                let Some(f) = d.fns().find(|f| *f.name == **name) else { return false };
                let (ck, what) = (self.ck, self.what);
                let body = || ck.alone(what, &f.params, |look, env| look.free(&ck.ev.eval(env, &f.body)));
                self.arguments(h, args) && ck.ev.g.holds(name, what, body)
            }
            _ => false,
        }
    }

    /// Whether the fields that are not ghost of the data type `name` are without a function, its `args` being so.
    fn fields(&mut self, name: &Name, args: &[V]) -> bool {
        let d = self.depth();
        // With other arguments it may have in it what it has not with these, as `A(0)` and `A(1)`.
        if self.open.iter().any(|(n, before)| n == name && args.iter().zip(before).all(|(a, b)| self.ck.ev.conv(d, a, b))) {
            return true;
        }
        let Some(Decl::Data(data)) = self.ck.ev.g.get(name).and_then(|g| g.decl.as_deref()) else { return false };
        // What is so for all arguments is found once.
        if self.ck.ev.g.holds(name, self.what, || self.ck.alone(self.what, &data.params, |look, env| look.each_field(data, env))) {
            return true;
        }
        // Of a type that waits for more arguments, as `D(a)` where `D(a, b)` is a type, nobody knows what they will be.
        if args.len() < data.params.len() {
            return false;
        }
        self.open.push((name.clone(), args.to_vec()));
        let found = self.each_field(data, args);
        self.open.pop();
        found
    }

    fn each_field(&mut self, data: &vow_core::DataDecl, args: &[V]) -> bool {
        let before = self.under.len();
        data.ctors.iter().all(|c| {
            let mut env = args.to_vec();
            let found = c.fields.iter().all(|f| {
                let ty = self.ck.ev.eval(&env, &f.ty);
                let found = f.mult == Mult::Ghost || self.free(&ty);
                env.push(self.push(&ty, true));
                found
            });
            self.under.truncate(before);
            found
        })
    }
}

impl Checker<'_> {
    /// What `look` finds of a declaration with the parameters `params`, if all of these are without a function.
    fn alone(&self, what: NoFunction, params: &[vow_core::Param], look: impl FnOnce(&mut Look, &[V]) -> bool) -> bool {
        let none = Ctx::default();
        let mut l = Look::new(self, &none, what);
        let mut env = Vec::with_capacity(params.len());
        for p in params {
            let ty = self.ev.eval(&env, &p.ty);
            env.push(l.push(&ty, false));
        }
        look(&mut l, &env)
    }

    pub(crate) fn needs(&self, ctx: &Ctx, v: &V, what: NoFunction) -> Needs {
        let mut look = Look::new(self, ctx, what);
        look.free(v).then_some(look.needs)
    }

    /// Whether the type `v` of the result of a declaration with all its arguments is, or may be, seen to be that of a function.
    pub(crate) fn is_function(&self, ctx: &Ctx, v: &V) -> bool {
        let mut look = Look { whole: true, ..Look::new(self, ctx, NoFunction::Itself) };
        !look.free(v)
    }

    /// Notes that the type `v` has to be `what` because of the call at `at`. Whether it can be.
    pub(crate) fn assume(&mut self, ctx: &Ctx, v: &V, what: NoFunction, at: Span) -> bool {
        let needs = self.needs(ctx, v, what);
        if needs.as_ref().is_some_and(Vec::is_empty) {
            return true;
        }
        let found = needs.is_some();
        if found {
            let (itself, inside) = if what == NoFunction::Itself { (needs, None) } else { (None, needs) };
            self.claims.push(Claim { of: Wants::Known(what), itself, inside, at });
        }
        found
    }

    /// What to do where the type `v` is not `what`, if it is not because of a function that is seen in it.
    pub(crate) fn what_else(&self, ctx: &Ctx, v: &V, what: NoFunction) -> Option<&'static str> {
        let mut look = Look::new(self, ctx, what);
        match look.free(v) {
            false if look.parts > PARTS => {
                Some("the type has more than 10,000 parts when it is written out, and the rest was not looked at; give its large parts a `type` of their own")
            }
            false if look.unknown => {
                Some("a type that no parameter of a declaration stands for may be a function; make a declaration of this code, with the type as a parameter: `fn name(ghost T: Type, ..)`")
            }
            _ => None,
        }
    }

    /// The parameters of the global `name` of which its body assumes something, or may do so if it is not checked yet.
    pub(crate) fn assumed(&self, name: &str) -> Vec<(u32, Option<Assumed>)> {
        let Some(g) = self.ev.g.get(name) else { return Vec::new() };
        let Some(f) = g.decl.as_ref().and_then(|d| d.fns().find(|f| *f.name == *name)) else { return Vec::new() };
        if g.checked {
            return f.assumes.iter().map(|a| (a.param, Some(*a))).collect();
        }
        let none = Ctx::default();
        let (mut look, mut ty, mut found) = (Look::new(self, &none, NoFunction::Inside), g.ty.clone(), Vec::new());
        for i in 0..u32::try_from(f.params.len()).unwrap_or(0) {
            let Val::Pi(_, _, a, c) = &*ty.clone() else { break };
            if look.has_types(a) {
                found.push((i, None));
            }
            let x = look.push(a, false);
            ty = self.ev.inst(c, x);
        }
        found
    }

    /// The call at `at` of the global `name`, whose body assumes `assumed`, with the values `vals`.
    pub(crate) fn discharge(&mut self, ctx: &Ctx, name: &Name, assumed: &[(u32, Option<Assumed>)], vals: &[(V, Span)], at: Span) {
        for (param, a) in assumed {
            let given = vals.get(*param as usize);
            let needs = |what| given.and_then(|(v, _)| self.needs(ctx, v, what));
            let span = given.map(|g| g.1).filter(|s| *s != Span::NONE).unwrap_or(at);
            let Some(a) = a else {
                let (itself, inside) = (needs(NoFunction::Itself), needs(NoFunction::Inside));
                // `T` for the `T` of the same function.
                let same = self.checking.as_ref() == Some(name) && itself.as_deref() == Some(&[*param]) && inside == itself;
                if !same && !(itself.as_ref().is_some_and(Vec::is_empty) && inside == itself) {
                    self.claims.push(Claim { of: Wants::Member(name.clone(), *param), itself, inside, at: span });
                }
                continue;
            };
            let needs = needs(a.what);
            let (itself, inside) = if a.what == NoFunction::Itself { (needs, None) } else { (None, needs) };
            if itself.is_none() && inside.is_none() {
                let show = |v| {
                    self.ev.quote_max(ctx.depth(), v, SHOWN).map_or_else(|| "a type too long to show".into(), |t| render(&t, &ctx.names))
                };
                let value = given.map(|(v, _)| show(v));
                let why = given.and_then(|(v, _)| self.what_else(ctx, v, a.what));
                let d = refused(self.ev.g, name, self.ev.g.get(name).and_then(|g| g.decl.as_deref()), *a, value, span, why);
                self.ownership(d);
            } else if itself.iter().chain(&inside).any(|n| !n.is_empty()) {
                self.claims.push(Claim { of: Wants::Known(a.what), itself, inside, at: span });
            }
        }
    }

    /// An error that only the rules of ownership know.
    pub(crate) fn ownership(&mut self, d: Diag) {
        match &self.aside {
            Some(aside) => aside.borrow_mut().push(d),
            None => self.diags.push(d),
        }
    }
}

/// Whether what `f` assumes of a type because of the place `at` is for something that is kept there, and not for what a call gives.
fn is_kept(g: &Globals, f: &FnDecl, at: Span) -> bool {
    let (mut f, mut at) = (f, at);
    for _ in 0..64 {
        // A call gives its own type on.
        let Some((name, i)) = crate::kept::call_around(&f.body, at) else { return false };
        let Some(next) = g.get(&name).and_then(|g| g.decl.as_deref()).and_then(|d| d.fns().find(|f| f.name == name)) else { return true };
        match next.params.get(i) {
            Some(p) if p.mult == Mult::Ghost => {}
            _ => return true,
        }
        let Some(a) = next.assumes.iter().find(|a| a.param as usize == i) else { return false };
        (f, at) = (next, a.at);
    }
    false
}

/// The type `value` is given at `span` for a parameter of `name` for which the body assumes `a`; or none is, and the function is a value.
/// `why`: what to do, if `what_else` knows.
fn refused(g: &Globals, name: &str, decl: Option<&Decl>, a: Assumed, value: Option<String>, span: Span, why: Option<&str>) -> Diag {
    let f = decl.and_then(|d| d.fns().find(|f| *f.name == *name));
    let param = f.and_then(|f| f.params.get(a.param as usize)).map_or("_", |p| &p.name);
    let without = match a.what {
        NoFunction::Itself => format!("where `{param}` is no function type"),
        NoFunction::Inside => format!("where a `{param}` has no function in it"),
    };
    let here = if a.at.file == span.file { format!("the call at {}..{}", a.at.start, a.at.end) } else { format!("a call in `{name}`") };
    // That is so of a call for what it gives, and of an argument for what is done with it.
    let does = if f.is_some_and(|f| is_kept(g, f, a.at)) { "keep" } else { "give back" };
    let (msg, hint) = match &value {
        Some(_) => (
            format!("`{name}` is right only {without}, and this may be one"),
            why.unwrap_or("give a type without a function: let the function that is given call what it gets, and return what comes out; or write this code for the function type itself"),
        ),
        None => (format!("`{name}` is right only {without}, so it is no function for all types"), "write a function that calls it with a type"),
    };
    let d = Diag::new(E_CAPTURED, span, msg);
    let d = value.into_iter().fold(d, |d, v| d.note(format!("given: {param} = {v}")));
    let kept = if a.what == NoFunction::Itself { "what it owns or borrows" } else { "a function that borrows" };
    d.note(format!("because: {here} may {does} {kept}, as a `{param}`")).note(format!("hint: {hint}"))
}

impl Env {
    /// Writes into `members`, which are checked and call each other, what their bodies assume: the least that is enough for all `claims`.
    pub(crate) fn settle_assumed(&self, members: &mut [FnDecl]) -> Result<(), Vec<Diag>> {
        let claims: Vec<Vec<Claim>> = members.iter().map(|f| self.claims.borrow_mut().remove(&f.name).unwrap_or_default()).collect();
        let at: HashMap<Name, usize> = members.iter().enumerate().map(|(i, f)| (f.name.clone(), i)).collect();
        members.iter_mut().for_each(|f| f.assumes.clear());
        // What a claim wants now.
        let wanted = |members: &[FnDecl], c: &Claim| match &c.of {
            Wants::Known(what) => Some(Assumed { param: 0, what: *what, at: c.at }),
            Wants::Member(name, param) => at.get(name).and_then(|i| members[*i].assumes.iter().find(|a| a.param == *param).copied()),
        };
        loop {
            let mut more = false;
            for (i, claims) in claims.iter().enumerate() {
                for c in claims {
                    let Some(want) = wanted(members, c) else { continue };
                    let needs = if want.what == NoFunction::Itself { &c.itself } else { &c.inside };
                    for param in needs.iter().flatten() {
                        let new = Assumed { param: *param, what: want.what, at: c.at };
                        let all = &mut members[i].assumes;
                        match all.binary_search_by_key(param, |a| a.param) {
                            Ok(k) if all[k].what >= want.what => continue,
                            Ok(k) => all[k] = new,
                            Err(k) => all.insert(k, new),
                        }
                        more = true;
                    }
                }
            }
            if !more {
                break;
            }
        }
        let mut diags = Vec::new();
        for c in claims.iter().flatten() {
            let (Wants::Member(name, param), Some(want)) = (&c.of, wanted(members, c)) else { continue };
            let param = *param;
            let needs = if want.what == NoFunction::Itself { &c.itself } else { &c.inside };
            if let (None, Some(f)) = (needs, at.get(&**name).map(|i| &members[*i])) {
                let a = Assumed { param, ..want };
                diags.push(refused(
                    &self.globals,
                    name,
                    Some(&Decl::Fn(f.clone())),
                    a,
                    Some("a type that may be a function".into()),
                    c.at,
                    None,
                ));
            }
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
}
