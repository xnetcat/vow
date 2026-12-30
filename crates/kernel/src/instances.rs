//! Which function a member of an interface is (docs/LANGUAGE.md 5.14).
//!
//! The parser makes a parameter of each member that a function asks for with `where T: Ord`,
//! right behind `T` and with the name `T.Ord.le`, and at a call puts a mark in its place. The
//! mark is replaced here, by a name and nothing else: for a type `D(..)` it is the function
//! `D.Ord.le`, applied to the arguments of the type and to the members that it asks for itself;
//! for a type parameter `T` it is the parameter `T.Ord.le`. There is one candidate, so nothing is
//! tried and taken back, and the types get smaller at each step, so it ends.
//!
//! Nothing found here is believed: the term is checked against the type of its parameter like
//! one from the source.
//!
//! What makes a function a member is its declaration ([`FnDecl::member`]), which only an
//! `instance` gives it. Its name alone says nothing: `A.B.C.m` can be a member of `B.C(A)` and of `C(A.B)`. The declaration is
//! believed only when the function has the type that the interface says ([`Checker::member_type`]).
//!
//! A law of an instance that asks for laws itself is not written out as an argument. Each law of a pair
//! needs all laws of both halves, so for pairs of pairs that would double with each level. The argument is
//! `P.Ord.total(A, B)` instead, a [`Term::Field`] with the name of the member behind it: the function
//! with the parameters of the type alone. It stands for the whole call, and that is what is checked
//! ([`Checker::instance_law`]), once for each type. Behind the parameters, after a [`Term::LeftOut`], are the names of
//! all members that the call has in it, so that what depends on them can be read from the term.

use std::rc::Rc;

use vow_core::builtins::{LEFT_BY, LEFT_BY_FIRST};
use vow_core::{Decl, Diag, FnDecl, FnKind, MemberOf, Mult, Name, Span, Term, TermRef};

use crate::check::{Checker, Ctx, Mode, Pos, R};
use crate::codes::*;
use crate::globals::{Globals, Kind};
use crate::hash::term_bytes;
use crate::needed::in_type;
use crate::pretty::render;
use crate::short::{left_out, Asking, Followed};
use crate::term_util::{mk, shift, spine, unshift, walk};
use crate::value::{vbad, vvar, Ev, Head, Here, Val, V};

/// The interfaces that operators call.
const OPERATED: [&str; 6] = ["std.Ord", "std.Equal", "std.Show", "std.Add", "std.Sub", "std.Mul"];

/// How many characters of a type are shown when the steps run out.
const MOST_SHOWN: usize = 60;

/// The member that `t` is a mark for.
pub(crate) fn mark(t: &Term) -> Option<&Name> {
    match t {
        Term::Field { scrut, field, .. } if matches!(**scrut, Term::LeftOut { .. }) => Some(field),
        _ => None,
    }
}

/// What stands for the argument `t` that a call leaves to an instance: a parameter with a `by`.
pub(crate) fn by_instance(t: &Term) -> Option<&TermRef> {
    match t {
        Term::Field { scrut, field, .. } if **field == *LEFT_BY || **field == *LEFT_BY_FIRST => Some(scrut),
        _ => None,
    }
}

/// The number of the argument whose type the mark at `i` is about: the last one before it that is
/// no mark.
pub(crate) fn about(args: &[(&TermRef, Span)], i: usize) -> Option<usize> {
    (0..i).rev().find(|k| args.get(*k).is_some_and(|(a, _)| mark(a).is_none()))
}

/// Whether the field `name` is the member of an interface: no program can write a dot in one.
pub(crate) fn is_member_name(name: &str) -> bool {
    name.contains('.')
}

/// The member that a parameter with this name is for. Only the parser makes a name with a dot.
pub(crate) fn asked(name: &str) -> Option<&str> {
    name.split_once('.').filter(|(of, _)| !of.starts_with('%')).map(|(_, m)| m)
}

/// The member that the parameter `name` behind the type parameter `of` is for. The operation of a service is a
/// parameter with a dot in its name, too, but behind no parameter with the name of the service.
pub(crate) fn asked_of<'n>(name: &'n str, of: &str) -> Option<&'n str> {
    name.strip_prefix(of)?.strip_prefix('.')
}

/// Whether a refinement `P` of `V` has the member `member` of `V`: the values of `P` are values of `V`, and what is true of
/// all of these is true of them. Not so for `std.Add.add`, whose result need not be a `P`. No instance of an interface of
/// the operators is for a refinement, so what is found does not depend on one that is missing.
pub(crate) fn is_of_values(member: &str) -> bool {
    ["std.Ord.", "std.Equal.", "std.Show."].iter().any(|i| member.starts_with(i))
}

/// The member `member` of the instance for the type `of`: its name in the program.
pub(crate) fn instance(g: &Globals, of: &str, member: &str) -> Option<Name> {
    let name = format!("{of}.{member}");
    let decl = g.get(&name)?.decl.as_deref()?;
    let f = decl.fns().find(|f| *f.name == *name)?;
    f.member.as_ref().is_some_and(|m| m.of.as_deref() == Some(of) && *m.member == *member).then(|| f.name.clone())
}

fn of_instance(f: &FnDecl) -> bool {
    f.member.as_ref().is_some_and(|m| m.of.is_some())
}

/// Whether the global `name` is a member of an instance.
pub(crate) fn is_member(g: &Globals, name: &str) -> bool {
    let decl = g.get(name).and_then(|g| g.decl.as_deref());
    decl.is_some_and(|d| d.fns().any(|f| *f.name == *name && of_instance(f)))
}

/// The function, the member and the parameters of the type that `t` has, when it is a law as the module comment says.
pub(crate) fn short_law(t: &Term) -> Option<(&Name, &Name, Vec<&TermRef>)> {
    let Term::Field { scrut, field, .. } = t else { return None };
    let (Term::Global { name, .. }, args) = spine(scrut) else { return None };
    is_member_name(field)
        .then(|| (name, field, args.into_iter().map(|(a, _)| a).take_while(|a| !matches!(***a, Term::LeftOut { .. })).collect()))
}

/// The function and the member of `t`, when it is a law in short with all its parts: the parameters of the type, one
/// [`Term::LeftOut`] and the names of members.
pub(crate) fn whole_short_law(t: &Term) -> Option<(&Name, &Name)> {
    let (name, member, own) = short_law(t)?;
    let Term::Field { scrut, .. } = t else { return None };
    let (_, args) = spine(scrut);
    let names = args.get(own.len() + 1..)?;
    names.iter().all(|(a, _)| matches!(***a, Term::Global { .. })).then_some((name, member))
}

/// Whether the function `name` is recorded as the member `member` of some type.
pub(crate) fn is_recorded(g: &Globals, name: &str, member: &str) -> bool {
    let of = name.strip_suffix(member).and_then(|of| of.strip_suffix('.'));
    of.is_some_and(|of| instance(g, of, member).is_some())
}

/// Whether `t` is a call of the function that stands for a member, such as `Ord.le(Seat, a, b)`.
pub(crate) fn calls_member(t: &Term) -> bool {
    let mut head = t;
    while let Term::App { fun, .. } = head {
        head = fun;
    }
    let Term::Global { name, .. } = head else { return false };
    let mut t = t;
    while let Term::App { fun, arg, .. } = t {
        if mark(arg) == Some(name) {
            return true;
        }
        t = fun;
    }
    false
}

/// An argument that is elaborated already.
pub(crate) struct Ready {
    pub term: TermRef,
    /// The parameter that it was checked for, when that is one of another function: of the one that stands for the member, or
    /// of no function yet, as the operand of an operator is.
    pub taken_as: Option<(Mult, V)>,
}

/// What [`Checker::infer_call`] knows of the instances that a call is about. All that looks into it is out of line: what is
/// in that function itself takes space on the stack for every call in a call.
pub(crate) struct Members<'a> {
    span: Span,
    head: &'a Term,
    /// The type of `head`.
    ty: V,
    args: &'a [(&'a TermRef, Span)],
    /// The arguments that are elaborated already.
    ready: Vec<Option<Ready>>,
    /// Which of the arguments left out the expected type said, and no argument.
    by_goal: Vec<bool>,
    /// Which of them are functions of an instance for a parameter with a `by`.
    instances: Vec<bool>,
    /// For each argument that is a mark the argument whose type it is about; empty when there is no mark.
    about: Vec<Option<usize>>,
    /// The type that the marks after it are about.
    of: Option<V>,
    /// The last argument that is not for a member: the type that the ones after it are for, when they are written.
    type_before: Option<(Name, TermRef, Option<V>)>,
}

impl<'a> Members<'a> {
    #[inline(never)]
    pub(crate) fn new((span, head, ty): (Span, &'a Term, &V), args: &'a [(&'a TermRef, Span)], ready: Vec<Option<Ready>>) -> Self {
        let marks = args.iter().any(|(a, _)| mark(a).is_some());
        let about = if marks { (0..args.len()).map(|i| mark(args[i].0).and_then(|_| about(args, i))).collect() } else { Vec::new() };
        Members { span, head, ty: ty.clone(), args, ready, by_goal: Vec::new(), instances: Vec::new(), about, of: None, type_before: None }
    }

    /// Takes what [`Checker::follow`] found.
    #[inline(never)]
    pub(crate) fn follow(&mut self, found: Followed) {
        let ready = found.first.into_iter().chain(found.rest.into_iter().map(|(t, _)| t));
        self.ready = ready.map(|term| Some(Ready { term, taken_as: None })).collect();
        (self.by_goal, self.instances) = (found.by_goal, found.instances);
    }

    pub(crate) fn call(&self) -> Asking<'_> {
        Asking { span: self.span, head: self.head, ty: &self.ty, args: self.args, by_goal: &self.by_goal, instances: &self.instances }
    }

    /// Whether the marks after argument `i` are about it.
    #[inline(never)]
    pub(crate) fn are_about(&self, i: usize) -> bool {
        self.about.get(i + 1).copied().flatten() == Some(i)
    }

    /// Argument `i` has the value `v`.
    #[inline(never)]
    pub(crate) fn are_for(&mut self, i: usize, v: &V) {
        if self.are_about(i) {
            self.of = Some(v.clone());
        }
    }
}

/// A law as a value. Two are the same proof when they are the same law for the same type.
pub(crate) struct Law {
    pub name: Name,
    pub member: Name,
    pub args: Vec<V>,
}

impl Ev<'_> {
    #[inline(never)]
    pub(crate) fn law(&self, env: &mut Here, t: &Term) -> V {
        let Some((name, member, args)) = short_law(t) else { return vbad() };
        let args = args.into_iter().map(|a| self.eval_in(env, a)).collect();
        Rc::new(Val::Neu(Head::Law(Rc::new(Law { name: name.clone(), member: member.clone(), args })), Vec::new()))
    }

    /// `law` as a term, where `args` are those of its type.
    pub(crate) fn written_law(&self, law: &Law, args: Vec<TermRef>, span: Span) -> TermRef {
        let mut names = Vec::new();
        self.rests_on(&law.name, &law.args, &mut Vec::new(), &mut names);
        names.sort();
        let app = |fun, arg| mk(Term::App { fun, arg, span });
        let scrut = args.into_iter().fold(mk(Term::Global { name: law.name.clone(), span }), app);
        let scrut = app(scrut, mk(Term::LeftOut { span }));
        let scrut = names.into_iter().map(|name| mk(Term::Global { name, span })).fold(scrut, app);
        mk(Term::Field { scrut, field: law.member.clone(), span })
    }

    /// Adds the members that the function `name` of an instance gets when the parameters of its type are `args`, and
    /// those that these get. `seen` are the types and members that were looked at.
    fn rests_on(&self, name: &str, args: &[V], seen: &mut Vec<(V, Name)>, out: &mut Vec<Name>) {
        let Some(f) = self.g.get(name).and_then(|g| g.decl.as_deref()).and_then(|d| d.fns().find(|f| *f.name == *name)) else { return };
        let (mut args, mut last) = (args.iter(), None);
        for p in &f.params {
            let Some((member, of)) = asked(&p.name).zip(last) else {
                last = args.next();
                if last.is_none() {
                    return;
                }
                continue;
            };
            let mut of: V = V::clone(of);
            while let Some(base) = self.refined(&of).filter(|_| is_of_values(member)) {
                of = base;
            }
            let of = &of;
            let Val::Neu(Head::Global(d), sp) = &**of else { continue };
            self.budget.charge(1 + seen.len() as u64);
            if self.budget.spent() || seen.iter().any(|(v, m)| Rc::ptr_eq(v, of) && **m == *member) {
                continue;
            }
            seen.push((V::clone(of), member.into()));
            let Some(member) = instance(self.g, d, member) else { continue };
            self.rests_on(&member, sp, seen, out);
            if !out.contains(&member) {
                out.push(member);
            }
        }
    }
}

/// The bytes of a law, and where the values of its variables are.
type LawAt = (Vec<u8>, Vec<usize>);

/// The types of the laws that were checked, by what they are and where: a law is the argument of every function on
/// the way to a nested type, and has the same type each time.
#[derive(Default)]
pub(crate) struct Laws {
    /// By the bytes of the law and the values of the variables that it mentions: the same `let` in two arms of a `match` can
    /// have two values. They are kept, so that no other value gets the place in memory of one of them.
    known: std::collections::HashMap<LawAt, (Vec<V>, V)>,
}

impl Checker<'_> {
    /// The member `member` of the instance for the type `ty`, as a term that leaves nothing out. As an argument `for_proof`
    /// a law is in its short form.
    pub(crate) fn member(&mut self, ctx: &Ctx, ty: &V, member: &str, for_proof: bool, span: Span) -> R<TermRef> {
        let deep = self.nested(ty);
        if deep > self.ev.budget.nested.borrow().0 {
            let shown = self.show(ctx, ty);
            let short = shown.char_indices().nth(MOST_SHOWN).map_or_else(|| shown.clone(), |(end, _)| format!("{}..", &shown[..end]));
            *self.ev.budget.nested.borrow_mut() = (deep, member.rsplit_once('.').map_or(member, |(i, _)| i).to_string(), short);
        }
        self.member_of(ctx, ty, member, for_proof, span)
    }

    /// How many types are in each other in `ty`.
    fn nested(&self, ty: &V) -> usize {
        self.ev.budget.charge(1);
        match &**ty {
            Val::Neu(Head::Global(_), sp) if !self.ev.budget.spent() => sp.iter().map(|a| self.nested(a) + 1).max().unwrap_or(0),
            _ => 0,
        }
    }

    fn member_of(&mut self, ctx: &Ctx, ty: &V, member: &str, for_proof: bool, span: Span) -> R<TermRef> {
        match &**ty {
            Val::Neu(Head::Var(l), sp) if sp.is_empty() => {
                let Some(of) = ctx.names.get(*l) else { return Err(()) };
                let name = format!("{of}.{member}");
                let mut behind = (*l + 1..ctx.depth()).take_while(|k| ctx.names[*k].contains('.'));
                if let Some(at) = behind.find(|k| *ctx.names[*k] == *name) {
                    let idx = u32::try_from(ctx.depth() - 1 - at).map_err(|_| ())?;
                    return Ok(mk(Term::Var { idx, span }));
                }
            }
            Val::Neu(Head::Global(d), sp) if self.ev.g.get(d).is_some_and(|g| matches!(g.kind, Kind::Data { .. } | Kind::Opaque)) => {
                if let Some(name) = instance(self.ev.g, d, member) {
                    let of_laws = self.ev.g.get(&name).and_then(|g| g.decl.as_deref()).is_some_and(|d| {
                        d.fns().any(|f| f.name == name && f.params.iter().any(|p| p.mult == Mult::Ghost && asked(&p.name).is_some()))
                    });
                    if for_proof && of_laws {
                        let args = sp.iter().map(|a| self.quote(ctx, a, span)).collect::<R<Vec<_>>>()?;
                        return Ok(self.ev.written_law(&Law { name, member: member.into(), args: sp.clone() }, args, span));
                    }
                    return self.whole(ctx, &name, sp, span);
                }
                if is_of_values(member) && self.refined(ty).is_some() {
                    return self.of_values(ctx, ty, member, for_proof, span);
                }
            }
            _ => {}
        }
        self.no_instance(ctx, ty, member, span)
    }

    /// The member `member` for the refinement `ty`: `fn(a, b) => V.std.Ord.le(a.self, b.self)`, with the member of the type
    /// of its values.
    #[inline(never)]
    fn of_values(&mut self, ctx: &Ctx, ty: &V, member: &str, for_proof: bool, span: Span) -> R<TermRef> {
        let base = self.unrefined(ty);
        let of = self.member_of(ctx, &base, member, for_proof, span)?;
        // The type that it has to have: that of the function of the interface, for this type and its members.
        let Some(mut rest) = self.ev.g.get(member).map(|g| g.ty.clone()) else { return Err(()) };
        let mut law = false;
        while let Val::Pi(m, p, _, c) = &*rest {
            let v = match asked(p) {
                Some(own) if own == member => {
                    law = *m == Mult::Ghost;
                    vbad()
                }
                // No type mentions a proof.
                Some(_) if *m == Mult::Ghost => vbad(),
                Some(before) => {
                    let before = self.member_of(ctx, ty, before, false, span)?;
                    self.eval(ctx, &before)
                }
                None => ty.clone(),
            };
            let is_last = asked(p) == Some(member);
            let next = self.ev.inst(c, v);
            rest = next;
            if is_last {
                break;
            }
        }
        let lambda = self.expanded(ctx, &of, &rest)?;
        self.check(&mut ctx.clone(), &lambda, &rest, if law { Mode::Ghost } else { Mode::Runtime }, Pos::Other)
    }

    /// The function `name` of an instance with the parameters `args` of its type and all members it asks for.
    fn whole(&mut self, ctx: &Ctx, name: &Name, args: &[V], span: Span) -> R<TermRef> {
        let Some(g) = self.ev.g.get(name) else { return Err(()) };
        let mut rest = g.ty.clone();
        let mut t = mk(Term::Global { name: name.clone(), span });
        let (mut given, mut last) = (args.iter(), None);
        while let Val::Pi(m, p, _, c) = &*rest {
            let (arg, v) = match (asked(p), &last) {
                (Some(member), Some(of)) => {
                    let of: V = V::clone(of);
                    (self.member_of(ctx, &of, member, *m == Mult::Ghost, span)?, vbad())
                }
                _ => {
                    let Some(a) = given.next() else { break };
                    last = Some(a.clone());
                    (self.quote(ctx, a, span)?, a.clone())
                }
            };
            t = mk(Term::App { fun: t, arg, span });
            let next = self.ev.inst(c, v);
            rest = next;
        }
        Ok(t)
    }

    /// Checks `of`, which stands for an argument that a call leaves to an instance, for a parameter of the type `dom`. The
    /// text of the program does not have it, so what is wrong with it is said of the call.
    #[inline(never)]
    pub(crate) fn instance_argument(&mut self, ctx: &mut Ctx, of: &TermRef, dom: &V, mode: Mode) -> R<TermRef> {
        let before = self.diags.len();
        // Nor is what this leaves out itself a finding for the text: it would stand where those of the call do.
        let finds = self.ev.budget.finds.clone();
        let found = finds.as_ref().map_or(0, |f| f.borrow().len());
        let checked = self.apart(|me| me.check(ctx, of, dom, mode, Pos::Other));
        if let Some(f) = finds {
            f.borrow_mut().truncate(found);
        }
        if checked.is_err() {
            let mut called = of;
            while let Term::Lam { body, .. } = &**called {
                called = body;
            }
            if let (Term::Global { name, .. }, Some(d)) = (spine(called).0, self.diags.get_mut(before)) {
                d.notes.push(format!("the call leaves an argument out, which is what `{name}` is for its type; hint: give another one"));
            }
        }
        checked
    }

    /// Argument `i` of a call, whose parameter is `(mult, name, dom)`, when it is elaborated already or a member.
    #[inline(never)]
    pub(crate) fn member_argument(
        &mut self,
        ctx: &mut Ctx,
        members: &Members,
        i: usize,
        (mult, name, dom): (Mult, &Name, &V),
        mode: Mode,
    ) -> R<Option<R<TermRef>>> {
        let arg = members.args[i].0;
        if let Some(Some(Ready { term, taken_as })) = members.ready.get(i) {
            return Ok(Some(match taken_as {
                Some((m, ty)) if !self.same_parameter(ctx, (*m, ty), (mult, dom), mode) => self.mismatch(ctx, arg.span(), dom, ty),
                _ => Ok(term.clone()),
            }));
        }
        if let (Some(name), Some(of)) = (mark(arg), &members.of) {
            let t = self.member(ctx, of, name, mult == Mult::Ghost, arg.span())?;
            return Ok(Some(self.check_member(ctx, &t, dom, mode)));
        }
        // A member that another one gets, for a type inside of its type.
        let is_member = mode == Mode::Runtime
            && matches!(**arg, Term::App { .. })
            && members.type_before.as_ref().is_some_and(|(of, ..)| asked_of(name, of).is_some());
        Ok(is_member.then(|| self.check_member(ctx, arg, dom, mode)))
    }

    /// Argument `i` for the parameter `name` is `ae`. What a program writes there for a member is looked at.
    #[inline(never)]
    pub(crate) fn stands_there(&mut self, ctx: &Ctx, members: &mut Members, i: usize, name: &Name, ae: &TermRef) -> R<()> {
        if asked(name).is_none() {
            members.type_before = Some((name.clone(), ae.clone(), None));
            return Ok(());
        }
        let by_hand = mark(members.args[i].0).is_none() && !matches!(members.ready.get(i), Some(Some(_)));
        let Some((before, of, value)) = &mut members.type_before else { return Ok(()) };
        let Some(member) = asked_of(name, before).filter(|_| by_hand) else { return Ok(()) };
        let of = value.get_or_insert_with(|| self.eval(ctx, of)).clone();
        self.stands_for_member(ctx, ae, &of, member)
    }

    /// The law `t` in its short form: checks the call that it stands for, whose type is its type.
    /// It is a proof and never runs, so it stands only where nothing does.
    #[inline(never)]
    pub(crate) fn instance_law(&mut self, ctx: &mut Ctx, t: &Term, mode: Mode) -> R<(TermRef, V)> {
        let span = t.span();
        let unknown = |me: &mut Self| me.err(E_NO_INSTANCE, span, "this is no law of an instance");
        let Some((name, member, args)) = short_law(t) else { return unknown(self) };
        if mode != Mode::Ghost || !is_recorded(self.ev.g, name, member) {
            return unknown(self);
        }
        let mut free = std::collections::BTreeSet::new();
        for a in &args {
            walk(a, 0, &mut |t, k| {
                if let Term::Var { idx, .. } = t {
                    free.extend((*idx as usize).checked_sub(k as usize));
                }
            });
        }
        let Some(at) = free.iter().map(|i| ctx.env.iter().rev().nth(*i).cloned()).collect::<Option<Vec<V>>>() else {
            return unknown(self);
        };
        let key = (term_bytes(t), at.iter().map(|v| Rc::as_ptr(v) as usize).collect());
        self.ev.budget.charge(1 + key.0.len() as u64 / 16);
        if let Some((_, ty)) = self.laws.known.get(&key) {
            return Ok((mk(t.clone()), ty.clone()));
        }
        let given = args.len();
        let args: Vec<V> = args.into_iter().map(|a| self.eval(ctx, a)).collect();
        let call = self.whole(ctx, name, &args, span)?;
        // Each parameter of the type once, and the names that belong to it.
        let own = self
            .ev
            .g
            .get(name)
            .and_then(|g| g.decl.as_deref())
            .and_then(|d| d.fns().find(|f| f.name == *name))
            .map_or(0, |f| f.params.iter().take(spine(&call).1.len()).filter(|p| asked(&p.name).is_none()).count());
        let Some(quoted) = args.iter().map(|a| self.quote(ctx, a, span)).collect::<R<Vec<_>>>().ok().filter(|_| own == given) else {
            return unknown(self);
        };
        let written = self.ev.written_law(&Law { name: name.clone(), member: member.clone(), args }, quoted, span);
        let (_, ty) = self.infer_call(ctx, &call, Vec::new(), Mode::Ghost, Pos::Other)?;
        // What is found again is given back as it stands, so only what is written out already is remembered.
        if term_bytes(&written) == key.0 {
            self.laws.known.insert(key, (at, ty.clone()));
        }
        Ok((written, ty))
    }

    /// Refuses `a`, the argument for the member `member` of the type `of`, when it is a function of an instance or a
    /// parameter for a member, but not this one. Any other function is an order that the program gives by hand.
    pub(crate) fn stands_for_member(&mut self, ctx: &Ctx, a: &TermRef, of: &V, member: &str) -> R<()> {
        let given = without_eta(a);
        let wrong = |me: &mut Self| {
            let (shown, given) = (me.show(ctx, of), render(&given, &ctx.names));
            let d = Diag::new(E_NO_INSTANCE, a.span(), format!("`{given}` is not `{member}` of `{shown}`"))
                .note(format!("hint: what an instance has is for its own type only; leave the argument out, or give a function of your own for `{member}`"));
            me.diags.push(d);
            Err(())
        };
        if let Term::Var { idx, .. } = &*given {
            let is_member = |l: &usize| {
                let of = (0..*l).rev().find(|k| asked(&ctx.names[*k]).is_none());
                of.is_some_and(|k| asked_of(&ctx.names[*l], &ctx.names[k]).is_some())
            };
            let level = ctx.depth().checked_sub(*idx as usize + 1).filter(is_member);
            let Some(level) = level else { return Ok(()) };
            let its = match &**of {
                Val::Neu(Head::Var(t), sp) if sp.is_empty() => {
                    let name = format!("{}.{member}", ctx.names.get(*t).map_or("", |n| &**n));
                    (*t + 1..ctx.depth()).take_while(|k| ctx.names[*k].contains('.')).find(|k| *ctx.names[*k] == *name)
                }
                _ => None,
            };
            return if its == Some(level) { Ok(()) } else { wrong(self) };
        }
        let (name, own) = if let Some((name, m, args)) = short_law(&given) {
            if **m != *member {
                return wrong(self);
            }
            (name.clone(), args.into_iter().cloned().collect::<Vec<_>>())
        } else {
            let (Term::Global { name, .. }, args) = spine(&given) else { return Ok(()) };
            let f = self.ev.g.get(name).and_then(|g| g.decl.as_deref()).and_then(|d| d.fns().find(|f| f.name == *name));
            let Some(f) = f.filter(|f| of_instance(f)) else { return Ok(()) };
            (name.clone(), f.params.iter().zip(args).filter(|(p, _)| asked(&p.name).is_none()).map(|(_, (a, _))| a.clone()).collect())
        };
        let Val::Neu(Head::Global(d), sp) = &**of else { return wrong(self) };
        if instance(self.ev.g, d, member).as_ref() != Some(&name) || own.len() != sp.len() {
            return wrong(self);
        }
        for (x, y) in own.iter().zip(sp) {
            let x = self.eval(ctx, x);
            if !self.ev.conv(ctx.depth(), &x, y) {
                return wrong(self);
            }
        }
        Ok(())
    }

    /// Whether the last of the `marks` members behind the first parameter of `ty` is a proof.
    pub(crate) fn asks_for_proof(&mut self, ty: &V, marks: usize) -> bool {
        let mut rest = ty.clone();
        for _ in 0..marks {
            let Val::Pi(_, _, _, c) = &*rest else { return false };
            let next = self.ev.inst(c, vbad());
            rest = next;
        }
        matches!(&*rest, Val::Pi(Mult::Ghost, ..))
    }

    /// The functions of the interface `name` without its laws, as they are written there.
    fn functions_of(&self, name: &str) -> Vec<String> {
        let mut own: Vec<(u32, String)> = self
            .ev
            .g
            .names()
            .filter_map(|n| {
                let member = n.strip_prefix(name)?.strip_prefix('.').filter(|m| !m.contains('.'))?;
                let g = self.ev.g.get(n)?;
                let Decl::Fn(f) = g.decl.as_deref()? else { return None };
                let proves = matches!(&*f.ret, Term::Eq { .. });
                (!proves).then(|| (f.span.start, member.to_string()))
            })
            .collect();
        own.sort();
        own.dedup();
        own.into_iter().map(|(_, m)| m).collect()
    }

    fn no_instance<T>(&mut self, ctx: &Ctx, ty: &V, member: &str, span: Span) -> R<T> {
        let interface = member.rsplit_once('.').map_or(member, |(i, _)| i);
        let shown = self.show(ctx, ty);
        let hint = match &**ty {
            Val::Neu(Head::Var(_), sp) if sp.is_empty() => {
                format!("hint: `{shown}` is any type here; ask for one that has it: `where {shown}: {interface}`")
            }
            Val::Neu(Head::Global(_), _) if OPERATED.contains(&interface) && self.refined(ty).is_some() => {
                let base = self.unrefined(ty);
                let base = self.show(ctx, &base);
                if is_of_values(member) {
                    format!(
                        "hint: write `instance {interface}({base}) {{ .. }}`: `{shown}` is a refinement of `{base}` and has what that has"
                    )
                } else {
                    format!("hint: `{shown}` is a refinement of `{base}`, and what `{member}` gives need not be one; ask for `{base}`: `f({base}, ..)`")
                }
            }
            Val::Neu(Head::Global(d), sp) => {
                let of = if sp.is_empty() { d.to_string() } else { format!("{d}(..)") };
                let file = |name: &str| Some(self.ev.g.get(name)?.decl.as_ref()?.span().file);
                if file(d) != Some(span.file) && file(member) != Some(span.file) {
                    format!(
                        "hint: `instance {interface}({of})` stands in the file of `{d}` or in that of `{interface}`; where neither is yours, declare a type of your own around `{of}`"
                    )
                } else if OPERATED.contains(&interface) {
                    format!(
                        "hint: write `instance {interface}({of}) by derive`, or with the functions between `{{` and `}}`, in the file of `{d}` or in that of `{interface}`, before this"
                    )
                } else {
                    let own = self.functions_of(interface);
                    let has: Vec<String> = own.iter().map(|m| format!("`{d}.{m}`")).collect();
                    format!(
                        "hint: write `instance {interface}({of}) {{ .. }}` before this, or `instance {interface}({of}) by derive` if there is {}; `derive ({})` after the type writes those that it knows",
                        has.join(", "),
                        own.join(", ")
                    )
                }
            }
            _ => "hint: only a type with a name has instances; declare one around this".to_string(),
        };
        let d =
            Diag::new(E_NO_INSTANCE, span, format!("no instance `{interface}({shown})`: this needs `{member}` for that type")).note(hint);
        self.diags.push(d);
        Err(())
    }

    /// For a call of the function that stands for a member, such as `Ord.le(Seat, a, b)`: the call
    /// of the member of the instance, `Seat.Ord.le(a, b)`, and which of its arguments are
    /// elaborated already.
    #[allow(clippy::type_complexity)]
    pub(crate) fn of_member(
        &mut self,
        ctx: &mut Ctx,
        t: &Term,
        goal: Option<&V>,
        given: &mut Vec<(TermRef, V)>,
        mode: Mode,
    ) -> R<Option<(TermRef, Vec<Option<Ready>>)>> {
        let (head, args) = spine(t);
        let Term::Global { name, span } = head else { return Ok(None) };
        let marks = args.iter().skip(1).take_while(|(a, _)| mark(a).is_some()).count();
        if marks == 0 || args.get(marks).and_then(|(a, _)| mark(a)) != Some(name) {
            return Ok(None);
        }
        let Some(g) = self.ev.g.get(name) else { return Ok(None) };
        // A law of a type parameter is gone when the program runs, but not the function that stands for
        // it, which can be called there like any lemma.
        if mode == Mode::Runtime && self.asks_for_proof(&g.ty, marks) {
            return Ok(None);
        }
        let (of, ready) = if left_out(&args) > 0 {
            let fty = g.ty.clone();
            let found = self.follow(ctx, (t.span(), head, &fty), &args, goal, std::mem::take(given), (mode, false))?;
            let Some(of) = found.first.into_iter().next() else { return Err(()) };
            (of, found.rest.into_iter().map(|(term, by)| Some(Ready { term, taken_as: Some(by) })).collect())
        } else {
            (self.infer(ctx, args[0].0, Mode::Ghost, Pos::Other)?.0, Vec::new())
        };
        let mut ty = self.eval(ctx, &of);
        // For values of a refinement it is the function for the values in them, and these are read again.
        let ready = if is_of_values(name) && self.refined(&ty).is_some() {
            ty = self.unrefined(&ty);
            Vec::new()
        } else {
            ready
        };
        let f = self.member(ctx, &ty, name, false, *span)?;
        let own = spine(&f).1.len();
        let call = args.iter().skip(1 + marks).fold(f, |fun, (arg, span)| mk(Term::App { fun, arg: (*arg).clone(), span: *span }));
        Ok(Some((call, std::iter::repeat_with(|| None).take(own).chain(ready).collect())))
    }

    /// Refuses `f`, a function of the type `ty` that says it is a member of an instance, unless it is a `fn` with the name of
    /// that member and the type of the function that stands for it, for the type of the instance. `f` is not declared yet.
    pub(crate) fn member_type(&mut self, f: &FnDecl, ty: &V) -> R<()> {
        let Some(MemberOf { of: Some(of), member }) = &f.member else { return Ok(()) };
        let stands = member;
        let wrong =
            |me: &mut Self, what: String| me.err(E_NO_INSTANCE, f.span, format!("`{}` is not `{member}` of `{of}`: {what}", f.name));
        let (Some(asked), Some(data)) = (self.ev.g.get(member), self.ev.g.get(of)) else {
            return wrong(self, "there is no such type or no such member".into());
        };
        if f.kind != FnKind::Total || *f.name != *format!("{of}.{member}") {
            return wrong(self, "expected a `fn` with that name".into());
        }
        // The parameters of the type, each with the members that are asked for it.
        let mut ctx = Ctx::default();
        let (mut own, mut left, mut last): (V, V, Option<Name>) = (ty.clone(), data.ty.clone(), None);
        let mut t = mk(Term::Global { name: of.clone(), span: f.span });
        while let Val::Pi(mult, name, dom, rest) = &*own.clone() {
            if last.as_ref().and_then(|of| asked_of(name, of)).is_none() {
                let Val::Pi(_, _, _, more) = &*left.clone() else { break };
                left = self.ev.inst(more, vvar(ctx.depth()));
                t = mk(Term::App { fun: shift(&t, 1), arg: mk(Term::Var { idx: 0, span: f.span }), span: f.span });
                last = Some(name.clone());
            } else {
                t = shift(&t, 1);
            }
            own = self.ev.inst(rest, vvar(ctx.depth()));
            ctx.push_var(name.clone(), *mult, dom.clone());
        }
        let asked = asked.ty.clone();
        let Val::Pi(_, param, sort, rest) = &*asked else { return wrong(self, format!("`{member}` is no member of an interface")) };
        let t = self.check_arg(&mut ctx, &t, sort, Mode::Ghost, Pos::Other)?;
        let of = self.eval(&ctx, &t);
        let mut wanted = self.ev.inst(rest, of.clone());
        let mut k = 0;
        while let Val::Pi(mult, name, _, rest) = &*wanted.clone() {
            let Some(member) = asked_of(name, param) else { break };
            k += 1;
            // Most are not in the type of this one, and `f` need not have what they ask for.
            let v = if in_type(self.ev.g, stands, k) {
                let t = self.member(&ctx, &of, member, *mult == Mult::Ghost, f.span)?;
                self.eval(&ctx, &t)
            } else {
                vbad()
            };
            wanted = self.ev.inst(rest, v);
        }
        if self.fits(&mut ctx, &own, &wanted, Mode::Runtime) {
            return Ok(());
        }
        let (wanted, own) = (self.show(&ctx, &wanted), self.show(&ctx, &own));
        wrong(self, format!("expected the type `{wanted}`, found `{own}`"))
    }
}

/// `fn(x, y) => f(x, y)` as `f`.
fn without_eta(t: &TermRef) -> TermRef {
    let (mut n, mut body) = (0, t);
    while let Term::Lam { body: b, .. } = &**body {
        (n, body) = (n + 1, b);
    }
    for i in 0..n {
        match &**body {
            Term::App { fun, arg, .. } if matches!(**arg, Term::Var { idx, .. } if idx == i) => body = fun,
            _ => return t.clone(),
        }
    }
    unshift(body, n).unwrap_or_else(|()| t.clone())
}

/// Whether `decl`, a declaration of the parser, asks for a member of an instance or is a function that
/// asks for some.
pub fn asks(decl: &Decl) -> bool {
    let mut found = false;
    for f in decl.fns() {
        found |= f.params.iter().any(|p| p.name.contains('.'));
        walk(&f.body, 0, &mut |t, _| found |= mark(t).is_some());
    }
    found
}

/// The functions that `f`, elaborated, gets from instances, each with the place of the call.
/// `is_member` tells the names of these.
pub fn members_in(f: &FnDecl, is_member: &dyn Fn(&str) -> bool) -> Vec<(Span, Name)> {
    let mut out = Vec::new();
    walk(&f.body, 0, &mut |t, _| {
        if let Term::Global { name, span } = t {
            if is_member(name) && *f.name != **name && !out.contains(&(*span, name.clone())) {
                out.push((*span, name.clone()));
            }
        }
    });
    out
}
