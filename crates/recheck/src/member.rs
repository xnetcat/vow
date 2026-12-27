//! Members of instances (docs/LANGUAGE.md 5.14): which function a type has for a member of an interface, by the record
//! of this checker, and the laws of nested types.
//!
//! A parameter `T.Ord.le` behind the type parameter `T` is for the member `Ord.le` of whatever type is given for `T`.
//! Nothing about types says so: any function of the right type would do, and what the program computes could be another
//! order than the one its text means. So a function of an instance is accepted there only for its own member and type
//! ([`Checker::fits`]); every other function is one that the program gives by hand. A function is the member of an instance because its declaration says so
//! ([`vow_core::MemberOf`]), which [`crate::statement`] compares with the text, and not because of its name. No call is
//! accepted because of that: its arguments are checked like those of any function. Still a function that says so has to have
//! the type that the interface says ([`Checker::has_type_of_member`]).
//!
//! `P.Ord.total(A, B)` with the name of the member behind it, a [`Term::Field`], is the law of that instance with all
//! members that it asks for. Its type is that of the whole call, which is written out and checked here, once for each type.

use std::rc::Rc;

use vow_core::{Decl, FnDecl, FnKind, MemberOf, Mult, Name, Span, Term, TermRef};

use crate::check::{err, Checker, Mode, Pos};
use crate::codes::*;
use crate::computed::unrefined;
use crate::decl_terms;
use crate::env::*;
use crate::machine::{Ctx, R};
use crate::statement::is_refinement;

/// The member that a parameter with this name is for. Only the parser makes a name with a dot.
pub(crate) fn asked(name: &str) -> Option<&str> {
    if name.starts_with('%') {
        return None;
    }
    name.split_once('.').map(|(_, m)| m)
}

/// The member that the parameter `name` behind the type parameter `of` is for. The operation of a service has a dot in
/// its name, too, and there is no parameter with the name of the service before it.
pub(crate) fn asked_of<'n>(name: &'n str, of: &str) -> Option<&'n str> {
    name.strip_prefix(of)?.strip_prefix('.')
}

/// Whether a refinement (5.11) has the member `member` of the type of its values, and none of its own. Not `std.Add.add`,
/// which gives a value for which nobody has shown the condition.
pub(crate) fn is_of_values(member: &str) -> bool {
    matches!(member.rsplit_once('.'), Some(("std.Ord" | "std.Equal" | "std.Show", _)))
}

/// Whether `member` is one of an interface that operators and texts stand for, of which a refinement has no instance (5.14).
pub(crate) fn is_of_operators(member: &str) -> bool {
    let of = member.rsplit_once('.').map(|(of, _)| of);
    matches!(of, Some("std.Ord" | "std.Equal" | "std.Show" | "std.Add" | "std.Sub" | "std.Mul"))
}

/// Whether the variable `idx` is the parameter for a member of a type parameter.
fn is_parameter(ctx: &Ctx, idx: u32) -> bool {
    let Some(name) = ctx.get(idx).map(|e| e.name.clone()).filter(|n| asked(n).is_some()) else { return false };
    let mut before = (idx + 1..).map_while(|i| ctx.get(i));
    before.find(|e| asked(&e.name).is_none()).is_some_and(|e| asked_of(&name, &e.name).is_some())
}

/// The function that is `member` of the instance for the type `of`.
pub(crate) fn recorded(g: &Globals, of: &str, member: &str) -> Option<Name> {
    let name = format!("{of}.{member}");
    match &g.get(&name)?.kind {
        Kind::Fn { member: Some(m), .. } if m.of.as_deref() == Some(of) && *m.member == *member => Some(name.into()),
        _ => None,
    }
}

/// A law in the short form: the function, the parameters of its type, and the names of all members that it rests on.
pub(crate) struct Short {
    pub name: Name,
    pub member: Name,
    pub args: Vec<TermRef>,
    pub names: Vec<TermRef>,
}

pub(crate) fn short(t: &Term) -> Option<Short> {
    let Term::Field { scrut, field, .. } = t else { return None };
    let (head, mut args) = spine(scrut);
    let Term::Global { name, .. } = &*head else { return None };
    let end = args.iter().position(|a| matches!(**a, Term::LeftOut { .. })).filter(|_| field.contains('.'))?;
    let names = args.split_off(end).split_off(1);
    Some(Short { name: name.clone(), member: field.clone(), args, names })
}

/// Whether the function of `law` is recorded as that member of some type.
fn is_law_of(g: &Globals, law: &Short) -> bool {
    let of = law.name.strip_suffix(&*law.member).and_then(|d| d.strip_suffix('.'));
    of.is_some_and(|of| recorded(g, of, &law.member).is_some())
}

/// What in `d` is not elaborated, wherever it stands: the code, the place and the words for it. Only a law in short has a
/// field access and an argument that is left out, one of each.
pub(crate) fn unelaborated(g: &Globals, d: &Decl) -> Option<(&'static str, Span, &'static str)> {
    let mut found = None;
    let is_own = |l: &Short| d.fns().any(|f| f.name == l.name && f.member.as_ref().is_some_and(|m| m.member == l.member));
    for t in decl_terms(d) {
        let (mut laws, mut left_out, mut last) = (0u64, 0u64, Span::NONE);
        any_node(t, &mut |n| {
            found = match n {
                Term::Hole { span } => Some((E_HOLE, *span, "a hole in an elaborated declaration")),
                Term::ByType { span, .. } => Some((E_NOT_ELABORATED, *span, "a call without its function")),
                Term::Let { ty: None, span, .. } => Some((E_NOT_ELABORATED, *span, "a let without its type")),
                Term::Match { scrut_ty, motive, arms, span, .. } => {
                    let whole = scrut_ty.is_some() && motive.is_some();
                    let marked = arms.iter().all(|a| a.mults.len() == a.binders.len());
                    let what =
                        if whole { "an arm without its binder multiplicities" } else { "a match without its scrutinee type or motive" };
                    (!whole || !marked).then_some((E_NOT_ELABORATED, *span, what))
                }
                Term::LeftOut { span } => {
                    (left_out, last) = (left_out + 1, *span);
                    None
                }
                Term::Field { span, .. } => match short(n) {
                    Some(l) if l.names.iter().all(|n| matches!(**n, Term::Global { .. })) => {
                        laws += 1;
                        (!is_own(&l) && !is_law_of(g, &l)).then_some((E_MEMBER, *span, "this is no law of an instance"))
                    }
                    _ => Some((E_NOT_ELABORATED, *span, "a field access")),
                },
                _ => None,
            };
            found.is_some()
        });
        found = found.or((laws != left_out).then_some((E_NOT_ELABORATED, last, "an argument that is left out")));
        if found.is_some() {
            break;
        }
    }
    found
}

/// A law whose type is known, and where: a law that mentions variables has it only among the same ones.
pub(crate) struct Known {
    mark: u64,
    law: Short,
    /// The types and the values of the variables.
    scope: Vec<(TermRef, Option<TermRef>)>,
    ty: TermRef,
}

/// A number that equal types have in common.
fn mark(t: &Term, n: &mut u64) {
    let add = |n: &mut u64, x: u64| *n = (n.rotate_left(7) ^ x).wrapping_mul(0x9e37_79b9_7f4a_7c15);
    match t {
        Term::Global { name, .. } => name.bytes().for_each(|b| add(n, u64::from(b))),
        Term::Var { idx, .. } => add(n, u64::from(*idx) + 1000),
        Term::App { fun, arg, .. } => {
            add(n, 1);
            mark(fun, n);
            mark(arg, n);
        }
        _ => add(n, 2),
    }
}

impl Checker<'_> {
    /// The parameters of the global `name` and whether each is a proof or a type.
    fn parameters(&self, name: &str) -> Vec<(Mult, Name)> {
        let mut out = Vec::new();
        let mut ty = self.m.g.get(name).map(|g| g.ty.clone());
        while let Some(Term::Pi { mult, name, cod, .. }) = ty.as_deref() {
            out.push((*mult, name.clone()));
            ty = Some(cod.clone());
        }
        out
    }

    /// The data type or builtin type that `ty` is, with its parameters, or the variable.
    fn head_of(&self, ctx: &Ctx, ty: &TermRef) -> R<(TermRef, Vec<TermRef>)> {
        Ok(spine(&self.m.whnf(ctx, ty)?))
    }

    /// The parameter for `member` of the variable `idx`, a type parameter.
    fn of_variable(ctx: &Ctx, idx: u32, member: &str) -> Option<TermRef> {
        let of = &ctx.get(idx)?.name;
        let name = format!("{of}.{member}");
        let behind = (0..idx).rev().take_while(|i| ctx.get(*i).is_some_and(|e| asked(&e.name).is_some()));
        behind.into_iter().find(|i| ctx.get(*i).is_some_and(|e| *e.name == *name)).map(var)
    }

    /// The member `member` for the type `ty`, with everything that it asks for; `None` when the type has none.
    fn member(&mut self, ctx: &mut Ctx, ty: &TermRef, member: &str, proof: bool) -> R<Option<TermRef>> {
        let _g = self.m.enter()?;
        self.m.tick(1)?;
        let (head, args) = self.head_of(ctx, ty)?;
        match &*head {
            Term::Var { idx, .. } if args.is_empty() => Ok(Self::of_variable(ctx, *idx, member)),
            Term::Global { name, .. } => {
                let Some(f) = recorded(self.m.g, name, member) else {
                    let values = if is_of_values(member) { self.values_of(ctx, ty)? } else { None };
                    return values.map_or(Ok(None), |of| self.of_values(ctx, ty, &of, member, proof));
                };
                if proof && self.parameters(&f).iter().any(|(m, p)| *m == Mult::Ghost && asked(p).is_some()) {
                    let names = self.rests_on(ctx, &f, &args)?;
                    let whole = app(apps(global(&f), &args), mk(Term::LeftOut { span: vow_core::Span::NONE }));
                    let scrut = names.iter().fold(whole, |t, n| app(t, global(n)));
                    return Ok(Some(mk(Term::Field { scrut, field: member.into(), span: vow_core::Span::NONE })));
                }
                self.whole(ctx, &f, &args)
            }
            _ => Ok(None),
        }
    }

    /// The type of the values of `ty`, when that is a refinement, or a refinement of one.
    fn values_of(&self, ctx: &Ctx, ty: &TermRef) -> R<Option<TermRef>> {
        let (mut head, mut args) = self.head_of(ctx, ty)?;
        let mut values = None;
        loop {
            let Term::Global { name, .. } = &*head else { return Ok(values) };
            let Some(Kind::Data { decl, .. }) = self.m.g.get(name).map(|g| &g.kind) else { return Ok(values) };
            if !is_refinement(decl) || args.len() != decl.params.len() {
                return Ok(values);
            }
            self.m.tick(1)?;
            let of = self.m.rebind(&decl.ctors[0].fields[0].ty, &args, 0)?;
            (head, args) = self.head_of(ctx, &of)?;
            values = Some(of);
        }
    }

    /// The member `member` of the refinement `ty`, whose values are of the type `of`: `fn(a, b) => V.std.Ord.le(a.self, b.self)`.
    fn of_values(&mut self, ctx: &mut Ctx, ty: &TermRef, of: &TermRef, member: &str, proof: bool) -> R<Option<TermRef>> {
        let Some(f) = self.member(ctx, of, member, proof)? else { return Ok(None) };
        // Its type is that of the function of the interface, for this type and the members before.
        let Some(mut rest) = self.m.g.get(member).map(|g| g.ty.clone()) else { return Ok(None) };
        while let Term::Pi { mult, name, cod, .. } = &*rest.clone() {
            let arg = match asked(name) {
                None => ty.clone(),
                // No type mentions a proof, or the member itself.
                Some(m) if *mult == Mult::Ghost || m == member => global(vow_core::builtins::UNIT_UNIT),
                Some(m) => match self.member(ctx, ty, m, false)? {
                    Some(t) => t,
                    None => return Ok(None),
                },
            };
            rest = self.m.subst1(cod, &arg)?;
            if asked(name) == Some(member) {
                break;
            }
        }
        let refinement = self.head_of(ctx, ty)?.0;
        let mut binders = Vec::new();
        while let Term::Pi { mult, name, dom, cod, .. } = &*rest.clone() {
            binders.push((*mult, name.clone(), dom.clone()));
            ctx.e.push(crate::machine::Entry { name: name.clone(), ty: dom.clone(), mult: *mult, def: None });
            rest = cod.clone();
        }
        let n = binders.len();
        let mut body = self.m.shift(&f, u32::try_from(n).unwrap_or(u32::MAX));
        for ((_, _, dom), idx) in binders.iter().zip((0..u32::try_from(n).unwrap_or(u32::MAX)).rev()) {
            let is_value = matches!((&*spine(dom).0, &*refinement),
                (Term::Global { name: a, .. }, Term::Global { name: b, .. }) if a == b);
            let arg = if is_value { unrefined(&self.m, ctx, var(idx), None) } else { var(idx) };
            body = body.map(|b| app(b, arg));
        }
        ctx.pop(n);
        let span = vow_core::Span::NONE;
        let lambda = binders.into_iter().rev().fold(body?, |body, (mult, name, dom)| mk(Term::Lam { mult, name, dom, body, span }));
        Ok(Some(lambda))
    }

    /// The call of the member `name` for the type with the parameters `of`, without the arguments of its own.
    fn whole(&mut self, ctx: &mut Ctx, name: &str, of: &[TermRef]) -> R<Option<TermRef>> {
        let mut t = global(name);
        let (mut of, mut last) = (of.iter(), None);
        for (mult, p) in self.parameters(name) {
            let arg = match (asked(&p), last) {
                (Some(m), Some(ty)) => match self.member(ctx, ty, m, mult == Mult::Ghost)? {
                    Some(a) => a,
                    None => return Ok(None),
                },
                _ => {
                    last = of.next();
                    let Some(a) = last else { break };
                    a.clone()
                }
            };
            t = app(t, arg);
        }
        Ok(of.next().is_none().then_some(t))
    }

    /// Refuses `f`, which is not declared yet, when it says that it is a member of an instance and is no `fn` with the name of
    /// that member, or its type is not the one of the member for the type of the instance.
    pub(crate) fn has_type_of_member(&mut self, f: &FnDecl) -> R<()> {
        let Some(MemberOf { of: Some(of), member }) = &f.member else { return Ok(()) };
        let wrong =
            || err(E_MEMBER, f.span, format!("`{}` does not have the name and the type of the member `{member}` of `{of}`", f.name));
        let Some((asked_type, param, sort)) = self.m.g.get(member).and_then(|g| match &*g.ty {
            Term::Pi { name, dom, cod, .. } => Some((cod.clone(), name.clone(), dom.clone())),
            _ => None,
        }) else {
            return wrong();
        };
        if self.m.g.get(of).is_none() || f.kind != FnKind::Total || *f.name != *format!("{of}.{member}") {
            return wrong();
        }
        // The parameters of the type come first in `f`, each before the members that are asked for it.
        let (mut ctx, mut levels, mut last) = (Ctx::default(), Vec::new(), None::<&Name>);
        let of_type = self.parameters(of).len();
        for p in &f.params {
            if last.and_then(|of| asked_of(&p.name, of)).is_none() {
                if levels.len() == of_type {
                    break;
                }
                levels.push(ctx.len());
                last = Some(&p.name);
            }
            ctx.push(p.name.clone(), p.ty.clone(), p.mult);
        }
        let own = pis(&f.params[ctx.len()..], false, f.ret.clone());
        let args: Vec<TermRef> = levels.iter().filter_map(|l| u32::try_from(ctx.len() - 1 - l).ok()).map(var).collect();
        let ty = apps(global(of), &args);
        self.check(&mut ctx, &ty, &sort, Mode::Ghost, Pos::Other)?;
        // Behind the members of the interface, which `f` need not have when they are not mentioned there.
        let (mut wanted, mut asked) = (asked_type, Vec::new());
        while let Term::Pi { mult, name, cod, .. } = &*wanted.clone() {
            let Some(m) = asked_of(name, &param) else { break };
            asked.push((m.to_string(), *mult == Mult::Ghost));
            wanted = cod.clone();
        }
        let mut given = vec![ty.clone()];
        for (m, proof) in &asked {
            let idx = u32::try_from(asked.len() - given.len()).unwrap_or(u32::MAX);
            let arg = if self.m.has_free(&wanted, idx)? { self.member(&mut ctx, &ty, m, *proof)? } else { Some(ty.clone()) };
            let Some(arg) = arg else { return wrong() };
            given.push(arg);
        }
        wanted = self.m.rebind(&wanted, &given, 0)?;
        if self.ref_marks_only(&mut ctx, &own, &wanted, Mode::Runtime)? {
            return Ok(());
        }
        wrong()
    }

    /// The names of all members that `whole` has in it, but for the first, in their order.
    fn rests_on(&mut self, ctx: &Ctx, name: &str, of: &[TermRef]) -> R<Vec<Name>> {
        let (mut out, mut seen): (Vec<Name>, Vec<(TermRef, String)>) = (Vec::new(), Vec::new());
        let mut todo: Vec<(Name, Vec<TermRef>)> = vec![(name.into(), of.to_vec())];
        while let Some((name, of)) = todo.pop() {
            let (mut of, mut last) = (of.iter(), None);
            for (_, p) in self.parameters(&name) {
                let (Some(m), Some(ty)) = (asked(&p), last) else {
                    last = of.next();
                    if last.is_none() {
                        break;
                    }
                    continue;
                };
                self.m.tick(1 + seen.len() as u64)?;
                if seen.iter().any(|(t, n)| Rc::ptr_eq(t, ty) && n == m) {
                    continue;
                }
                seen.push((TermRef::clone(ty), m.to_string()));
                let values = if is_of_values(m) { self.values_of(ctx, ty)? } else { None };
                let (head, args) = self.head_of(ctx, values.as_ref().unwrap_or(ty))?;
                let Term::Global { name, .. } = &*head else { continue };
                let Some(f) = recorded(self.m.g, name, m) else { continue };
                if !out.contains(&f) {
                    out.push(f.clone());
                }
                todo.push((f, args));
            }
        }
        out.sort();
        Ok(out)
    }

    /// Whether these are written the same.
    fn same_law(&self, a: &Short, b: &Short) -> R<bool> {
        if a.name != b.name || a.member != b.member || a.args.len() != b.args.len() || a.names.len() != b.names.len() {
            return Ok(false);
        }
        for (x, y) in a.args.iter().chain(&a.names).zip(b.args.iter().chain(&b.names)) {
            if !self.m.syn_eq(x, y)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// The type of the law `t`, in the short form. Nothing of a law runs, so it cannot stand where something does.
    pub(crate) fn law(&mut self, ctx: &mut Ctx, t: &TermRef, mode: Mode) -> R<TermRef> {
        let wrong = || err(E_MEMBER, t.span(), "this is no law of an instance");
        let Some(law) = short(t) else { return err(E_NOT_ELABORATED, t.span(), "a field access") };
        if mode != Mode::Ghost || !is_law_of(self.m.g, &law) {
            return wrong();
        }
        let mut n = 0;
        mark(&apps(global(&law.name), &law.args), &mut n);
        let closed = self.m.fv(t)? == 0;
        // The value of a `let` belongs to its scope as much as its type: two arms of a `match` can have the same names.
        let here: Vec<(TermRef, Option<TermRef>)> =
            if closed { Vec::new() } else { ctx.e.iter().map(|e| (e.ty.clone(), e.def.clone())).collect() };
        let is = |(a, x): &(TermRef, Option<TermRef>), (b, y): &(TermRef, Option<TermRef>)| {
            Rc::ptr_eq(a, b)
                && match (x, y) {
                    (Some(x), Some(y)) => Rc::ptr_eq(x, y),
                    (x, y) => x.is_none() && y.is_none(),
                }
        };
        for k in &self.laws {
            let same = k.mark == n && k.scope.len() == here.len() && k.scope.iter().zip(&here).all(|(a, b)| is(a, b));
            if same && self.same_law(&k.law, &law)? {
                return Ok(k.ty.clone());
            }
        }
        let names = self.rests_on(ctx, &law.name, &law.args)?;
        let listed = names.len() == law.names.len()
            && names.iter().zip(&law.names).all(|(n, t)| matches!(&**t, Term::Global { name, .. } if name == n));
        if !listed {
            return wrong();
        }
        let Some(whole) = self.whole(ctx, &law.name, &law.args)? else { return wrong() };
        let ty = self.infer(ctx, &whole, Mode::Ghost, Pos::Other)?;
        self.laws.push(Known { mark: n, law, scope: here, ty: ty.clone() });
        Ok(ty)
    }

    /// Whether `a`, which was checked, can stand for the member `member` of the type `ty`. A function of an instance
    /// stands for its own member of its own type only, and so does a parameter for a member. Any other function
    /// is an order that the program gives by hand.
    pub(crate) fn fits(&mut self, ctx: &mut Ctx, a: &TermRef, ty: &TermRef, member: &str) -> R<bool> {
        let given = self.without_eta(a)?;
        let (head, args) = spine(&given);
        if let Term::Var { idx, .. } = &*head {
            if !args.is_empty() || !is_parameter(ctx, *idx) {
                return Ok(true);
            }
            let (of, args) = self.head_of(ctx, ty)?;
            let Term::Var { idx: of, .. } = &*of else { return Ok(false) };
            return Ok(
                args.is_empty() && matches!(Self::of_variable(ctx, *of, member).as_deref(), Some(Term::Var { idx: i, .. }) if i == idx)
            );
        }
        // What a member gets itself is compared where that is checked: these are arguments like this one.
        let (name, own) = match short(&given) {
            Some(l) if *l.member == *member => (l.name, l.args),
            Some(_) => return Ok(false),
            None => {
                let Term::Global { name, .. } = &*head else { return Ok(true) };
                if !matches!(self.m.g.get(name).map(|g| &g.kind), Some(Kind::Fn { member: Some(MemberOf { of: Some(_), .. }), .. })) {
                    return Ok(true);
                }
                let of_type = self.parameters(name).into_iter().zip(args).filter(|((_, p), _)| asked(p).is_none()).map(|(_, a)| a);
                (name.clone(), of_type.collect())
            }
        };
        let (of, args) = self.head_of(ctx, ty)?;
        let Term::Global { name: of, .. } = &*of else { return Ok(false) };
        if recorded(self.m.g, of, member).as_ref() != Some(&name) || own.len() != args.len() {
            return Ok(false);
        }
        for (x, y) in own.iter().zip(&args) {
            if !self.m.conv(ctx, x, y)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// `fn(x, y) => f(x, y)` as `f`.
    fn without_eta(&self, t: &TermRef) -> R<TermRef> {
        let (mut n, mut body) = (0u32, t.clone());
        while let Term::Lam { body: b, .. } = &*body.clone() {
            (n, body) = (n + 1, b.clone());
        }
        for i in 0..n {
            let Term::App { fun, arg, .. } = &*body.clone() else { return Ok(t.clone()) };
            if !matches!(**arg, Term::Var { idx, .. } if idx == i) {
                return Ok(t.clone());
            }
            body = fun.clone();
        }
        Ok(self.m.outside(&body, n)?.unwrap_or_else(|| t.clone()))
    }
}
