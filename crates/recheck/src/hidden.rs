//! Rule 9 of docs/LANGUAGE.md 7.2 for what is generic. Such code sees a variable `T` where a type is given, and may use a `T` for as
//! long as it likes. If `T` is a function type, or has a function in it, then a `T` may keep what its function borrows, and the code
//! does not know. So the place that gives the type is refused, if the types that the code sees let it get at such a `T`.
//!
//! Each of these types is one term, which is walked in two contexts at once. They have the same variables: in the one that the code sees
//! those that get a value with a function in it here are variables, in the other they are defined as it. Nothing is substituted.
//! What a variable may become is written beside it (`Who`).

use std::rc::Rc;

use vow_core::builtins::PROC;
use vow_core::{DataDecl, Diag, LoopVar, Mult, Name, Param, Span, Term, TermRef};

use crate::codes::E_OWN_FUNCTION;
use crate::env::*;
use crate::machine::{Ctx, Entry, Machine, R};
use crate::own::{may_copy, type_of, Owner};

/// Who says what type a variable is, if it is one.
#[derive(Clone, Copy, PartialEq)]
pub(crate) enum Who {
    /// Who calls the code around here, and there it is asked whether there is a function in it.
    Outside,
    /// This place, and it has a function in it.
    Here,
    /// Each call of the function whose type is walked through.
    EachCall,
    /// Nobody that can be asked: it came out of a value or from a proc.
    Nobody,
}

/// The two contexts.
#[derive(Clone, Copy, PartialEq)]
enum Side {
    Seen,
    Given,
}

/// How much a type is asked for: to be a function type, or `inside` to have a function in it; and `always`, whatever is found
/// out about its variables, or only perhaps.
#[derive(Clone, Copy)]
struct Want {
    inside: bool,
    always: bool,
}

const IS: Want = Want { inside: false, always: false };
const HAS: Want = Want { inside: true, always: false };

/// The reasons to refuse.
#[derive(Clone, Copy, PartialEq)]
enum Leak {
    Argument,
    Function,
    Equation,
}

/// What the function that gives a type has got before.
#[derive(Clone, Copy, Default)]
struct Got {
    owned: bool,
    function: bool,
    /// A function for the hidden type.
    taker: bool,
}

/// A data type that is looked into: its arguments are terms under `under` variables.
struct Opened {
    data: Name,
    args: Vec<TermRef>,
    under: usize,
}

struct View<'m, 'g> {
    m: &'m Machine<'g>,
    seen: Ctx,
    given: Ctx,
    says: Vec<Who>,
    /// How many variables were there before the walk began.
    outside: usize,
    /// In a field of a data type: what the value owns is asked where it is made.
    in_field: bool,
    /// The data types whose fields were walked through, with what was hidden of their arguments.
    walked: Vec<(Name, Vec<bool>)>,
}

fn unknown_type() -> TermRef {
    mk(Term::Hole { span: Span::NONE })
}

/// Whether what has the type `ty` is a type, or a function that gives one. So is a value of a variable of the kind `Type(1)`, which
/// may stand for `Type`.
fn is_kind(m: &Machine, ctx: &mut Ctx, ty: &TermRef) -> R<bool> {
    let ty = m.whnf(ctx, ty)?;
    Ok(match &*ty {
        Term::Type { .. } | Term::Own { .. } => true,
        Term::Pi { dom, cod, .. } => {
            ctx.push("_".into(), dom.clone(), Mult::Ghost);
            let found = is_kind(m, ctx, cod);
            ctx.pop(1);
            found?
        }
        Term::Hole { .. } | Term::Eq { .. } => false,
        _ => match &*spine(&ty).0 {
            Term::Global { name, .. } if is_type_name(m, name) => false,
            _ => {
                let sort = type_of(m, ctx, &ty)?;
                matches!(&*m.whnf(ctx, &sort)?, Term::Type { level, .. } if *level > 0)
            }
        },
    })
}

/// Whether `name` is a type such as `vec.Vec` or `i64`.
fn is_type_name(m: &Machine, name: &str) -> bool {
    matches!(m.g.get(name).map(|g| &g.kind), Some(Kind::Data { .. } | Kind::DataPending | Kind::BuiltinType | Kind::Opaque))
}

/// Whether the global `name` is a `fn` that gives types.
fn gives_types(m: &Machine, name: &str) -> R<bool> {
    match m.g.get(name) {
        Some(g) if matches!(g.kind, Kind::Fn { .. }) => is_kind(m, &mut Ctx::default(), &g.ty),
        _ => Ok(false),
    }
}

/// Whether what the global function `g` gives may have a type in it: it is one, or a value of a data type above `Type(0)`.
fn gives_what_has_types(m: &Machine, g: &Global) -> R<bool> {
    let mut end = g.ty.clone();
    while let Term::Pi { cod, .. } = &*end {
        end = cod.clone();
    }
    match &*spine(&end).0 {
        Term::Global { name, .. } => match m.g.get(name).map(|g| &g.kind) {
            Some(Kind::Data { decl, .. }) => Ok(level(decl.sort) > 0),
            _ => is_kind(m, &mut Ctx::default(), &g.ty),
        },
        _ => is_kind(m, &mut Ctx::default(), &g.ty),
    }
}

/// The body of the `fn` with this name and the number of its parameters; that of one with `decreases` is in its lemma.
fn body_of(m: &Machine, name: &str) -> Option<(TermRef, usize)> {
    if let Kind::Fn { arity, body: Some(body), .. } = &m.g.get(name)?.kind {
        return Some((body.clone(), *arity));
    }
    let mut ty = m.g.get(&format!("{name}{}", crate::UNFOLD_SUFFIX))?.ty.clone();
    let mut n = 0;
    loop {
        let next = match &*ty {
            Term::Pi { cod, .. } => cod.clone(),
            Term::Eq { rhs, .. } => return Some((rhs.clone(), n)),
            _ => return None,
        };
        n += 1;
        ty = next;
    }
}

/// Whether a value of the data type `decl` may have a function in it when nothing is known of its arguments. If not, then only what
/// they are matters.
fn may_hold(m: &Machine, decl: &DataDecl) -> R<bool> {
    if let Some(known) = m.g.constants.function_in(&decl.name) {
        return Ok(known);
    }
    let mut v = View::new(m, Ctx::default(), Vec::new());
    let args = v.parameters(&decl.params)?;
    let found = v.fields_of(Side::Seen, decl, &args, HAS, &mut Vec::new(), &mut Vec::new())?;
    m.g.constants.keep_function_in(&decl.name, found);
    Ok(found)
}

impl<'m, 'g> View<'m, 'g> {
    fn new(m: &'m Machine<'g>, ctx: Ctx, says: Vec<Who>) -> View<'m, 'g> {
        View { m, given: ctx.clone(), outside: says.len(), seen: ctx, says, in_field: false, walked: Vec::new() }
    }

    fn ctx(&mut self, side: Side) -> &mut Ctx {
        match side {
            Side::Seen => &mut self.seen,
            Side::Given => &mut self.given,
        }
    }

    /// A variable of the type `ty`. What it is, if that is known, both contexts know, but for one that hides a function.
    fn push(&mut self, ty: TermRef, says: Who, def: Option<TermRef>) {
        let entry = Entry { name: "_".into(), ty, mult: Mult::Ghost, def: None };
        self.given.e.push(Entry { def: def.clone(), ..entry.clone() });
        self.seen.e.push(Entry { def: def.filter(|_| says != Who::Here), ..entry });
        self.says.push(says);
    }

    fn pop_to(&mut self, n: usize) {
        self.seen.pop(self.says.len() - n);
        self.given.pop(self.says.len() - n);
        self.says.truncate(n);
    }

    /// New variables for the parameters `of` a data type.
    fn parameters(&mut self, of: &[Param]) -> R<Vec<TermRef>> {
        of.iter().for_each(|p| self.push(p.ty.clone(), Who::Outside, None));
        Ok((0..of.len() as u32).rev().map(var).collect())
    }

    /// The types of the fields of constructor `c` of a type with the arguments `args`, each in scope of those before it.
    fn field_types(&self, fields: &[Param], args: &[TermRef]) -> R<Vec<TermRef>> {
        (0..)
            .zip(fields)
            .map(|(i, f)| {
                let mut vals = args.iter().map(|a| self.m.shift(a, i)).collect::<R<Vec<_>>>()?;
                vals.extend((0..i).rev().map(var));
                self.m.rebind(&f.ty, &vals, 0)
            })
            .collect()
    }

    /// Does `f` with what the arm `a` of a match on a value of the type `of` binds.
    fn in_arm<T>(&mut self, a: &vow_core::Arm, of: Option<&TermRef>, equation: bool, f: impl FnOnce(&mut Self) -> R<T>) -> R<T> {
        let before = self.says.len();
        let mut types = Vec::new();
        if let Some(of) = of {
            let (head, args) = spine(&self.m.whnf(&self.seen, of)?);
            if let Term::Global { name, .. } = &*head {
                if let Some(Kind::Data { decl, .. }) = self.m.g.get(name).map(|g| &g.kind) {
                    if let Some(c) = decl.ctors.iter().find(|c| c.name == a.ctor) {
                        types = self.field_types(&c.fields, &args)?;
                    }
                }
            }
        }
        types.resize(a.binders.len() + usize::from(equation), unknown_type());
        types.into_iter().for_each(|ty| self.push(ty, Who::Nobody, None));
        let found = f(self);
        self.pop_to(before);
        found
    }

    /// Who says what the variable `idx` is, if it is a type or gives one.
    fn says_of(&mut self, side: Side, idx: u32) -> R<Who> {
        let Some(says) = self.says.len().checked_sub(idx as usize + 1).map(|l| self.says[l]) else { return Ok(Who::Nobody) };
        let m = self.m;
        let Some(ty) = self.ctx(side).get(idx).map(|e| e.ty.clone()) else { return Ok(Who::Nobody) };
        let ty = m.shift(&ty, idx + 1)?;
        if says == Who::Outside {
            // `k(n)` for a `k: proc(n: i64) -> Type` is whatever that proc gives.
            let mut end = &ty;
            while let Term::Pi { cod, .. } = &**end {
                end = cod;
            }
            return Ok(if matches!(head_of(end), Term::Global { name, .. } if &**name == PROC) { Who::Nobody } else { says });
        }
        Ok(if says == Who::Here || is_kind(m, self.ctx(side), &ty)? { says } else { Who::Outside })
    }

    /// Whether the type `t`, or what the type function `t` gives, is a function type or has a function in it, as it is asked. `open`
    /// are the type functions that are looked into, `inside` the data types.
    fn function(&mut self, side: Side, t: &TermRef, want: Want, open: &mut Vec<Name>, inside: &mut Vec<Opened>) -> R<bool> {
        let t = self.m.whnf(self.ctx(side), t)?;
        match &*t {
            Term::Pi { .. } => return Ok(true),
            Term::Lam { dom, body, .. } => {
                let before = self.says.len();
                self.push(dom.clone(), Who::Outside, None);
                let found = self.function(side, body, want, open, inside);
                self.pop_to(before);
                return found;
            }
            _ => {}
        }
        let (head, args) = spine(&t);
        let found = match &*head {
            Term::Var { idx, .. } => match self.says_of(side, *idx)? {
                Who::Nobody => true,
                Who::EachCall => !want.always,
                Who::Here => side == Side::Given,
                Who::Outside => false,
            },
            Term::Match { scrut, scrut_ty, motive, arms, eq_name, .. } => {
                if let Some(motive) = motive {
                    let before = self.says.len();
                    self.push(scrut_ty.clone().unwrap_or_else(unknown_type), Who::Outside, None);
                    let m = self.m;
                    let kind = is_kind(m, self.ctx(side), &motive.body);
                    self.pop_to(before);
                    if !kind? {
                        return Ok(false);
                    }
                }
                let mut all = !arms.is_empty() && !(want.always && self.has_bound(scrut)?);
                for a in arms {
                    let one = self.in_arm(a, scrut_ty.as_ref(), eq_name.is_some(), |me| me.function(side, &a.body, want, open, inside))?;
                    if one && !want.always {
                        return Ok(true);
                    }
                    all &= one;
                }
                return Ok(want.always && all);
            }
            Term::EqElim { base, .. } => self.function(side, base, want, open, inside)?,
            Term::Global { name, .. } if &**name == PROC => false,
            Term::Global { name, .. } => match self.m.g.get(name).map(|g| &g.kind) {
                Some(Kind::Data { decl, .. }) if want.inside => self.any_field(side, decl, &args, want, open, inside)?,
                Some(Kind::BuiltinType | Kind::DataPending) if want.inside => false,
                Some(Kind::Fn { .. }) if gives_types(self.m, name)? => {
                    !want.always && !open.contains(name) && self.ends_in(name, want, open)?
                }
                _ => return Ok(false),
            },
            _ => return Ok(false),
        };
        if found {
            return Ok(true);
        }
        for a in &args {
            if self.function(side, a, want, open, inside)? {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// [`View::function`] for what the type function `name`, which does not unfold, can end in.
    fn ends_in(&mut self, name: &Name, want: Want, open: &mut Vec<Name>) -> R<bool> {
        let Some((body, n)) = body_of(self.m, name) else { return Ok(true) };
        open.push(name.clone());
        let mut v = View::new(self.m, Ctx::default(), Vec::new());
        let mut ty = self.m.g.get(name).map_or_else(unknown_type, |g| g.ty.clone());
        for _ in 0..n {
            let (dom, cod) = match &*ty {
                Term::Pi { dom, cod, .. } => (dom.clone(), cod.clone()),
                _ => (unknown_type(), unknown_type()),
            };
            v.push(dom, Who::Outside, None);
            ty = cod;
        }
        v.function(Side::Seen, &body, want, open, &mut Vec::new())
    }

    /// [`View::function`] for the fields that are not ghost of the data type `decl` with the arguments `args`.
    fn any_field(
        &mut self,
        side: Side,
        decl: &DataDecl,
        args: &[TermRef],
        want: Want,
        open: &mut Vec<Name>,
        inside: &mut Vec<Opened>,
    ) -> R<bool> {
        // Within another type the answer for this one may hang on that, so there only what is known already helps.
        let none = if inside.is_empty() { !may_hold(self.m, decl)? } else { self.m.g.constants.function_in(&decl.name) == Some(false) };
        Ok(!none && self.fields_of(side, decl, args, want, open, inside)?)
    }

    /// `any_field`, field by field.
    fn fields_of(
        &mut self,
        side: Side,
        decl: &DataDecl,
        args: &[TermRef],
        want: Want,
        open: &mut Vec<Name>,
        inside: &mut Vec<Opened>,
    ) -> R<bool> {
        // The same type with other arguments may be another one inside: `type A(n: i64) : Type { a(x: G(n)) }`, where `G(n)` computes
        // a type. The second time, the look is at variables in place of the arguments. It finds each function that some argument leads
        // to, and there is no third one, whatever the type does with its arguments on the way down.
        let mut same = Vec::new();
        for o in inside.iter().filter(|o| o.data == decl.name) {
            same.push(o.has(self.m, if side == Side::Seen { &mut self.seen } else { &mut self.given }, args)?);
        }
        let known = match same[..] {
            [] => true,
            [false] => false,
            _ => return Ok(false),
        };
        let outside = self.says.len();
        let args = if known { args.to_vec() } else { self.parameters(&decl.params)? };
        inside.push(Opened { data: decl.name.clone(), args: args.clone(), under: self.says.len() });
        let around = self.says.len();
        let mut found = false;
        for c in &decl.ctors {
            for (f, ty) in c.fields.iter().zip(self.field_types(&c.fields, &args)?) {
                found = found || (f.mult != Mult::Ghost && self.function(side, &ty, want, open, inside)?);
                self.push(ty, Who::Nobody, None);
            }
            self.pop_to(around);
            if found {
                break;
            }
        }
        self.pop_to(outside);
        Ok(found)
    }

    /// Whether `t` has a variable in it that belongs to the type that is walked through, and that each call chooses.
    fn has_bound(&self, t: &TermRef) -> R<bool> {
        let t = self.m.nf(&mut self.seen.clone(), t)?;
        let n = self.says.len();
        for l in self.outside..n {
            if self.says[l] != Who::Here && self.m.has_free(&t, (n - 1 - l) as u32)? {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// Whether `t` mentions a type that is hidden here, other than as one that a value or a number is computed for.
    fn mentions(&self, t: &TermRef) -> R<bool> {
        let t = self.m.nf(&mut self.seen.clone(), t)?;
        self.found_in(&t, 0)
    }

    /// `mentions` for a part of a normal form, under `k` variables of its own.
    fn found_in(&self, t: &TermRef, k: usize) -> R<bool> {
        let (head, args) = spine(t);
        let mut skip = 0;
        let found = match &*head {
            Term::Var { idx, .. } => {
                let l = (*idx as usize).checked_sub(k).and_then(|i| self.says.len().checked_sub(i + 1));
                l.is_some_and(|l| self.says[l] == Who::Here)
            }
            Term::Pi { dom, cod: body, .. } | Term::Lam { dom, body, .. } => self.found_in(dom, k)? || self.found_in(body, k + 1)?,
            Term::Eq { ty, lhs, rhs, .. } => self.found_in(ty, k)? || self.found_in(lhs, k)? || self.found_in(rhs, k)?,
            Term::EqElim { lhs, rhs, base, .. } => self.found_in(lhs, k)? || self.found_in(rhs, k)? || self.found_in(base, k)?,
            Term::Match { scrut, arms, eq_name, .. } => {
                let mut found = self.found_in(scrut, k)?;
                for a in arms {
                    found = found || self.found_in(&a.body, k + a.binders.len() + usize::from(eq_name.is_some()))?;
                }
                found
            }
            Term::Global { name, .. } => {
                let Some(g) = self.m.g.get(name) else { return Ok(false) };
                match &g.kind {
                    Kind::Data { .. } | Kind::DataPending | Kind::BuiltinType | Kind::Opaque => {}
                    // What its type is made of says nothing about a value.
                    Kind::Ctor { data, .. } => skip = data.params.len(),
                    _ if gives_what_has_types(self.m, g)? => {}
                    _ => return Ok(false),
                }
                false
            }
            _ => false,
        };
        if found {
            return Ok(true);
        }
        for a in args.iter().skip(skip) {
            if self.found_in(a, k)? {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// Whether `t` is a type of functions that are given something of a hidden type: with `(x: T) -> R` a function gets rid of a `T`.
    fn takes_it(&mut self, t: &TermRef) -> R<bool> {
        let t = self.m.whnf(&self.seen, t)?;
        if let Term::Pi { mult, dom, cod, .. } = &*t {
            if *mult != Mult::Ghost && self.mentions(dom)? {
                return Ok(true);
            }
            let before = self.says.len();
            self.push(dom.clone(), Who::EachCall, None);
            let found = self.takes_it(cod);
            self.pop_to(before);
            return found;
        }
        let (head, args) = spine(&t);
        match &*head {
            Term::Match { scrut_ty, arms, eq_name, .. } => {
                for a in arms {
                    if self.in_arm(a, scrut_ty.as_ref(), eq_name.is_some(), |me| me.takes_it(&a.body))? {
                        return Ok(true);
                    }
                }
                Ok(false)
            }
            // A data type may have such a function in it, if it knows of both.
            Term::Global { .. } => Ok(self.any(&args, |me, a| me.mentions(a))? && self.any(&args, |me, a| me.has_bound(a))?),
            _ => Ok(false),
        }
    }

    fn any(&mut self, ts: &[TermRef], mut f: impl FnMut(&mut Self, &TermRef) -> R<bool>) -> R<bool> {
        ts.iter().try_fold(false, |found, t| Ok(found || f(self, t)?))
    }

    /// What the type `t`, as the code sees it, lets through: `t` is what a function gives that has `got` something before.
    fn leak(&mut self, t: &TermRef, got: Got) -> R<Option<Leak>> {
        let t = self.m.whnf(&self.seen, t)?;
        let before = self.says.len();
        match &*t {
            Term::Pi { mult, dom, cod, .. } => {
                if let Some(l) = self.leak(dom, Got::default())? {
                    return Ok(Some(l));
                }
                let owned =
                    matches!(mult, Mult::Linear | Mult::Ref) && !self.in_field && !may_copy(self.m, &mut self.given, dom).unwrap_or(false);
                let runs = *mult != Mult::Ghost;
                let got = Got {
                    owned: got.owned || owned,
                    function: got.function || runs && self.may(Side::Seen, dom, HAS)?,
                    taker: got.taker || runs && self.takes_it(dom)?,
                };
                self.push(dom.clone(), Who::EachCall, None);
                let found = self.leak(cod, got);
                self.pop_to(before);
                return found;
            }
            Term::Lam { dom, body, .. } => {
                self.push(dom.clone(), Who::EachCall, None);
                let found = self.leak(body, Got::default());
                self.pop_to(before);
                return found;
            }
            Term::Eq { ty, lhs, rhs, .. } => {
                if self.mentions(lhs)? || self.mentions(rhs)? {
                    return Ok(Some(Leak::Equation));
                }
                return self.leak(ty, Got::default());
            }
            _ => {}
        }
        // A call can choose `R` = `T` for `(f: (n: i64) -> i64, take: (x: T) -> R) -> R`, with a `take` that returns what it gets: `f`, or
        // a lambda that borrows, if there is something to borrow.
        if (got.function || got.owned) && got.taker && self.may(Side::Seen, &t, HAS)? && self.has_bound(&t)? {
            return Ok(Some(if got.owned { Leak::Argument } else { Leak::Function }));
        }
        let (head, args) = spine(&t);
        if let Term::Match { scrut_ty, arms, eq_name, .. } = &*head {
            // The code may find out which arm it is.
            for a in arms {
                if let Some(l) = self.in_arm(a, scrut_ty.as_ref(), eq_name.is_some(), |me| me.leak(&a.body, got))? {
                    return Ok(Some(l));
                }
            }
            return Ok(None);
        }
        if (got.owned || got.function) && self.mentions(&t)? {
            // Code that sees a function type makes no call that lends it something.
            let plain = Want { always: true, ..IS };
            if got.owned && self.may(Side::Given, &t, IS)? && !self.may(Side::Seen, &t, plain)? {
                return Ok(Some(Leak::Argument));
            }
            // But it may give on the argument of a lambda, and keep the part of the result that it cannot see into.
            if got.function && self.may(Side::Given, &t, HAS)? {
                return Ok(Some(Leak::Function));
            }
        }
        match &*head {
            Term::Global { name, .. } if !gives_types(self.m, name)? => {
                for a in &args {
                    let got = if &**name == PROC { got } else { Got::default() };
                    if let Some(l) = self.leak(a, got)? {
                        return Ok(Some(l));
                    }
                }
                let hidden = args.iter().map(|a| self.mentions(a)).collect::<R<Vec<bool>>>()?;
                match self.m.g.get(name).map(|g| &g.kind) {
                    Some(Kind::Data { decl, .. }) if hidden.contains(&true) => self.leak_of_fields(decl, hidden),
                    _ => Ok(None),
                }
            }
            // Nothing is known of what such a type does with the one that is given.
            Term::Global { .. } | Term::Var { .. } => Ok(self.any(&args, |me, a| me.mentions(a))?.then_some(Leak::Equation)),
            Term::EqElim { .. } => Ok(self.mentions(&t)?.then_some(Leak::Equation)),
            _ => Ok(None),
        }
    }

    fn may(&mut self, side: Side, t: &TermRef, want: Want) -> R<bool> {
        self.function(side, t, want, &mut Vec::new(), &mut Vec::new())
    }

    /// `leak` for the fields of the data type `decl`, ghost ones too, where some of its arguments are `hidden`.
    fn leak_of_fields(&mut self, decl: &DataDecl, hidden: Vec<bool>) -> R<Option<Leak>> {
        let now = (decl.name.clone(), hidden);
        if self.walked.contains(&now) {
            return Ok(None);
        }
        let mut v = View::new(self.m, Ctx::default(), Vec::new());
        for (p, here) in decl.params.iter().zip(&now.1) {
            v.push(p.ty.clone(), if *here { Who::Here } else { Who::Outside }, None);
        }
        v.in_field = true;
        v.walked = std::mem::take(&mut self.walked);
        v.walked.push(now);
        let args: Vec<TermRef> = (0..decl.params.len() as u32).rev().map(var).collect();
        let mut found = Ok(None);
        for c in &decl.ctors {
            for ty in v.field_types(&c.fields, &args)? {
                found = v.leak(&ty, Got::default());
                if !matches!(found, Ok(None)) {
                    break;
                }
                v.push(ty, Who::Nobody, None);
            }
            v.pop_to(args.len());
            if !matches!(found, Ok(None)) {
                break;
            }
        }
        self.walked = v.walked;
        found
    }

    /// A variable of the type `ty` that is given `val`, or that a later call gives something.
    fn give(&mut self, ty: TermRef, val: Option<TermRef>) -> R<()> {
        let says = match &val {
            None => Who::EachCall,
            Some(v) if self.may(Side::Given, v, HAS)? => Who::Here,
            Some(_) => Who::Outside,
        };
        self.push(ty, says, val);
        Ok(())
    }
}

impl Opened {
    /// Whether these are its arguments. Both are compared under as many variables as the one with more of them has.
    fn has(&self, m: &Machine, ctx: &mut Ctx, args: &[TermRef]) -> R<bool> {
        let (now, all) = (ctx.len(), ctx.len().max(self.under));
        let by = |from: usize| u32::try_from(all - from).unwrap_or(u32::MAX);
        (now..all).for_each(|_| ctx.push("_".into(), unknown_type(), Mult::Ghost));
        let mut same = Ok(true);
        for (a, b) in self.args.iter().zip(args) {
            same = m.shift(a, by(self.under)).and_then(|a| m.conv(ctx, &a, &m.shift(b, by(now))?));
            if !matches!(same, Ok(true)) {
                break;
            }
        }
        ctx.pop(all - now);
        same
    }
}

impl<'g, 'a> Owner<'g, 'a> {
    /// The scope as it is.
    fn view(&mut self) -> R<View<'_, 'g>> {
        let says = self.says();
        let (ctx, m) = self.context()?;
        Ok(View::new(m, ctx, says))
    }

    /// The scope for the result of a call. A declaration that gets all its arguments does the same with every type, and what it can do
    /// with one that nobody says is asked where it gets it (`call_hides`). So only what other functions give may be anything.
    fn view_of_result(&mut self, whole: bool) -> R<View<'_, 'g>> {
        let mut v = self.view()?;
        if whole {
            v.says.fill(Who::Outside);
        }
        Ok(v)
    }

    /// Whether the value of the call `t` may have a function in it; `whole` if it calls a declaration with all its arguments.
    pub(crate) fn result_has_function(&mut self, t: &TermRef, whole: bool) -> R<bool> {
        let mut v = self.view_of_result(whole)?;
        let ty = type_of(v.m, &mut v.seen, t)?;
        v.may(Side::Seen, &ty, HAS)
    }

    /// Whether the type `ty` of the result of a call, in the scope as it is, may be that of a function.
    pub(crate) fn is_function_type(&mut self, ty: &TermRef, whole: bool) -> R<bool> {
        self.view_of_result(whole)?.may(Side::Seen, ty, IS)
    }

    /// Whether `t` may be a type with a function in it, or give one. It is computed only if its type says that it is a type or gives
    /// one: the value of a variable can be large.
    fn gives_function(&mut self, t: &TermRef) -> R<bool> {
        let mut end = t;
        while let Term::Lam { body, .. } | Term::Let { body, .. } | Term::App { fun: body, .. } = &**end {
            end = body;
        }
        let possible = match &**end {
            Term::Pi { .. } => true,
            Term::Global { name, .. } => match self.kind_of(name) {
                Some(Kind::Fn { .. }) => gives_types(self.machine(), name)?,
                // The usual types have no arguments, or those that are seen here.
                Some(Kind::Data { decl, .. }) => {
                    may_hold(self.machine(), decl)?
                        || self.any_function(spine(t).1.iter())?
                        || !matches!(&**t, Term::App { .. } | Term::Global { .. })
                }
                Some(Kind::BuiltinType) => !matches!(&**t, Term::Global { .. }),
                _ => false,
            },
            // One that the caller gives has no function in it, and one that is bound inside of `t` may stand for anything.
            Term::Var { idx, .. } if Rc::ptr_eq(end, t) && !self.is_defined(*idx) && !self.is_field(*idx) => false,
            Term::Var { .. } | Term::EqElim { .. } | Term::Match { .. } => {
                let (mut ctx, m) = self.context()?;
                type_of(m, &mut ctx, t).and_then(|ty| is_kind(m, &mut ctx, &ty)).unwrap_or(true)
            }
            _ => false,
        };
        Ok(possible && self.view()?.may(Side::Seen, t, HAS)?)
    }

    fn any_function<'t>(&mut self, mut ts: impl Iterator<Item = &'t TermRef>) -> R<bool> {
        ts.try_fold(false, |found, t| Ok(found || self.gives_function(t)?))
    }

    fn leaks<T>(&self, leak: Leak, span: Span) -> R<T> {
        let msg = match leak {
            Leak::Argument => {
                "a type given here is a function type, and code that cannot see this gets it from a function that owns or borrows an argument"
            }
            Leak::Function => {
                "a type given here has a function in it, and code that cannot see this gets it from a function that is given another one"
            }
            Leak::Equation => "a type given here has a function in it, and another type tells code that cannot see this what it is",
        };
        Err(Diag::new(E_OWN_FUNCTION, span, msg))
    }

    /// The call at `t` of `head` with `args`.
    pub(crate) fn call_hides(&mut self, t: &TermRef, head: &TermRef, args: &[&TermRef]) -> R<()> {
        if !self.any_function(args.iter().copied())? {
            return Ok(());
        }
        let mut v = self.view()?;
        let mut ty = type_of(v.m, &mut v.seen, head)?;
        let mut i = 0;
        while let Term::Pi { dom, cod, .. } = &*v.m.whnf(&v.seen, &ty)? {
            if let Some(leak) = v.leak(dom, Got::default())? {
                return self.leaks(leak, args.get(i).map_or(t.span(), |a| a.span()));
            }
            let val = args.get(i).map(|a| v.m.shift(a, u32::try_from(i).unwrap_or(u32::MAX))).transpose()?;
            v.give(dom.clone(), val)?;
            ty = cod.clone();
            i += 1;
        }
        match v.leak(&ty, Got::default())? {
            Some(leak) => self.leaks(leak, t.span()),
            None => Ok(()),
        }
    }

    /// An arm at `at` for a constructor with the fields `fields` of a data type with these arguments.
    pub(crate) fn fields_hide(&mut self, args: &[TermRef], fields: &[Param], at: Span) -> R<()> {
        if !self.any_function(args.iter())? {
            return Ok(());
        }
        let mut v = self.view()?;
        for (i, a) in (0..).zip(args) {
            let val = v.m.shift(a, i)?;
            v.give(unknown_type(), Some(val))?;
        }
        for f in fields {
            // Who made the value was asked about the equations in it.
            if let Some(leak) = v.leak(&f.ty, Got::default())?.filter(|l| *l != Leak::Equation) {
                return self.leaks(leak, at);
            }
            v.push(f.ty.clone(), Who::Nobody, None);
        }
        Ok(())
    }

    /// A round of the loop with the variables `vars` begins with `vals`, `inside` variables further in than the loop.
    pub(crate) fn round_hides(&mut self, vars: &'a [LoopVar], vals: &[&TermRef], inside: u32, at: Span) -> R<()> {
        if !self.any_function(vals.iter().copied())? {
            return Ok(());
        }
        let mut v = self.view()?;
        for ((i, x), val) in (0..).zip(vars).zip(vals) {
            let before: Vec<TermRef> = (0..i).rev().map(var).collect();
            let ty = v.m.rebind(&x.ty, &before, inside + i)?;
            if let Some(leak) = v.leak(&ty, Got::default())? {
                return self.leaks(leak, at);
            }
            let val = v.m.shift(val, i)?;
            v.give(ty, Some(val))?;
        }
        Ok(())
    }

    /// `Eq.elim` with this motive, between the two sides of an equation.
    pub(crate) fn elim_hides(&mut self, motive: &TermRef, sides: [&TermRef; 2], at: Span) -> R<()> {
        if !self.any_function(sides.into_iter())? {
            return Ok(());
        }
        for side in sides {
            let mut v = self.view()?;
            v.push(unknown_type(), Who::Here, Some(side.clone()));
            v.push(unknown_type(), Who::Outside, None);
            let ty = apps(v.m.shift(motive, 2)?, &[var(1), var(0)]);
            // The equation is no news here.
            if let Some(leak) = v.leak(&ty, Got::default())?.filter(|l| *l != Leak::Equation) {
                return self.leaks(leak, at);
            }
        }
        Ok(())
    }
}
