//! Rule 9 of docs/LANGUAGE.md 7.2 for what is generic. Such code sees a variable `T` where a type is given, and may use
//! the `T` that a function returns any number of times. If the function owns or borrows an argument and `T` is a
//! function type, that result may be the function waiting for more, with the argument in it. So the place that
//! gives the type is refused.
//!
//! The type that the generic code sees is walked in two contexts at once, which have the same variables: in `seen` those
//! that get a value here are variables, in `given` they are defined as it. Nothing is substituted: at the end of a chain
//! of arrows that owns or borrows, the same term is a function type in the one or in the other.

use std::rc::Rc;

use vow_core::builtins::PROC;
use vow_core::{Diag, LoopVar, Mult, Span, Term, TermRef};

use crate::codes::E_OWN_FUNCTION;
use crate::env::*;
use crate::machine::{Ctx, Entry, Machine, R};
use crate::own::{may_copy, type_of, Owner};

struct Two {
    seen: Ctx,
    given: Ctx,
}

impl Two {
    fn new(ctx: Ctx) -> Two {
        Two { given: ctx.clone(), seen: ctx }
    }

    /// A variable of the type `ty`, which has the value `def` if it gets one here.
    fn push(&mut self, ty: TermRef, def: Option<TermRef>) {
        let entry = Entry { name: "_".into(), ty, mult: Mult::Ghost, def: None };
        self.given.e.push(Entry { def, ..entry.clone() });
        self.seen.e.push(entry);
    }

    fn pop(&mut self, n: usize) {
        self.seen.pop(n);
        self.given.pop(n);
    }
}

fn unknown_type() -> TermRef {
    mk(Term::Hole { span: Span::NONE })
}

fn bind(ctx: &mut Ctx, n: usize) {
    for _ in 0..n {
        ctx.push("_".into(), unknown_type(), Mult::Ghost);
    }
}

/// Whether what has the type `ty` is a type, or a function that gives one.
fn is_kind(m: &Machine, ctx: &mut Ctx, ty: &TermRef) -> R<bool> {
    Ok(match &*m.whnf(ctx, ty)? {
        Term::Type { .. } | Term::Own { .. } => true,
        Term::Pi { dom, cod, .. } => {
            ctx.push("_".into(), dom.clone(), Mult::Ghost);
            let found = is_kind(m, ctx, cod);
            ctx.pop(1);
            found?
        }
        _ => false,
    })
}

/// Whether the global `name` is a `fn` that gives types.
fn gives_types(m: &Machine, name: &str) -> R<bool> {
    match m.g.get(name) {
        Some(g) if matches!(g.kind, Kind::Fn { .. }) => is_kind(m, &mut Ctx::default(), &g.ty),
        _ => Ok(false),
    }
}

/// The body of the `fn` with this name and the number of its parameters; that of one with `decreases` is in its lemma.
fn body_of(m: &Machine, name: &str) -> Option<(TermRef, usize)> {
    if let Kind::Fn { arity, body: Some(body), .. } = &m.g.get(name)?.kind {
        return Some((body.clone(), *arity));
    }
    let mut ty = m.g.get(&*format!("{name}{}", crate::UNFOLD_SUFFIX))?.ty.clone();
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

/// Whether the type `t` is a function type or may become one when more is known: a match that nothing decides has an
/// arm that is one or that is a type out of a field, or a type function that does not unfold can end in one. A proc
/// type's result counts, and a function that gives such a type. `open` are the type functions that are looked into.
fn may_be_function(m: &Machine, ctx: &mut Ctx, t: &TermRef, open: &mut Vec<vow_core::Name>) -> R<bool> {
    let t = m.whnf(ctx, t)?;
    match &*t {
        Term::Pi { .. } => return Ok(true),
        Term::Lam { dom, body, .. } => {
            ctx.push("_".into(), dom.clone(), Mult::Ghost);
            let found = may_be_function(m, ctx, body, open);
            ctx.pop(1);
            return found;
        }
        _ => {}
    }
    let (head, args) = spine(&t);
    match &*head {
        Term::Match { motive, arms, eq_name, .. } => {
            if let Some(motive) = motive {
                bind(ctx, 1);
                let kind = is_kind(m, ctx, &motive.body);
                ctx.pop(1);
                if !kind? {
                    return Ok(false);
                }
            }
            for a in arms {
                let n = a.binders.len() + usize::from(eq_name.is_some());
                bind(ctx, n);
                let field = m.whnf(ctx, &a.body).map(|b| matches!(&*spine(&b).0, Term::Var { idx, .. } if (*idx as usize) < n));
                let found = field.and_then(|field| Ok(field || may_be_function(m, ctx, &a.body, open)?));
                ctx.pop(n);
                if found? {
                    return Ok(true);
                }
            }
            Ok(false)
        }
        Term::EqElim { base, .. } => may_be_function(m, ctx, base, open),
        Term::Global { name, .. } if &**name == PROC || gives_types(m, name)? => {
            for a in &args {
                if may_be_function(m, ctx, a, open)? {
                    return Ok(true);
                }
            }
            if &**name == PROC || open.contains(name) {
                return Ok(false);
            }
            let Some((body, n)) = body_of(m, name) else { return Ok(true) };
            open.push(name.clone());
            let mut inside = Ctx::default();
            bind(&mut inside, n);
            may_be_function(m, &mut inside, &body, open)
        }
        _ => Ok(false),
    }
}

/// Whether a value of the type `t` may have a function in it that is not ghost: `t` is a function type, or an argument
/// of it or the type of a field has one. `open` are the data types that are looked into, with their arguments.
fn has_function(m: &Machine, ctx: &mut Ctx, t: &TermRef, open: &mut Vec<Opened>) -> R<bool> {
    if may_be_function(m, ctx, t, &mut Vec::new())? {
        return Ok(true);
    }
    let (head, args) = spine(&m.whnf(ctx, t)?);
    for a in &args {
        if has_function(m, ctx, a, open)? {
            return Ok(true);
        }
    }
    let Term::Global { name, .. } = &*head else { return Ok(false) };
    let Some(Kind::Data { decl, .. }) = m.g.get(&**name).map(|g| &g.kind) else { return Ok(false) };
    // The same type with other arguments may be another one inside: `type A(n: i64) : Type { a(x: G(n)) }`, where `G(n)` computes a type.
    // The second time, the look is at variables in place of the arguments. It finds each function that some argument leads to, and there
    // is no third one, whatever the type does with its arguments on the way down.
    let mut same = Vec::new();
    for o in open.iter().filter(|o| o.data == *name) {
        same.push(o.has(m, ctx, &args)?);
    }
    let unknown = match same[..] {
        [] => false,
        [false] => true,
        _ => return Ok(false),
    };
    open.push(Opened { data: name.clone(), args: args.clone(), under: ctx.len() });
    if !unknown {
        return any_field(m, ctx, decl, &args, open);
    }
    let n = args.len();
    bind(ctx, n);
    let args: Vec<TermRef> = (0..n as u32).rev().map(var).collect();
    let found = any_field(m, ctx, decl, &args, open);
    ctx.pop(n);
    found
}

/// A data type that [`has_function`] looks into: its arguments are terms under `under` variables.
struct Opened {
    data: vow_core::Name,
    args: Vec<TermRef>,
    under: usize,
}

impl Opened {
    /// Whether these are its arguments. Both are compared under as many variables as the one with more of them has.
    fn has(&self, m: &Machine, ctx: &mut Ctx, args: &[TermRef]) -> R<bool> {
        let (now, all) = (ctx.len(), ctx.len().max(self.under));
        let by = |from: usize| u32::try_from(all - from).unwrap_or(u32::MAX);
        bind(ctx, all - now);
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

/// Whether a field of the data type `decl` with the arguments `args` may have a function in it.
fn any_field(m: &Machine, ctx: &mut Ctx, decl: &vow_core::DataDecl, args: &[TermRef], open: &mut Vec<Opened>) -> R<bool> {
    for c in &decl.ctors {
        let around = ctx.len();
        let mut found = false;
        for (i, f) in (0..).zip(&c.fields) {
            let mut vals = Vec::with_capacity(args.len() + c.fields.len());
            for a in args {
                vals.push(m.shift(a, i)?);
            }
            vals.extend((0..i).rev().map(var));
            let ty = m.rebind(&f.ty, &vals, 0)?;
            found = found || (f.mult != Mult::Ghost && has_function(m, ctx, &ty, open)?);
            ctx.push(f.name.clone(), ty, f.mult);
        }
        ctx.pop(ctx.len() - around);
        if found {
            return Ok(true);
        }
    }
    Ok(false)
}

/// Whether `t`, a type that the generic code sees, hides a function in what is given. `held`: `t` is the result of a
/// function that owns or borrows an argument.
fn hides(m: &Machine, two: &mut Two, t: &TermRef, held: bool) -> R<bool> {
    let s = m.whnf(&two.seen, t)?;
    if held && !may_be_function(m, &mut two.seen, &s, &mut Vec::new())? && may_be_function(m, &mut two.given, &s, &mut Vec::new())? {
        return Ok(true);
    }
    let under = |two: &mut Two, dom: &TermRef, body: &TermRef, held: bool| {
        two.push(dom.clone(), None);
        let found = hides(m, two, body, held);
        two.pop(1);
        found
    };
    match &*s {
        Term::Pi { mult, dom, cod, .. } => {
            if hides(m, two, dom, false)? {
                return Ok(true);
            }
            let owns = matches!(mult, Mult::Linear | Mult::Ref) && !may_copy(m, &mut two.given, dom).unwrap_or(false);
            return under(two, dom, cod, held || owns);
        }
        Term::Lam { dom, body, .. } => return under(two, dom, body, false),
        Term::Eq { ty, lhs, rhs, .. } => return Ok(hides(m, two, ty, false)? || hides(m, two, lhs, false)? || hides(m, two, rhs, false)?),
        _ => {}
    }
    let (head, args) = spine(&s);
    match &*head {
        // The code may find out which arm it is.
        Term::Match { arms, eq_name, .. } => {
            for a in arms {
                let n = a.binders.len() + usize::from(eq_name.is_some());
                (0..n).for_each(|_| two.push(unknown_type(), None));
                let found = hides(m, two, &a.body, held);
                two.pop(n);
                if found? {
                    return Ok(true);
                }
            }
            Ok(false)
        }
        // What such a call becomes is not followed. It counts as hiding what there is a function in.
        Term::Global { name, .. } if gives_types(m, name)? => {
            for a in &args {
                if may_be_function(m, &mut two.given, a, &mut Vec::new())? {
                    return Ok(true);
                }
            }
            let now = m.whnf(&two.given, &s)?;
            let same = matches!(&*spine(&now).0, Term::Global { name: n, .. } if n == name);
            Ok(!same && keeps(m, &mut two.given, &now, held)?)
        }
        Term::Global { name, .. } => {
            for a in &args {
                if hides(m, two, a, held && &**name == PROC)? {
                    return Ok(true);
                }
            }
            Ok(false)
        }
        _ => Ok(false),
    }
}

/// Whether `t` has anywhere a function that owns or borrows an argument and returns a function.
fn keeps(m: &Machine, ctx: &mut Ctx, t: &TermRef, held: bool) -> R<bool> {
    let t = m.whnf(ctx, t)?;
    let Term::Pi { mult, dom, cod, .. } = &*t else { return Ok(held && may_be_function(m, ctx, &t, &mut Vec::new())?) };
    if held || keeps(m, ctx, dom, false)? {
        return Ok(true);
    }
    ctx.push("_".into(), dom.clone(), Mult::Ghost);
    let found = keeps(m, ctx, cod, matches!(mult, Mult::Linear | Mult::Ref));
    ctx.pop(1);
    found
}

impl<'a> Owner<'_, 'a> {
    /// Whether the value of the call `t` may have a function in it.
    pub(crate) fn result_has_function(&mut self, t: &TermRef) -> R<bool> {
        let (mut ctx, m) = self.context()?;
        let ty = type_of(m, &mut ctx, t)?;
        has_function(m, &mut ctx, &ty, &mut Vec::new())
    }

    /// Whether the type `ty`, in the scope as it is, may be that of a function.
    pub(crate) fn is_function_type(&mut self, ty: &TermRef) -> R<bool> {
        let (mut ctx, m) = self.context()?;
        may_be_function(m, &mut ctx, ty, &mut Vec::new())
    }

    /// Whether `t` may be a function type or give one. It is computed only if its type says that it is a type or gives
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
                _ => false,
            },
            // One without a value is no function type, and one that is bound inside of `t` may stand for anything.
            Term::Var { idx, .. } if Rc::ptr_eq(end, t) && !self.is_defined(*idx) => false,
            Term::Var { .. } | Term::EqElim { .. } | Term::Match { .. } => {
                let (mut ctx, m) = self.context()?;
                type_of(m, &mut ctx, t).and_then(|ty| is_kind(m, &mut ctx, &ty)).unwrap_or(true)
            }
            _ => false,
        };
        Ok(possible && self.is_function_type(t)?)
    }

    fn any_function<'t>(&mut self, mut ts: impl Iterator<Item = &'t TermRef>) -> R<bool> {
        ts.try_fold(false, |found, t| Ok(found || self.gives_function(t)?))
    }

    fn hidden<T>(&self, span: Span) -> R<T> {
        let msg =
            "a type given here is a function type, and code that cannot see this gets it from a function that owns or borrows an argument";
        Err(Diag::new(E_OWN_FUNCTION, span, msg))
    }

    /// The call at `t` of `head` with `args`.
    pub(crate) fn call_hides(&mut self, t: &TermRef, head: &TermRef, args: &[&TermRef]) -> R<()> {
        if !self.any_function(args.iter().copied())? {
            return Ok(());
        }
        let (mut ctx, m) = self.context()?;
        let mut ty = type_of(m, &mut ctx, head)?;
        let mut two = Two::new(ctx);
        let mut i = 0;
        while let Term::Pi { dom, cod, .. } = &*m.whnf(&two.seen, &ty)? {
            if hides(m, &mut two, dom, false)? {
                return self.hidden(args.get(i).map_or(t.span(), |a| a.span()));
            }
            let def = args.get(i).map(|a| m.shift(a, u32::try_from(i).unwrap_or(u32::MAX))).transpose()?;
            two.push(dom.clone(), def);
            ty = cod.clone();
            i += 1;
        }
        if hides(m, &mut two, &ty, false)? {
            return self.hidden(t.span());
        }
        Ok(())
    }

    /// An arm at `at` for a constructor with the fields `fields` of a data type with these arguments.
    pub(crate) fn fields_hide(&mut self, args: &[TermRef], fields: &[vow_core::Param], at: Span) -> R<()> {
        if !self.any_function(args.iter())? {
            return Ok(());
        }
        let (ctx, m) = self.context()?;
        let mut two = Two::new(ctx);
        for (i, a) in (0..).zip(args) {
            two.push(unknown_type(), Some(m.shift(a, i)?));
        }
        for f in fields {
            if hides(m, &mut two, &f.ty, false)? {
                return self.hidden(at);
            }
            two.push(f.ty.clone(), None);
        }
        Ok(())
    }

    /// A round of the loop with the variables `vars` begins with `vals`, `inside` variables further in than the loop.
    pub(crate) fn round_hides(&mut self, vars: &'a [LoopVar], vals: &[&TermRef], inside: u32, at: Span) -> R<()> {
        if !self.any_function(vals.iter().copied())? {
            return Ok(());
        }
        let (ctx, m) = self.context()?;
        let mut two = Two::new(ctx);
        for ((i, v), val) in (0..).zip(vars).zip(vals) {
            let before: Vec<TermRef> = (0..i).rev().map(var).collect();
            let ty = m.rebind(&v.ty, &before, inside + i)?;
            if hides(m, &mut two, &ty, false)? {
                return self.hidden(at);
            }
            two.push(ty, Some(m.shift(val, i)?));
        }
        Ok(())
    }

    /// `Eq.elim` with this motive, between the two sides of an equation.
    pub(crate) fn elim_hides(&mut self, motive: &TermRef, sides: [&TermRef; 2], at: Span) -> R<()> {
        if !self.any_function(sides.into_iter())? {
            return Ok(());
        }
        let (ctx, m) = self.context()?;
        for side in sides {
            let mut two = Two::new(ctx.clone());
            two.push(unknown_type(), Some(side.clone()));
            two.push(unknown_type(), None);
            let ty = apps(m.shift(motive, 2)?, &[var(1), var(0)]);
            if hides(m, &mut two, &ty, false)? {
                return self.hidden(at);
            }
        }
        Ok(())
    }
}
