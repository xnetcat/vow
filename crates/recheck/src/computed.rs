//! A type in a statement that has to be computed (docs/LANGUAGE.md 5.5): where a parameter exists at run time and its
//! type is a call, an `if` or a block that stands for a function type, the core term has that function type. So
//! the text cannot be compared with it part by part. Here the text becomes a term by the rules of the reference, and
//! that term has to be equal to the core term by definition (5.4).
//!
//! A part that is not made into a term is a hole, and what differs elsewhere is still a difference. Only if the hole
//! decides is the answer [`Answer::Unknown`], which is reported (9.6). Only a type that is computed can come here,
//! which its text decides, so an ordinary type never has this answer.

use std::cell::RefCell;
use std::collections::HashSet;
use std::rc::Rc;

use vow_core::builtins::*;
use vow_core::{Arm, Decl, FnKind, Motive, Mult, Name, Span, Term, TermRef};

use crate::env::*;
use crate::machine::{Ctx, Entry, Machine, R};
use crate::member::recorded;
use crate::own::type_of;
use crate::read::{Binder, Expr};
use crate::single::{single, single_of, SINGLE};
use crate::statement::{arguments, at_variable, found, is_refinement, same_mult, Look, Means, Path, Written, MOST_LAYERS};
use crate::wide::literal_of;
use crate::{decl_terms, Core, FUEL};

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Answer {
    Same,
    Different,
    /// It could not be computed or compared.
    Unknown,
}

impl Answer {
    /// Both parts have to be the same, and one difference is enough.
    fn and(self, other: impl FnOnce() -> R<Answer>) -> R<Answer> {
        Ok(match self {
            Answer::Same => other()?,
            Answer::Different => Answer::Different,
            Answer::Unknown => match other()? {
                Answer::Different => Answer::Different,
                _ => Answer::Unknown,
            },
        })
    }
}

/// The declarations that types are computed with, added when one needs them.
pub(crate) type Known = RefCell<Core>;

/// Adds what `t` mentions, and what that mentions.
fn learn(core: &mut Core, seen: &mut HashSet<Name>, declared: crate::statement::Declared, t: &Term) {
    let mut names = Vec::new();
    any_node(t, &mut |n| {
        if let Term::Global { name, .. } = n {
            names.push(name.clone());
        }
        false
    });
    for name in names {
        if core.globals.contains_key(&name) || !seen.insert(name.clone()) {
            continue;
        }
        let Some(d) = declared(&name) else { continue };
        seen.extend(d.names().cloned());
        if let Decl::Fn(f) = d {
            if f.kind == FnKind::Proc || f.decreases.is_some() {
                // Nothing that is computed looks into it, and those of a group (5.9) mention each other.
                for t in f.params.iter().map(|p| &p.ty).chain([&f.ret]) {
                    learn(core, seen, declared, t);
                }
                core.declare_member(f);
                if f.has_unfold() {
                    learn(core, seen, declared, &f.body);
                    core.declare_lemma(f);
                }
                continue;
            }
        }
        for t in decl_terms(d) {
            learn(core, seen, declared, t);
        }
        // What cannot be added stays unknown, and so does what is computed with it.
        let _ = core.assume_here(d);
    }
}

/// What stands for a part of the text that is not made into a term. It is equal to nothing.
fn hole() -> TermRef {
    mk(Term::Hole { span: Span::NONE })
}

fn has_hole(t: &Term) -> bool {
    any_node(t, &mut |n| matches!(n, Term::Hole { .. }))
}

fn boolean(b: bool) -> TermRef {
    global(if b { BOOL_TRUE } else { BOOL_FALSE })
}

/// `if scrut { yes } else { no }`, whose arms have a variable for the equation if `equation` says so.
fn choice(scrut: TermRef, equation: Option<&str>, yes: TermRef, no: TermRef) -> TermRef {
    let arm = |ctor: &str, body| Arm { ctor: ctor.into(), binders: Vec::new(), mults: Vec::new(), body, span: Span::NONE };
    mk(Term::Match {
        scrut,
        scrut_ty: Some(global(BOOL)),
        eq_name: equation.map(Into::into),
        motive: None,
        arms: vec![arm("true", yes), arm("false", no)],
        borrow: false,
        span: Span::NONE,
    })
}

fn is_elim(path: &[&str]) -> bool {
    path == [SPECIAL_EQ, "elim"]
}

/// Whether the type `e` is computed: behind its arrows stands a call of a type function, a choice, a block, a part of a
/// value or a name that has a value. `is_function` knows the functions, `is_given` these names.
pub(crate) fn is_computed(e: &Expr, is_function: &dyn Fn(&str) -> bool, is_given: &dyn Fn(&str) -> bool) -> bool {
    match e {
        Expr::Name(path) => is_given(path[0]),
        Expr::Arrow(_, to) => is_computed(to, is_function, is_given),
        Expr::Proc(_, to) => to.as_ref().is_some_and(|to| is_computed(to, is_function, is_given)),
        Expr::Call(f, _) => match &**f {
            Expr::Name(path) => is_elim(path) || is_function(&path.join(".")),
            f => is_computed(f, is_function, is_given) || matches!(f, Expr::Lambda(..)),
        },
        Expr::If { .. } | Expr::Let { .. } | Expr::Match { .. } | Expr::Field(..) | Expr::At(..) | Expr::With(..) => true,
        _ => false,
    }
}

impl<'p, 's, 'd> Look<'p, 's, 'd>
where
    's: 'p,
{
    /// The type `ty` behind the parameters `before`, if it stands for another one.
    pub(crate) fn computed_behind(&self, before: &[vow_core::Param], ty: &TermRef) -> Option<TermRef> {
        if !matches!(head_of(ty), Term::Global { name, .. } if (self.declared)(name).is_some_and(|d| d.fns().any(|f| f.name == *name))) {
            return None;
        }
        let known = &self.all.known;
        let mut core = known.try_borrow_mut().ok()?;
        let mut seen = HashSet::new();
        before.iter().map(|p| &p.ty).chain([ty]).for_each(|ty| learn(&mut core, &mut seen, self.declared, ty));
        drop(core);
        let core = known.borrow();
        let mut ctx = Ctx::default();
        ctx.e.extend(before.iter().map(|p| Entry { name: "_".into(), ty: p.ty.clone(), mult: Mult::Many, def: None }));
        Machine::new(&core.globals, FUEL, Span::NONE).whnf(&ctx, ty).ok()
    }

    /// Runs `f` with a machine for the scope as it is, which knows what `t` and `e` mention.
    pub(crate) fn computing<T>(
        &mut self,
        t: &TermRef,
        e: Option<&'p Expr<'s>>,
        f: impl FnOnce(&mut Self, &Machine, &mut Ctx) -> T,
    ) -> Option<T> {
        let known = &self.all.known;
        let Ok(mut core) = known.try_borrow_mut() else { return None };
        let mut seen = HashSet::new();
        for ty in self.types.iter().chain(&self.values).flatten() {
            learn(&mut core, &mut seen, self.declared, ty);
        }
        learn(&mut core, &mut seen, self.declared, t);
        if let Some(e) = e {
            // A constant can be in front of its fields.
            let mut each =
                |path: &[&str]| (1..=path.len()).for_each(|n| learn(&mut core, &mut seen, self.declared, &global(&path[..n].join("."))));
            crate::read::names(e, &mut each);
        }
        drop(core);
        let core = known.borrow();
        let m = Machine::new(&core.globals, FUEL, Span::NONE);
        let mut ctx = Ctx::default();
        for (ty, def) in self.types.iter().zip(&self.values) {
            let ty = ty.clone().unwrap_or_else(hole);
            ctx.e.push(Entry { name: "_".into(), ty, mult: Mult::Many, def: def.clone() });
        }
        Some(f(self, &m, &mut ctx))
    }

    /// Whether `t` is the function type that the computed type `e` stands for.
    pub(crate) fn computes_to(&mut self, e: &'p Expr<'s>, t: &TermRef) -> Answer {
        let answer = self.computing(t, Some(e), |l, m, ctx| match l.type_term(m, ctx, e) {
            Some(written) => alike(m, ctx, &written, t).unwrap_or(Answer::Unknown),
            // A name that nothing has was not checked.
            None => Answer::Different,
        });
        answer.unwrap_or(Answer::Unknown)
    }

    /// Whether the type of `t` is that of a fact, so that `t`, which the second checker has verified, is a proof.
    pub(crate) fn is_proof(&mut self, t: &TermRef) -> Answer {
        // A variable with an equation, and all arguments of a lemma: nothing has to be computed.
        let is_seen = match head_of(t) {
            Term::Var { idx, .. } if matches!(**t, Term::Var { .. }) => {
                let ty = self.depth.checked_sub(*idx as usize + 1).and_then(|l| self.types[l].as_deref());
                matches!(ty, Some(Term::Eq { .. }))
            }
            Term::Global { name, .. } => match (self.declared)(name) {
                Some(Decl::Fn(f)) => matches!(*f.ret, Term::Eq { .. }) && *f.name == **name && spine(t).1.len() == f.params.len(),
                _ => false,
            },
            _ => false,
        };
        if is_seen {
            return Answer::Same;
        }
        self.computing(t, None, |_, m, ctx| of_fact(m, ctx, t).unwrap_or(Answer::Unknown)).unwrap_or(Answer::Unknown)
    }

    /// Whether `e` is a value of the data type `data`, or of a refinement of it.
    pub(crate) fn is_value_of(&mut self, e: &'p Expr<'s>, data: &str) -> Answer {
        let answer = self.computing(&global(data), Some(e), |l, m, ctx| {
            let Some(t) = l.term(m, ctx, e) else { return Answer::Different };
            let mut ty = type_of(m, ctx, &t).ok();
            for _ in 0..MOST_LAYERS {
                let Some(Ok(of)) = ty.take().map(|ty| m.whnf(ctx, &ty)) else { return Answer::Unknown };
                match data_of(m, &of) {
                    Some((d, _)) if &*d.name == data => return Answer::Same,
                    Some((d, args)) if is_refinement(&d) => ty = m.rebind(&d.ctors[0].fields[0].ty, &args, 0).ok(),
                    Some(_) => return Answer::Different,
                    None if waits(&of) => return Answer::Unknown,
                    None => return Answer::Different,
                }
            }
            Answer::Unknown
        });
        answer.unwrap_or(Answer::Unknown)
    }

    /// `e` where a type is expected: a condition stands for the equation that it is true (3.7). The result is `None` if
    /// the text has a name that is neither in scope nor declared.
    fn type_term(&mut self, m: &Machine, ctx: &mut Ctx, e: &'p Expr<'s>) -> Option<TermRef> {
        let t = self.term(m, ctx, e)?;
        let condition = match e {
            Expr::Two(..) | Expr::Apart(_) | Expr::Not(_) | Expr::Within { .. } | Expr::Among(..) => true,
            Expr::Arrow(..) | Expr::Proc(..) | Expr::Type(_) | Expr::Own | Expr::Lambda(..) => false,
            // Whether it is one or a type is not looked for in there. What is computed is a type.
            Expr::If { .. } | Expr::Let { .. } | Expr::Match { .. } | Expr::With(..) => false,
            _ => match type_of(m, ctx, &t).and_then(|ty| m.whnf(ctx, &ty)) {
                Ok(ty) => matches!(&*ty, Term::Global { name, .. } if &**name == BOOL),
                Err(_) => return Some(hole()),
            },
        };
        Some(if condition { mk(Term::Eq { ty: global(BOOL), lhs: t, rhs: boolean(true), span: Span::NONE }) } else { t })
    }

    /// Runs `f` with one more variable in scope.
    fn within<T>(
        &mut self,
        ctx: &mut Ctx,
        name: &'p str,
        ty: TermRef,
        def: Option<TermRef>,
        f: impl FnOnce(&mut Self, &mut Ctx) -> T,
    ) -> T {
        self.bind(name, Some(&ty));
        ctx.e.push(Entry { name: name.into(), ty, mult: Mult::Many, def });
        let out = f(self, ctx);
        ctx.pop(1);
        self.unbind(1);
        out
    }

    fn arrow(&mut self, m: &Machine, ctx: &mut Ctx, params: &'p [Written<'s>], to: Option<&'p Expr<'s>>, is_proc: bool) -> Option<TermRef> {
        let Some((p, rest)) = params.split_first() else {
            let to = match to {
                Some(to) => self.type_term(m, ctx, to)?,
                None => global(UNIT),
            };
            return Some(if is_proc { app(global(PROC), to) } else { to });
        };
        let dom = self.type_term(m, ctx, &p.ty)?;
        let cod = self.within(ctx, p.name, dom.clone(), None, |l, ctx| l.arrow(m, ctx, rest, to, is_proc))?;
        Some(mk(Term::Pi { mult: p.mult, name: p.name.into(), dom, cod, span: Span::NONE }))
    }

    /// `a == b`, by the type of `a` (3.7).
    fn equality_term(&self, m: &Machine, ctx: &mut Ctx, a: TermRef, b: TermRef) -> TermRef {
        let (a, b) = of_one_type(m, ctx, a, b);
        let Ok(ty) = type_of(m, ctx, &a).and_then(|ty| m.whnf(ctx, &ty)) else { return hole() };
        let Term::Global { name: of, .. } = head_of(&ty) else { return hole() };
        let f = match &**of {
            I64 => I64_EQ.into(),
            BOOL => STD_EQ_BOOL.into(),
            STR => STR_EQ.into(),
            of => match recorded(m.g, of, "std.Equal.eq") {
                Some(f) if !self.has_equality(of) => f,
                _ => Name::from(format!("{of}.eq")),
            },
        };
        by_values(m, ctx, &f, &[a, b])
    }

    pub(crate) fn term(&mut self, m: &Machine, ctx: &mut Ctx, e: &'p Expr<'s>) -> Option<TermRef> {
        let Ok(_deep) = m.enter() else { return Some(hole()) };
        Some(match e {
            Expr::Name(path) => return self.name_term(m, ctx, path),
            Expr::Int(n, _) => mk(Term::Int { value: *n, span: Span::NONE }),
            Expr::Float(x, _) => mk(Term::Float { bits: x.to_bits(), span: Span::NONE }),
            Expr::Text(b, _) => mk(Term::Str { bytes: b.as_slice().into(), span: Span::NONE }),
            Expr::Type(n) => mk(Term::Type { level: *n, span: Span::NONE }),
            Expr::Own => mk(Term::Own { span: Span::NONE }),
            Expr::Auto => mk(Term::Auto { span: Span::NONE }),
            Expr::Unit => global(UNIT_UNIT),
            // Only the value of a constant has one, and nothing is computed with it.
            Expr::List(_) => return None,
            Expr::Arrow(params, to) => return self.arrow(m, ctx, params, Some(to), false),
            Expr::Proc(params, to) => return self.arrow(m, ctx, params, to.as_deref(), true),
            Expr::Call(..) => return self.call_term(m, ctx, e),
            Expr::Not(a) => choice(self.value(m, ctx, a)?, None, boolean(false), boolean(true)),
            Expr::Minus(a) => match &**a {
                Expr::Int(n, _) => mk(Term::Int { value: n.wrapping_neg(), span: Span::NONE }),
                Expr::Float(x, _) => mk(Term::Float { bits: (-x).to_bits(), span: Span::NONE }),
                a => apps(global(I64_SUB), &[mk(Term::Int { value: 0, span: Span::NONE }), self.value(m, ctx, a)?]),
            },
            Expr::Two(op, a, b) => {
                let (a, b) = (self.value(m, ctx, a)?, self.value(m, ctx, b)?);
                match crate::statement::operator(op) {
                    Some((name, true)) => operation(m, ctx, name, b, a),
                    Some((name, false)) => operation(m, ctx, name, a, b),
                    None => match *op {
                        "&&" => choice(a, None, b, boolean(false)),
                        "||" => choice(a, None, boolean(true), b),
                        "==" => self.equality_term(m, ctx, a, b),
                        "!=" => choice(self.equality_term(m, ctx, a, b), None, boolean(false), boolean(true)),
                        "!=." => choice(of_floats(m, ctx, F64_EQ, a, b), None, boolean(false), boolean(true)),
                        _ => hole(),
                    },
                }
            }
            Expr::Apart(e) => return self.term(m, ctx, e),
            Expr::Within { value, lo, hi, closed } => {
                let (x, lo, hi) = (self.value(m, ctx, value)?, self.value(m, ctx, lo)?, self.value(m, ctx, hi)?);
                let to = operation(m, ctx, if *closed { I64_LE } else { I64_LT }, x.clone(), hi);
                choice(operation(m, ctx, I64_LE, lo, x), None, to, boolean(false))
            }
            Expr::Among(value, bytes) => {
                let x = self.value(m, ctx, value)?;
                let mut is = |b: &u8| self.equality_term(m, ctx, x.clone(), mk(Term::Int { value: i64::from(*b), span: Span::NONE }));
                let Some((last, before)) = bytes.split_last() else { return Some(boolean(false)) };
                before.iter().rfold(is(last), |rest, b| choice(is(b), None, boolean(true), rest))
            }
            Expr::With(value, new) => return self.changed_term(m, ctx, value, new),
            Expr::If { cond, with, yes, no } => {
                let scrut = self.value(m, ctx, cond)?;
                let Some(h) = with else { return Some(choice(scrut, None, self.term(m, ctx, yes)?, self.term(m, ctx, no)?)) };
                let mut arm = |l: &mut Self, value: bool, body: &'p Expr<'s>| {
                    let ty = mk(Term::Eq { ty: global(BOOL), lhs: scrut.clone(), rhs: boolean(value), span: Span::NONE });
                    l.within(ctx, h, ty, None, |l, ctx| l.term(m, ctx, body))
                };
                let (yes, no) = (arm(self, true, yes)?, arm(self, false, no)?);
                choice(scrut, Some(h), yes, no)
            }
            Expr::Let { ghost, name, ty, val, body } => {
                let val = self.term(m, ctx, val)?;
                let ty = match ty {
                    Some(ty) => self.type_term(m, ctx, ty)?,
                    None => type_of(m, ctx, &val).unwrap_or_else(|_| hole()),
                };
                let val = fitted(m, ctx, val, &ty);
                let body = self.within(ctx, name, ty.clone(), Some(val.clone()), |l, ctx| l.term(m, ctx, body))?;
                let mult = if *ghost { Mult::Ghost } else { Mult::Many };
                mk(Term::Let { mult, name: (*name).into(), ty: Some(ty), val, body, span: Span::NONE, run: Default::default() })
            }
            Expr::Lambda(binders, body) => return self.lambda_term(m, ctx, binders, body),
            Expr::Field(of, name) => {
                let of = self.term(m, ctx, of)?;
                field_term(m, ctx, of, name)
            }
            Expr::Named(..) | Expr::At(..) | Expr::Match { .. } | Expr::Runs(_) => hole(),
        })
    }

    /// `e` where a number, a truth value or the operand of an `==` is expected: of a refinement type it is the value.
    fn value(&mut self, m: &Machine, ctx: &mut Ctx, e: &'p Expr<'s>) -> Option<TermRef> {
        let t = self.term(m, ctx, e)?;
        Some(unrefined(m, ctx, t, None))
    }

    /// `value with { .. }`: the constructor with these fields and those of `value`.
    fn changed_term(&mut self, m: &Machine, ctx: &mut Ctx, value: &'p Expr<'s>, new: &'p [(&'s str, Expr<'s>)]) -> Option<TermRef> {
        let of = self.term(m, ctx, value)?;
        let of = unrefined(m, ctx, of, new.first().map(|(field, _)| *field));
        let Some((d, args)) = type_of(m, ctx, &of).and_then(|ty| m.whnf(ctx, &ty)).ok().and_then(|ty| data_of(m, &ty)) else {
            return Some(hole());
        };
        let [c] = d.ctors.as_slice() else { return Some(hole()) };
        let mut call = apps(global(&format!("{}.{}", d.name, c.name)), &args);
        for f in &c.fields {
            let arg = match new.iter().find(|(field, _)| *field == &*f.name) {
                Some((_, e)) => {
                    let t = self.term(m, ctx, e)?;
                    fitted(m, ctx, t, &f.ty)
                }
                None if matches!(*f.ty, Term::Eq { .. }) => mk(Term::Auto { span: Span::NONE }),
                None => field_term(m, ctx, of.clone(), &f.name),
            };
            call = app(call, arg);
        }
        Some(call)
    }

    fn lambda_term(&mut self, m: &Machine, ctx: &mut Ctx, binders: &'p [Binder<'s>], body: &'p Expr<'s>) -> Option<TermRef> {
        let Some((b, rest)) = binders.split_first() else { return self.term(m, ctx, body) };
        let dom = match &b.ty {
            Some(ty) => self.type_term(m, ctx, ty)?,
            None => hole(),
        };
        let body = self.within(ctx, b.name, dom.clone(), None, |l, ctx| l.lambda_term(m, ctx, rest, body))?;
        Some(mk(Term::Lam { mult: b.mult, name: b.name.into(), dom, body, span: Span::NONE }))
    }

    fn name_term(&mut self, m: &Machine, ctx: &mut Ctx, path: &'p [&'s str]) -> Option<TermRef> {
        let fields = |of: TermRef, ctx: &mut Ctx, after: usize| path[after..].iter().fold(of, |of, name| field_term(m, ctx, of, name));
        let what = match path {
            ["_"] | [SPECIAL_EQ] | [SPECIAL_REFL] | [SPECIAL_EQ, "elim"] => return Some(hole()),
            // Which function it is depends on the type.
            path if self.is_member(path) => return Some(hole()),
            [name] => match self.variable(name) {
                Some(Means::Variable(level)) => Path::Variable(level),
                Some(Means::Given(e, scope)) => Path::Given(e, scope),
                Some(Means::Whole(_)) => return Some(hole()),
                Some(Means::Barrier) | None => Path::Global,
            },
            _ => match self.means(path) {
                (what, None) => what,
                // It depends on what the file imports.
                (_, Some(_)) => return Some(hole()),
            },
        };
        match what {
            // What has no such field was not checked.
            Path::Variable(level) if path.len() > 1 && !self.has_field(level, path[1]) => None,
            Path::Constant(n) if !self.constant_has_field(&path[..n].join("."), path[n]) => None,
            Path::Variable(level) => {
                let v = u32::try_from(self.depth - 1 - level).map_or_else(|_| hole(), var);
                Some(fields(v, ctx, 1))
            }
            Path::Given(e, scope) => {
                let hidden = self.names.split_off(scope);
                let t = self.term(m, ctx, e);
                self.names.extend(hidden);
                Some(fields(t?, ctx, 1))
            }
            Path::Whole(_) => Some(hole()),
            Path::Constant(n) => Some(fields(global(&path[..n].join(".")), ctx, n)),
            Path::Global => match path {
                ["true"] => Some(boolean(true)),
                ["false"] => Some(boolean(false)),
                _ => {
                    let name = path.join(".");
                    if m.g.contains_key(name.as_str()) {
                        return Some(global(&name));
                    }
                    (self.declared)(&name).map(|_| hole())
                }
            },
        }
    }

    /// A call, with the first arguments that follow from the others (3.7) and `auto` for the facts (3.6).
    fn call_term(&mut self, m: &Machine, ctx: &mut Ctx, e: &'p Expr<'s>) -> Option<TermRef> {
        let mut lists: Vec<&'p [Expr<'s>]> = Vec::new();
        let mut head = e;
        while let Expr::Call(f, args) = head {
            lists.push(args);
            head = f;
        }
        lists.reverse();
        let (names, given) = arguments(&lists);
        let is_eq = matches!(head, Expr::Name(p) if p.as_slice() == [SPECIAL_EQ]);
        if let (true, [ty, a, b]) = (is_eq, given.as_slice()) {
            let (ty, lhs, rhs) = (self.term(m, ctx, ty)?, self.term(m, ctx, a)?, self.term(m, ctx, b)?);
            return Some(mk(Term::Eq { ty, lhs, rhs, span: Span::NONE }));
        }
        if let (Expr::Name(path), [ty, val]) = (head, given.as_slice()) {
            if path.as_slice() == [SPECIAL_REFL] {
                let (ty, val) = (self.term(m, ctx, ty)?, self.term(m, ctx, val)?);
                return Some(mk(Term::Refl { ty, val, span: Span::NONE }));
            }
        }
        // Which functions these get depends on the types.
        if matches!(head, Expr::Name(path) if self.is_member(path) || self.asks(&path.join("."))) {
            return Some(hole());
        }
        let f = self.term(m, ctx, head)?;
        let mut args = Vec::with_capacity(given.len());
        for g in given {
            args.push(self.term(m, ctx, g)?);
        }
        if let (Expr::Name(path), [ty, lhs, rhs, motive, proof, base]) = (head, args.as_slice()) {
            if is_elim(path) {
                let [ty, lhs, rhs, motive, proof, base] = [ty, lhs, rhs, motive, proof, base].map(Rc::clone);
                return Some(mk(Term::EqElim { ty, lhs, rhs, motive, proof, base, span: Span::NONE }));
            }
        }
        if let Term::Global { name, .. } = &*f {
            let (first, facts) = self.left_out(name, lists.len(), args.len());
            let typed = first > 0 && args.first().is_some_and(|a| may_be_type(m, ctx, a));
            let sure = args.first().is_some_and(|a| is_type(m, ctx, a));
            if (typed || (first, facts) == (0, 0)) && self.may_leave_to_instance(name, args.len(), sure) {
                // Which function that is depends on the types.
                return Some(hole());
            }
            if self.has_by_at_end(name, facts) {
                return Some(hole());
            }
            if !self.fit(&names, name, first) {
                return None;
            }
            let mut ty = m.g.get(name).map_or_else(hole, |g| g.ty.clone());
            for i in 0..first + args.len() {
                let Term::Pi { dom, cod, .. } = &*ty.clone() else { break };
                if let Some(arg) = i.checked_sub(first).map(|i| &mut args[i]) {
                    *arg = fitted(m, ctx, arg.clone(), dom);
                }
                ty = cod.clone();
            }
            args.extend((0..facts).map(|_| mk(Term::Auto { span: Span::NONE })));
            if first > 0 {
                args.splice(0..0, following(m, ctx, name, first, &args));
            }
        }
        Some(apps(f, &args))
    }
}

/// Whether `t` can be a type: everything but a value that is seen to be one.
fn may_be_type(m: &Machine, ctx: &Ctx, t: &TermRef) -> bool {
    match head_of(t) {
        Term::Global { name, .. } => m.g.get(name).is_none_or(|g| !matches!(g.kind, Kind::Ctor { .. })),
        Term::Var { idx, .. } => ctx.get(*idx).is_none_or(|e| matches!(&*e.ty, Term::Type { .. } | Term::Own { .. } | Term::Hole { .. })),
        Term::Lam { .. } | Term::Int { .. } | Term::Str { .. } => false,
        _ => true,
    }
}

/// Whether `t` is seen to be a type.
fn is_type(m: &Machine, ctx: &Ctx, t: &TermRef) -> bool {
    match head_of(t) {
        Term::Type { .. } | Term::Own { .. } => true,
        Term::Global { name, .. } => m.g.get(name).is_some_and(|g| matches!(g.kind, Kind::Data { .. })),
        Term::Var { idx, .. } => ctx.get(*idx).is_some_and(|e| matches!(&*e.ty, Term::Type { .. } | Term::Own { .. })),
        _ => false,
    }
}

/// The data type that `ty` is, and its arguments.
pub(crate) fn data_of(m: &Machine, ty: &TermRef) -> Option<(Rc<vow_core::DataDecl>, Vec<TermRef>)> {
    let (head, args) = spine(ty);
    let Term::Global { name, .. } = &*head else { return None };
    match m.g.get(name).map(|g| &g.kind) {
        Some(Kind::Data { decl, .. }) => Some((decl.clone(), args)),
        _ => None,
    }
}

/// The value of `t` when its type is a refinement (5.11), or a refinement of one. With a `field` it is enough that the type
/// has this field.
pub(crate) fn unrefined(m: &Machine, ctx: &mut Ctx, mut t: TermRef, field: Option<&str>) -> TermRef {
    for _ in 0..MOST_LAYERS {
        let Ok(ty) = type_of(m, ctx, &t).and_then(|ty| m.whnf(ctx, &ty)) else { break };
        let Some((d, _)) = data_of(m, &ty).filter(|(d, _)| is_refinement(d)) else { break };
        if field.is_some_and(|field| d.ctors[0].fields.iter().any(|f| &*f.name == field)) {
            break;
        }
        t = field_term(m, ctx, t, REFINED_VALUE);
    }
    t
}

/// `t` where a value of the type `want` is expected, of which only the name matters. A value of a refinement of it is taken
/// out; one that has to be put into a refinement is a hole.
fn fitted(m: &Machine, ctx: &mut Ctx, t: TermRef, want: &TermRef) -> TermRef {
    let Term::Global { name, .. } = head_of(want) else { return t };
    let t = single_of(literal_of(t, name), name);
    let mut of = t.clone();
    for _ in 0..MOST_LAYERS {
        let Ok(ty) = type_of(m, ctx, &of).and_then(|ty| m.whnf(ctx, &ty)) else { return t };
        match data_of(m, &ty) {
            Some((d, _)) if d.name == *name => return of,
            Some((d, _)) if is_refinement(&d) => of = field_term(m, ctx, of, REFINED_VALUE),
            _ => break,
        }
    }
    if matches!(m.g.get(name).map(|g| &g.kind), Some(Kind::Data { decl, .. }) if is_refinement(decl)) {
        hole()
    } else {
        of
    }
}

/// The two sides of a comparison, one of which may be a literal: then it has the type of the other one (5.13).
fn of_one_type(m: &Machine, ctx: &mut Ctx, a: TermRef, b: TermRef) -> (TermRef, TermRef) {
    let mut like = |t: TermRef, other: &TermRef| {
        if !matches!(*t, Term::Int { .. }) {
            return t;
        }
        let ty = type_of(m, ctx, other).and_then(|ty| m.whnf(ctx, &ty));
        match ty.as_ref().map(|ty| spine(ty).0).as_deref() {
            Ok(Term::Global { name, .. }) => literal_of(t, name),
            _ => t,
        }
    };
    let a = like(a, &b);
    let b = like(b, &a);
    (a, b)
}

/// What the operator of `i64` with the name `name` is for `a` and `b`, by the type of `a` (5.14).
fn operation(m: &Machine, ctx: &mut Ctx, name: &str, a: TermRef, b: TermRef) -> TermRef {
    let (member, turned) = match name {
        I64_ADD => ("std.Add.add", false),
        I64_SUB => ("std.Sub.sub", false),
        I64_MUL => ("std.Mul.mul", false),
        I64_LE => ("std.Ord.le", false),
        I64_LT => ("std.Ord.le", true),
        _ => return of_floats(m, ctx, name, a, b),
    };
    // In `1 + x` the first operand is an `i64`.
    let (a, b) = if member == "std.Ord.le" || !matches!(*a, Term::Int { .. }) { of_one_type(m, ctx, a, b) } else { (a, b) };
    let Ok(ty) = type_of(m, ctx, &a).and_then(|ty| m.whnf(ctx, &ty)) else { return hole() };
    let f = match head_of(&ty) {
        Term::Global { name: of, .. } if &**of == I64 => return apps(global(name), &[a, b]),
        Term::Global { name: of, .. } if &**of == STR && member == "std.Ord.le" => STD_LE_STR.into(),
        Term::Global { name: of, .. } if &**of == BOOL && member == "std.Ord.le" => STD_LE_BOOL.into(),
        Term::Global { name: of, .. } => match recorded(m.g, of, member) {
            Some(f) => f,
            None => return hole(),
        },
        _ => return hole(),
    };
    // `a < b` is `!(b <= a)`.
    let args = if turned { [b, a] } else { [a, b] };
    let call = by_values(m, ctx, &f, &args);
    if turned {
        app(global("std.not"), call)
    } else {
        call
    }
}

/// What the operator of `f64` with the name `name` is for `a` and `b`: that of `f32` when the first of them that is no literal is one.
fn of_floats(m: &Machine, ctx: &mut Ctx, name: &str, a: TermRef, b: TermRef) -> TermRef {
    let says = if matches!(*a, Term::Float { .. }) { &b } else { &a };
    let is_single = |t: &TermRef, ctx: &mut Ctx| {
        let ty = type_of(m, ctx, t).and_then(|ty| m.whnf(ctx, &ty));
        ty.is_ok_and(|ty| matches!(&*ty, Term::Global { name, .. } if **name == *SINGLE))
    };
    match single(name).filter(|_| m.g.contains_key(SINGLE)) {
        Some(f) if is_single(says, ctx) => apps(global(f), &[single_of(a, SINGLE), single_of(b, SINGLE)]),
        _ => apps(global(name), &[a, b]),
    }
}

/// The call of `f` with `args`, its last arguments; those before them follow from these, or are holes.
fn by_values(m: &Machine, ctx: &mut Ctx, f: &str, args: &[TermRef]) -> TermRef {
    let Some(g) = m.g.get(f) else { return hole() };
    let (mut n, mut ty) = (0usize, &g.ty);
    while let Term::Pi { cod, .. } = &**ty {
        n += 1;
        ty = cod;
    }
    let mut all = following(m, ctx, f, n.saturating_sub(args.len()), args);
    all.extend_from_slice(args);
    apps(global(f), &all)
}

/// The field `name` of `of`: a match with one arm that is this field (6.4). Its type can mention the fields before it.
pub(crate) fn field_term(m: &Machine, ctx: &mut Ctx, of: TermRef, name: &str) -> TermRef {
    let Ok(ty) = type_of(m, ctx, &of).and_then(|ty| m.whnf(ctx, &ty)) else { return hole() };
    let (head, mut known) = spine(&ty);
    let Term::Global { name: data, .. } = &*head else { return hole() };
    let Some(Kind::Data { decl, .. }) = m.g.get(data).map(|g| &g.kind) else { return hole() };
    let [c] = decl.ctors.as_slice() else { return hole() };
    let Some(i) = c.fields.iter().position(|f| &*f.name == name) else {
        // It is a field of the value in a refinement.
        let Ok(_deep) = m.enter() else { return hole() };
        let inner = if is_refinement(decl) { field_term(m, ctx, of, REFINED_VALUE) } else { return hole() };
        return field_term(m, ctx, inner, name);
    };
    // `known` gets the arguments of the type and then each field up to this one.
    for (j, f) in c.fields[..=i].iter().enumerate() {
        let Ok(body) = m.rebind(&f.ty, &known, 0).and_then(|ty| m.shift(&ty, 1)) else { return hole() };
        let Ok(idx) = u32::try_from(c.fields.len() - 1 - j) else { return hole() };
        let arm = Arm {
            ctor: c.name.clone(),
            binders: c.fields.iter().map(|f| f.name.clone()).collect(),
            mults: c.fields.iter().map(|f| f.mult).collect(),
            body: var(idx),
            span: Span::NONE,
        };
        known.push(mk(Term::Match {
            scrut: of.clone(),
            scrut_ty: Some(ty.clone()),
            eq_name: None,
            motive: Some(Motive { name: "_".into(), body }),
            arms: vec![arm],
            borrow: false,
            span: Span::NONE,
        }));
    }
    known.pop().unwrap_or_else(hole)
}

/// The `first` arguments of `name` that `rest`, the others, show by their types. One that follows from something else,
/// such as the type that is expected, is a hole.
fn following(m: &Machine, ctx: &mut Ctx, name: &str, first: usize, rest: &[TermRef]) -> Vec<TermRef> {
    let mut doms = Vec::new();
    let mut ty = m.g.get(name).map_or_else(hole, |g| g.ty.clone());
    while let Term::Pi { dom, cod, .. } = &*ty.clone() {
        doms.push(dom.clone());
        ty = cod.clone();
    }
    let shown = |ctx: &mut Ctx, i: usize| {
        rest.iter().zip(first..).find_map(|(a, j)| {
            let idx = u32::try_from(j - i - 1).ok()?;
            let ty = type_of(m, ctx, a).ok()?;
            let whole = m.whnf(ctx, &ty).ok()?;
            let (part, inside) = [&ty, &whole].into_iter().find_map(|ty| at_variable(doms.get(j)?, idx, ty, 0))?;
            m.outside(part, u32::try_from(inside).ok()?).ok()?
        })
    };
    (0..first).map(|i| shown(ctx, i).unwrap_or_else(hole)).collect()
}

/// Whether `t` cannot be computed further because of a hole, so that nothing is known about its form.
fn waits(t: &TermRef) -> bool {
    match head_of(t) {
        Term::Hole { .. } => true,
        Term::Match { scrut, .. } => has_hole(scrut),
        _ => false,
    }
}

/// Whether two calls of `f` can only be equal if their arguments are.
fn is_rigid(m: &Machine, f: &Term) -> bool {
    match f {
        Term::Var { .. } => true,
        Term::Global { name, .. } => {
            matches!(m.g.get(name).map(|g| &g.kind), Some(Kind::Data { .. } | Kind::Ctor { .. } | Kind::BuiltinType))
        }
        _ => false,
    }
}

/// Whether the type of `t` is an equation, or says one for all values of its parameters.
fn of_fact(m: &Machine, ctx: &mut Ctx, t: &TermRef) -> R<Answer> {
    let mut ty = type_of(m, ctx, t)?;
    let mut inside = 0;
    let answer = loop {
        ty = match m.whnf(ctx, &ty) {
            Ok(ty) => ty,
            Err(e) => {
                ctx.pop(inside);
                return Err(e);
            }
        };
        let next = match &*ty {
            Term::Eq { .. } => break Answer::Same,
            Term::Pi { name, dom, cod, .. } => {
                ctx.push(name.clone(), dom.clone(), Mult::Ghost);
                inside += 1;
                cod.clone()
            }
            _ if waits(&ty) => break Answer::Unknown,
            _ => break Answer::Different,
        };
        ty = next;
    };
    ctx.pop(inside);
    Ok(answer)
}

/// `t` computed, without the calls and matches that go from a refinement type to the type under it and back (5.11). The text does
/// not show them, and they change no value.
fn bare(m: &Machine, ctx: &Ctx, t: &TermRef) -> R<TermRef> {
    let mut t = m.whnf(ctx, t)?;
    let is = |name: &str| matches!(m.g.get(name).map(|g| &g.kind), Some(Kind::Data { decl, .. }) if is_refinement(decl));
    loop {
        let (head, args) = spine(&t);
        let inner = match &*head {
            Term::Global { name, .. } => match name.strip_suffix(REFINED).and_then(|n| n.strip_suffix('.')).filter(|n| is(n)) {
                Some(_) if args.len() >= 2 => args[args.len() - 2].clone(),
                _ => return Ok(t),
            },
            Term::Match { scrut, scrut_ty: Some(ty), arms, .. } if args.is_empty() => match (arms.as_slice(), head_of(ty)) {
                ([arm], Term::Global { name, .. }) if is(name) && matches!(*arm.body, Term::Var { idx: 1, .. }) => scrut.clone(),
                _ => return Ok(t),
            },
            _ => return Ok(t),
        };
        t = m.whnf(ctx, &inner)?;
    }
}

/// Whether `a`, made from the text, and `b`, which was checked, are equal by definition and have the same marks.
pub(crate) fn alike(m: &Machine, ctx: &mut Ctx, a: &TermRef, b: &TermRef) -> R<Answer> {
    use Answer::*;
    let _deep = m.enter()?;
    // Which proof it is does not matter; the second checker has verified that it is one.
    if found(a) && (found(b) || of_fact(m, ctx, b).is_ok_and(|x| x == Same)) {
        return Ok(Same);
    }
    let (a, b) = (bare(m, ctx, a)?, bare(m, ctx, b)?);
    if waits(&a) {
        return Ok(Unknown);
    }
    let under = |ctx: &mut Ctx, n: usize, a: &TermRef, b: &TermRef| {
        (0..n).for_each(|_| ctx.push("_".into(), hole(), Mult::Ghost));
        let r = alike(m, ctx, a, b);
        ctx.pop(n);
        r
    };
    match (&*a, &*b) {
        (Term::Pi { mult: w, dom: d1, cod: c1, .. }, Term::Pi { mult: c, dom: d2, cod: c2, .. }) => {
            if !same_mult(*w, *c) {
                return Ok(Different);
            }
            return alike(m, ctx, d1, d2)?.and(|| under(ctx, 1, c1, c2));
        }
        (Term::Eq { ty: t1, lhs: l1, rhs: r1, .. }, Term::Eq { ty: t2, lhs: l2, rhs: r2, .. }) => {
            return alike(m, ctx, t1, t2)?.and(|| alike(m, ctx, l1, l2))?.and(|| alike(m, ctx, r1, r2));
        }
        (Term::Lam { mult: w, dom: d, body: x, .. }, Term::Lam { mult: c, dom, body: y, .. }) => {
            if !same_mult(*w, *c) {
                return Ok(Different);
            }
            // The text need not have the type of the parameter of a lambda.
            let doms = if matches!(**d, Term::Hole { .. }) { Same } else { alike(m, ctx, d, dom)? };
            return doms.and(|| under(ctx, 1, x, y));
        }
        _ => {}
    }
    let ((f, xs), (g, ys)) = (spine(&a), spine(&b));
    let heads = match (&*f, &*g) {
        (Term::Global { name: x, .. }, Term::Global { name: y, .. }) if x == y => Same,
        (Term::Var { idx: x, .. }, Term::Var { idx: y, .. }) if x == y => Same,
        (Term::Match { scrut: s, eq_name: p, arms: v, .. }, Term::Match { scrut: t, eq_name: q, arms: w, .. }) if v.len() == w.len() => {
            let mut all = alike(m, ctx, s, t)?;
            for x in v {
                let Some(y) = w.iter().find(|y| y.ctor == x.ctor && y.binders.len() == x.binders.len()) else { return Ok(Different) };
                // The equation is only for proofs, and the text need not name it.
                let (p, q) = (p.is_some(), q.is_some());
                let x1 = m.shift(&x.body, u32::from(q && !p))?;
                let y1 = m.shift(&y.body, u32::from(p && !q))?;
                all = all.and(|| under(ctx, x.binders.len() + usize::from(p || q), &x1, &y1))?;
            }
            all
        }
        // A function that waits for arguments, a proof, or two things that are not equal.
        _ => {
            return Ok(if m.conv(ctx, &a, &b)? {
                Same
            } else if proves(&a) || proves(&b) || has_hole(&a) {
                Unknown
            } else {
                Different
            })
        }
    };
    if xs.len() != ys.len() {
        return Ok(Different);
    }
    let mut all = heads;
    for (x, y) in xs.iter().zip(&ys) {
        all = all.and(|| alike(m, ctx, x, y))?;
    }
    // A function can give the same for different arguments, and with a hole it is not known what it gives.
    Ok(if all == Different && !is_rigid(m, &f) && has_hole(&a) { Unknown } else { all })
}

/// Whether `t` itself is a proof, of which there can be many for one fact.
fn proves(t: &TermRef) -> bool {
    found(t) || matches!(&**t, Term::EqElim { .. })
}

pub(crate) fn no_declarations() -> Known {
    RefCell::new(Core::new())
}

/// Whether the calls of the function `d` may be types: its result is not said to be a proof or a value.
pub(crate) fn is_type_function(d: Option<&Decl>) -> bool {
    let Some(d @ (Decl::Fn(_) | Decl::Rec(_))) = d else { return false };
    d.fns().any(|f| {
        let mut ret: &Rc<Term> = &f.ret;
        while let Term::Pi { cod, .. } = &**ret {
            ret = cod;
        }
        !matches!(head_of(ret), Term::Eq { .. }) && !matches!(head_of(ret), Term::Global { name, .. } if matches!(&**name, I64 | BOOL))
    })
}
