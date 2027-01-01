//! Rule 9 of docs/LANGUAGE.md 7.2 for types that are not known where they are used. A call that is given a function which borrows, or
//! something owned, and whose result is a `T`, is right as long as no function hides behind `T`. A declaration says so of its parameters
//! (`FnDecl::assumes`). This is the judge of it: it believes nothing, and refuses a body that needs more than its declaration says, as
//! well as a call of it with a type that has what it says is not there. What the kernel found is no more here than what somebody wrote.
//!
//! [`Search::clean`] is asked both: of the type of a result, and of what is given for a parameter. It walks through the normal form from
//! the head down and stops at the first arrow.

use std::rc::Rc;

use vow_core::builtins::{I64, PROC};
use vow_core::{Arm, Assumed, DataDecl, Mult, Name, NoFunction, Param, Span, Term, TermRef};

use crate::codes::E_OWN_FUNCTION;
use crate::env::*;
use crate::machine::{Ctx, Entry, Machine, R};
use crate::own::{type_of, Owner};

/// How many types are asked about for one question, those inside of others too. After that the answer is no. The kernel gives up earlier.
const MOST: usize = 40_000;

/// What a variable may stand for, if it is a type or has one in it.
#[derive(Clone, Copy, PartialEq)]
pub(crate) enum Who {
    /// Whatever callers give for this parameter of the declaration. They are asked.
    Caller(u32),
    /// Something that is asked about by itself, or a parameter of what is looked into, whose arguments are.
    Asked,
    /// Anything.
    Anything,
}

/// A data type that is looked into. Its arguments, under so many variables, if it is about these and not about all.
struct Opened {
    name: Name,
    args: Option<(Vec<TermRef>, usize)>,
}

struct Search<'m, 'g> {
    m: &'m Machine<'g>,
    ctx: Ctx,
    who: Vec<Who>,
    what: NoFunction,
    /// What the declaration says of its parameters; `None` where a variable does not matter.
    assumes: Option<&'m [Assumed]>,
    opened: Vec<Opened>,
    /// Where type functions are looked into, those that were met: they are next.
    met: Option<Vec<Name>>,
    asked: usize,
    /// If somebody wants to know it: the parameters that would have to be without a function, too, of which the declaration does not say so.
    lacks: Option<Vec<u32>>,
}

/// For which parameters, next to those of which `assumes` says so, it has to be known that they are without a function for `t` to be;
/// `None` if that is not enough. `who`: what each variable of `ctx` may be. Both are as before afterwards.
pub(crate) fn lacking(
    m: &Machine,
    (ctx, who): (&mut Ctx, &mut Vec<Who>),
    assumes: &[Assumed],
    t: &TermRef,
    what: NoFunction,
) -> R<Option<Vec<u32>>> {
    let (ctx_, who_) = (std::mem::take(ctx), std::mem::take(who));
    let before = who_.len();
    let mut s =
        Search { m, ctx: ctx_, who: who_, what, assumes: Some(assumes), opened: Vec::new(), met: None, asked: 0, lacks: Some(Vec::new()) };
    let found = s.clean(t);
    s.back_to(before);
    (*ctx, *who) = (s.ctx, s.who);
    Ok(if found? { s.lacks } else { None })
}

/// Whether what has the type `ty` may be a type, give one or have one in it.
fn has_types(m: &Machine, ctx: &mut Ctx, ty: &TermRef) -> R<bool> {
    let ty = m.whnf(ctx, ty)?;
    Ok(match &*ty {
        Term::Type { .. } | Term::Own { .. } => true,
        Term::Pi { dom, cod, .. } => {
            ctx.push("_".into(), dom.clone(), Mult::Ghost);
            let found = has_types(m, ctx, cod);
            ctx.pop(1);
            found?
        }
        Term::Hole { .. } | Term::Eq { .. } => false,
        _ => match &*spine(&ty).0 {
            Term::Global { name, .. } if &**name == PROC => false,
            Term::Global { name, .. } => match m.g.get(name).map(|g| &g.kind) {
                Some(Kind::Data { decl, .. }) => level(decl.sort) > 0,
                Some(Kind::DataPending | Kind::BuiltinType) => false,
                Some(Kind::Opaque) if &**name == I64 => false,
                _ => above(m, ctx, &ty)?,
            },
            _ => above(m, ctx, &ty)?,
        },
    })
}

/// Whether the type `ty` is in `Type(1)` or above.
fn above(m: &Machine, ctx: &mut Ctx, ty: &TermRef) -> R<bool> {
    let sort = type_of(m, ctx, ty)?;
    Ok(!matches!(&*m.whnf(ctx, &sort)?, Term::Type { level: 0, .. } | Term::Own { .. }))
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

fn nothing_known() -> TermRef {
    mk(Term::Hole { span: Span::NONE })
}

impl<'m, 'g> Search<'m, 'g> {
    /// A search in what is looked into by itself, with variables for `params`.
    fn inside(m: &'m Machine<'g>, what: NoFunction, params: &[TermRef]) -> Search<'m, 'g> {
        let mut s = Search {
            m,
            ctx: Ctx::default(),
            who: Vec::new(),
            what,
            assumes: Some(&[]),
            opened: Vec::new(),
            met: None,
            asked: 0,
            lacks: None,
        };
        params.iter().for_each(|p| s.push(p.clone(), Who::Asked));
        s
    }

    fn push(&mut self, ty: TermRef, who: Who) {
        self.ctx.e.push(Entry { name: "_".into(), ty, mult: Mult::Ghost, def: None });
        self.who.push(who);
    }

    fn back_to(&mut self, n: usize) {
        self.ctx.pop(self.who.len() - n);
        self.who.truncate(n);
    }

    /// The types of `fields` for a data type with the arguments `args`, each in scope of the fields before it.
    fn field_types(&self, fields: &[Param], args: &[TermRef]) -> R<Vec<TermRef>> {
        let one = |(i, f): (u32, &Param)| {
            let mut vals = args.iter().map(|a| self.m.shift(a, i)).collect::<R<Vec<_>>>()?;
            vals.extend((0..i).rev().map(var));
            self.m.rebind(&f.ty, &vals, 0)
        };
        (0..).zip(fields).map(one).collect()
    }

    /// Whether no function is found in the type `t`, in what the type function `t` gives, or in a type that the value `t` has in it.
    fn clean(&mut self, t: &TermRef) -> R<bool> {
        self.asked += 1;
        if self.asked > MOST {
            return Ok(false);
        }
        let t = self.m.whnf(&self.ctx, t)?;
        let before = self.who.len();
        if let Term::Lam { dom, body, .. } = &*t {
            self.push(dom.clone(), Who::Asked);
            let found = self.clean(body);
            self.back_to(before);
            return found;
        }
        let (head, args) = spine(&t);
        Ok(match &*head {
            Term::Pi { .. } => false,
            Term::Var { idx, .. } => self.stands_for_none(*idx)? && self.each(&head, &args)?,
            Term::EqElim { base, .. } => self.clean(base)? && self.each(&head, &args)?,
            Term::Match { scrut, scrut_ty, arms, eq_name, .. } => {
                // What an arm binds is a part of it.
                let of_types = match scrut_ty {
                    Some(ty) => has_types(self.m, &mut self.ctx, ty)?,
                    None => true,
                };
                if of_types && !self.clean(scrut)? {
                    return Ok(false);
                }
                for a in arms {
                    self.bind(a, scrut_ty.as_ref(), eq_name.is_some())?;
                    let found = self.clean(&a.body);
                    self.back_to(before);
                    if !found? {
                        return Ok(false);
                    }
                }
                self.each(&head, &args)?
            }
            Term::Global { name, .. } if &**name == PROC => self.all(&args)?,
            Term::Global { name, .. } => match self.m.g.get(name).map(|g| &g.kind) {
                // `i64`. Else it is an axiom: a type of which nothing is known, and that may be equal to the type of a function.
                Some(Kind::Opaque) => &**name == I64,
                Some(Kind::Data { .. } | Kind::DataPending | Kind::BuiltinType) if self.what == NoFunction::Itself => true,
                Some(Kind::Data { decl, .. }) => self.each(&head, &args)? && self.data(decl, &args)?,
                Some(Kind::DataPending | Kind::BuiltinType | Kind::Ctor { .. }) => self.each(&head, &args)?,
                Some(Kind::Fn { .. }) => self.each(&head, &args)? && self.type_function(name)?,
                _ => false,
            },
            Term::Type { .. } | Term::Own { .. } | Term::Eq { .. } | Term::Refl { .. } | Term::Int { .. } => true,
            _ => false,
        })
    }

    fn all(&mut self, ts: &[TermRef]) -> R<bool> {
        for t in ts {
            if !self.clean(t)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// `clean` for those arguments of `head` that are types or have some.
    fn each(&mut self, head: &TermRef, args: &[TermRef]) -> R<bool> {
        if args.is_empty() {
            return Ok(true);
        }
        let mut ty = type_of(self.m, &mut self.ctx, head)?;
        for a in args {
            let Term::Pi { dom, cod, .. } = &*self.m.whnf(&self.ctx, &ty)? else { return self.all(args) };
            if has_types(self.m, &mut self.ctx, dom)? && !self.clean(a)? {
                return Ok(false);
            }
            ty = self.m.subst1(cod, a)?;
        }
        Ok(true)
    }

    /// Whether the variable `idx` stands for no function and has none in it.
    fn stands_for_none(&mut self, idx: u32) -> R<bool> {
        let l = self.who.len().checked_sub(idx as usize + 1);
        let (Some(who), Some(e)) = (l.map(|l| self.who[l]), self.ctx.get(idx)) else { return Ok(false) };
        let said = match (who, self.assumes) {
            (Who::Asked, _) | (_, None) => true,
            (Who::Caller(p), Some(all)) => all.iter().any(|a| a.param == p && a.what >= self.what),
            (Who::Anything, Some(_)) => false,
        };
        if said {
            return Ok(true);
        }
        let ty = self.m.shift(&e.ty, idx + 1)?;
        let none = !has_types(self.m, &mut self.ctx, &ty)?;
        if let (Who::Caller(p), Some(lacks), false) = (who, &mut self.lacks, none) {
            if !lacks.contains(&p) {
                lacks.push(p);
            }
            return Ok(true);
        }
        Ok(none)
    }

    /// Brings what the arm `a` of a match on something of the type `of` binds into scope.
    fn bind(&mut self, a: &Arm, of: Option<&TermRef>, equation: bool) -> R<()> {
        let mut types = Vec::new();
        if let Some(of) = of {
            let (head, args) = spine(&self.m.whnf(&self.ctx, of)?);
            if let Term::Global { name, .. } = &*head {
                if let Some(Kind::Data { decl, .. }) = self.m.g.get(name).map(|g| &g.kind) {
                    if let Some(c) = decl.ctors.iter().find(|c| c.name == a.ctor) {
                        types = self.field_types(&c.fields, &args)?;
                    }
                }
            }
        }
        types.resize(a.binders.len() + usize::from(equation), nothing_known());
        types.into_iter().for_each(|ty| self.push(ty, Who::Asked));
        Ok(())
    }

    /// Whether values of the data type `decl` have no function in a field that is not ghost, its arguments `args` being clean.
    fn data(&mut self, decl: &Rc<DataDecl>, args: &[TermRef]) -> R<bool> {
        for o in self.opened.iter().filter(|o| o.name == decl.name) {
            // `A(1)` may hold what `A(0)` does not.
            let known = match &o.args {
                None => true,
                Some((before, under)) => same(self.m, &mut self.ctx, (before, *under), args)?,
            };
            if known {
                return Ok(true);
            }
        }
        let m = self.m;
        let for_all = m.g.constants.clean(&decl.name, self.what, || {
            let params: Vec<TermRef> = decl.params.iter().map(|p| p.ty.clone()).collect();
            let args: Vec<TermRef> = (0..level_of(params.len())).rev().map(var).collect();
            let mut s = Search::inside(m, NoFunction::Inside, &params);
            s.opened.push(Opened { name: decl.name.clone(), args: None });
            s.fields(decl, &args)
        })?;
        if for_all {
            return Ok(true);
        }
        // What takes more arguments gives some data type, and which one depends on them.
        if args.len() != decl.params.len() {
            return Ok(false);
        }
        self.opened.push(Opened { name: decl.name.clone(), args: Some((args.to_vec(), self.who.len())) });
        let found = self.fields(decl, args);
        self.opened.pop();
        found
    }

    fn fields(&mut self, decl: &DataDecl, args: &[TermRef]) -> R<bool> {
        let before = self.who.len();
        for c in &decl.ctors {
            for (f, ty) in c.fields.iter().zip(self.field_types(&c.fields, args)?) {
                if f.mult != Mult::Ghost && !self.clean(&ty)? {
                    self.back_to(before);
                    return Ok(false);
                }
                self.push(ty, Who::Anything);
            }
            self.back_to(before);
        }
        Ok(true)
    }

    /// Whether the `fn` with this name, which is not unfolded, gives clean types for clean arguments. So do all that it needs, once each of
    /// their bodies is clean if all of them are.
    fn type_function(&mut self, name: &Name) -> R<bool> {
        if let Some(met) = &mut self.met {
            if !met.contains(name) {
                met.push(name.clone());
            }
            return Ok(true);
        }
        let (m, what) = (self.m, self.what);
        m.g.constants.clean(name, what, || {
            let (mut met, mut next) = (vec![name.clone()], 0);
            while let Some(name) = met.get(next) {
                let Some((body, n)) = body_of(m, name) else { return Ok(false) };
                let mut ty = m.g.get(name).map_or_else(nothing_known, |g| g.ty.clone());
                let mut params = Vec::new();
                for _ in 0..n {
                    let Term::Pi { dom, cod, .. } = &*ty.clone() else { return Ok(false) };
                    params.push(dom.clone());
                    ty = cod.clone();
                }
                let mut s = Search::inside(m, what, &params);
                s.met = Some(met);
                if !s.clean(&body)? {
                    return Ok(false);
                }
                met = s.met.take().unwrap_or_default();
                next += 1;
            }
            Ok(true)
        })
    }
}

fn level_of(n: usize) -> u32 {
    u32::try_from(n).unwrap_or(u32::MAX)
}

/// Whether `args` are the arguments `before` were, which stood under `under` variables of `ctx`.
fn same(m: &Machine, ctx: &mut Ctx, (before, under): (&[TermRef], usize), args: &[TermRef]) -> R<bool> {
    let deeper = level_of(ctx.len().saturating_sub(under));
    for (a, b) in before.iter().zip(args) {
        if !m.conv(ctx, &m.shift(a, deeper)?, b)? {
            return Ok(false);
        }
    }
    Ok(true)
}

impl<'g, 'a> Owner<'g, 'a> {
    /// [`Search::clean`] for `t` here. With `visible` a type that is not known does not count.
    fn clean(&mut self, t: &TermRef, what: NoFunction, visible: bool) -> R<bool> {
        let (assumes, params) = (self.assumes, self.params);
        let (ctx, m) = self.context()?;
        let who = (0..ctx.len()).map(|l| if l < params { Who::Caller(level_of(l)) } else { Who::Anything }).collect();
        Search { m, ctx, who, what, assumes: (!visible).then_some(assumes), opened: Vec::new(), met: None, asked: 0, lacks: None }.clean(t)
    }

    /// Whether the value of the call `t` may have a function in it that was given to it.
    pub(crate) fn may_give_back(&mut self, t: &TermRef) -> R<bool> {
        let (mut ctx, m) = self.context()?;
        let ty = type_of(m, &mut ctx, t)?;
        Ok(!self.clean(&ty, NoFunction::Inside, false)?)
    }

    /// Whether the call `t` is seen to give a function.
    pub(crate) fn gives_function(&mut self, t: &TermRef) -> R<bool> {
        let (mut ctx, m) = self.context()?;
        let ty = type_of(m, &mut ctx, t)?;
        self.is_function_type(&ty, true)
    }

    /// Whether the type `ty` of the result of a call may be that of a function; `whole` if a declaration got all its arguments. Then only
    /// what is seen counts: its own body keeps none of them in a function.
    pub(crate) fn is_function_type(&mut self, ty: &TermRef, whole: bool) -> R<bool> {
        Ok(!self.clean(ty, NoFunction::Itself, whole)?)
    }

    /// What the declaration `name` says of its parameters holds of `args`, where it is used at `at`.
    pub(crate) fn as_assumed(&mut self, name: &Name, args: &[&TermRef], at: Span) -> R<()> {
        let globals = self.globals;
        for a in globals.get(name).map_or(&[][..], |g| &g.assumes) {
            let Some(given) = args.get(a.param as usize) else {
                let msg =
                    format!("`{name}` is not right for all types, and is used as if it were: it could give back a function that borrows");
                return self.refuse(E_OWN_FUNCTION, at, msg);
            };
            if !self.clean(given, a.what, false)? {
                let what = if a.what == NoFunction::Itself { "may be a function type" } else { "may have a function in it" };
                let msg =
                    format!("the type given here {what}, and `{name}` could then give back a function that borrows, or keeps an argument");
                return self.refuse(E_OWN_FUNCTION, given.span(), msg);
            }
        }
        Ok(())
    }
}
