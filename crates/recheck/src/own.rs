//! Ownership: the rules of docs/LANGUAGE.md 7.2 to 7.4 and of docs/THREADS.md 1 and 2, from
//! those texts. The first implementation of them is `vow-linear`; this one shares nothing with it.
//!
//! It runs on a declaration that the type checker of this crate has accepted, so every
//! multiplicity it reads is right and every call has the types it needs.
//!
//! # How it works
//!
//! A term is judged from the inside out. [`Uses`] says for each owned variable around a term
//! whether the term borrows it and whether the term consumes it. What runs one after the other is
//! put together by [`Owner::then`], which refuses a use after a consumption; the arms of a match
//! by [`Owner::either`], which wants them to consume the same; and where a variable ends,
//! [`Owner::close`] takes its entry out and wants an owned one to be consumed. Nothing about what
//! happened before is known inside of a term, so no rule depends on the order of the walk.
//!
//! A borrowed variable stands for the *anchors* it is a part of: the owned variables that its view (7.5)
//! begins with, or the `ref` parameters, of which nothing in this declaration is the owner. So a
//! use of a part is a borrow of its anchors. A name of a function that borrows stands for all
//! anchors that the function holds, in the same way.
//!
//! [`Owner::lend`] says of a term that is lent, next to its uses, which anchors it has. Whoever takes it has
//! to see to it that they are there for as long: a call and a `let` in [`Owner::apart`], a variable by standing
//! for them, a block in [`Owner::close`], and a function by its `-> ref`.

use std::rc::Rc;

use vow_core::{Diag, FnDecl, LoopVar, Mult, Name, Run, Sort, Span, Term, TermRef};

use crate::codes::*;
use crate::env::*;
use crate::hidden::Who;
use crate::machine::{Ctx, Entry, Machine, R};
use crate::FUEL;

/// What a term does with one anchor. When both are there, the borrows come first.
#[derive(Clone, Copy, Default)]
struct Use {
    borrowed: Option<Span>,
    consumed: Option<Span>,
}

/// What a term does with the variables around it.
#[derive(Default)]
struct Uses {
    /// By the level of the anchor (0 is the first parameter), ascending.
    of: Vec<(u32, Use)>,
    /// No path leads through the term: it is a match without arms.
    never: bool,
}

/// What a variable at run time stands for.
#[derive(Clone)]
enum Owns {
    /// A value that may be copied, or one that does not exist at run time.
    Nothing,
    /// A value of linear type.
    Itself,
    /// A borrowed value: the levels of its anchors, which is its own for a parameter.
    Part(Rc<[u32]>),
    /// A function that borrows these anchors.
    Holds(Rc<[u32]>),
}

/// The type of a variable, computed only for the rare rule that needs it.
#[derive(Clone, Copy)]
enum Ty<'a> {
    Known(&'a TermRef),
    /// Field number `index` of the constructor `ctor` of the data type `of`, whose arguments are in the scope
    /// before the first field.
    Field {
        of: &'a TermRef,
        ctor: &'a Name,
        index: u32,
    },
    /// The equation of a match, which no rule here looks at.
    Equation,
}

struct Binder<'a> {
    name: &'a Name,
    mult: Mult,
    owns: Owns,
    ty: Ty<'a>,
    /// The value of a `let`.
    def: Option<&'a TermRef>,
    span: Span,
}

/// How a call passes its arguments.
struct Passing {
    /// For each argument given.
    mults: Vec<Mult>,
    /// So many of the arguments go to a function that has a name, and for which it is therefore
    /// known who frees what it is given. The others go to the result of a call, a block or a field.
    named: usize,
    /// The call has exactly the arguments of the declaration or of the type of the variable.
    complete: bool,
    /// The call has fewer.
    partial: bool,
    /// Whether the result is a function, when that is known already.
    function: Option<bool>,
    /// A function passed for a parameter that may be copied may borrow: what is called has a body,
    /// or is a variable (7.2, rule 9).
    lends: bool,
}

/// What the type of a function says about a call.
struct Computed {
    mults: Vec<Mult>,
    /// There are more parameters after these arguments.
    more: bool,
    /// The result is a function, or its type may become a function type (7.2, rule 9).
    function: bool,
}

/// What a call does.
struct Called {
    uses: Uses,
    held: Held,
    /// For a function `-> ref T`: the anchors of the result.
    part: Option<Anchors>,
}

/// The anchors that a call borrows until it returns.
type Held = Vec<(u32, Span)>;

/// The levels of the anchors of what is lent, each of them once: a view that is made of itself twice, line after line, has no more.
type Anchors = Vec<u32>;

/// Adds the anchors `more` to `to`.
fn join(to: &mut Anchors, more: &[u32]) {
    to.extend(more);
    to.sort_unstable();
    to.dedup();
}

/// A loop around a term.
struct Round<'a> {
    vars: &'a [LoopVar],
    /// For each `ref` variable the anchors of its first value, which are those of its value in every round.
    of: Rc<[Anchors]>,
    /// How many variables are in scope outside.
    outside: usize,
    /// For a loop whose value is lent: the anchors of what a `break` gives.
    gives: Option<Anchors>,
}

pub(crate) struct Owner<'g, 'a> {
    globals: &'g Globals,
    span: Span,
    /// What computes types, made when it is needed.
    machine: Option<Machine<'g>>,
    scope: Vec<Binder<'a>>,
    /// The loops around, the innermost last.
    loops: Vec<Round<'a>>,
}

fn level(n: usize) -> u32 {
    u32::try_from(n).unwrap_or(u32::MAX)
}

/// The head of a call and its arguments in order.
fn call_of(t: &TermRef) -> (&TermRef, Vec<&TermRef>) {
    let mut args = Vec::new();
    let mut head = t;
    while let Term::App { fun, arg, .. } = &**head {
        args.push(arg);
        head = fun;
    }
    args.reverse();
    (head, args)
}

/// Whether `t` is written as a field of what it matches on: one arm, which is one of its variables.
fn reads_field(t: &Term) -> bool {
    let Term::Match { eq_name: None, arms, .. } = t else { return false };
    let [arm] = arms.as_slice() else { return false };
    matches!(&*arm.body, Term::Var { idx, .. } if (*idx as usize) < arm.binders.len())
}

/// What is left of a type after one parameter for each entry added to `mults`, as far as the
/// arrows are written out.
fn arrows<'t>(mut ty: &'t TermRef, want: usize, mults: &mut Vec<Mult>) -> &'t TermRef {
    while let (Term::Pi { mult, cod, .. }, true) = (&**ty, mults.len() < want) {
        mults.push(*mult);
        ty = cod;
    }
    ty
}

/// Checks the body of `f`, which is declared already (as its own calls need).
pub(crate) fn check(globals: &Globals, f: &FnDecl) -> R<()> {
    let mut o = Owner { globals, span: f.span, machine: None, scope: Vec::new(), loops: Vec::new() };
    for p in &f.params {
        o.bind(&p.name, p.mult, Ty::Known(&p.ty), p.span);
    }
    let (mut uses, anchors) = o.end(&f.body, f.lends.is_some())?;
    if let Some(l) = anchors.iter().find(|l| f.lends.as_ref().is_none_or(|of| !of.contains(l))) {
        let msg = format!("the result is a part of `{}`, which the `-> ref` of this function does not name", o.name(*l));
        return o.refuse(E_OWN_VIEW, f.body.span(), msg);
    }
    o.close(f.params.len(), &mut uses, &[])
}

impl<'g, 'a> Owner<'g, 'a> {
    // ----- variables ----------------------------------------------------------------

    /// A variable with the multiplicity `mult`; a `ref` one is its own anchor.
    fn bind(&mut self, name: &'a Name, mult: Mult, ty: Ty<'a>, span: Span) {
        let owns = match mult {
            Mult::Ghost | Mult::Many => Owns::Nothing,
            Mult::Linear => Owns::Itself,
            Mult::Ref => Owns::Part(Rc::new([level(self.scope.len())])),
        };
        self.scope.push(Binder { name, mult, owns, ty, def: None, span });
    }

    /// Ends the innermost `n` variables: each owned one has to be consumed by `uses`, the uses of
    /// their whole scope, which keeps those of the variables around them. None is among the `anchors` of what
    /// the scope gives, or of what a `break` in it does.
    fn close(&mut self, n: usize, uses: &mut Uses, anchors: &[u32]) -> R<()> {
        for _ in 0..n {
            let Some(b) = self.scope.pop() else { return self.confused(self.span) };
            let own = level(self.scope.len());
            let jump = self.loops.last().and_then(|l| l.gives.as_deref()).unwrap_or_default();
            if anchors.contains(&own) || jump.contains(&own) {
                return self.refuse(E_OWN_VIEW, b.span, format!("a part of `{}` leaves the block that `{}` ends with", b.name, b.name));
            }
            let used = match uses.of.last() {
                Some((l, u)) if *l == own => {
                    let u = *u;
                    uses.of.pop();
                    u
                }
                _ => Use::default(),
            };
            if matches!(b.owns, Owns::Itself) && used.consumed.is_none() && !uses.never {
                return self.refuse(E_OWN_LEFT, b.span, format!("`{}` is not consumed on a path through its scope", b.name));
            }
        }
        Ok(())
    }

    fn var(&self, idx: u32, span: Span) -> R<&Binder<'a>> {
        match self.scope.len().checked_sub(idx as usize + 1).and_then(|l| self.scope.get(l)) {
            Some(b) => Ok(b),
            None => self.confused(span),
        }
    }

    fn name(&self, l: u32) -> &str {
        self.scope.get(l as usize).map_or("_", |b| b.name)
    }

    fn refuse<T>(&self, code: &'static str, span: Span, msg: String) -> R<T> {
        Err(Diag::new(code, span, msg))
    }

    /// The type checker has accepted the declaration, so this cannot be.
    fn confused<T>(&self, span: Span) -> R<T> {
        Err(Diag::new(E_INTERNAL, span, "a term that the type checker should have refused"))
    }

    // ----- putting uses together ----------------------------------------------------

    /// `first`, and then `next`. What was consumed is not used again.
    fn then(&self, first: Uses, next: Uses) -> R<Uses> {
        // Nothing comes after a path that does not exist.
        if first.never {
            return Ok(first);
        }
        let never = next.never;
        let late = |l: u32, before: &Use, after: &Use| -> R<()> {
            let (Some(_), Some(at)) = (before.consumed, after.borrowed.or(after.consumed)) else { return Ok(()) };
            self.refuse(E_OWN_AGAIN, at, format!("`{}`, or a part of it, is used after it was consumed", self.name(l)))
        };
        // The smaller one goes into the larger one, so a long block costs no more than its text.
        let mut of;
        if first.of.len() <= next.of.len() {
            of = next.of;
            for (l, u) in first.of {
                match of.binary_search_by_key(&l, |e| e.0) {
                    Ok(i) => {
                        late(l, &u, &of[i].1)?;
                        of[i].1.borrowed = u.borrowed.or(of[i].1.borrowed);
                    }
                    Err(i) => of.insert(i, (l, u)),
                }
            }
        } else {
            of = first.of;
            for (l, u) in next.of {
                match of.binary_search_by_key(&l, |e| e.0) {
                    Ok(i) => {
                        late(l, &of[i].1, &u)?;
                        of[i].1.borrowed = of[i].1.borrowed.or(u.borrowed);
                        of[i].1.consumed = u.consumed;
                    }
                    Err(i) => of.insert(i, (l, u)),
                }
            }
        }
        Ok(Uses { of, never })
    }

    /// One of the two arms `a` and `b`, which have to consume the same. An arm through which no path
    /// leads needs what it uses, but nothing has to happen in it.
    fn either(&self, a: Uses, b: Uses, span: Span) -> R<Uses> {
        let never = a.never && b.never;
        let (a_never, b_never) = (a.never, b.never);
        let mut of = Vec::with_capacity(a.of.len().max(b.of.len()));
        let (mut a, mut b) = (a.of.into_iter().peekable(), b.of.into_iter().peekable());
        while let Some(l) = a.peek().map(|e| e.0).into_iter().chain(b.peek().map(|e| e.0)).min() {
            let x = a.next_if(|e| e.0 == l).map(|e| e.1).unwrap_or_default();
            let y = b.next_if(|e| e.0 == l).map(|e| e.1).unwrap_or_default();
            let consumed = match (x.consumed, y.consumed) {
                (Some(at), Some(_)) => Some(at),
                (x, _) if b_never => x,
                (_, y) if a_never => y,
                (None, None) => None,
                _ => {
                    let msg = format!("`{}` is consumed in one arm of a match and not in another", self.name(l));
                    return self.refuse(E_OWN_ARMS, span, msg);
                }
            };
            let mut borrowed = x.borrowed.or(y.borrowed);
            if consumed.is_none() {
                borrowed = borrowed.or(x.consumed).or(y.consumed);
            }
            of.push((l, Use { borrowed, consumed }));
        }
        Ok(Uses { of, never })
    }

    fn borrow_all(levels: &[u32], at: Span) -> Uses {
        let mut levels = levels.to_vec();
        levels.sort_unstable();
        levels.dedup();
        Uses { of: levels.into_iter().map(|l| (l, Use { borrowed: Some(at), consumed: None })).collect(), never: false }
    }

    // ----- values -------------------------------------------------------------------

    /// `t` where its value is taken: it is returned, bound, stored or passed on.
    fn value(&mut self, t: &'a TermRef) -> R<Uses> {
        match &**t {
            Term::Var { idx, span } => {
                let b = self.var(*idx, *span)?;
                match &b.owns {
                    Owns::Nothing => Ok(Uses::default()),
                    Owns::Itself => {
                        let own = level(self.scope.len()) - 1 - idx;
                        Ok(Uses { of: vec![(own, Use { borrowed: None, consumed: Some(*span) })], never: false })
                    }
                    Owns::Part(_) => {
                        self.refuse(E_OWN_BORROWED, *span, format!("`{}` is only borrowed here and cannot be consumed", b.name))
                    }
                    Owns::Holds(_) => self.refuse(
                        E_OWN_FUNCTION,
                        *span,
                        format!("`{}` borrows what is around it and can only be called or passed on", b.name),
                    ),
                }
            }
            // Types and proofs do not run. A name alone holds nothing.
            Term::Global { .. }
            | Term::Type { .. }
            | Term::Own { .. }
            | Term::Pi { .. }
            | Term::Eq { .. }
            | Term::Refl { .. }
            | Term::Auto { .. }
            | Term::Int { .. }
            | Term::Float { .. }
            | Term::Str { .. } => Ok(Uses::default()),
            Term::EqElim { base, motive, lhs, rhs, span, .. } => {
                self.elim_hides(motive, [lhs, rhs], *span)?;
                self.value(base)
            }
            Term::Lam { span, .. } => {
                let uses = self.function(t)?;
                match uses.of.first() {
                    None => Ok(uses),
                    Some((l, _)) => {
                        let msg = format!("a function that borrows `{}` stands where it might be kept", self.name(*l));
                        self.refuse(E_OWN_FUNCTION, *span, msg)
                    }
                }
            }
            Term::App { .. } => self.call(t).map(|called| called.uses),
            Term::Let { .. } => self.block(t, false).map(|(uses, _)| uses),
            Term::Match { .. } => self.arms(t, false).map(|(uses, _)| uses),
            Term::Loop { .. } => self.rounds(t, false).map(|(uses, _)| uses),
            Term::Continue { args, span } => {
                let Some((vars, of, outside)) = self.loops.last().map(|l| (l.vars, l.of.clone(), l.outside)) else {
                    return self.confused(*span);
                };
                let vals: Vec<&TermRef> = args.iter().collect();
                self.round_hides(vars, &vals, level(self.scope.len() - outside), *span)?;
                let (uses, parts) = self.passed_on(args.iter().zip(vars.iter().map(|v| v.mult)))?;
                for (now, first) in parts.iter().zip(of.iter()) {
                    if let Some(l) = now.iter().find(|l| !first.contains(l)) {
                        let msg = format!("a loop variable becomes a part of `{}`, and its first value is not one", self.name(*l));
                        return self.refuse(E_OWN_VIEW, *span, msg);
                    }
                }
                Ok(uses)
            }
            Term::Break { value, .. } => {
                let lent = self.loops.last().is_some_and(|l| l.gives.is_some());
                let (uses, anchors) = self.end(value, lent)?;
                if let Some(gives) = self.loops.last_mut().and_then(|l| l.gives.as_mut()) {
                    join(gives, &anchors);
                }
                Ok(uses)
            }
            Term::Hole { span } | Term::Field { span, .. } | Term::LeftOut { span } | Term::ByType { span, .. } => self.confused(*span),
        }
    }

    /// The last term of a block, a match arm, a `break` or a function, whose value is taken, or `lent`.
    fn end(&mut self, t: &'a TermRef, lent: bool) -> R<(Uses, Anchors)> {
        if !lent {
            return Ok((self.value(t)?, Anchors::new()));
        }
        match self.lend(t)? {
            Some(x) => Ok(x),
            None => self.refuse(E_OWN_PLACE, t.span(), "a new value where a part of another is promised".to_string()),
        }
    }

    fn after(&mut self, first: Uses, t: &'a TermRef) -> R<Uses> {
        if first.never {
            return Ok(first);
        }
        let next = self.value(t)?;
        self.then(first, next)
    }

    /// The values for the variables of a loop, one after the other. For each `ref` one the anchors: they are there
    /// when all values are, and no other of the values consumes one.
    fn passed_on(&mut self, values: impl Iterator<Item = (&'a TermRef, Mult)>) -> R<(Uses, Vec<Anchors>)> {
        let mut uses = Uses::default();
        let mut parts = Vec::new();
        for (t, mult) in values.filter(|(_, m)| *m != Mult::Ghost) {
            if uses.never {
                break;
            }
            let (next, anchors) = self.end(t, mult == Mult::Ref)?;
            uses = self.then(uses, next)?;
            if mult == Mult::Ref {
                parts.push(anchors);
            }
        }
        for l in parts.iter().flatten() {
            if let Some(at) = uses.of.iter().find(|(o, _)| o == l).and_then(|(_, u)| u.consumed) {
                return self.refuse(E_OWN_SHARED, at, format!("`{}` is consumed, and a loop variable is a part of it", self.name(*l)));
            }
        }
        Ok((uses, parts))
    }

    /// The lambda `t`: what it borrows from around it. It must not consume anything there, for it may
    /// be called any number of times. A lambda directly in a lambda is one with several parameters.
    fn function(&mut self, t: &'a TermRef) -> R<Uses> {
        let mut params = 0;
        let mut body = t;
        while let Term::Lam { mult, name, dom, body: inner, span } = &**body {
            // `ref x: i64` is any number, and not lent (5.5).
            let mult = if *mult == Mult::Ref && self.copyable(dom)? { Mult::Many } else { *mult };
            self.bind(name, mult, Ty::Known(dom), *span);
            params += 1;
            body = inner;
        }
        let loops = std::mem::take(&mut self.loops);
        let mut uses = self.value(body)?;
        self.loops = loops;
        self.close(params, &mut uses, &[])?;
        // If nothing ever returns from it, it can still be called.
        uses.never = false;
        match uses.of.iter().find_map(|(l, u)| u.consumed.map(|at| (*l, at))) {
            Some((l, at)) => self.refuse(E_OWN_FUNCTION, at, format!("a function consumes `{}`, which is outside of it", self.name(l))),
            None => Ok(uses),
        }
    }

    /// A function in a position that shows how long it is there: a lambda, or a name of one that
    /// borrows. What it borrows, or none if `t` is something else.
    fn lent_function(&mut self, t: &'a TermRef) -> R<Option<Uses>> {
        match &**t {
            Term::Lam { .. } => self.function(t).map(Some),
            Term::Var { idx, span } => Ok(match &self.var(*idx, *span)?.owns {
                Owns::Holds(levels) => Some(Self::borrow_all(levels, *span)),
                _ => None,
            }),
            _ => Ok(None),
        }
    }

    // ----- places -------------------------------------------------------------------

    /// `t` where a value is only lent: a view (7.5) with its anchors, or a text of the program. None
    /// for anything else.
    fn lend(&mut self, t: &'a TermRef) -> R<Option<(Uses, Anchors)>> {
        let (uses, anchors) = match &**t {
            Term::Var { idx, span } => {
                let own = level(self.scope.len()).wrapping_sub(1).wrapping_sub(*idx);
                let anchors: Anchors = match &self.var(*idx, *span)?.owns {
                    Owns::Nothing => return Ok(Some((Uses::default(), Anchors::new()))),
                    Owns::Holds(_) => return Ok(None),
                    Owns::Itself => vec![own],
                    Owns::Part(anchors) => anchors.to_vec(),
                };
                (Self::borrow_all(&anchors, *span), anchors)
            }
            Term::Global { .. } | Term::App { .. } => {
                let (head, args) = call_of(t);
                let Term::Global { name, span } = &**head else { return Ok(None) };
                let globals = self.globals;
                let Some(g) = globals.get(name) else { return self.confused(*span) };
                if let Kind::Ctor { data, index } = &g.kind {
                    match data.ctors.get(*index) {
                        Some(c) if data.params.len() + c.fields.len() == args.len() => {
                            self.assembled(t.span(), &data.name, &c.fields, &args[data.params.len()..])?
                        }
                        _ => return Ok(None),
                    }
                } else if matches!(g.kind, Kind::Fn { constant: true, .. }) && args.is_empty() {
                    // A part of the program: nobody owns it, so nothing can consume it.
                    (Uses::default(), Anchors::new())
                } else if g.lends.is_some() {
                    let called = self.call(t)?;
                    match called.part {
                        Some(part) => (called.uses, part),
                        None => return Ok(None),
                    }
                } else {
                    return Ok(None);
                }
            }
            Term::Match { scrut, borrow: true, .. } if reads_field(t) => return self.lend(scrut),
            Term::Let { .. } => self.block(t, true)?,
            Term::Match { .. } => self.arms(t, true)?,
            Term::Loop { .. } => self.rounds(t, true)?,
            // Data of the program.
            Term::Str { .. } => (Uses::default(), Anchors::new()),
            _ => return Ok(None),
        };
        self.apart(&uses, &anchors.iter().map(|l| (*l, t.span())).collect())?;
        Ok(Some((uses, anchors)))
    }

    /// A value of the type `data` put together from views for its linear `fields`. None of them may be in a block of its own,
    /// which nothing would free. One is made around a field whose type names `data`, however deep, as `List(Expr)` does in
    /// `Expr`, and around nothing else: the other constructors of such a type, as `num(n: i64)` beside `add(a: Expr, b: Expr)`,
    /// are their fields side by side. (`vec.Vec(Expr)` needs none, but is refused with the rest.) The declaration tells it all:
    /// what a parameter stands for was made before, by itself. What is ghost is not there at run time.
    fn assembled(&mut self, span: Span, data: &str, fields: &[vow_core::Param], args: &[&'a TermRef]) -> R<(Uses, Anchors)> {
        if fields.iter().any(|f| f.mult != Mult::Ghost && crate::termination::mentions(&f.ty, data)) {
            return self.refuse(E_OWN_VIEW, span, format!("a new `{data}` as a view, with a field in a block of the heap"));
        }
        let mut uses = Uses::default();
        let mut anchors = Anchors::new();
        for (f, a) in fields.iter().zip(args) {
            if uses.never {
                break;
            }
            match f.mult {
                Mult::Ghost => {}
                Mult::Many => uses = self.after(uses, a)?,
                Mult::Linear | Mult::Ref => {
                    let (lent, more) = self.end(a, true)?;
                    uses = self.then(uses, lent)?;
                    join(&mut anchors, &more);
                }
            }
        }
        Ok((uses, anchors))
    }

    // ----- calls --------------------------------------------------------------------

    /// The call `t`, or a name alone.
    fn call(&mut self, t: &'a TermRef) -> R<Called> {
        let (head, args) = call_of(t);
        let mut held = Held::new();
        // Rule 9 gives a lambda no place at the head of a call, but a name of one.
        let named = if matches!(&**head, Term::Var { .. }) { self.lent_function(head)? } else { None };
        let mut uses = match named {
            Some(uses) => {
                held.extend(uses.of.iter().map(|(l, _)| (*l, head.span())));
                uses
            }
            None => self.value(head)?,
        };
        let how = self.passing(head, &args)?;
        if !how.complete && !held.is_empty() {
            let msg = "a function that borrows what is around it is called with fewer or more arguments than it has".to_string();
            return self.refuse(E_OWN_FUNCTION, t.span(), msg);
        }
        let of = match &**head {
            Term::Global { name, .. } if how.complete => self.globals.get(name).and_then(|g| g.lends.as_deref()),
            _ => None,
        };
        let mut part = of.map(|_| Anchors::new());
        let mut functions = !held.is_empty();
        for (i, (a, m)) in args.iter().copied().zip(&how.mults).enumerate() {
            // An argument never ends: nothing is called, and nothing gets to the next.
            if uses.never {
                return Ok(Called { uses, held: Held::new(), part });
            }
            match m {
                Mult::Ghost => {}
                Mult::Ref if i >= how.named => {
                    if !self.argument_copyable(head, &args, i)? {
                        let msg = "a function without a name borrows an argument, and nothing says who frees it".to_string();
                        return self.refuse(E_OWN_FUNCTION, a.span(), msg);
                    }
                    uses = self.after(uses, a)?;
                }
                Mult::Ref => {
                    // A value that may be copied needs nobody who frees it.
                    let lent = if self.is_made(a) && self.argument_copyable(head, &args, i)? { None } else { self.lend(a)? };
                    let (lent, anchors) = match lent {
                        Some(x) => x,
                        None if self.argument_copyable(head, &args, i)? => (self.value(a)?, Anchors::new()),
                        None => {
                            let msg = "an argument that is lent and is not a view: nothing would free it".to_string();
                            return self.refuse(E_OWN_PLACE, a.span(), msg);
                        }
                    };
                    uses = self.then(uses, lent)?;
                    held.extend(anchors.iter().map(|l| (*l, a.span())));
                    if let (Some(part), true) = (&mut part, of.is_some_and(|of| of.contains(&level(i)))) {
                        join(part, &anchors);
                    }
                }
                Mult::Many if how.complete && how.lends => match self.lent_function(a)? {
                    Some(lent) => {
                        functions |= !lent.of.is_empty();
                        held.extend(lent.of.iter().map(|(l, _)| (*l, a.span())));
                        uses = self.then(uses, lent)?;
                    }
                    None => uses = self.after(uses, a)?,
                },
                Mult::Many | Mult::Linear => uses = self.after(uses, a)?,
            }
        }
        self.kept(t, (head, &args), &how)?;
        if functions && self.result_has_function(t, self.is_whole(head, args.len()))? {
            let msg = "the result of a call may keep a function that borrows what is around it".to_string();
            return self.refuse(E_OWN_FUNCTION, t.span(), msg);
        }
        self.call_hides(t, head, &args)?;
        self.apart(&uses, &held)?;
        Ok(Called { uses, held, part })
    }

    /// Whether `t`, which is lent, is written as a block or as a new value of a data type: something that is a view
    /// only when what it is made of is one.
    fn is_made(&self, t: &TermRef) -> bool {
        match &**t {
            Term::Let { .. } | Term::Loop { .. } => true,
            Term::Match { .. } => !reads_field(t),
            Term::App { .. } | Term::Global { .. } => match &**call_of(t).0 {
                Term::Global { name, .. } => matches!(self.kind_of(name), Some(Kind::Ctor { .. })),
                _ => false,
            },
            _ => false,
        }
    }

    /// A call whose result is a function: that would hold what the call was given, and can be called
    /// any number of times. An argument may be a value that has no name, so this asks how each is
    /// passed and not what is used. (What runs inside of the arguments runs once, when the call is made.)
    fn kept(&mut self, t: &'a TermRef, (head, args): (&TermRef, &[&TermRef]), how: &Passing) -> R<()> {
        let owned: Vec<usize> = (0..args.len()).filter(|i| matches!(how.mults[*i], Mult::Linear | Mult::Ref)).collect();
        if how.partial && !owned.is_empty() {
            let msg = "a call that waits for more arguments holds one that is linear or borrowed".to_string();
            return self.refuse(E_OWN_FUNCTION, t.span(), msg);
        }
        if how.partial || owned.is_empty() || !self.returns_function(head, args, how)? {
            return Ok(());
        }
        for i in owned {
            if !self.argument_copyable(head, args, i)? {
                let msg = "the result of a call is a function, which might keep this linear or borrowed argument".to_string();
                return self.refuse(E_OWN_FUNCTION, args[i].span(), msg);
            }
        }
        Ok(())
    }

    fn returns_function(&mut self, head: &TermRef, args: &[&TermRef], how: &Passing) -> R<bool> {
        if let Some(known) = how.function {
            return Ok(known);
        }
        if let Term::Global { name, .. } = &**head {
            let globals = self.globals;
            let mut mults = Vec::new();
            let result = globals.get(name).map(|g| arrows(&g.ty, args.len(), &mut mults));
            if let (Some(result), true) = (result, mults.len() == args.len()) {
                // The result of `fn id(ghost T: Own, x: T) -> T` is what is given for `T`.
                let given = match &**result {
                    Term::Var { idx, .. } => args.len().checked_sub(*idx as usize + 1).map(|i| args[i]),
                    _ => None,
                };
                if self.no_arrow(given.unwrap_or(result)) {
                    return Ok(false);
                }
                if let Some(Term::Var { idx, span }) = given.map(|t| &**t) {
                    let b = self.var(*idx, *span)?;
                    if matches!((b.ty, b.def), (Ty::Known(sort), None) if matches!(&**sort, Term::Own { .. } | Term::Type { .. })) {
                        return Ok(false);
                    }
                }
            }
        }
        Ok(self.computed(head, args)?.function)
    }

    /// What is borrowed for as long as something runs is not consumed by what runs before it starts: rule 4,
    /// and for the branches of a `par let` together rule 5 of docs/THREADS.md 1.
    fn apart(&self, uses: &Uses, held: &Held) -> R<()> {
        for (l, at) in held {
            let used = uses.of.binary_search_by_key(l, |e| e.0).map(|i| uses.of[i].1);
            if used.is_ok_and(|u| u.consumed.is_some()) {
                return self.refuse(E_OWN_SHARED, *at, format!("`{}` is borrowed and consumed at the same time", self.name(*l)));
            }
        }
        Ok(())
    }

    /// How the call of `head` with `args` passes them.
    fn passing(&mut self, head: &'a TermRef, args: &[&'a TermRef]) -> R<Passing> {
        let n = args.len();
        let mut mults = Vec::with_capacity(n);
        match &**head {
            Term::Global { name, span } => {
                let globals = self.globals;
                let Some(g) = globals.get(name) else { return self.confused(*span) };
                let (arity, lends) = match &g.kind {
                    Kind::Fn { arity, .. } => (*arity, true),
                    Kind::Proc { arity, body, .. } => (*arity, *body),
                    Kind::BuiltinFn { arity } => (*arity, false),
                    Kind::Ctor { data, index } => (data.params.len() + data.ctors.get(*index).map_or(0, |c| c.fields.len()), false),
                    Kind::Data { decl, .. } => (decl.params.len(), false),
                    Kind::Prim(op) => (op.arity(), false),
                    Kind::Length => (1, false),
                    Kind::ByteAt => (4, false),
                    Kind::DataPending | Kind::BuiltinType | Kind::Opaque => {
                        arrows(&g.ty, usize::MAX, &mut mults);
                        (std::mem::take(&mut mults).len(), false)
                    }
                };
                arrows(&g.ty, n, &mut mults);
                let mut function = None;
                if mults.len() < n {
                    let result = self.computed(head, args)?;
                    mults = result.mults;
                    function = Some(result.function);
                }
                Ok(Passing { mults, named: arity, complete: n == arity, partial: n < arity, function, lends })
            }
            Term::Var { idx, span } => {
                let ty = self.var(*idx, *span)?.ty;
                if let Ty::Known(ty) = ty {
                    let rest = arrows(ty, n, &mut mults);
                    if mults.len() == n && self.no_arrow(rest) {
                        return Ok(Passing { mults, named: n, complete: true, partial: false, function: Some(false), lends: true });
                    }
                }
                let Computed { mults, more, function } = self.computed(head, args)?;
                let function = Some(function);
                match ty {
                    Ty::Known(_) => Ok(Passing { mults, named: n, complete: !more, partial: more, function, lends: true }),
                    _ => Ok(Passing { mults, named: 0, complete: !more, partial: false, function, lends: true }),
                }
            }
            // A block, a `match` or a field gives some function: nothing says what that does with one it is given.
            _ => {
                let Computed { mults, more, function } = self.computed(head, args)?;
                Ok(Passing { mults, named: 0, complete: !more, partial: false, function: Some(function), lends: false })
            }
        }
    }

    /// Whether `t` is seen to be no function type without computing anything.
    fn no_arrow(&self, t: &TermRef) -> bool {
        let mut head = t;
        while let Term::App { fun, .. } = &**head {
            head = fun;
        }
        match &**head {
            // The result of a proc type is what the call has.
            Term::Global { name, .. } if &**name == vow_core::builtins::PROC => match &**t {
                Term::App { arg, .. } => self.no_arrow(arg),
                _ => true,
            },
            Term::Global { name, .. } => {
                &**name == vow_core::builtins::I64
                    || matches!(self.globals.get(name).map(|g| &g.kind), Some(Kind::Data { .. } | Kind::BuiltinType))
            }
            Term::Eq { .. } | Term::Type { .. } | Term::Own { .. } => true,
            _ => false,
        }
    }

    // ----- blocks, matches, loops ---------------------------------------------------

    /// A block: the `let`s that follow one another, and then its value, which is taken or `lent`.
    fn block(&mut self, t: &'a TermRef, lent: bool) -> R<(Uses, Anchors)> {
        // What the value of each statement uses, and how many variables it binds.
        let mut statements: Vec<(Uses, usize)> = Vec::new();
        let mut rest = t;
        while let Term::Let { mult, name, ty, val, body, span, run } = &**rest {
            // Nothing gets here, so no rule applies.
            if statements.last().is_some_and(|(uses, _)| uses.never) {
                break;
            }
            if *mult != Mult::Ghost && *run == Run::WithNext {
                let (uses, branches, after) = self.beside(rest)?;
                statements.push((uses, branches));
                rest = after;
                continue;
            }
            let Some(ty) = ty else { return self.confused(*span) };
            let mut owns = None;
            let uses = match run {
                _ if *mult == Mult::Ghost => Uses::default(),
                _ if *mult == Mult::Ref => {
                    let (uses, anchors) = self.end(val, true)?;
                    owns = Some(Owns::Part(anchors.into()));
                    uses
                }
                Run::Spawn => {
                    let Called { uses, held, .. } = self.call(val)?;
                    if let Some((l, at)) = held.first() {
                        let msg = format!("a thread is given a borrow of `{}`, and nothing says for how long", self.name(*l));
                        return self.refuse(E_OWN_THREAD, *at, msg);
                    }
                    uses
                }
                _ => match self.lent_function(val)? {
                    Some(uses) => {
                        owns = (!uses.of.is_empty()).then(|| Owns::Holds(uses.of.iter().map(|e| e.0).collect()));
                        uses
                    }
                    None => self.value(val)?,
                },
            };
            self.bind(name, *mult, Ty::Known(ty), *span);
            self.define(val, owns);
            statements.push((uses, 1));
            rest = body;
        }
        let (mut uses, anchors) = match statements.last() {
            Some((Uses { never: true, .. }, _)) => (Uses { of: Vec::new(), never: true }, Anchors::new()),
            _ => self.end(rest, lent)?,
        };
        for (before, variables) in statements.into_iter().rev() {
            self.close(variables, &mut uses, &anchors)?;
            uses = self.then(before, uses)?;
        }
        Ok((uses, anchors))
    }

    /// The innermost variable is a `let` with the value `val`, and holds what `owns` says if that is known.
    fn define(&mut self, val: &'a TermRef, owns: Option<Owns>) {
        if let Some(b) = self.scope.last_mut() {
            b.def = Some(val);
            if let Some(owns) = owns {
                b.owns = owns;
            }
        }
    }

    /// `par let`: the arguments of all branches come first, one after the other; then all calls run at once.
    /// What this uses, the number of branches, which stay in scope, and what comes after them.
    fn beside(&mut self, t: &'a TermRef) -> R<(Uses, usize, &'a TermRef)> {
        let mut uses = Uses::default();
        let mut held = Held::new();
        let mut branches = 0;
        let mut t = t;
        loop {
            let Term::Let { mult, name, ty: Some(ty), val, body, span, run } = &**t else { return self.confused(t.span()) };
            let Called { uses: one, held: borrows, .. } = self.call(val)?;
            uses = self.then(uses, one)?;
            held.extend(borrows);
            self.bind(name, *mult, Ty::Known(ty), *span);
            self.define(val, None);
            branches += 1;
            t = body;
            if uses.never || *run != Run::WithNext {
                break;
            }
        }
        self.apart(&uses, &held)?;
        Ok((uses, branches, t))
    }

    fn arms(&mut self, t: &'a TermRef, lent: bool) -> R<(Uses, Anchors)> {
        let Term::Match { scrut, scrut_ty, eq_name, arms, borrow, span, .. } = &**t else { return self.confused(t.span()) };
        let Some(scrut_ty) = scrut_ty else { return self.confused(*span) };
        let (before, seen) = if *borrow {
            match self.lend(scrut)? {
                Some(x) => x,
                None => return self.refuse(E_OWN_PLACE, scrut.span(), "a match that borrows and does not look at a place".to_string()),
            }
        } else {
            (self.value(scrut)?, Anchors::new())
        };
        let seen: Rc<[u32]> = seen.into();
        let mut anchors = Anchors::new();
        let (data, args) = self.data(scrut_ty)?;
        if before.never {
            return Ok((before, anchors));
        }
        let mut all: Option<Uses> = None;
        for a in arms {
            if !args.is_empty() {
                let ctor = data.as_ref().and_then(|d| d.ctors.iter().find(|c| c.name == a.ctor));
                self.fields_hide(&args, ctor.map_or(&[], |c| &c.fields), a.span)?;
            }
            for (i, (name, mult)) in a.binders.iter().zip(&a.mults).enumerate() {
                self.bind(name, *mult, Ty::Field { of: scrut_ty, ctor: &a.ctor, index: level(i) }, a.span);
                if let (Mult::Ref, Some(b)) = (mult, self.scope.last_mut()) {
                    b.owns = Owns::Part(seen.clone());
                }
            }
            if let Some(h) = eq_name {
                self.bind(h, Mult::Ghost, Ty::Equation, a.span);
            }
            let (mut uses, of) = self.end(&a.body, lent)?;
            self.close(a.binders.len() + usize::from(eq_name.is_some()), &mut uses, &of)?;
            join(&mut anchors, &of);
            all = Some(match all {
                Some(before) => self.either(before, uses, a.span)?,
                None => uses,
            });
        }
        Ok((self.then(before, all.unwrap_or(Uses { of: Vec::new(), never: true }))?, anchors))
    }

    fn rounds(&mut self, t: &'a TermRef, lent: bool) -> R<(Uses, Anchors)> {
        let Term::Loop { vars, body, span, .. } = &**t else { return self.confused(t.span()) };
        let inits: Vec<&TermRef> = vars.iter().map(|v| &v.init).collect();
        self.round_hides(vars, &inits, 0, *span)?;
        let (before, of) = self.passed_on(vars.iter().map(|v| (&v.init, v.mult)))?;
        if before.never {
            return Ok((before, Anchors::new()));
        }
        let mut parts = of.iter();
        for v in vars {
            self.bind(&v.name, v.mult, Ty::Known(&v.ty), v.span);
            if let (Mult::Ref, Some(b)) = (v.mult, self.scope.last_mut()) {
                b.owns = Owns::Part(parts.next().cloned().unwrap_or_default().into());
            }
        }
        self.loops.push(Round { vars, of: of.into(), outside: self.scope.len() - vars.len(), gives: lent.then(Anchors::new) });
        let mut uses = self.value(body)?;
        let anchors = self.loops.pop().and_then(|l| l.gives).unwrap_or_default();
        self.close(vars.len(), &mut uses, &anchors)?;
        if let Some((l, at)) = uses.of.iter().find_map(|(l, u)| u.consumed.map(|at| (*l, at))) {
            return self.refuse(E_OWN_LOOP, at, format!("a loop consumes `{}`, which is declared outside of it", self.name(l)));
        }
        Ok((self.then(before, uses)?, anchors))
    }

    // ----- types --------------------------------------------------------------------

    pub(crate) fn kind_of(&self, name: &str) -> Option<&'g Kind> {
        self.globals.get(name).map(|g| &g.kind)
    }

    /// Whether the variable `idx` stands for a value that is known.
    pub(crate) fn is_defined(&self, idx: u32) -> bool {
        self.scope.iter().rev().nth(idx as usize).is_some_and(|b| b.def.is_some())
    }

    /// Whether the variable `idx` was read from a field.
    pub(crate) fn is_field(&self, idx: u32) -> bool {
        self.scope.iter().rev().nth(idx as usize).is_some_and(|b| matches!(b.ty, Ty::Field { .. }))
    }

    /// For each variable of the scope who says what type it is, if it is one (hidden.rs).
    pub(crate) fn says(&mut self) -> Vec<Who> {
        let of = |m: &Machine, b: &Binder| match (b.ty, b.def) {
            (Ty::Field { .. }, _) => Who::Nobody,
            (_, Some(v)) if m.opaque_value(v) => Who::Nobody,
            _ => Who::Outside,
        };
        self.machine();
        let m = self.machine.as_ref();
        self.scope.iter().map(|b| m.map_or(Who::Nobody, |m| of(m, b))).collect()
    }

    /// The data type `ty` and its arguments.
    fn data(&mut self, ty: &TermRef) -> R<(Option<Rc<vow_core::DataDecl>>, Vec<TermRef>)> {
        let (mut head, mut args) = spine(ty);
        if !matches!(&*head, Term::Global { name, .. } if matches!(self.kind_of(name), Some(Kind::Data { .. }))) {
            let (ctx, m) = self.context()?;
            (head, args) = spine(&m.whnf(&ctx, ty)?);
        }
        Ok(match &*head {
            Term::Global { name, .. } => match self.kind_of(name) {
                Some(Kind::Data { decl, .. }) => (Some(decl.clone()), args),
                _ => (None, args),
            },
            _ => (None, args),
        })
    }

    pub(crate) fn machine(&mut self) -> &Machine<'g> {
        let (globals, span) = (self.globals, self.span);
        self.machine.get_or_insert_with(|| Machine::new(globals, FUEL, span))
    }

    /// The scope as the type checker has it, and what computes in it.
    pub(crate) fn context(&mut self) -> R<(Ctx, &Machine<'g>)> {
        let (globals, span) = (self.globals, self.span);
        let m = &*self.machine.get_or_insert_with(|| Machine::new(globals, FUEL, span));
        let mut ctx = Ctx::default();
        for b in &self.scope {
            let ty = match b.ty {
                Ty::Known(ty) => ty.clone(),
                Ty::Equation => sort_term(Sort::Type(0)),
                Ty::Field { of, ctor, index } => {
                    let of = m.whnf(&ctx, &m.shift(of, index)?)?;
                    let (head, args) = spine(&of);
                    let Term::Global { name, .. } = &*head else {
                        return Err(Diag::new(E_INTERNAL, b.span, "a match on what is no data type"));
                    };
                    let field = match globals.get(name).map(|g| &g.kind) {
                        Some(Kind::Data { decl, .. }) => {
                            decl.ctors.iter().find(|c| c.name == *ctor).and_then(|c| c.fields.get(index as usize)).cloned()
                        }
                        _ => None,
                    };
                    let Some(field) = field else {
                        return Err(Diag::new(E_INTERNAL, b.span, "a field that its data type does not have"));
                    };
                    let mut vals = args;
                    vals.extend((0..index).rev().map(var));
                    m.rebind(&field.ty, &vals, 0)?
                }
            };
            let def = b.def.filter(|v| !m.opaque_value(v)).cloned();
            ctx.e.push(Entry { name: b.name.clone(), ty, mult: b.mult, def });
        }
        Ok((ctx, m))
    }

    /// Whether values of the type `ty`, in the scope as it is, may be copied.
    fn copyable(&mut self, ty: &'a TermRef) -> R<bool> {
        let mut head = ty;
        while let Term::App { fun, .. } = &**head {
            head = fun;
        }
        // The usual types say it themselves.
        match &**head {
            Term::Global { name, .. } => match self.globals.get(name).map(|g| &g.kind) {
                Some(Kind::Data { decl, .. }) => return Ok(decl.sort != Sort::Own),
                Some(Kind::Opaque) if &**name == vow_core::builtins::I64 => return Ok(true),
                _ => {}
            },
            Term::Var { idx, span } if Rc::ptr_eq(head, ty) => {
                let b = self.var(*idx, *span)?;
                if let (Ty::Known(sort), None) = (b.ty, b.def) {
                    match &**sort {
                        Term::Own { .. } => return Ok(false),
                        Term::Type { .. } => return Ok(true),
                        _ => {}
                    }
                }
            }
            _ => {}
        }
        let (mut ctx, m) = self.context()?;
        may_copy(m, &mut ctx, ty)
    }

    /// Whether `head` is a declaration with `n` parameters.
    fn is_whole(&self, head: &TermRef, n: usize) -> bool {
        let Term::Global { name, .. } = &**head else { return false };
        let arity = match self.kind_of(name) {
            Some(Kind::Fn { arity, .. } | Kind::Proc { arity, .. } | Kind::BuiltinFn { arity }) => *arity,
            Some(Kind::Ctor { data, index }) => data.params.len() + data.ctors.get(*index).map_or(0, |c| c.fields.len()),
            Some(Kind::Prim(op)) => op.arity(),
            _ => return false,
        };
        arity == n
    }

    /// How a call of `head` with `args` passes them and what it gives, from the computed type of `head`.
    fn computed(&mut self, head: &TermRef, args: &[&TermRef]) -> R<Computed> {
        let (mut ctx, m) = self.context()?;
        let mut ty = type_of(m, &mut ctx, head)?;
        let mut mults = Vec::with_capacity(args.len());
        for a in args {
            let Term::Pi { mult, cod, .. } = &*m.whnf(&ctx, &ty)? else {
                return Err(Diag::new(E_INTERNAL, a.span(), "an argument for what is no function"));
            };
            mults.push(*mult);
            ty = m.subst1(cod, a)?;
        }
        let more = matches!(&*m.whnf(&ctx, &ty)?, Term::Pi { .. });
        let whole = self.is_whole(head, args.len());
        Ok(Computed { mults, more, function: more || self.is_function_type(&ty, whole)? })
    }

    /// Whether the parameter for argument `i` of a call has a type whose values may be copied.
    fn argument_copyable(&mut self, head: &TermRef, args: &[&TermRef], i: usize) -> R<bool> {
        let (mut ctx, m) = self.context()?;
        let mut ty = type_of(m, &mut ctx, head)?;
        for (k, a) in args.iter().enumerate() {
            let Term::Pi { dom, cod, .. } = &*m.whnf(&ctx, &ty)? else { break };
            if k == i {
                return may_copy(m, &mut ctx, dom);
            }
            ty = m.subst1(cod, a)?;
        }
        Err(Diag::new(E_INTERNAL, head.span(), "an argument without a parameter"))
    }
}

/// Whether values of the type `ty` may be copied: whether the type of its weak-head normal form is
/// another sort than `Own`.
pub(crate) fn may_copy(m: &Machine, ctx: &mut Ctx, ty: &TermRef) -> R<bool> {
    let ty = m.whnf(ctx, ty)?;
    // Functions and proofs.
    if matches!(&*ty, Term::Pi { .. } | Term::Eq { .. } | Term::Type { .. } | Term::Own { .. }) {
        return Ok(true);
    }
    let sort = type_of(m, ctx, &ty)?;
    match &*m.whnf(ctx, &sort)? {
        Term::Type { .. } => Ok(true),
        Term::Own { .. } => Ok(false),
        _ => Err(Diag::new(E_INTERNAL, ty.span(), "a type that is none")),
    }
}

/// The type of `t`, which the type checker has accepted where it stands: it is read off and nothing is
/// checked again, for what `auto` proved there does not follow from the types of the variables alone.
pub(crate) fn type_of(m: &Machine, ctx: &mut Ctx, t: &TermRef) -> R<TermRef> {
    let wrong = |span: Span| Err(Diag::new(E_INTERNAL, span, "a function or a type whose own type is not written down"));
    match &**t {
        Term::Global { name, span } => match m.g.get(name) {
            Some(g) => Ok(g.ty.clone()),
            None => wrong(*span),
        },
        Term::Var { idx, span } => match ctx.get(*idx).map(|e| e.ty.clone()) {
            Some(ty) => m.shift(&ty, idx.saturating_add(1)),
            None => wrong(*span),
        },
        Term::App { span, .. } => {
            let (head, args) = call_of(t);
            let mut ty = type_of(m, ctx, head)?;
            for a in args {
                let Term::Pi { cod, .. } = &*m.whnf(ctx, &ty)? else { return wrong(*span) };
                ty = m.subst1(cod, a)?;
            }
            Ok(ty)
        }
        Term::Let { mult, name, ty: Some(ty), val, body, .. } => {
            let def = Some(val).filter(|v| !m.opaque_value(v)).cloned();
            ctx.e.push(Entry { name: name.clone(), ty: ty.clone(), mult: *mult, def });
            let of_body = type_of(m, ctx, body);
            ctx.e.pop();
            m.subst1(&of_body?, val)
        }
        Term::Lam { mult, name, dom, body, span } => {
            ctx.e.push(Entry { name: name.clone(), ty: dom.clone(), mult: *mult, def: None });
            let of_body = type_of(m, ctx, body);
            ctx.e.pop();
            Ok(Rc::new(Term::Pi { mult: *mult, name: name.clone(), dom: dom.clone(), cod: of_body?, span: *span }))
        }
        Term::Match { scrut, motive: Some(motive), .. } => m.subst1(&motive.body, scrut),
        Term::EqElim { rhs, motive, proof, span, .. } => {
            let at = Rc::new(Term::App { fun: motive.clone(), arg: rhs.clone(), span: *span });
            Ok(Rc::new(Term::App { fun: at, arg: proof.clone(), span: *span }))
        }
        Term::Loop { ret, .. } => Ok(ret.clone()),
        // For the body of a lambda.
        Term::Int { span, .. } => Ok(Rc::new(Term::Global { name: vow_core::builtins::I64.into(), span: *span })),
        Term::Float { span, .. } => Ok(Rc::new(Term::Global { name: vow_core::builtins::F64.into(), span: *span })),
        Term::Str { span, .. } => Ok(Rc::new(Term::Global { name: vow_core::builtins::STR.into(), span: *span })),
        Term::Refl { ty, val, span } => Ok(Rc::new(Term::Eq { ty: ty.clone(), lhs: val.clone(), rhs: val.clone(), span: *span })),
        Term::Pi { .. } | Term::Eq { .. } | Term::Type { .. } | Term::Own { .. } => Ok(sort_term(Sort::Type(0))),
        _ => wrong(t.span()),
    }
}
