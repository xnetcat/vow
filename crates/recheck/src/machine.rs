//! Terms as de Bruijn trees: substitution, weak-head reduction, untyped conversion with
//! eta for functions, and full normalisation (for the arithmetic facts).
//!
//! Every recursive function here takes a depth token ([`Machine::enter`]) and every step
//! costs fuel, so no input can overflow the stack or run for ever: both limits end in a
//! diagnostic that means "not verified".

use std::cell::{Cell, RefCell};
use std::collections::HashMap;
use std::rc::Rc;

use vow_core::builtins::{BOOL, BOOL_FALSE, BOOL_TRUE, I64};
use vow_core::diag::WHEN_IT_IS_TOO_MUCH;
use vow_core::{Arm, Diag, Motive, Mult, Name, Rounds, Span, Term, TermRef};

use crate::codes::*;
use crate::env::*;
use crate::eval::{self, Paid};
use crate::member::short;

pub(crate) type R<T> = Result<T, Diag>;

/// Recursion depth (in nested calls of this module and the checker) before giving up.
pub(crate) const MAX_DEPTH: u32 = 200_000;

/// How many arms of a `match` are looked at for one step more.
const ARMS_PER_STEP: usize = 32;

type Unequal = HashMap<(*const Term, *const Term, usize), (TermRef, TermRef), Fast>;

/// How far a term is computed (`Machine::written`).
#[derive(Clone, Copy)]
pub(crate) enum Form {
    Full,
    Short,
    Open,
}

/// One local variable.
#[derive(Clone, Debug)]
pub(crate) struct Entry {
    pub name: Name,
    /// In scope of the entries before this one.
    pub ty: TermRef,
    pub mult: Mult,
    /// The value of a transparent `let`, in scope of the entries before this one.
    pub def: Option<TermRef>,
}

#[derive(Clone, Debug, Default)]
pub(crate) struct Ctx {
    pub e: Vec<Entry>,
}

impl Ctx {
    pub fn len(&self) -> usize {
        self.e.len()
    }
    /// The entry of de Bruijn index `idx`.
    pub fn get(&self, idx: u32) -> Option<&Entry> {
        let i = usize::try_from(idx).ok()?;
        let n = self.e.len();
        if i < n {
            self.e.get(n - 1 - i)
        } else {
            None
        }
    }
    pub fn push(&mut self, name: Name, ty: TermRef, mult: Mult) {
        self.e.push(Entry { name, ty, mult, def: None });
    }
    pub fn pop(&mut self, n: usize) {
        let k = self.e.len().saturating_sub(n);
        self.e.truncate(k);
    }
}

pub(crate) struct Guard(Rc<Cell<u32>>);

impl Drop for Guard {
    fn drop(&mut self) {
        self.0.set(self.0.get().saturating_sub(1));
    }
}

type Equals = HashMap<(*const Term, *const Term), (TermRef, TermRef), Fast>;

/// What the comparison of two terms comes to.
enum Same {
    Is(bool),
    /// They are equal if these two are, and unequal if these are.
    If(TermRef, TermRef),
}

/// What one substitution made of the parts of a term, by node and how many binders are around it.
type Made = RefCell<HashMap<(*const Term, u32), TermRef, Fast>>;

/// Whether `t` has no parts.
fn is_leaf(t: &Term) -> bool {
    matches!(
        t,
        Term::Var { .. }
            | Term::Global { .. }
            | Term::Type { .. }
            | Term::Int { .. }
            | Term::Hole { .. }
            | Term::LeftOut { .. }
            | Term::Own { .. }
            | Term::Str { .. }
            | Term::Auto { .. }
            | Term::Float { .. }
    )
}

/// `Machine::fv` of a leaf, or of applications of leaves that are nested at most `levels` deep. To look for these in a table takes longer.
fn few_variables(t: &Term, levels: u32) -> Option<u32> {
    match t {
        Term::Var { idx, .. } => Some(idx.saturating_add(1)),
        Term::App { fun, arg, .. } => {
            let levels = levels.checked_sub(1)?;
            Some(few_variables(arg, levels)?.max(few_variables(fun, levels)?))
        }
        t => is_leaf(t).then_some(0),
    }
}

/// Whether `t` is a `match` or one that is applied to arguments.
fn is_match(mut t: &TermRef) -> bool {
    while let Term::App { fun, .. } = &**t {
        t = fun;
    }
    matches!(**t, Term::Match { .. })
}

/// A substitution that has used more fuel keeps what it makes of those that stand in several places: a term can be small and have
/// more parts than there is memory when it is read as a tree.
const FEW_PARTS: u64 = 1_000;

/// The same for a comparison, which keeps pairs of terms.
const FEW_PAIRS: u64 = 64;

/// One substitution (`Machine::rebind`).
struct Subst<'a> {
    /// How many variables get a value.
    n: u32,
    vals: &'a [TermRef],
    lift: u32,
    /// The fuel that there was at its start.
    fuel: u64,
    made: Made,
}

pub(crate) struct Machine<'g> {
    pub g: &'g Globals,
    fuel: Cell<u64>,
    pub depth: Rc<Cell<u32>>,
    /// The deepest level so far.
    pub deepest: Cell<u32>,
    /// How many terms `eval::value` could not compute.
    pub stuck: Cell<u32>,
    pub span: Cell<Span>,
    pub paid: Paid,
    /// `fv(t)` by node: one more than the largest free index (0 when closed). The term is kept alive so that its address is not
    /// reused.
    fv_memo: RefCell<HashMap<*const Term, (TermRef, u32), Fast>>,
    /// `acts(t)` by node: whether it mentions a proc or a loop.
    acts_memo: RefCell<HashMap<*const Term, (TermRef, bool), Fast>>,
    /// The weak-head normal form of a term without free variables, by node. Such a term means the
    /// same in every context, and a substitution hands it on without a copy. So an argument that
    /// is used many times is reduced once.
    closed: RefCell<HashMap<*const Term, (TermRef, TermRef), Fast>>,
    /// Pairs of terms that `syn_eq` found the same, by node, and the terms. What it says holds in every context.
    equals: RefCell<Equals>,
    /// Pairs that `conv` found unequal in the comparison that runs now, with the number of variables in scope. The terms are kept, so
    /// that no other gets their address.
    unequal: RefCell<Unequal>,
    /// The fuel that there was when the comparison by `conv` that runs now began.
    conv_from: Cell<u64>,
    /// Whether `whnf_short` left a call as it is.
    left_one: Cell<bool>,
    /// Whether `nf_open` opened a call.
    opened_one: Cell<bool>,
    /// The same for `syn_eq`.
    syn_eq_from: Cell<u64>,
    /// Which parameters of a global are proofs: see `equal_but_proofs`.
    proofs: RefCell<HashMap<Name, Rc<[bool]>>>,
}

fn hole() -> TermRef {
    mk(Term::Hole { span: Span::NONE })
}

/// What the name after `with` stands for in the arm that a `match` on `val` takes.
fn is_itself(ty: Option<TermRef>, val: &TermRef) -> TermRef {
    mk(Term::Refl { ty: ty.unwrap_or_else(hole), val: val.clone(), span: Span::NONE })
}

impl<'g> Machine<'g> {
    pub fn new(g: &'g Globals, fuel: u64, span: Span) -> Self {
        Machine {
            g,
            fuel: Cell::new(fuel),
            depth: Rc::new(Cell::new(0)),
            deepest: Cell::new(0),
            stuck: Cell::new(0),
            span: Cell::new(span),
            paid: Paid::default(),
            fv_memo: RefCell::default(),
            acts_memo: RefCell::default(),
            closed: RefCell::default(),
            equals: RefCell::default(),
            unequal: RefCell::default(),
            conv_from: Cell::new(0),
            left_one: Cell::new(false),
            opened_one: Cell::new(false),
            syn_eq_from: Cell::new(0),
            proofs: RefCell::default(),
        }
    }

    /// The fuel that is left.
    pub fn fuel(&self) -> u64 {
        self.fuel.get()
    }

    /// Whether one may go `levels` deeper than here.
    pub fn reach(&self, levels: u32) -> R<()> {
        let d = self.depth.get().saturating_add(levels);
        if d > MAX_DEPTH {
            let message = format!("steps nested more than {MAX_DEPTH} deep; gave up, not verified");
            return Err(WHEN_IT_IS_TOO_MUCH.iter().fold(Diag::new(E_TOO_DEEP, self.span.get(), message), |d, hint| d.note(*hint)));
        }
        if d > self.deepest.get() {
            self.deepest.set(d);
        }
        Ok(())
    }

    pub fn enter(&self) -> R<Guard> {
        self.reach(1)?;
        self.depth.set(self.depth.get() + 1);
        Ok(Guard(self.depth.clone()))
    }

    /// The steps that are left.
    pub fn left(&self) -> u64 {
        self.fuel.get()
    }

    pub fn tick(&self, n: u64) -> R<()> {
        let f = self.fuel.get();
        if f < n {
            let diag = Diag::new(E_GAVE_UP, self.span.get(), "reduction budget exhausted; gave up, not verified");
            return Err(WHEN_IT_IS_TOO_MUCH.iter().fold(diag, |d, hint| d.note(*hint)));
        }
        self.fuel.set(f - n);
        Ok(())
    }

    /// The fuel that was used since `then` was left.
    fn used_since(&self, then: u64) -> u64 {
        then.wrapping_sub(self.fuel.get())
    }

    /// The arm for the constructor `name`, which is mostly at the place `at`, that of the constructor in its type. To look through many
    /// others costs fuel.
    pub fn arm<'a>(&self, arms: &'a [Arm], at: usize, name: &Name) -> R<Option<&'a Arm>> {
        if let Some(arm) = arms.get(at).filter(|a| a.ctor == *name) {
            return Ok(Some(arm));
        }
        let found = arms.iter().position(|a| a.ctor == *name);
        self.tick((found.unwrap_or(arms.len()) / ARMS_PER_STEP) as u64)?;
        Ok(found.map(|i| &arms[i]))
    }

    // ----- substitution -------------------------------------------------------------

    /// `t` is in scope `G, x1..xn` (`xn` innermost). Returns it in scope `D`, where each
    /// `xi` becomes `vals[i - 1]` (a term in `D`) and every variable of `G` is shifted up
    /// by `lift` (so `D` extends `G` by `lift` variables).
    pub fn rebind(&self, t: &TermRef, vals: &[TermRef], lift: u32) -> R<TermRef> {
        if vals.is_empty() && lift == 0 {
            return Ok(t.clone());
        }
        let n = u32::try_from(vals.len()).map_err(|_| self.internal("too many values"))?;
        self.rb(t, 0, &Subst { n, vals, lift, fuel: self.fuel.get(), made: Made::default() })
    }

    pub fn shift(&self, t: &TermRef, by: u32) -> R<TermRef> {
        self.rebind(t, &[], by)
    }

    /// `t` outside the innermost `n` binders of its scope; none if it mentions one of them.
    pub fn outside(&self, t: &TermRef, n: u32) -> R<Option<TermRef>> {
        if self.has_free_of(t, 0, n)? {
            return Ok(None);
        }
        // None of the values is used; a hole is not accepted anywhere.
        self.rebind(t, &vec![hole(); n as usize], 0).map(Some)
    }

    /// `body` binds one variable; replace it by `v`.
    pub fn subst1(&self, body: &TermRef, v: &TermRef) -> R<TermRef> {
        self.rebind(body, std::slice::from_ref(v), 0)
    }

    fn internal(&self, msg: &str) -> Diag {
        Diag::new(E_INTERNAL, self.span.get(), msg.to_string())
    }

    /// One more than the largest free variable index of `t`; 0 when `t` is closed.
    pub fn fv(&self, t: &TermRef) -> R<u32> {
        if let Some(v) = few_variables(t, 2) {
            return Ok(v);
        }
        let key = Rc::as_ptr(t);
        if let Some((_, v)) = self.fv_memo.borrow().get(&key) {
            return Ok(*v);
        }
        let _g = self.enter()?;
        self.tick(1)?;
        let mut v = 0u32;
        self.parts(t, &mut |x, k| {
            v = v.max(self.fv(x)?.saturating_sub(k));
            Ok(())
        })?;
        self.fv_memo.borrow_mut().insert(key, (t.clone(), v));
        Ok(v)
    }

    /// What [`Machine::opaque_value`] says. It looks once at a part that stands in many places.
    pub fn acts(&self, t: &TermRef) -> R<bool> {
        match &**t {
            Term::Global { name, .. } => return Ok(matches!(self.g.get(name).map(|g| &g.kind), Some(Kind::Proc { .. }))),
            Term::Loop { .. } => return Ok(true),
            t if is_leaf(t) => return Ok(false),
            _ => {}
        }
        let key = Rc::as_ptr(t);
        if let Some((_, acts)) = self.acts_memo.borrow().get(&key) {
            return Ok(*acts);
        }
        let _g = self.enter()?;
        self.tick(1)?;
        let mut acts = false;
        self.parts(t, &mut |x, _| {
            acts = acts || self.acts(x)?;
            Ok(())
        })?;
        self.acts_memo.borrow_mut().insert(key, (t.clone(), acts));
        Ok(acts)
    }

    /// Calls `sub` with each part of `t` and the number of variables that are bound around it there.
    fn parts(&self, t: &Term, sub: &mut dyn FnMut(&TermRef, u32) -> R<()>) -> R<()> {
        match t {
            Term::Pi { dom, cod, .. } => {
                sub(dom, 0)?;
                sub(cod, 1)?;
            }
            Term::Lam { dom, body, .. } => {
                sub(dom, 0)?;
                sub(body, 1)?;
            }
            Term::App { fun, arg, .. } => {
                sub(fun, 0)?;
                sub(arg, 0)?;
            }
            Term::Let { ty, val, body, .. } => {
                if let Some(ty) = ty {
                    sub(ty, 0)?;
                }
                sub(val, 0)?;
                sub(body, 1)?;
            }
            Term::Eq { ty, lhs, rhs, .. } => {
                for x in [ty, lhs, rhs] {
                    sub(x, 0)?;
                }
            }
            Term::Refl { ty, val, .. } => {
                sub(ty, 0)?;
                sub(val, 0)?;
            }
            Term::EqElim { ty, lhs, rhs, motive, proof, base, .. } => {
                for x in [ty, lhs, rhs, motive, proof, base] {
                    sub(x, 0)?;
                }
            }
            Term::Match { scrut, scrut_ty, eq_name, motive, arms, .. } => {
                sub(scrut, 0)?;
                if let Some(s) = scrut_ty {
                    sub(s, 0)?;
                }
                if let Some(m) = motive {
                    sub(&m.body, 1)?;
                }
                for a in arms {
                    sub(&a.body, arm_binders(a, eq_name.is_some()))?;
                }
            }
            Term::Loop { vars, ret, ends, body, .. } => {
                for (i, x) in vars.iter().enumerate() {
                    sub(&x.ty, u32::try_from(i).unwrap_or(u32::MAX))?;
                    sub(&x.init, 0)?;
                }
                sub(ret, 0)?;
                if let Some(m) = ends.measure() {
                    sub(m, u32::try_from(vars.len()).unwrap_or(u32::MAX))?;
                }
                sub(body, u32::try_from(vars.len()).unwrap_or(u32::MAX))?;
            }
            Term::Continue { args, .. } => {
                for a in args {
                    sub(a, 0)?;
                }
            }
            Term::Break { value, .. } => sub(value, 0)?,
            Term::Field { scrut, .. } => sub(scrut, 0)?,
            Term::ByType { args: [a, b], .. } => {
                sub(a, 0)?;
                sub(b, 0)?;
            }
            _ => {}
        }
        Ok(())
    }

    /// `t` below `c` binders of what `s` is for.
    fn rb(&self, t: &TermRef, c: u32, s: &Subst) -> R<TermRef> {
        let _g = self.enter()?;
        self.tick(1)?;
        if self.fv(t)? <= c {
            return Ok(t.clone());
        }
        let shared = self.used_since(s.fuel) > FEW_PARTS && Rc::strong_count(t) > 1 && matches!(**t, Term::App { .. });
        // The term is held by the one that the substitution is made in, so its address stays its own.
        let key = (Rc::as_ptr(t), c);
        if shared {
            if let Some(made) = s.made.borrow().get(&key) {
                return Ok(made.clone());
            }
        }
        let made = self.rb_parts(t, c, s)?;
        if shared {
            s.made.borrow_mut().insert(key, made.clone());
        }
        Ok(made)
    }

    #[inline(always)]
    fn rb_parts(&self, t: &TermRef, c: u32, s: &Subst) -> R<TermRef> {
        let Subst { n, vals, lift, .. } = *s;
        let f = |x: &TermRef, k: u32| self.rb(x, c.saturating_add(k), s);
        let out = match &**t {
            Term::Var { idx, span } => {
                let j = *idx;
                if j < c {
                    return Ok(t.clone());
                }
                let r = j - c;
                if r < n {
                    let v = vals.get((n - 1 - r) as usize).ok_or_else(|| self.internal("bad substitution"))?;
                    return self.rebind(v, &[], c);
                }
                let k = (j - n).checked_add(lift).ok_or_else(|| self.internal("index overflow"))?;
                if k == j {
                    return Ok(t.clone());
                }
                Term::Var { idx: k, span: *span }
            }
            Term::Global { .. }
            | Term::Type { .. }
            | Term::Int { .. }
            | Term::Hole { .. }
            | Term::LeftOut { .. }
            | Term::Own { .. }
            | Term::Str { .. }
            | Term::Auto { .. }
            | Term::Float { .. } => return Ok(t.clone()),
            Term::Pi { mult, name, dom, cod, span } => {
                Term::Pi { mult: *mult, name: name.clone(), dom: f(dom, 0)?, cod: f(cod, 1)?, span: *span }
            }
            Term::Lam { mult, name, dom, body, span } => {
                Term::Lam { mult: *mult, name: name.clone(), dom: f(dom, 0)?, body: f(body, 1)?, span: *span }
            }
            Term::App { fun, arg, span } => Term::App { fun: f(fun, 0)?, arg: f(arg, 0)?, span: *span },
            Term::Let { mult, name, ty, val, body, span, run } => Term::Let {
                mult: *mult,
                name: name.clone(),
                ty: ty.as_ref().map(|t| f(t, 0)).transpose()?,
                val: f(val, 0)?,
                body: f(body, 1)?,
                span: *span,
                run: *run,
            },
            Term::Eq { ty, lhs, rhs, span } => Term::Eq { ty: f(ty, 0)?, lhs: f(lhs, 0)?, rhs: f(rhs, 0)?, span: *span },
            Term::Refl { ty, val, span } => Term::Refl { ty: f(ty, 0)?, val: f(val, 0)?, span: *span },
            Term::EqElim { ty, lhs, rhs, motive, proof, base, span } => Term::EqElim {
                ty: f(ty, 0)?,
                lhs: f(lhs, 0)?,
                rhs: f(rhs, 0)?,
                motive: f(motive, 0)?,
                proof: f(proof, 0)?,
                base: f(base, 0)?,
                span: *span,
            },
            Term::Match { scrut, scrut_ty, eq_name, motive, arms, borrow, span } => {
                let mut out_arms = Vec::with_capacity(arms.len());
                for a in arms {
                    let k = arm_binders(a, eq_name.is_some());
                    out_arms.push(Arm { body: f(&a.body, k)?, ..a.clone() });
                }
                Term::Match {
                    scrut: f(scrut, 0)?,
                    scrut_ty: scrut_ty.as_ref().map(|t| f(t, 0)).transpose()?,
                    eq_name: eq_name.clone(),
                    motive: match motive {
                        Some(m) => Some(Motive { name: m.name.clone(), body: f(&m.body, 1)? }),
                        None => None,
                    },
                    arms: out_arms,
                    borrow: *borrow,
                    span: *span,
                }
            }
            Term::Loop { vars, ret, ends, body, span } => {
                let mut out = Vec::with_capacity(vars.len());
                for (i, v) in vars.iter().enumerate() {
                    let i = u32::try_from(i).unwrap_or(u32::MAX);
                    out.push(vow_core::LoopVar { ty: f(&v.ty, i)?, init: f(&v.init, 0)?, ..v.clone() });
                }
                let nv = u32::try_from(vars.len()).unwrap_or(u32::MAX);
                let ends = match ends {
                    Rounds::By(m) => Rounds::By(f(m, nv)?),
                    Rounds::Unsaid | Rounds::Apart | Rounds::Forever => ends.clone(),
                };
                Term::Loop { vars: out, ret: f(ret, 0)?, ends, body: f(body, nv)?, span: *span }
            }
            Term::Continue { args, span } => Term::Continue { args: args.iter().map(|a| f(a, 0)).collect::<R<_>>()?, span: *span },
            Term::Break { value, span } => Term::Break { value: f(value, 0)?, span: *span },
            Term::Field { scrut, field, span } => Term::Field { scrut: f(scrut, 0)?, field: field.clone(), span: *span },
            Term::ByType { form, args: [a, b], span } => Term::ByType { form: *form, args: [f(a, 0)?, f(b, 0)?], span: *span },
        };
        Ok(Rc::new(out))
    }

    /// Whether variable `k` (at the top of `t`) occurs free in `t`.
    pub fn has_free(&self, t: &TermRef, k: u32) -> R<bool> {
        self.has_free_of(t, k, 1)
    }

    /// Whether one of the `n` variables from `k` on (at the top of `t`) occurs free in `t`.
    pub(crate) fn has_free_of(&self, t: &TermRef, k: u32, n: u32) -> R<bool> {
        let _g = self.enter()?;
        self.tick(1)?;
        if self.fv(t)? <= k {
            return Ok(false);
        }
        let f = |x: &TermRef, b: u32| self.has_free_of(x, k.saturating_add(b), n);
        Ok(match &**t {
            Term::Var { idx, .. } => idx.checked_sub(k).is_some_and(|i| i < n),
            Term::Global { .. }
            | Term::Type { .. }
            | Term::Int { .. }
            | Term::Hole { .. }
            | Term::LeftOut { .. }
            | Term::Own { .. }
            | Term::Str { .. }
            | Term::Auto { .. }
            | Term::Float { .. } => false,
            Term::Pi { dom, cod, .. } => f(dom, 0)? || f(cod, 1)?,
            Term::Lam { dom, body, .. } => f(dom, 0)? || f(body, 1)?,
            Term::App { fun, arg, .. } => f(fun, 0)? || f(arg, 0)?,
            Term::Let { ty, val, body, .. } => {
                (match ty {
                    Some(t) => f(t, 0)?,
                    None => false,
                }) || f(val, 0)?
                    || f(body, 1)?
            }
            Term::Eq { ty, lhs, rhs, .. } => f(ty, 0)? || f(lhs, 0)? || f(rhs, 0)?,
            Term::Refl { ty, val, .. } => f(ty, 0)? || f(val, 0)?,
            Term::EqElim { ty, lhs, rhs, motive, proof, base, .. } => {
                f(ty, 0)? || f(lhs, 0)? || f(rhs, 0)? || f(motive, 0)? || f(proof, 0)? || f(base, 0)?
            }
            Term::Match { scrut, scrut_ty, eq_name, motive, arms, .. } => {
                if f(scrut, 0)? {
                    return Ok(true);
                }
                if let Some(s) = scrut_ty {
                    if f(s, 0)? {
                        return Ok(true);
                    }
                }
                if let Some(m) = motive {
                    if f(&m.body, 1)? {
                        return Ok(true);
                    }
                }
                for a in arms {
                    if f(&a.body, arm_binders(a, eq_name.is_some()))? {
                        return Ok(true);
                    }
                }
                false
            }
            Term::Loop { vars, ret, ends, body, .. } => {
                for (i, v) in vars.iter().enumerate() {
                    if f(&v.ty, u32::try_from(i).unwrap_or(u32::MAX))? || f(&v.init, 0)? {
                        return Ok(true);
                    }
                }
                let n = u32::try_from(vars.len()).unwrap_or(u32::MAX);
                if let Some(m) = ends.measure() {
                    if f(m, n)? {
                        return Ok(true);
                    }
                }
                f(ret, 0)? || f(body, u32::try_from(vars.len()).unwrap_or(u32::MAX))?
            }
            Term::Continue { args, .. } => {
                for a in args {
                    if f(a, 0)? {
                        return Ok(true);
                    }
                }
                false
            }
            Term::Break { value, .. } => f(value, 0)?,
            Term::Field { scrut, .. } => f(scrut, 0)?,
            Term::ByType { args: [a, b], .. } => f(a, 0)? || f(b, 0)?,
        })
    }

    /// Syntactic equality up to names, spans and the ownership marks that `conv` ignores as
    /// well (alpha-equivalence on de Bruijn terms).
    pub fn syn_eq(&self, a: &TermRef, b: &TermRef) -> R<bool> {
        self.syn_eq_from.set(self.fuel.get());
        self.equal(a, b, false)
    }

    /// The same, but the arguments for parameters of type `Eq(Bool, x, y)` may differ in a
    /// call of a global. Two proofs that two truth values are equal are the same value, so two
    /// calls that differ in these only have the same value too.
    pub fn equal_but_proofs(&self, a: &TermRef, b: &TermRef) -> R<bool> {
        self.equal(a, b, true)
    }

    /// For each parameter of the global `name`, whether its type is `Eq(Bool, x, y)`.
    pub fn proof_params(&self, name: &Name) -> R<Rc<[bool]>> {
        if let Some(known) = self.proofs.borrow().get(name) {
            return Ok(known.clone());
        }
        let mut found = Vec::new();
        let mut ty = self.g.get(name).map(|g| g.ty.clone());
        while let Some(t) = ty {
            let t = self.whnf(&Ctx::default(), &t)?;
            ty = None;
            if let Term::Pi { dom, cod, .. } = &*t {
                let dom = self.whnf(&Ctx::default(), dom)?;
                found.push(match &*dom {
                    Term::Eq { ty, .. } => matches!(&*self.whnf(&Ctx::default(), ty)?, Term::Global { name, .. } if &**name == BOOL),
                    _ => false,
                });
                ty = Some(cod.clone());
            }
        }
        let found: Rc<[bool]> = found.into();
        self.proofs.borrow_mut().insert(name.clone(), found.clone());
        Ok(found)
    }

    fn equal(&self, a: &TermRef, b: &TermRef, but_proofs: bool) -> R<bool> {
        if Rc::ptr_eq(a, b) {
            return Ok(true);
        }
        // Only what stands in several places on both sides can come again. The first parts are compared as they stand.
        let again = self.used_since(self.syn_eq_from.get()) > FEW_PAIRS
            && !but_proofs
            && matches!(**a, Term::App { .. })
            && Rc::strong_count(a) > 1
            && Rc::strong_count(b) > 1;
        let key = (Rc::as_ptr(a), Rc::as_ptr(b));
        if again && self.equals.borrow().contains_key(&key) {
            return Ok(true);
        }
        let equal = self.equal_parts(a, b, but_proofs)?;
        if again && equal {
            self.equals.borrow_mut().insert(key, (a.clone(), b.clone()));
        }
        Ok(equal)
    }

    #[inline(always)]
    fn equal_parts(&self, a: &TermRef, b: &TermRef, but_proofs: bool) -> R<bool> {
        let _g = self.enter()?;
        self.tick(1)?;
        let e = |x: &TermRef, y: &TermRef| self.equal(x, y, but_proofs);
        let oe = |x: &Option<TermRef>, y: &Option<TermRef>| match (x, y) {
            (Some(x), Some(y)) => self.equal(x, y, but_proofs),
            (None, None) => Ok(true),
            _ => Ok(false),
        };
        if let (true, Term::App { .. }, Term::App { .. }) = (but_proofs, &**a, &**b) {
            let ((f, xs), (g, ys)) = (spine(a), spine(b));
            if let (Term::Global { name: f, .. }, Term::Global { name: g, .. }) = (&*f, &*g) {
                if f != g || xs.len() != ys.len() {
                    return Ok(false);
                }
                let proofs = self.proof_params(f)?;
                for (i, (x, y)) in xs.iter().zip(&ys).enumerate() {
                    if proofs.get(i) != Some(&true) && !e(x, y)? {
                        return Ok(false);
                    }
                }
                return Ok(true);
            }
        }
        Ok(match (&**a, &**b) {
            (Term::Var { idx: i, .. }, Term::Var { idx: j, .. }) => i == j,
            (Term::Global { name: x, .. }, Term::Global { name: y, .. }) => x == y,
            (Term::Type { level: x, .. }, Term::Type { level: y, .. }) => x == y,
            (Term::Int { value: x, .. }, Term::Int { value: y, .. }) => x == y,
            (Term::Str { bytes: x, .. }, Term::Str { bytes: y, .. }) => x == y,
            (Term::Float { bits: x, .. }, Term::Float { bits: y, .. }) => same_float(*x, *y),
            (Term::Own { .. }, Term::Own { .. }) | (Term::Auto { .. }, Term::Auto { .. }) => true,
            (Term::Hole { .. }, Term::Hole { .. }) => false,
            (Term::Pi { mult: m1, dom: d1, cod: c1, .. }, Term::Pi { mult: m2, dom: d2, cod: c2, .. }) => {
                same_kind(*m1, *m2) && e(d1, d2)? && e(c1, c2)?
            }
            (Term::Lam { mult: m1, dom: d1, body: b1, .. }, Term::Lam { mult: m2, dom: d2, body: b2, .. }) => {
                same_kind(*m1, *m2) && e(d1, d2)? && e(b1, b2)?
            }
            (Term::App { fun: f1, arg: a1, .. }, Term::App { fun: f2, arg: a2, .. }) => e(f1, f2)? && e(a1, a2)?,
            (Term::Let { mult: m1, ty: t1, val: v1, body: b1, .. }, Term::Let { mult: m2, ty: t2, val: v2, body: b2, .. }) => {
                same_kind(*m1, *m2) && oe(t1, t2)? && e(v1, v2)? && e(b1, b2)?
            }
            (Term::Eq { ty: t1, lhs: l1, rhs: r1, .. }, Term::Eq { ty: t2, lhs: l2, rhs: r2, .. }) => {
                e(t1, t2)? && e(l1, l2)? && e(r1, r2)?
            }
            (Term::Refl { ty: t1, val: v1, .. }, Term::Refl { ty: t2, val: v2, .. }) => e(t1, t2)? && e(v1, v2)?,
            (
                Term::EqElim { ty: a1, lhs: b1, rhs: c1, motive: d1, proof: e1, base: f1, .. },
                Term::EqElim { ty: a2, lhs: b2, rhs: c2, motive: d2, proof: e2, base: f2, .. },
            ) => e(a1, a2)? && e(b1, b2)? && e(c1, c2)? && e(d1, d2)? && e(e1, e2)? && e(f1, f2)?,
            (
                Term::Match { scrut: s1, scrut_ty: st1, eq_name: q1, motive: m1, arms: a1, .. },
                Term::Match { scrut: s2, scrut_ty: st2, eq_name: q2, motive: m2, arms: a2, .. },
            ) => {
                if q1.is_some() != q2.is_some() || a1.len() != a2.len() || !e(s1, s2)? || !oe(st1, st2)? {
                    return Ok(false);
                }
                match (m1, m2) {
                    (Some(x), Some(y)) => {
                        if !e(&x.body, &y.body)? {
                            return Ok(false);
                        }
                    }
                    (None, None) => {}
                    _ => return Ok(false),
                }
                for (x, y) in a1.iter().zip(a2) {
                    if x.ctor != y.ctor || x.binders.len() != y.binders.len() || !e(&x.body, &y.body)? {
                        return Ok(false);
                    }
                }
                true
            }
            (Term::Loop { vars: v1, ret: r1, ends: n1, body: b1, .. }, Term::Loop { vars: v2, ret: r2, ends: n2, body: b2, .. }) => {
                let same = match (n1, n2) {
                    (Rounds::By(x), Rounds::By(y)) => e(x, y)?,
                    (Rounds::Unsaid, Rounds::Unsaid) | (Rounds::Apart, Rounds::Apart) | (Rounds::Forever, Rounds::Forever) => true,
                    _ => false,
                };
                if !same {
                    return Ok(false);
                }
                if v1.len() != v2.len() || !e(r1, r2)? || !e(b1, b2)? {
                    return Ok(false);
                }
                for (x, y) in v1.iter().zip(v2) {
                    if x.mult != y.mult || !e(&x.ty, &y.ty)? || !e(&x.init, &y.init)? {
                        return Ok(false);
                    }
                }
                true
            }
            (Term::Continue { args: x, .. }, Term::Continue { args: y, .. }) => {
                if x.len() != y.len() {
                    return Ok(false);
                }
                for (p, q) in x.iter().zip(y) {
                    if !e(p, q)? {
                        return Ok(false);
                    }
                }
                true
            }
            (Term::Break { value: x, .. }, Term::Break { value: y, .. }) => e(x, y)?,
            (Term::Field { scrut: x, field: f, .. }, Term::Field { scrut: y, field: g, .. }) => f == g && e(x, y)?,
            _ => false,
        })
    }

    // ----- reduction ----------------------------------------------------------------

    /// Whether the value of a `let` makes it opaque: it calls a proc or runs a loop.
    pub fn opaque_value(&self, val: &Term) -> bool {
        any_node(val, &mut |n| match n {
            Term::Global { name, .. } => matches!(self.g.get(name).map(|g| &g.kind), Some(Kind::Proc { .. })),
            Term::Loop { .. } => true,
            _ => false,
        })
    }

    /// A fully applied constructor: its data declaration, its index and the arguments.
    pub fn ctor_app(&self, t: &TermRef) -> Option<(Rc<vow_core::DataDecl>, usize, Vec<TermRef>)> {
        let (h, args) = spine(t);
        let Term::Global { name, .. } = &*h else { return None };
        match &self.g.get(name)?.kind {
            Kind::Ctor { data, index } => {
                let c = data.ctors.get(*index)?;
                if args.len() == data.params.len() + c.fields.len() {
                    Some((data.clone(), *index, args))
                } else {
                    None
                }
            }
            _ => None,
        }
    }

    /// `rebind(body, vals, 0)`, but a `match` on one of the values that is written as a constructor becomes its arm, with the
    /// fields as further values. The other arms are not used, and for a type with many constructors they are most of the work.
    fn opened(&self, body: &TermRef, mut vals: Vec<TermRef>) -> R<TermRef> {
        let mut body = body;
        while let Term::Match { scrut, scrut_ty, eq_name, arms, .. } = &**body {
            let Term::Var { idx, .. } = &**scrut else { break };
            let Some(value) = vals.len().checked_sub(*idx as usize + 1).and_then(|i| vals.get(i)).cloned() else { break };
            let Some((data, ci, args)) = self.ctor_app(&value) else { break };
            let Some(c) = data.ctors.get(ci) else { break };
            let Some(arm) = arms.iter().find(|a| a.ctor == c.name && a.binders.len() == c.fields.len()) else { break };
            self.tick(1)?;
            let ty = scrut_ty.as_ref().filter(|_| eq_name.is_some()).map(|t| self.rebind(t, &vals, 0)).transpose()?;
            vals.extend_from_slice(&args[data.params.len()..]);
            if eq_name.is_some() {
                vals.push(is_itself(ty, &value));
            }
            body = &arm.body;
        }
        self.rebind(body, &vals, 0)
    }

    fn int_of(&self, ctx: &Ctx, t: &TermRef) -> R<Option<i64>> {
        Ok(match &*self.whnf(ctx, t)? {
            Term::Int { value, .. } => Some(*value),
            _ => None,
        })
    }

    /// One unfolding step of the global `name` applied to `args`, if the rules allow it
    /// (LANGUAGE.md 5.2 and 6.5).
    fn unfold(&self, ctx: &Ctx, name: &str, args: &[TermRef]) -> R<Option<TermRef>> {
        let Some(g) = self.g.get(name) else { return Ok(None) };
        match &g.kind {
            Kind::Fn { arity, body: Some(body), rec_arg, .. } if args.len() >= *arity => {
                if let Some(p) = rec_arg {
                    let Some(a) = args.get(*p) else { return Ok(None) };
                    let a = self.whnf(ctx, a)?;
                    if self.ctor_app(&a).is_none() {
                        return Ok(None);
                    }
                }
                let b = self.opened(body, args[..*arity].to_vec())?;
                Ok(Some(apps(b, &args[*arity..])))
            }
            Kind::Length => {
                let [s] = args else { return Ok(None) };
                let n = match &*self.whnf(ctx, s)? {
                    Term::Str { bytes, .. } => i64::try_from(bytes.len()).ok(),
                    _ => None,
                };
                Ok(n.map(|value| mk(Term::Int { value, span: Span::NONE })))
            }
            Kind::ByteAt => {
                // The two proofs are not looked at: whether the byte is there is seen here.
                let [s, i, _, _] = args else { return Ok(None) };
                let Some(i) = self.int_of(ctx, i)? else { return Ok(None) };
                let byte = match &*self.whnf(ctx, s)? {
                    Term::Str { bytes, .. } if 0 <= i => bytes.get(usize::try_from(i).unwrap_or(usize::MAX)).copied(),
                    _ => None,
                };
                Ok(byte.map(|b| mk(Term::Int { value: i64::from(b), span: Span::NONE })))
            }
            Kind::Prim(op @ Prim::TrailingZeros) if args.len() >= op.arity() => {
                let Some(a) = self.int_of(ctx, &args[0])? else { return Ok(None) };
                // A number without bits has 64 zeros.
                let zeros = (0..64).find(|k| a >> k & 1 == 1).unwrap_or(64);
                Ok(Some(apps(mk(Term::Int { value: zeros, span: Span::NONE }), &args[op.arity()..])))
            }
            Kind::Prim(op @ Prim::Same { of, .. }) if args.len() >= op.arity() => {
                Ok(Some(apps(apps(global(of), &args[..2]), &args[op.arity()..])))
            }
            Kind::Prim(op) if args.len() >= op.arity() => {
                let (Some(a), Some(b)) = (self.int_of(ctx, &args[0])?, self.int_of(ctx, &args[1])?) else {
                    return Ok(None);
                };
                let int = |v: i64| Some(mk(Term::Int { value: v, span: Span::NONE }));
                let boolean = |c: bool| Some(global(if c { BOOL_TRUE } else { BOOL_FALSE }));
                let r = match op {
                    Prim::Add => int(a.wrapping_add(b)),
                    Prim::Sub => int(a.wrapping_sub(b)),
                    Prim::Mul => int(a.wrapping_mul(b)),
                    Prim::Div if b != 0 => int(a.wrapping_div(b)),
                    Prim::Rem if b != 0 => int(a.wrapping_rem(b)),
                    Prim::Div | Prim::Rem => None,
                    Prim::And => int(a & b),
                    Prim::Or => int(a | b),
                    Prim::Xor => int(a ^ b),
                    // The low six bits of the count say how far to shift.
                    Prim::ShiftLeft => int(a << (b & 63)),
                    Prim::ShiftRight => int(((a as u64) >> (b & 63)) as i64),
                    Prim::ShiftRightSigned => int(a >> (b & 63)),
                    Prim::Eq => boolean(a == b),
                    Prim::Lt => boolean(a < b),
                    Prim::Le => boolean(a <= b),
                    Prim::SumFits => boolean(in_range(i128::from(a) + i128::from(b))),
                    Prim::DifferenceFits => boolean(in_range(i128::from(a) - i128::from(b))),
                    Prim::ProductFits => boolean(in_range(i128::from(a) * i128::from(b))),
                    Prim::TrailingZeros | Prim::Same { .. } => None,
                };
                Ok(r.map(|r| apps(r, &args[op.arity()..])))
            }
            _ => Ok(None),
        }
    }

    /// One step of `t`, a transparent `let`, a `match` on a constructor or an `Eq.elim` of
    /// `refl`. `None` for anything else.
    fn step(&self, ctx: &Ctx, t: &TermRef) -> R<Option<TermRef>> {
        Ok(match &**t {
            Term::Let { val, body, .. } if !self.acts(val)? => Some(self.subst1(body, val)?),
            Term::Match { scrut, scrut_ty, eq_name, arms, .. } => {
                let s = self.whnf(ctx, scrut)?;
                let Some((data, ci, args)) = self.ctor_app(&s) else { return Ok(None) };
                let Some(c) = data.ctors.get(ci) else { return Ok(None) };
                let Some(arm) = self.arm(arms, ci, &c.name)? else { return Ok(None) };
                if arm.binders.len() != c.fields.len() {
                    return Ok(None);
                }
                let mut vals: Vec<TermRef> = args[data.params.len()..].to_vec();
                if eq_name.is_some() {
                    vals.push(is_itself(scrut_ty.clone(), scrut));
                }
                Some(self.opened(&arm.body, vals)?)
            }
            Term::EqElim { proof, base, .. } => matches!(&*self.whnf(ctx, proof)?, Term::Refl { .. }).then(|| base.clone()),
            _ => None,
        })
    }

    /// Weak-head normal form.
    pub fn whnf(&self, ctx: &Ctx, t: &TermRef) -> R<TermRef> {
        if let Some(v) = eval::value(self, ctx, t)? {
            return Ok(v);
        }
        let mut steps = Vec::new();
        let r = self.reduce(ctx, t, &mut steps)?;
        let mut closed = self.closed.borrow_mut();
        for t in steps {
            closed.insert(Rc::as_ptr(&t), (t, r.clone()));
        }
        Ok(r)
    }

    /// The same. `steps` gets the terms without free variables that were on the way.
    fn reduce(&self, ctx: &Ctx, t: &TermRef, steps: &mut Vec<TermRef>) -> R<TermRef> {
        let _g = self.enter()?;
        let mut t = t.clone();
        loop {
            self.tick(1)?;
            if matches!(&*t, Term::App { .. } | Term::Let { .. } | Term::Match { .. }) && self.fv(&t)? == 0 {
                if let Some((_, r)) = self.closed.borrow().get(&Rc::as_ptr(&t)) {
                    return Ok(r.clone());
                }
                steps.push(t.clone());
            }
            let next = match &*t {
                Term::Var { idx, .. } => match ctx.get(*idx).and_then(|e| e.def.clone()) {
                    Some(d) => self.shift(&d, idx.saturating_add(1))?,
                    None => return Ok(t),
                },
                Term::App { .. } | Term::Global { .. } => {
                    let (head, args) = spine(&t);
                    // A global head is already in weak-head form; only unfolding applies.
                    let h = if matches!(&*head, Term::Global { .. }) { head.clone() } else { self.whnf(ctx, &head)? };
                    match &*h {
                        Term::Lam { body, .. } if !args.is_empty() => {
                            let b = self.subst1(body, &args[0])?;
                            apps(b, &args[1..])
                        }
                        Term::Global { name, .. } => match self.unfold(ctx, name, &args)? {
                            Some(r) => r,
                            None if Rc::ptr_eq(&h, &head) => return Ok(t),
                            None => return Ok(apps(h, &args)),
                        },
                        Term::App { .. } => apps(h, &args),
                        _ if Rc::ptr_eq(&h, &head) => return Ok(t),
                        _ => return Ok(apps(h, &args)),
                    }
                }
                Term::Let { .. } | Term::Match { .. } | Term::EqElim { .. } => match self.step(ctx, &t)? {
                    Some(next) => next,
                    None => return Ok(t),
                },
                _ => return Ok(t),
            };
            t = next;
        }
    }

    /// Whether the body of the function `name` starts with a `match` on a parameter whose argument here is a constructor.
    fn takes_an_arm(&self, ctx: &Ctx, name: &Name, args: &[TermRef]) -> R<bool> {
        let Some(Kind::Fn { body: Some(body), arity, .. }) = self.g.get(name).map(|g| &g.kind) else { return Ok(false) };
        let (mut body, mut bound) = (body, 0);
        while let Term::Let { body: rest, .. } = &**body {
            (body, bound) = (rest, bound + 1);
        }
        let Term::Match { scrut, .. } = &**body else { return Ok(false) };
        let Term::Var { idx, .. } = &**scrut else { return Ok(false) };
        let Some(a) = (arity + bound).checked_sub(*idx as usize + 1).and_then(|i| args.get(..*arity)?.get(i)) else { return Ok(false) };
        Ok(self.ctor_app(&self.whnf(ctx, a)?).is_some())
    }

    /// The same as `whnf_short`, but a call that took an arm of one `match` before it came to a stop at another is what it came to:
    /// `eq(P.p(a, b), P.p(c, d))` is `eq(a, c) && eq(b, d)`. The second value says whether an arm was taken.
    fn whnf_open(&self, ctx: &Ctx, t: &TermRef) -> R<(TermRef, bool)> {
        let _g = self.enter()?;
        let (mut t, mut took) = (self.whnf_short(ctx, t)?, false);
        loop {
            self.tick(1)?;
            let (head, args) = spine(&t);
            t = match &*head {
                Term::Global { name, .. } => {
                    let Some(value) = self.unfold(ctx, name, &args)? else { return Ok((t, took)) };
                    let arm = self.takes_an_arm(ctx, name, &args)?;
                    let (value, more) = self.whnf_open(ctx, &value)?;
                    if is_match(&value) && !arm && !more {
                        return Ok((t, took));
                    }
                    return Ok((value, true));
                }
                Term::Match { .. } => match self.step(ctx, &head)? {
                    Some(next) => {
                        took = true;
                        apps(next, &args)
                    }
                    None => return Ok((t, took)),
                },
                _ => return Ok((t, took)),
            };
        }
    }

    /// Weak-head normal form, except that a call of a `fn` that comes to a stop at a `match`,
    /// because nothing decides it, is left as the call; and so is a variable that is defined as
    /// a stuck `match`, but for a number. When functions call one another, it is the last call.
    fn whnf_short(&self, ctx: &Ctx, t: &TermRef) -> R<TermRef> {
        let _g = self.enter()?;
        let mut t = t.clone();
        loop {
            self.tick(1)?;
            let (head, args) = spine(&t);
            t = match &*head {
                Term::Var { idx, .. } => {
                    let Some((def, ty)) = ctx.get(*idx).and_then(|e| Some((e.def.clone()?, e.ty.clone()))) else {
                        return Ok(t);
                    };
                    let up = idx.saturating_add(1);
                    let value = self.whnf_short(ctx, &self.shift(&def, up)?)?;
                    if is_match(&value) {
                        let ty = self.whnf(ctx, &self.shift(&ty, up)?)?;
                        if !matches!(&*ty, Term::Global { name, .. } if &**name == I64) {
                            return Ok(t);
                        }
                    }
                    if args.is_empty() {
                        return Ok(value);
                    }
                    apps(value, &args)
                }
                Term::Global { name, .. } => {
                    let Some(value) = self.unfold(ctx, name, &args)? else { return Ok(t) };
                    let value = self.whnf_short(ctx, &value)?;
                    if !is_match(&value) {
                        return Ok(value);
                    }
                    self.left_one.set(true);
                    return Ok(t);
                }
                Term::Lam { body, .. } if !args.is_empty() => apps(self.subst1(body, &args[0])?, &args[1..]),
                _ => match self.step(ctx, &head)? {
                    Some(next) => apps(next, &args),
                    None => return Ok(t),
                },
            };
        }
    }

    /// Whether `t` (in weak-head normal form) is a non-recursive `fn` applied to fewer
    /// arguments than its arity: it unfolds once saturated, so conversion eta-expands it.
    fn partial_fn(&self, t: &TermRef) -> bool {
        let (h, args) = spine(t);
        let Term::Global { name, .. } = &*h else { return false };
        matches!(self.g.get(name).map(|g| &g.kind),
            Some(Kind::Fn { arity, body: Some(_), rec_arg: None, .. }) if args.len() < *arity)
    }

    pub(crate) fn under<T>(&self, ctx: &mut Ctx, k: usize, f: impl FnOnce(&mut Ctx) -> R<T>) -> R<T> {
        for _ in 0..k {
            ctx.push("_".into(), hole(), Mult::Ghost);
        }
        let r = f(ctx);
        ctx.pop(k);
        r
    }

    /// Definitional equality (LANGUAGE.md 5.4): untyped, by weak-head reduction of both
    /// sides, with eta for functions and any two `auto` proofs equal (8.1).
    pub fn conv(&self, ctx: &mut Ctx, a: &TermRef, b: &TermRef) -> R<bool> {
        self.conv_from.set(self.fuel.get());
        let r = self.conv_in(ctx, a, b);
        self.unequal.borrow_mut().clear();
        r
    }

    /// The same within one comparison. A pair that is not equal is kept until it is over: where two calls have unequal arguments, their
    /// bodies are compared after them, and those have the arguments in them again. The variables that `under` adds have no
    /// definition, so in one comparison the number of variables in scope says which scope it is.
    ///
    /// Two calls whose other arguments are equal are equal if their last ones are. Those are compared here and not one level deeper, so a
    /// number like `succ(succ(..))` or a list takes no stack for its length.
    fn conv_in(&self, ctx: &mut Ctx, a: &TermRef, b: &TermRef) -> R<bool> {
        let _g = self.enter()?;
        let (mut a, mut b) = (a.clone(), b.clone());
        // The pairs whose answer is that for the one that is compared now.
        let mut before = Vec::new();
        let equal = loop {
            if self.syn_eq(&a, &b)? {
                break true;
            }
            if self.used_since(self.conv_from.get()) > FEW_PAIRS && matches!(&*a, Term::App { .. }) {
                let key = (Rc::as_ptr(&a), Rc::as_ptr(&b), ctx.len());
                if self.unequal.borrow().contains_key(&key) {
                    break false;
                }
                before.push((key, (a.clone(), b.clone())));
            }
            match self.conv_parts(ctx, &a, &b)? {
                Same::Is(answer) => break answer,
                Same::If(x, y) => (a, b) = (x, y),
            }
        };
        if !equal {
            self.unequal.borrow_mut().extend(before);
        }
        Ok(equal)
    }

    /// Compares two terms that are not the same as they stand. It is one function with `conv_in`: terms that are deep in another argument than
    /// the last one take the stack of both for each level, and a page has little of it.
    #[inline(always)]
    fn conv_parts(&self, ctx: &mut Ctx, a: &TermRef, b: &TermRef) -> R<Same> {
        if self.same_call(ctx, a, b, true)? {
            return Ok(Same::Is(true));
        }
        let (was_a, was_b) = (a, b);
        let a = self.whnf(ctx, a)?;
        let b = self.whnf(ctx, b)?;
        if self.syn_eq(&a, &b)? {
            return Ok(Same::Is(true));
        }
        if is_match(&a) && is_match(&b) && self.same_call(ctx, was_a, was_b, false)? {
            return Ok(Same::Is(true));
        }
        let v0 = var(0);
        match (&*a, &*b) {
            (Term::Lam { body: b1, .. }, Term::Lam { body: b2, .. }) => {
                return self.conv_below(ctx, b1, b2).map(Same::Is);
            }
            (Term::Lam { body, .. }, _) => {
                let other = app(self.shift(&b, 1)?, v0);
                return self.conv_below(ctx, body, &other).map(Same::Is);
            }
            (_, Term::Lam { body, .. }) => {
                let other = app(self.shift(&a, 1)?, v0);
                return self.conv_below(ctx, &other, body).map(Same::Is);
            }
            _ => {}
        }
        if self.partial_fn(&a) || self.partial_fn(&b) {
            let x = app(self.shift(&a, 1)?, v0.clone());
            let y = app(self.shift(&b, 1)?, v0);
            return self.conv_below(ctx, &x, &y).map(Same::Is);
        }
        Ok(Same::Is(match (&*a, &*b) {
            (Term::Type { level: i, .. }, Term::Type { level: j, .. }) => i == j,
            (Term::Own { .. }, Term::Own { .. }) | (Term::Auto { .. }, Term::Auto { .. }) => true,
            (Term::Int { value: i, .. }, Term::Int { value: j, .. }) => i == j,
            (Term::Str { bytes: x, .. }, Term::Str { bytes: y, .. }) => x == y,
            (Term::Float { bits: x, .. }, Term::Float { bits: y, .. }) => same_float(*x, *y),
            (Term::Pi { mult: m1, dom: d1, cod: c1, .. }, Term::Pi { mult: m2, dom: d2, cod: c2, .. }) => {
                same_kind(*m1, *m2) && self.conv_in(ctx, d1, d2)? && self.conv_below(ctx, c1, c2)?
            }
            (Term::Eq { ty: t1, lhs: l1, rhs: r1, .. }, Term::Eq { ty: t2, lhs: l2, rhs: r2, .. }) => {
                self.conv_in(ctx, t1, t2)? && self.conv_in(ctx, l1, l2)? && self.conv_in(ctx, r1, r2)?
            }
            (Term::Refl { ty: t1, val: v1, .. }, Term::Refl { ty: t2, val: v2, .. }) => {
                self.conv_in(ctx, t1, t2)? && self.conv_in(ctx, v1, v2)?
            }
            (Term::Let { val: v1, body: b1, .. }, Term::Let { val: v2, body: b2, .. }) => {
                self.conv_in(ctx, v1, v2)? && self.conv_below(ctx, b1, b2)?
            }
            (
                Term::App { .. } | Term::Var { .. } | Term::Global { .. } | Term::Match { .. } | Term::EqElim { .. } | Term::Field { .. },
                _,
            ) => {
                let (h1, mut s1) = spine(&a);
                let (h2, mut s2) = spine(&b);
                if s1.len() != s2.len() || !self.conv_head(ctx, &h1, &h2)? {
                    return Ok(Same::Is(false));
                }
                let last = s1.pop().zip(s2.pop());
                for (x, y) in s1.iter().zip(&s2) {
                    if !self.conv_in(ctx, x, y)? {
                        return Ok(Same::Is(false));
                    }
                }
                match last {
                    Some((x, y)) => return Ok(Same::If(x, y)),
                    None => true,
                }
            }
            _ => false,
        }))
    }

    /// Whether `a` and `b` are equal below one more binder.
    #[inline(never)]
    fn conv_below(&self, ctx: &mut Ctx, a: &TermRef, b: &TermRef) -> R<bool> {
        self.under(ctx, 1, |c| self.conv_in(c, a, b))
    }

    /// What `t` calls and with which arguments, also where it is a lambda around the call that gets them.
    fn called(&self, t: &TermRef) -> R<(TermRef, Vec<TermRef>)> {
        let (mut head, mut args) = spine(t);
        while let (Term::Lam { .. }, false) = (&*head, args.is_empty()) {
            let (mut body, mut n) = (head.clone(), 0);
            while let (Term::Lam { body: inner, .. }, true) = (&*body.clone(), n < args.len()) {
                (body, n) = (inner.clone(), n + 1);
            }
            let rest = args.split_off(n);
            (head, args) = spine(&apps(self.rebind(&body, &args, 0)?, &rest));
        }
        Ok((head, args))
    }

    /// Whether `a` and `b` call the same function, or the same `member` of an instance, with equal arguments. Then they are equal. The body of one for
    /// a nested type has that of the next one in it, so it is only looked at when this is not enough.
    #[inline(never)]
    fn same_call(&self, ctx: &mut Ctx, a: &TermRef, b: &TermRef, member: bool) -> R<bool> {
        let ((f, x), (g, y)) = (self.called(a)?, self.called(b)?);
        let (Term::Global { name: f, .. }, Term::Global { name: g, .. }) = (&*f, &*g) else { return Ok(false) };
        let is = |n: &Name| matches!(self.g.get(n).map(|g| &g.kind), Some(Kind::Fn { member: m, .. }) if m.is_some() == member);
        if f != g || x.len() != y.len() || !is(f) {
            return Ok(false);
        }
        for (x, y) in x.iter().zip(&y) {
            if !self.conv_in(ctx, x, y)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Compares two heads of neutral spines (both already in weak-head normal form).
    #[inline(never)]
    fn conv_head(&self, ctx: &mut Ctx, a: &TermRef, b: &TermRef) -> R<bool> {
        Ok(match (&**a, &**b) {
            (Term::Var { idx: i, .. }, Term::Var { idx: j, .. }) => i == j,
            (Term::Global { name: x, .. }, Term::Global { name: y, .. }) => x == y,
            // The same law for the same type (member.rs). What it rests on follows from that.
            (Term::Field { .. }, Term::Field { .. }) => {
                let (Some(x), Some(y)) = (short(a), short(b)) else { return Ok(false) };
                if x.name != y.name || x.args.len() != y.args.len() {
                    return Ok(false);
                }
                for (x, y) in x.args.iter().zip(&y.args) {
                    if !self.conv_in(ctx, x, y)? {
                        return Ok(false);
                    }
                }
                true
            }
            (
                Term::EqElim { ty: a1, lhs: b1, rhs: c1, motive: d1, proof: e1, base: f1, .. },
                Term::EqElim { ty: a2, lhs: b2, rhs: c2, motive: d2, proof: e2, base: f2, .. },
            ) => {
                self.conv_in(ctx, a1, a2)?
                    && self.conv_in(ctx, b1, b2)?
                    && self.conv_in(ctx, c1, c2)?
                    && self.conv_in(ctx, d1, d2)?
                    && self.conv_in(ctx, e1, e2)?
                    && self.conv_in(ctx, f1, f2)?
            }
            (
                Term::Match { scrut: s1, eq_name: q1, motive: m1, arms: a1, .. },
                Term::Match { scrut: s2, eq_name: q2, motive: m2, arms: a2, .. },
            ) => {
                if a1.len() != a2.len() || !self.conv_in(ctx, s1, s2)? {
                    return Ok(false);
                }
                match (m1, m2) {
                    (Some(x), Some(y)) => {
                        if !self.conv_below(ctx, &x.body, &y.body)? {
                            return Ok(false);
                        }
                    }
                    (None, None) => {}
                    _ => return Ok(false),
                }
                for (at, x) in a1.iter().enumerate() {
                    let Some(y) = self.arm(a2, at, &x.ctor)? else { return Ok(false) };
                    if x.binders.len() != y.binders.len() {
                        return Ok(false);
                    }
                    // A match that gives its arms the equation has the same value as one that
                    // does not when no arm uses it: both are the arm for what the scrutinee
                    // is. So the arm without the proof is put in scope of it, unused.
                    let proof = q1.is_some() || q2.is_some();
                    let arm = |a: &Arm, has: bool| self.shift(&a.body, u32::from(proof && !has));
                    let (bx, by) = (arm(x, q1.is_some())?, arm(y, q2.is_some())?);
                    if !self.under(ctx, arm_binders(x, proof) as usize, |c| self.conv_in(c, &bx, &by))? {
                        return Ok(false);
                    }
                }
                true
            }
            _ => false,
        })
    }

    /// Full normal form (used for the arithmetic facts of LANGUAGE.md 8.1).
    pub fn nf(&self, ctx: &mut Ctx, t: &TermRef) -> R<TermRef> {
        self.written(ctx, t, Form::Full)
    }

    /// `t` with every part of it in the form of `whnf_short`. It is equal to `t` by definition.
    pub fn nf_short(&self, ctx: &mut Ctx, t: &TermRef) -> R<TermRef> {
        self.written(ctx, t, Form::Short)
    }

    /// `t` with every part of it in the form of `whnf_open`. It is equal to `t` by definition.
    pub fn nf_open(&self, ctx: &mut Ctx, t: &TermRef) -> R<TermRef> {
        self.written(ctx, t, Form::Open)
    }

    /// Whether `nf_short` left a call as it is since this was last asked. If not, `nf_open` gives the same.
    pub fn left_a_call(&self) -> bool {
        self.left_one.take()
    }

    /// Whether `nf_open` opened a call since this was last asked. If not, it gave what `nf_short` gives.
    pub fn opened_a_call(&self) -> bool {
        self.opened_one.take()
    }

    /// Says that a call was left, or opened, as if that had been done now.
    pub fn told(&self, left: bool, opened: bool) {
        self.left_one.set(self.left_one.get() || left);
        self.opened_one.set(self.opened_one.get() || opened);
    }

    /// `t` in weak-head normal form, or in one of the short ones.
    pub(crate) fn head_form(&self, ctx: &Ctx, t: &TermRef, form: Form) -> R<TermRef> {
        match form {
            Form::Full => self.whnf(ctx, t),
            Form::Short => self.whnf_short(ctx, t),
            Form::Open => {
                let (t, took) = self.whnf_open(ctx, t)?;
                self.opened_one.set(self.opened_one.get() || took);
                Ok(t)
            }
        }
    }

    /// `t` with every part of it in weak-head normal form, or in one of the short ones.
    fn written(&self, ctx: &mut Ctx, t: &TermRef, form: Form) -> R<TermRef> {
        let _g = self.enter()?;
        let go = |c: &mut Ctx, t: &TermRef| self.written(c, t, form);
        let t = self.head_form(ctx, t, form)?;
        let out = match &*t {
            Term::Var { .. }
            | Term::Global { .. }
            | Term::Type { .. }
            | Term::Int { .. }
            | Term::Hole { .. }
            | Term::LeftOut { .. }
            | Term::Own { .. }
            | Term::Str { .. }
            | Term::Auto { .. }
            | Term::Float { .. } => return Ok(t),
            Term::App { fun, arg, span } => Term::App { fun: go(ctx, fun)?, arg: go(ctx, arg)?, span: *span },
            Term::Pi { mult, name, dom, cod, span } => {
                Term::Pi { mult: *mult, name: name.clone(), dom: go(ctx, dom)?, cod: self.under(ctx, 1, |c| go(c, cod))?, span: *span }
            }
            Term::Lam { mult, name, dom, body, span } => {
                Term::Lam { mult: *mult, name: name.clone(), dom: go(ctx, dom)?, body: self.under(ctx, 1, |c| go(c, body))?, span: *span }
            }
            Term::Eq { ty, lhs, rhs, span } => Term::Eq { ty: go(ctx, ty)?, lhs: go(ctx, lhs)?, rhs: go(ctx, rhs)?, span: *span },
            Term::Refl { ty, val, span } => Term::Refl { ty: go(ctx, ty)?, val: go(ctx, val)?, span: *span },
            Term::EqElim { ty, lhs, rhs, motive, proof, base, span } => Term::EqElim {
                ty: go(ctx, ty)?,
                lhs: go(ctx, lhs)?,
                rhs: go(ctx, rhs)?,
                motive: go(ctx, motive)?,
                proof: go(ctx, proof)?,
                base: go(ctx, base)?,
                span: *span,
            },
            Term::Match { scrut, scrut_ty, eq_name, motive, arms, borrow, span } => {
                let mut out = Vec::new();
                for a in arms {
                    let k = arm_binders(a, eq_name.is_some()) as usize;
                    out.push(Arm { body: self.under(ctx, k, |c| go(c, &a.body))?, ..a.clone() });
                }
                Term::Match {
                    scrut: go(ctx, scrut)?,
                    scrut_ty: scrut_ty.as_ref().map(|s| go(ctx, s)).transpose()?,
                    eq_name: eq_name.clone(),
                    motive: match motive {
                        Some(m) => Some(Motive { name: m.name.clone(), body: self.under(ctx, 1, |c| go(c, &m.body))? }),
                        None => None,
                    },
                    arms: out,
                    borrow: *borrow,
                    span: *span,
                }
            }
            // Stuck lets (opaque values) and runtime-only forms are left as they are.
            _ => return Ok(t),
        };
        Ok(Rc::new(out))
    }
}

/// Whether two binders with equal types differ at most in a mark that follows from the type:
/// a binder that is neither ghost nor borrowed is `Linear` exactly when its type is linear.
fn same_kind(a: Mult, b: Mult) -> bool {
    let class = |m: Mult| if m == Mult::Linear { Mult::Many } else { m };
    class(a) == class(b)
}

/// Number of variables an arm's body binds.
pub(crate) fn arm_binders(a: &Arm, has_eq: bool) -> u32 {
    u32::try_from(a.binders.len() + usize::from(has_eq)).unwrap_or(u32::MAX)
}

/// Whether two float literals are the same value: every NaN is, and otherwise the bits
/// decide, so `0.0` and `-0.0` differ.
fn same_float(x: u64, y: u64) -> bool {
    x == y || (f64::from_bits(x).is_nan() && f64::from_bits(y).is_nan())
}

/// Whether the integer `n` is an `i64`.
pub(crate) fn in_range(n: i128) -> bool {
    i128::from(i64::MIN) <= n && n <= i128::from(i64::MAX)
}

#[cfg(test)]
mod tests {
    use super::*;
    use vow_core::{LoopVar, Run};

    const S: Span = Span::NONE;

    fn int(value: i64) -> TermRef {
        mk(Term::Int { value, span: S })
    }
    fn var(idx: u32) -> TermRef {
        mk(Term::Var { idx, span: S })
    }
    fn global(name: &str) -> TermRef {
        mk(Term::Global { name: name.into(), span: S })
    }
    fn ap(fun: TermRef, arg: TermRef) -> TermRef {
        mk(Term::App { fun, arg, span: S })
    }
    fn let_(val: TermRef, body: TermRef) -> TermRef {
        mk(Term::Let { mult: Mult::Many, name: "x".into(), ty: None, val, body, span: S, run: Run::Here })
    }
    fn lam(body: TermRef) -> TermRef {
        mk(Term::Lam { mult: Mult::Many, name: "x".into(), dom: global(I64), body, span: S })
    }

    /// `ask`, a proc with a body, and `sys`, one without; `pure`, a function that nobody knows.
    fn globals() -> Globals {
        let mut g = Globals::default();
        for (name, kind) in [
            ("ask", Kind::Proc { arity: 1, body: true, ends: vow_core::Ends::Unsaid }),
            ("sys", Kind::Proc { arity: 1, body: false, ends: vow_core::Ends::Unsaid }),
            ("pure", Kind::BuiltinFn { arity: 1 }),
        ] {
            g.insert(name.into(), Global { ty: global(I64), kind, lends: None, assumes: Vec::new(), limits: Vec::new() });
        }
        g
    }

    /// `2^levels` different applications to `last`, so a substitution or a comparison that begins with them keeps what comes after them.
    fn many(levels: u32, last: &TermRef) -> TermRef {
        if levels == 0 {
            return ap(global("pure"), last.clone());
        }
        ap(many(levels - 1, last), many(levels - 1, last))
    }

    /// Small terms are looked at each time and larger ones once. Both say the same number.
    #[test]
    fn the_free_variables_of_small_and_large_terms() {
        let g = globals();
        let m = Machine::new(&g, 1_000_000, S);
        let leaves = [var(0), var(3), var(8), int(5), global("pure")];
        let mut terms: Vec<(TermRef, u32)> = leaves.iter().map(|t| (t.clone(), few_variables(t, 0).expect("a leaf"))).collect();
        assert_eq!(terms.iter().map(|t| t.1).collect::<Vec<_>>(), [1, 4, 9, 0, 0]);
        for _ in 0..2 {
            let some: Vec<_> = terms.iter().step_by(terms.len().div_ceil(12)).cloned().collect();
            for (a, n) in &some {
                terms.extend(some.iter().map(|(b, k)| (ap(a.clone(), b.clone()), *n.max(k))));
            }
        }
        for (t, n) in &terms {
            assert!(few_variables(t, 2).is_none_or(|v| v == *n));
            // The second time from the table.
            for _ in 0..2 {
                assert_eq!((m.fv(t).ok(), m.fv(&lam(t.clone())).ok()), (Some(*n), Some(n.saturating_sub(1))));
            }
        }
    }

    /// The same term stands outside of a function and in it, where its first variable is the parameter.
    #[test]
    fn a_term_below_a_binder_is_another_one() {
        let g = globals();
        let m = Machine::new(&g, 1_000_000, S);
        let shared = ap(ap(global("pure"), var(0)), var(1));
        let body = ap(ap(ap(many(10, &var(0)), shared.clone()), lam(shared.clone())), shared);
        let outside = ap(ap(global("pure"), int(7)), var(0));
        let below = ap(ap(global("pure"), var(0)), int(7));
        let want = ap(ap(ap(many(10, &int(7)), outside.clone()), lam(below)), outside);
        let made = m.subst1(&body, &int(7)).expect("enough fuel");
        assert!(m.syn_eq(&made, &want).expect("enough fuel"));
        // Both uses in the same scope are one term, so the table was in use.
        let Term::App { fun, arg: last, .. } = &*made else { panic!("an application") };
        let Term::App { fun, .. } = &**fun else { panic!("an application") };
        let Term::App { arg: first, .. } = &**fun else { panic!("an application") };
        assert!(Rc::ptr_eq(first, last));
    }

    /// A comparison keeps pairs that are the same. One that is not stays unequal however often it is asked for.
    #[test]
    fn unequal_terms_stay_unequal() {
        let g = globals();
        let m = Machine::new(&g, 1_000_000, S);
        let pair = |n: i64| ap(ap(global("pure"), int(n)), int(1));
        let (one, two, other) = (pair(1), pair(1), pair(2));
        let whole = |last: &TermRef| ap(ap(many(6, &int(0)), last.clone()), last.clone());
        let (a, b, c) = (whole(&one), whole(&two), whole(&other));
        for _ in 0..3 {
            assert!(m.syn_eq(&a, &b).expect("enough fuel"));
            assert!(!m.syn_eq(&a, &c).expect("enough fuel"));
            assert!(!m.syn_eq(&c, &b).expect("enough fuel"));
        }
        let kept = |x: &TermRef, y: &TermRef| m.equals.borrow().contains_key(&(Rc::as_ptr(x), Rc::as_ptr(y)));
        assert!(kept(&one, &two), "the table was in use");
    }

    /// A `let` is only replaced by its value when running it does nothing: a proc or a loop in it, however deep, keeps it.
    #[test]
    fn a_let_that_acts_is_not_replaced() {
        let g = globals();
        let m = Machine::new(&g, 100_000, S);
        let v = LoopVar { mult: Mult::Many, name: "i".into(), ty: global(I64), init: int(0), span: S };
        let round = mk(Term::Loop {
            vars: vec![v],
            ret: global(I64),
            ends: vow_core::Rounds::Unsaid,
            body: mk(Term::Break { value: int(7), span: S }),
            span: S,
        });
        let acts = [
            ap(global("ask"), int(1)),
            ap(global("sys"), int(1)),
            round.clone(),
            ap(global("pure"), ap(global("ask"), int(1))),
            ap(global("pure"), round),
            let_(int(1), ap(global("sys"), var(0))),
            lam(ap(global("ask"), var(0))),
            global("ask"),
        ];
        for (i, val) in acts.into_iter().enumerate() {
            let t = let_(val.clone(), int(3));
            // Twice, as the second answer comes from what was kept.
            for _ in 0..2 {
                assert!(matches!(&*m.whnf(&Ctx::default(), &t).unwrap(), Term::Let { .. }), "value {i}");
            }
            // One that is shared by a value that acts and one that does not.
            let both = let_(ap(global("pure"), int(1)), let_(val, int(3)));
            assert!(matches!(&*m.whnf(&Ctx::default(), &both).unwrap(), Term::Let { .. }), "value {i}");
        }
        for val in [int(1), ap(global("pure"), int(1)), lam(var(0)), let_(int(1), var(0))] {
            assert!(matches!(&*m.whnf(&Ctx::default(), &let_(val, int(3))).unwrap(), Term::Int { value: 3, .. }));
        }
    }

    /// Only a term without free variables means the same everywhere: one node with a variable, reduced where the variable is 1 and
    /// then where it is 2.
    #[test]
    fn what_has_a_free_variable_is_not_kept() {
        let g = globals();
        let m = Machine::new(&g, 100_000, S);
        let place = |value: i64| {
            let mut ctx = Ctx::default();
            ctx.push("a".into(), global(I64), Mult::Many);
            ctx.e[0].def = Some(int(value));
            ctx
        };
        let choice = |on: TermRef| ap(lam(var(0)), on);
        for t in [choice(var(0)), let_(var(0), var(0)), choice(let_(int(5), var(1)))] {
            for value in [1, 2, 1] {
                let r = m.whnf(&place(value), &t).unwrap();
                assert!(matches!(&*r, Term::Int { value: v, .. } if *v == value), "{r:?} where the variable is {value}");
            }
            assert!(!matches!(&*m.whnf(&Ctx::default(), &t).unwrap_or(int(0)), Term::Int { value: 1 | 2, .. }));
        }
    }
}
