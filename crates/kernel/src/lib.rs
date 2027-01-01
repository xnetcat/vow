//! The trusted kernel of Vow: a bidirectional dependent type checker for the core terms
//! of `docs/LANGUAGE.md` sections 5 to 8 and 11, with normalisation by evaluation.
//!
//! Module map:
//! - `value`: values, evaluation, quotation and conversion (NbE);
//! - `check`: the bidirectional checker with modes, proc placement, loops, `auto` and
//!   `decreases` obligations;
//! - `auto`: translation of normal forms into the facts of the arithmetic solver;
//! - `search`, `closure`, `build`: `auto` by unfolding, equations, lemmas, cases and induction, as terms that are checked;
//! - `suggest`: what a failed `auto` says besides its goal;
//! - `place`: borrowing a part of a value, and field access;
//! - `rest`, `passing`: what an arm `_` and an `e?` stand for, written out before it is checked;
//! - `procs`: functions with effects as arguments;
//! - `signature`: what a diagnostic about a call says of the function;
//! - `look`: what the checker knows at a place in the text, for editors;
//! - `structural`: termination and positivity;
//! - `pretty`, `hash`, `codes`: printing, hashing and diagnostic codes;
//! - `stack`: every public entry point runs on a thread with a large stack.

mod assume;
mod auto;
mod bound;
mod build;
mod check;
mod closure;
pub mod codes;
mod compile;
mod ends;
mod globals;
mod hash;
mod hidden;
mod instances;
mod kept;
mod laws;
mod look;
mod narrow;
mod needed;
mod numbered;
mod operators;
mod other_proof;
mod overflow;
mod passing;
mod place;
mod pretty;
mod procs;
mod proofs;
mod quoted;
mod ran;
mod refine;
mod rest;
mod returned;
mod said;
mod same;
mod scope;
mod search;
mod shared;
mod short;
mod signature;
mod single;
mod sought;
mod stack;
mod structural;
mod suggest;
mod sure;
mod term_util;
mod told;
mod update;
mod uses;
mod value;
mod wide;

use std::cell::RefCell;
use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use vow_core::builtins::*;
use vow_core::later::Later;
use vow_core::{
    AxiomDecl, CtorDecl, DataDecl, Decl, Diag, Ends, ExternDecl, FnDecl, FnKind, Link, Mult, Name, Param, RecDecl, Sort, Span, Term,
    TermRef, TypeConstDecl,
};

use check::{level, Checker, Ctx, Mode, Pos, RecInfo};
use codes::*;
use globals::{Global, Globals, Kind, Op};
use passing::Alive;
use search::{By, Induction};
use term_util::{app, global, mk, pi, pis, var};
use value::{vglobal, vvar, Budget, Ev, Val, STEP_LIMIT, V};

pub use auto::facts as arith_facts;
pub use bound::Depth;
pub use ends::Endless;
pub use hash::{decl_hash, deps, sha256, KERNEL_VERSION};
pub use instances::{asks, members_in};
pub use look::{Look, Shown, Variable};
pub use passing::{passes_on, Passed};
pub use pretty::pretty;
pub use proofs::{Consumed, Proof, Proofs};
#[doc(hidden)]
pub use short::FOR_OWNED;
pub use sought::{Asked, Questions};
pub use stack::with_big_stack;

/// The checked declarations so far. A clone shares the terms, so it costs one table.
#[derive(Clone)]
pub struct Env {
    globals: Globals,
    /// Each with the number of axioms that [`Env::assume_later`] had given when it was declared.
    axioms: Vec<(usize, Name)>,
    /// Names the kernel declared itself: the `f.unfold` lemma of each `decreases` function.
    derived: HashSet<Name>,
    tainted: bool,
    /// The work left to the declaration being checked (`value::Budget`).
    budget: Rc<Budget>,
    /// What [`Env::look`] and [`Env::proofs`] take notes of; `None` in every other environment.
    watch: Option<Rc<look::Watch>>,
    /// Set only in the copy that `found` checks in.
    finds: Option<look::Finds>,
    /// Set by [`Env::with_ownership_aside`]: what the ownership checker said, instead of a refusal.
    ownership: Option<Rc<RefCell<Vec<Diag>>>>,
    /// What the bodies assume that were checked and are not declared yet (hidden.rs).
    claims: RefCell<HashMap<Name, Vec<hidden::Claim>>>,
}

impl Default for Env {
    fn default() -> Self {
        Env::new()
    }
}

/// The rejection of a declaration whose checking ran out of `budget`.
fn gave_up(budget: &Budget, span: Span) -> Vec<Diag> {
    let msg = format!(
        "gave up after {} steps: the declaration is not verified (evaluation and conversion may take at most {} steps and nest at most {} deep)",
        budget.used(),
        budget.limit(),
        value::DEPTH_LIMIT
    );
    let d = deep_instance(budget, Diag::new(E_GAVE_UP, span, msg));
    vec![vow_core::diag::WHEN_IT_IS_TOO_MUCH.iter().fold(d, |d, hint| d.note(*hint))]
}

/// `d`, which says that something is too much, with the instance for a deeply nested type that can be the reason.
fn deep_instance(budget: &Budget, d: Diag) -> Diag {
    let (deep, interface, of) = &*budget.nested.borrow();
    if *deep < NESTED {
        return d;
    }
    d.note(format!("it needs the instance of `{interface}` for a type that is nested {deep} deep: `{of}`")).note(
        "hint: what such an instance takes grows with each level; declare a type of its own around an inner one, with its own instance"
            .to_string(),
    )
}

/// From how many types in each other on an instance is worth a word when something is too much.
const NESTED: usize = 4;

fn redeclared(name: &str, span: Span) -> Diag {
    Diag::new(E_REDECLARED, span, format!("`{name}` is already declared"))
}

/// Makes sure a failed check carries at least one diagnostic.
fn failed(mut diags: Vec<Diag>, span: Span) -> Vec<Diag> {
    if diags.is_empty() {
        diags.push(Diag::new(E_INTERNAL, span, "check failed without a diagnostic"));
    }
    once(diags)
}

/// `diags` with each error once: the body of an arm `_`, or of one that nested patterns reach
/// in several ways, is checked several times. (Errors at no place in the text are told apart by
/// nothing, so they all stay.)
fn once(diags: Vec<Diag>) -> Vec<Diag> {
    let mut seen = HashSet::new();
    diags.into_iter().filter(|d| d.span == Span::NONE || seen.insert((d.code, d.span, d.message.clone()))).collect()
}

/// Checks parameter types left to right, pushing each onto `ctx`. Returns the elaborated
/// parameters (with their elaborated multiplicities), or `None` after the first failure.
/// `ref` is accepted only with `allow_ref`, on the parameters of a function declaration.
fn check_params(ck: &mut Checker, ctx: &mut Ctx, params: &[Param], allow_ref: bool) -> Option<Vec<Param>> {
    let mut out = Vec::new();
    for p in params {
        let (e, sort) = ck.check_type(ctx, &p.ty).ok()?;
        let mult = ck.binder_mult(p.mult, sort, allow_ref, p.span).ok()?;
        let v = ck.eval(ctx, &e);
        let e = ck.written_out(ctx, e, &v, mult, p.span).ok()?;
        ctx.push_var(p.name.clone(), mult, v);
        out.push(Param { mult, ty: e, ..p.clone() });
    }
    Some(out)
}

fn sort_term(s: Sort) -> TermRef {
    match s {
        Sort::Type(level) => mk(Term::Type { level, span: Span::NONE }),
        Sort::Own => mk(Term::Own { span: Span::NONE }),
    }
}

fn sort_name(s: Sort) -> String {
    match s {
        Sort::Type(level) => format!("Type({level})"),
        Sort::Own => "Own".to_string(),
    }
}

/// The name of the lemma declared beside a `decreases` function.
pub(crate) fn unfold_name(f: &str) -> Name {
    format!("{f}.unfold").into()
}

/// Refuses `f` in the group `r` if it is a `fn` without a measure, or not the same as the others.
pub(crate) fn group_member(r: &RecDecl, f: &FnDecl) -> Result<(), Diag> {
    if f.kind != r.first.kind {
        let msg =
            format!("`{}` and `{}` in one `rec` group are a proc and a fn: only the same kind may call each other", r.first.name, f.name);
        return Err(Diag::new(E_REC_MEMBER, f.span, msg));
    }
    if f.kind == FnKind::Total && (f.decreases.is_none() || f.constant) {
        let msg = format!("the fn `{}` in a `rec` group has no measure, so nothing shows that the calls end", f.name);
        let hint = "hint: write `decreases m` before the body, with an `i64` that is smaller at each call of a member";
        let depth =
            "hint: a `fn` alone may take a value apart instead, those of a group may not: give each how deep it may go, `d: i64` with \
             `decreases d`, and call with `d - 1`";
        return Err(Diag::new(E_REC_MEMBER, f.span, msg).note(hint).note(depth));
    }
    if f.member.is_some() {
        return Err(Diag::new(E_REC_MEMBER, f.span, format!("the member `{}` of an instance is in a `rec` group", f.name)));
    }
    Ok(())
}

/// What is said of the name `n` that nothing declares.
pub(crate) fn unknown_global(n: &str) -> String {
    format!("unknown global `{n}`")
}

/// `diags` of the group `r`, with a hint where it is a member or its lemma that is not known yet.
fn known_after(r: &RecDecl, mut diags: Vec<Diag>) -> Vec<Diag> {
    for d in diags.iter_mut().filter(|d| d.code == E_UNKNOWN_GLOBAL) {
        let hint = r.members().find_map(|f| {
            let lemma = unfold_name(&f.name);
            if d.message == unknown_global(&f.name) {
                Some(format!(
                    "hint: a type or a measure in a group mentions no member: what is said about `{}` goes after the group",
                    f.name
                ))
            } else if d.message == unknown_global(&lemma) {
                Some(format!("hint: `{lemma}` is there after the group: a proof that needs it goes there"))
            } else {
                None
            }
        });
        d.notes.extend(hint);
    }
    diags
}

/// `(ghost params) -> Eq(R, f(params), body)`, the unfolding lemma of a `decreases`
/// function (LANGUAGE.md 8.1).
pub(crate) fn unfold_lemma(f: &FnDecl) -> TermRef {
    let n = f.params.len();
    let call = (0..n).fold(global(&f.name), |t, j| app(t, var(u32::try_from(n - 1 - j).unwrap_or(u32::MAX))));
    let eq = mk(Term::Eq { ty: f.ret.clone(), lhs: call, rhs: f.body.clone(), span: Span::NONE });
    pis(&f.params, true, eq)
}

/// The multiplicities of the parameters of a function type, up to `n` of them; `None`
/// when the evaluator's budget ran out.
fn pi_mults(ev: &Ev, ty: &V, n: usize) -> Option<Vec<Mult>> {
    let mut out = Vec::new();
    let mut t = ty.clone();
    while out.len() < n {
        let next = match &*t {
            Val::Pi(m, _, _, c) => {
                out.push(*m);
                ev.inst(c, vvar(out.len()))
            }
            _ => break,
        };
        t = next;
    }
    (!ev.budget.spent()).then_some(out)
}

/// The parameter multiplicities the ownership checker needs, backed by the environment
/// and by the declaration being checked (for its recursive calls).
struct Sigs<'a> {
    env: &'a Env,
    current: &'a FnDecl,
    seen: scope::Seen,
}

impl vow_linear::Signatures for Sigs<'_> {
    fn params(&self, global: &str) -> Option<Vec<Mult>> {
        if *self.current.name == *global {
            return Some(self.current.params.iter().map(|p| p.mult).collect());
        }
        self.env.param_mults(global)
    }

    fn result(&self, global: &str) -> Option<TermRef> {
        if *self.current.name == *global {
            return Some(self.current.ret.clone());
        }
        match self.env.globals.get(global)?.decl.as_deref() {
            Some(Decl::Fn(f)) if *f.name == *global => Some(f.ret.clone()),
            _ => None,
        }
    }

    fn field(&self, ctor: &str, index: usize) -> Option<Param> {
        let g = self.env.globals.get(ctor)?;
        let (Kind::Ctor { bare, .. }, Some(Decl::Data(d))) = (&g.kind, g.decl.as_deref()) else { return None };
        d.ctors.iter().find(|c| c.name == *bare)?.fields.get(index).cloned()
    }

    fn lends(&self, global: &str) -> Option<Vec<u32>> {
        if *self.current.name == *global {
            return self.current.lends.clone();
        }
        match self.env.globals.get(global)?.decl.as_deref()? {
            Decl::Fn(f) if *f.name == *global => {
                if f.constant {
                    Some(Vec::new())
                } else {
                    f.lends.clone()
                }
            }
            Decl::Extern(e) => e.lends.clone(),
            _ => None,
        }
    }

    fn built(&self, global: &str) -> Option<vow_linear::Built> {
        let g = self.env.globals.get(global)?;
        let (Kind::Ctor { bare, .. }, Some(Decl::Data(d))) = (&g.kind, g.decl.as_deref()) else { return None };
        let c = d.ctors.iter().find(|c| c.name == *bare)?;
        let inside = c.fields.iter().any(|f| f.mult != Mult::Ghost && term_util::mentions_global(&f.ty, &d.name));
        Some(if inside { vow_linear::Built::InBlocks } else { vow_linear::Built::InPlace })
    }

    fn passed(&self, scope: &dyn vow_linear::Scope, head: &Term, args: &[&Term]) -> Option<Vec<Mult>> {
        let ck = Checker::with_budget(&self.env.globals, false, self.env.budget.clone());
        self.seen.passed(&ck, scope, head, args)
    }

    fn runs(&self, global: &str) -> Option<FnKind> {
        if *self.current.name == *global {
            return Some(self.current.kind);
        }
        match self.env.globals.get(global)?.decl.as_deref() {
            Some(Decl::Fn(f)) if *f.name == *global => Some(f.kind),
            _ => None,
        }
    }
}

/// A function whose signature was checked, before it is registered.
struct Signed {
    /// With the elaborated signature and the body as written.
    sig: FnDecl,
    ty: V,
    kind: Kind,
    /// Its parameters, and the result type in scope of them.
    ctx: Ctx,
    ret: V,
}

/// A registered function whose body is to be checked: as in [`Signed`].
#[derive(Clone)]
struct Open {
    sig: FnDecl,
    ctx: Ctx,
    ret: V,
}

/// One try to check a body.
struct Attempt {
    /// What gets smaller when `auto` uses the function itself.
    by: Option<By>,
    /// Whether nobody reads why it fails.
    quiet: bool,
    /// Whether there was one before.
    again: bool,
    /// Finds out how deep the recursion goes, in a body that checked before (`bound.rs`).
    deep: Option<Rc<bound::Deep>>,
    /// The members of the group of the function that have a measure, with the number of their parameters.
    group: Vec<(Name, usize, TermRef)>,
    budget: Rc<Budget>,
}

impl Attempt {
    fn new(budget: Rc<Budget>) -> Attempt {
        Attempt { by: None, quiet: false, again: false, deep: None, group: Vec::new(), budget }
    }
}

/// A variable of the context given to [`Env::normalize_in`], its type and definition in
/// scope of the ones before it.
pub struct Binding {
    pub name: Name,
    pub ty: TermRef,
    pub def: Option<TermRef>,
}

impl Env {
    /// An environment that has not even the builtins.
    fn empty() -> Env {
        Env {
            globals: Globals::default(),
            axioms: Vec::new(),
            derived: HashSet::new(),
            tainted: false,
            budget: Budget::new(STEP_LIMIT),
            watch: None,
            finds: None,
            ownership: None,
            claims: RefCell::default(),
        }
    }

    /// An environment containing the builtins of LANGUAGE.md section 5.2.
    pub fn new() -> Env {
        let mut env = Env::empty();
        let i64g = Global { ty: Rc::new(Val::Type(0)), kind: Kind::Opaque, decl: None, checked: true };
        env.globals.insert(I64.into(), i64g);
        // `proc : (T: Own) -> Type(0)`, about which nothing else is known.
        let own = mk(Term::Own { span: Span::NONE });
        let ty = Ev::new(&env.globals).eval(&[], &pi(Mult::Many, "T", own, mk(Term::Type { level: 0, span: Span::NONE })));
        env.globals.insert(PROC.into(), Global { ty, kind: Kind::Opaque, decl: None, checked: true });
        let ctor = |name: &str| CtorDecl { name: name.into(), fields: Vec::new(), span: Span::NONE };
        for (name, ctors) in [(BOOL, vec![ctor("true"), ctor("false")]), (UNIT, vec![ctor("unit")])] {
            let d = DataDecl { name: name.into(), params: Vec::new(), sort: Sort::Type(0), ctors, ends: Vec::new(), span: Span::NONE };
            // Cannot fail: the declarations are closed and well formed.
            let _ = env.check_decl(&Decl::Data(d));
        }
        let i64t = || global(I64);
        let binop = |res: &str| pi(Mult::Many, "a", i64t(), pi(Mult::Many, "b", i64t(), global(res)));
        // `nz : Eq(Bool, i64.eq(b, 0), false)` with `b` as index 0.
        let nz = mk(Term::Eq {
            ty: global(BOOL),
            lhs: app(app(global(I64_EQ), var(0)), mk(Term::Int { value: 0, span: Span::NONE })),
            rhs: global(BOOL_FALSE),
            span: Span::NONE,
        });
        let divop = pi(Mult::Many, "a", i64t(), pi(Mult::Many, "b", i64t(), pi(Mult::Ghost, "nz", nz, i64t())));
        // `fits : Eq(Bool, i64.add_fits(a, b), true)`.
        let exact = |fits: &str| {
            let fits = app(app(global(fits), var(1)), var(0));
            let fits = mk(Term::Eq { ty: global(BOOL), lhs: fits, rhs: global(BOOL_TRUE), span: Span::NONE });
            pi(Mult::Many, "a", i64t(), pi(Mult::Many, "b", i64t(), pi(Mult::Ghost, "fits", fits, i64t())))
        };
        let overflowing = OVERFLOWING.iter().flat_map(|o| {
            [(o.fits, Op::Fits(o.op), binop(BOOL)), (o.exact, Op::Exact(o.op), exact(o.fits)), (o.or_stop, Op::OrStop(o.op), binop(I64))]
        });
        let ops = [
            (I64_ADD, Op::Add, binop(I64)),
            (I64_SUB, Op::Sub, binop(I64)),
            (I64_MUL, Op::Mul, binop(I64)),
            (I64_DIV, Op::Div, divop.clone()),
            (I64_REM, Op::Rem, divop),
            (I64_AND, Op::And, binop(I64)),
            (I64_OR, Op::Or, binop(I64)),
            (I64_XOR, Op::Xor, binop(I64)),
            (I64_SHL, Op::Shl, binop(I64)),
            (I64_SHR_U, Op::ShrU, binop(I64)),
            (I64_SHR_S, Op::ShrS, binop(I64)),
            (I64_EQ, Op::Eq, binop(BOOL)),
            (I64_LT, Op::Lt, binop(BOOL)),
            (I64_LE, Op::Le, binop(BOOL)),
            (I64_CTZ, Op::Ctz, pi(Mult::Many, "a", i64t(), i64t())),
        ];
        for (name, op, ty) in ops.into_iter().chain(overflowing) {
            let ty = Ev::new(&env.globals).eval(&[], &ty);
            env.globals.insert(name.into(), Global { ty, kind: Kind::Builtin(op), decl: None, checked: true });
        }
        let print = pi(Mult::Many, "x", i64t(), global(UNIT));
        let ty = Ev::new(&env.globals).eval(&[], &print);
        let g = Global { ty, kind: Kind::Proc { arity: 1, group: None }, decl: None, checked: true };
        env.globals.insert(IO_PRINT_I64.into(), g);
        env.tainted = false;
        env
    }

    /// Checks one declaration against everything checked before it. On success the
    /// declaration is added to the environment and returned elaborated: every `Let.ty`,
    /// `Match.scrut_ty` and `Match.motive` is `Some`, every `Arm.mults` is filled in, and
    /// every non-ghost binder whose type is linear is `Mult::Linear` (`Mult::Ref` stays
    /// only on parameters of function declarations). A `fn` or `proc` must also pass the
    /// ownership checker (`vow_linear`), whose diagnostics are returned as the
    /// declaration's. A `fn` with `decreases` also declares the derived lemma `f.unfold`
    /// (see [`Env::is_derived`]). On failure returns every diagnostic
    /// found. When only the body of a declaration fails, its name is still registered
    /// by its checked signature (as an opaque constant that never unfolds, with no
    /// constructors for a data type) and the environment is marked as having errors.
    ///
    /// Always terminates: evaluation, conversion and quotation share a deterministic
    /// budget of steps and a depth limit per declaration (`value::Budget`). Running out
    /// is a rejection, `E2038`, whatever the checker concluded; nothing evaluated after
    /// the budget ran out is ever registered.
    pub fn check_decl(&mut self, decl: &Decl) -> Result<Decl, Vec<Diag>> {
        self.globals.sought.take();
        stack::on_big_stack(|| self.check_decl_here(decl))
    }

    /// What the last [`Env::check_decl`] looked for by names that the declaration does not mention. Its result is good only where the
    /// same is found.
    pub fn sought(&self) -> Questions {
        self.globals.sought.take()
    }

    /// How many steps the last declaration took, for tests.
    #[doc(hidden)]
    pub fn steps(&self) -> u64 {
        self.budget.used()
    }

    fn check_decl_here(&mut self, decl: &Decl) -> Result<Decl, Vec<Diag>> {
        self.budget = Budget::watching(STEP_LIMIT, self.watch.clone(), self.finds.clone());
        let deepest = hash::decl_terms(decl).into_iter().map(stack::nesting).max().unwrap_or(0);
        let r = if deepest > stack::MAX_NESTING {
            let msg = format!("terms nested {deepest} deep; the kernel supports {}", stack::MAX_NESTING);
            Err(vec![Diag::new(E_TOO_DEEP, decl.span(), msg)])
        } else if self.globals.contains_key(decl.name()) {
            Err(vec![redeclared(decl.name(), decl.span())])
        } else {
            let fitting = asks(decl).then(|| needed::marks_that_fit(&self.globals, decl));
            match fitting.as_ref().unwrap_or(decl) {
                Decl::Data(d) => self.check_data(d),
                Decl::Fn(f) if needed::gets_members(f) => self.check_with_members(f),
                Decl::Fn(f) => self.check_fn(f),
                Decl::Rec(r) => self.check_rec(r),
                Decl::Axiom(a) => self.check_axiom(a),
                Decl::Extern(e) => self.check_extern(e),
                Decl::TypeConst(c) => self.check_type_const(c),
            }
        };
        // Running out is always a rejection, whatever the checker concluded from the
        // ill-formed values it was handed once the budget was spent. (Nothing is
        // registered as checked after that point: see `within_budget`.)
        let r = if self.budget.spent() { Err(gave_up(&self.budget, decl.span())) } else { r };
        // Whatever the way that it took: nothing that is not elaborated leaves the kernel.
        let r = r.and_then(|e| match assume::unelaborated(&self.globals, &e) {
            Some(what) => {
                let msg = format!("`{}` was not elaborated: it contains {what}", decl.name());
                Err(vec![Diag::new(E_INTERNAL, decl.span(), msg)])
            }
            None => Ok(e),
        });
        if r.is_err() {
            self.tainted = true;
        }
        r
    }

    /// A proc `name` that takes a value of the closed type `ty` and frees it as a `?` would (LANGUAGE.md 6.9), or why nothing is known
    /// that does. It is not checked: it is for [`Env::check_decl`], like one of the parser.
    pub fn freeing(&self, name: &str, ty: &TermRef, at: Span) -> Result<Decl, String> {
        stack::on_big_stack(|| Checker::new(&self.globals, false).freeing(name, ty, at))
    }

    /// Puts what is kept of `checked`, which [`Env::check_decl`] accepted, at `at`: each position in it is that one then. Nothing else
    /// changes.
    pub fn place(&mut self, checked: &Decl, at: Span) {
        // The constructors of a type share its declaration.
        let mut moved: Option<(Rc<Decl>, Rc<Decl>)> = None;
        for n in vow_core::later::brings(checked) {
            let Some(decl) = self.globals.get_mut(&n).and_then(|g| g.decl.as_mut()) else { continue };
            let new = match &moved {
                Some((old, new)) if Rc::ptr_eq(old, decl) => new.clone(),
                _ => Rc::new(vow_core::place::at(decl, at)),
            };
            moved = Some((std::mem::replace(decl, new.clone()), new));
        }
    }

    /// **Trusted.** Registers `elaborated`, a declaration as returned by a successful
    /// [`Env::check_decl`], without type-checking it: its argument is believed. Afterwards
    /// `decl`, `is_checked`, `rec_arg`, `axioms`, `global_type` and later checks behave as
    /// if `check_decl` had succeeded on it. Refuses, changing nothing, a name (or
    /// constructor name) already declared, a mention of a global that is not a completely
    /// checked declaration, an unelaborated or too deep term, and a recursive `fn` whose
    /// structural check fails. Only feed it declarations this kernel version produced in
    /// an environment where every dependency had the same meaning (see `vow-cache`).
    pub fn assume_decl(&mut self, elaborated: &Decl) -> Result<(), Diag> {
        stack::on_big_stack(|| assume::assume_decl(self, elaborated))
    }

    /// **Trusted.** Takes the declarations of `from` as checked before all others, as [`Env::assume_decl`] does, but
    /// each only when it is first asked for. For an environment that has none yet.
    pub fn assume_later(&mut self, from: Rc<dyn Later>) {
        self.globals.after(from);
    }

    /// Whether any declaration failed to check.
    pub fn has_errors(&self) -> bool {
        self.tainted
    }

    /// The elaborated declaration of a checked global, by its global name. For a
    /// constructor name such as `Nat.succ` this returns the data declaration, for the lemma
    /// `f.unfold` of a `decreases` function the declaration of `f`, and for a member of a
    /// group its own `Decl::Fn` (never the `Decl::Rec`). Primitive
    /// builtins (`i64`, the `i64.*` operations, `io.print_i64`) have no declaration, and
    /// neither has a name whose declaration failed: only checked terms are returned.
    pub fn decl(&self, name: &str) -> Option<&Decl> {
        let g = self.globals.get(name)?;
        if g.checked {
            g.decl.as_deref()
        } else {
            None
        }
    }

    /// Whether `name` is a builtin or a declaration that checked completely. A name
    /// registered only by its signature after a failure is not.
    pub fn is_checked(&self, name: &str) -> bool {
        self.globals.is_checked(name)
    }

    /// For a recursive `fn`, the index of its structurally decreasing parameter.
    pub fn rec_arg(&self, name: &str) -> Option<usize> {
        match self.globals.get(name)?.kind {
            Kind::Fn { rec_arg, .. } => rec_arg,
            _ => None,
        }
    }

    /// Names of the axioms declared so far. Builtin and extern declarations and derived
    /// lemmas are not axioms.
    pub fn axioms(&self) -> Vec<Name> {
        let before = self.globals.before().map(|b| b.axioms()).unwrap_or_default();
        vow_core::later::in_order(&before, &self.axioms)
    }

    fn has_axiom(&mut self, name: &Name) {
        self.axioms.push((self.globals.before().map_or(0, |b| b.axioms().len()), name.clone()));
    }

    /// Whether `name` was declared by the kernel itself rather than by a declaration: the
    /// lemma `f.unfold` of a function `f` with a `decreases` measure, which is proved by
    /// the well-founded recursion the kernel checked, not assumed.
    pub fn is_derived(&self, name: &str) -> bool {
        self.derived.contains(name)
            || self.globals.before().is_some_and(|b| {
                let of = name.strip_suffix(UNFOLD_SUFFIX).filter(|_| b.place(name).is_some());
                of.and_then(|f| self.decl(f)).is_some_and(|d| matches!(d, Decl::Fn(f) if f.has_unfold() && *f.name != *name))
            })
    }

    /// Every declaration that checked completely, once each (not once per constructor or
    /// derived lemma), sorted by name. Read only: lowering uses it to find `export`s and
    /// `extern`s that `main` does not reach.
    pub fn decls(&self) -> Vec<&Decl> {
        self.with_before(|b| b.names())
    }

    /// Those of [`Env::decls`] that the host sees, `extern` and `export`: the interface of a program. And the lemmas that
    /// say `compile`.
    pub fn linked(&self) -> Vec<&Decl> {
        let mut out = self.with_before(|b| b.linked());
        out.retain(|d| matches!(d, Decl::Extern(_)) || matches!(d, Decl::Fn(f) if f.export || f.compile));
        out
    }

    /// Every declaration that was checked here, and those that `names` lists of the ones before.
    fn with_before(&self, names: fn(&dyn Later) -> Vec<&Name>) -> Vec<&Decl> {
        let mut out: Vec<&Decl> = self
            .globals
            .iter()
            .filter(|(name, g)| g.checked && g.decl.as_ref().is_some_and(|d| **d.name() == ***name))
            .filter_map(|(_, g)| g.decl.as_deref())
            .collect();
        let before = self.globals.before().map(names).unwrap_or_default();
        out.extend(before.into_iter().filter_map(|n| self.decl(n)));
        out.sort_by(|a, b| a.name().cmp(b.name()));
        out
    }

    /// The parameter multiplicities of a global function, extern, builtin or constructor,
    /// as the ownership checker sees them.
    fn param_mults(&self, name: &str) -> Option<Vec<Mult>> {
        let g = self.globals.get(name)?;
        let of = |ps: &[Param]| ps.iter().map(|p| p.mult).collect::<Vec<_>>();
        if self.is_derived(name) {
            return match g.decl.as_deref() {
                Some(Decl::Fn(f)) => Some(vec![Mult::Ghost; f.params.len()]),
                _ => None,
            };
        }
        match (&g.kind, g.decl.as_deref()) {
            (Kind::Fn { .. } | Kind::Proc { .. }, Some(Decl::Fn(f))) => Some(of(&f.params)),
            (Kind::Fn { .. } | Kind::Proc { .. }, Some(Decl::Extern(e))) => Some(of(&e.params)),
            (Kind::Ctor { bare, params, .. }, Some(Decl::Data(d))) => {
                let c = d.ctors.iter().find(|c| c.name == *bare)?;
                let mut out = vec![Mult::Ghost; *params];
                out.extend(of(&c.fields));
                Some(out)
            }
            (Kind::Axiom, Some(Decl::Axiom(a))) => {
                let (mut ty, mut out) = (&a.ty, Vec::new());
                while let Term::Pi { mult, cod, .. } = &**ty {
                    out.push(*mult);
                    ty = cod;
                }
                Some(out)
            }
            (Kind::Fn { arity, .. } | Kind::Proc { arity, .. }, None) => pi_mults(&Ev::new(&self.globals), &g.ty, *arity),
            (Kind::Builtin(op), _) => pi_mults(&Ev::new(&self.globals), &g.ty, op.arity()),
            _ => None,
        }
    }

    /// The type of a global, in normal form.
    pub fn global_type(&self, name: &str) -> Option<TermRef> {
        let g = self.globals.get(name)?;
        stack::on_big_stack(|| {
            let ev = Ev::new(&self.globals);
            ev.quote(0, &g.ty).filter(|_| !ev.budget.spent())
        })
    }

    /// Normal form of a closed, well-typed term. A term that does not type-check, or
    /// whose normal form is too large to write out, is returned unchanged.
    pub fn normalize(&self, term: &TermRef) -> TermRef {
        stack::on_big_stack(|| self.normalize_here(term))
    }

    fn normalize_here(&self, term: &TermRef) -> TermRef {
        if stack::nesting(term) > stack::MAX_NESTING {
            return term.clone();
        }
        let mut ck = Checker::new(&self.globals, false);
        let mut ctx = Ctx::default();
        match ck.infer(&mut ctx, term, Mode::Ghost, Pos::Other) {
            Ok((e, _)) if ck.diags.is_empty() => match ck.ev.quote(0, &ck.ev.eval(&[], &e)) {
                Some(n) if !ck.ev.budget.spent() => n,
                _ => term.clone(),
            },
            _ => term.clone(),
        }
    }

    /// Normal form of `term` in the context `context`, outermost first. Both must come from
    /// declarations this environment accepted: they are computed, not checked again (a type
    /// recorded in one can hold an `auto` that stands outside the place where it was
    /// proved). A variable with a definition is replaced by it when it stands for a type or
    /// a function; another one, and a call that computes to a stuck match, may stay as it
    /// is, so that a type that mentions a large value is not large itself. `None` when a
    /// term makes no sense, or the work or the result is too large.
    pub fn normalize_in(&self, context: &[Binding], term: &TermRef) -> Option<TermRef> {
        stack::on_big_stack(|| {
            let parts = context.iter().flat_map(|b| std::iter::once(&b.ty).chain(&b.def)).chain([term]);
            if parts.map(|t| stack::nesting(t)).any(|n| n > stack::MAX_NESTING) {
                return None;
            }
            let ev = Ev::new(&self.globals);
            let (mut env, mut tys) = (Vec::new(), Vec::new());
            for b in context {
                let ty = ev.eval(&env, &b.ty);
                let val = b.def.as_ref().map_or_else(|| value::vvar(env.len()), |d| ev.eval(&env, d));
                tys.push(ty);
                env.push(val);
            }
            let nf = ev.quote_folded(env.len(), &env, &tys, &ev.eval(&env, term))?;
            (!ev.budget.spent() && !term_util::has_hole(&nf)).then_some(nf)
        })
    }

    /// Refuses once the declaration's budget is spent. Called before anything is
    /// registered, so that no value computed after the budget ran out is ever believed.
    fn within_budget(&self, span: Span) -> Result<(), Vec<Diag>> {
        if self.budget.spent() {
            Err(gave_up(&self.budget, span))
        } else {
            Ok(())
        }
    }

    /// `check` with the budget of a declaration of its own, for a member of a group (being in one
    /// rejects no proc for its size) and for the lemma of a function. As in `check_decl`, running out is a rejection.
    fn on_own_budget<T>(&mut self, span: Span, check: impl FnOnce(&Env) -> Result<T, Vec<Diag>>) -> Result<T, Vec<Diag>> {
        let whole = std::mem::replace(&mut self.budget, Budget::watching(STEP_LIMIT, self.watch.clone(), self.finds.clone()));
        let r = check(self);
        let r = self.within_budget(span).and(r);
        self.budget = whole;
        r
    }

    fn check_axiom(&mut self, a: &AxiomDecl) -> Result<Decl, Vec<Diag>> {
        let mut ck = Checker::with_budget(&self.globals, false, self.budget.clone());
        let r = ck.check_type(&mut Ctx::default(), &a.ty);
        let (te, ty) = match r {
            Ok((te, _)) if ck.diags.is_empty() => {
                let ty = ck.ev.eval(&[], &te);
                (te, ty)
            }
            _ => return Err(failed(ck.diags, a.span)),
        };
        let elab = Decl::Axiom(AxiomDecl { ty: te, ..a.clone() });
        self.within_budget(a.span)?;
        let g = Global { ty, kind: Kind::Axiom, decl: Some(Rc::new(elab.clone())), checked: true };
        self.globals.insert(a.name.clone(), g);
        self.has_axiom(&a.name);
        Ok(elab)
    }

    /// The signature of `f`, and its measure in scope of the parameters. Neither `f` nor another
    /// member of its group is declared yet, so none of these may mention one.
    fn check_signature(&self, f: &FnDecl) -> Result<Signed, Vec<Diag>> {
        let arity = f.params.len();
        let mut ck = Checker::with_budget(&self.globals, false, self.budget.clone());
        let mut ctx = Ctx::default();
        let params = check_params(&mut ck, &mut ctx, &f.params, true);
        let ret = match &params {
            Some(_) => ck.check_type(&mut ctx, &f.ret).ok(),
            None => None,
        };
        let measure = match (&ret, &f.decreases) {
            (Some(_), Some(m)) => Some(ck.check(&mut ctx, m, &vglobal(I64), Mode::Ghost, Pos::Other).ok()),
            _ => None,
        };
        let (Some(params), Some((ret, _))) = (params, ret) else {
            return Err(failed(ck.diags, f.span));
        };
        let measure = match measure {
            Some(Some(m)) => Some(m),
            Some(None) => return Err(failed(ck.diags, f.span)),
            None => None,
        };
        if !ck.diags.is_empty() {
            return Err(ck.diags);
        }
        let ty = ck.ev.eval(&[], &pis(&params, false, ret.clone()));
        if ck.member_type(f, &ty).is_err() {
            return Err(failed(ck.diags, f.span));
        }
        let retv = ck.eval(&ctx, &ret);
        ck.lent_result(&ctx, (&f.lends, &params, f.export), &retv, f.ret.span().to(f.span))?;
        let kind = match f.kind {
            FnKind::Proc => Kind::Proc { arity, group: None },
            FnKind::Total => Kind::Fn { arity, body: None, rec_arg: None, group: None },
        };
        self.within_budget(f.span)?;
        let sig = FnDecl { params, ret, decreases: measure, ..f.clone() };
        Ok(Signed { sig, ty, kind, ctx, ret: retv })
    }

    /// Declares a function by its signature, opaque, so that bodies may refer to it.
    ///
    /// The signature is kept as the declaration, unchecked: if the body fails, callers still
    /// see which parameters are `ref` (the type erases that), so the ownership checker does
    /// not report spurious errors in them. `decl()`, `decls()` and unfolding ignore an
    /// unchecked declaration.
    fn register(&mut self, s: Signed) -> Open {
        let g = Global { ty: s.ty, kind: s.kind, decl: Some(Rc::new(Decl::Fn(s.sig.clone()))), checked: false };
        self.globals.insert(s.sig.name.clone(), g);
        Open { sig: s.sig, ctx: s.ctx, ret: s.ret }
    }

    /// The body of a function that is registered. Not whether it terminates.
    fn check_body(&self, open: Open, how: Attempt) -> Result<FnDecl, Vec<Diag>> {
        let Open { sig: f, ctx, ret } = open;
        let shown = self.watch.as_ref().map(|w| w.passed.borrow().len());
        let group = how.group.clone();
        let (body, taken) = self.check_body_with(&f, ctx.clone(), &ret, None, how)?;
        if taken.is_empty() {
            return Ok(FnDecl { body, ..f });
        }
        // What `?` frees was a guess.
        let elab = FnDecl { body, ..f.clone() };
        let alive = self.alive(&elab, &taken);
        if alive.iter().all(|(k, levels)| taken.get(k) == Some(levels)) {
            return Ok(elab);
        }
        if let (Some(w), Some(n)) = (&self.watch, shown) {
            w.passed.borrow_mut().truncate(n);
        }
        // What was left out is the same as before and noted already.
        let budget = Budget::watching(STEP_LIMIT, None, None);
        let checked = self.check_body_with(&f, ctx, &ret, Some(alive), Attempt { group, ..Attempt::new(budget.clone()) });
        if budget.spent() {
            return Err(gave_up(&budget, f.span));
        }
        Ok(FnDecl { body: checked?.0, ..f })
    }

    /// What the ownership checker's walk finds alive at each `?` of `elab`, which are those of `taken`.
    fn alive(&self, elab: &FnDecl, taken: &Alive) -> Alive {
        let places: HashSet<Span> = taken.keys().map(|k| k.0).collect();
        let found = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            vow_linear::alive_at(elab, &Sigs { env: self, current: elab, seen: scope::Seen::default() }, &places)
        }));
        // `check_ownership`, which walks the same way, reports a failure.
        found.unwrap_or_default().into_iter().map(|a| ((a.span, a.names), a.levels)).collect()
    }

    /// The elaborated body of `f`, and what its `?` free: what is `alive`, or a guess.
    fn check_body_with(
        &self,
        f: &FnDecl,
        mut ctx: Ctx,
        ret: &V,
        alive: Option<Alive>,
        how: Attempt,
    ) -> Result<(TermRef, Alive), Vec<Diag>> {
        let is_proc = f.kind == FnKind::Proc;
        let mut ck = Checker::with_budget(&self.globals, is_proc, how.budget);
        // What a try says that fails is not kept.
        ck.aside = self.ownership.as_ref().map(|_| Rc::default());
        ck.quiet = how.quiet;
        ck.in_constant = f.constant;
        ck.again = how.again;
        ck.checking = Some(f.name.clone());
        ck.params = f.params.len();
        ck.states = !is_proc && matches!(**ret, Val::Eq(..));
        ck.passing.known = alive;
        ck.passing.shown = self.watch.as_ref().map(|_| Vec::new());
        ck.rec = f
            .decreases
            .clone()
            .map(|measure| Rc::new(RecInfo { name: f.name.clone(), arity: f.params.len(), measure, deep: how.deep, others: how.group }));
        // A lemma with a measure may use itself where that decreases.
        let by = how.by.or_else(|| f.decreases.clone().filter(|_| matches!(**ret, Val::Eq(..))).map(By::Measure));
        ck.induction = by.map(|by| Rc::new(Induction { name: f.name.clone(), arity: f.params.len(), by }));
        let pos = match (is_proc, f.lends.is_some()) {
            (true, false) => Pos::Stmt,
            (true, true) => Pos::LendStmt,
            (false, true) => Pos::Place,
            (false, false) => Pos::Other,
        };
        let body = ck.check(&mut ctx, &f.body, ret, Mode::Runtime, pos);
        if let (Some(w), Some(shown)) = (&self.watch, ck.passing.shown.take()) {
            w.passed.borrow_mut().extend(shown);
        }
        if body.is_err() {
            ck.show_false_fact(&ctx, &f.body, ret, &ctx.env, &f.ret);
        }
        ck.note_written(&ctx, &f.body, &ctx.env, &f.ret);
        match body {
            Ok(body) if ck.diags.is_empty() => {
                if let (Some(all), Some(aside)) = (&self.ownership, &ck.aside) {
                    all.borrow_mut().append(&mut aside.borrow_mut());
                }
                self.claims.borrow_mut().insert(f.name.clone(), ck.claims);
                Ok((body, ck.passing.taken))
            }
            _ => Err(failed(ck.diags, f.span)),
        }
    }

    /// **For the tests that compare the two ownership checkers.** An environment that accepts what only the
    /// ownership checker refuses, and gives its diagnostics to [`Env::take_ownership`]. What is in it is not
    /// checked for memory safety.
    pub fn with_ownership_aside(mut self) -> Env {
        self.ownership = Some(Rc::default());
        self
    }

    /// The diagnostics of the ownership checker since the last call. See [`Env::with_ownership_aside`].
    pub fn take_ownership(&self) -> Vec<Diag> {
        self.ownership.as_ref().map(|o| o.take()).unwrap_or_default()
    }

    /// Ownership (LANGUAGE.md 7.2).
    fn check_ownership(&self, elab: &FnDecl) -> Result<(), Vec<Diag>> {
        let own = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            vow_linear::check_fn(elab, &Sigs { env: self, current: elab, seen: scope::Seen::default() })
        }));
        match own {
            Ok(diags) if diags.is_empty() => Ok(()),
            Ok(diags) => match &self.ownership {
                Some(aside) => {
                    aside.borrow_mut().extend(once(diags));
                    Ok(())
                }
                None => Err(once(diags)),
            },
            Err(_) => Err(vec![Diag::new(E_INTERNAL, elab.span, "the ownership checker failed")]),
        }
    }

    /// `check_body`, and the parameter that a recursive function without a measure decreases.
    fn terminating(&self, open: Open, how: Attempt) -> Result<(FnDecl, Option<usize>), Vec<Diag>> {
        let elab = self.check_body(open, how)?;
        // A `decreases` function terminates by its measure instead of structurally.
        if elab.kind == FnKind::Proc || elab.decreases.is_some() {
            return Ok((elab, None));
        }
        let rec_arg = structural::find_rec_arg(&elab.name, elab.params.len(), &elab.body).map_err(|()| {
            vec![Diag::new(
                E_TERMINATION,
                elab.span,
                format!(
                    "cannot show that `{}` terminates: no parameter decreases structurally in every recursive call, or a recursive call is not fully applied",
                    elab.name
                ),
            )]
        })?;
        Ok((elab, rec_arg))
    }

    /// What the lemma `f` may be proved by induction on; nothing if it is no lemma, or says itself what decreases.
    fn inductions(&self, open: &Open) -> Vec<By> {
        let f = &open.sig;
        if f.kind != FnKind::Total || f.decreases.is_some() || !matches!(*open.ret, Val::Eq(..)) {
            return Vec::new();
        }
        Checker::new(&self.globals, false).inductions(&open.ctx, &open.ret, f.span)
    }

    /// The body of `open`. A lemma that does not check as it is is tried with proofs that use the lemma itself where one of
    /// `tries` gets smaller. It is then a recursive function like one that is written as such, with the same checks.
    fn check_proof(&self, open: &Open) -> Result<(FnDecl, Option<usize>), Vec<Diag>> {
        let mut tries = self.inductions(open);
        let first = Attempt { quiet: !tries.is_empty(), ..Attempt::new(self.budget.clone()) };
        let diags = match self.terminating(open.clone(), first) {
            Ok(checked) => return Ok(checked),
            Err(diags) if tries.is_empty() || self.budget.spent() => return Err(diags),
            Err(diags) => diags,
        };
        // Only an `auto` can do more with it.
        let failed = diags.iter().any(|d| d.code == E_AUTO_GOAL || d.code == E_AUTO_UNPROVED);
        // What is false for some values has no proof.
        let failed = failed && Checker::with_budget(&self.globals, false, self.budget.again()).false_for(&open.ctx, &open.ret).is_none();
        for by in tries.iter().filter(|_| failed) {
            let measure = match by {
                // It is checked as one that is written.
                By::Measure(m) => {
                    let mut ck = Checker::with_budget(&self.globals, false, self.budget.again());
                    let m = ck.check(&mut open.ctx.clone(), m, &vglobal(I64), Mode::Ghost, Pos::Other);
                    match m {
                        Ok(m) if ck.diags.is_empty() => Some(m),
                        _ => continue,
                    }
                }
                By::Argument(_) => None,
            };
            if measure.is_some() && self.globals.contains_key(&unfold_name(&open.sig.name)) {
                continue;
            }
            let open = Open { sig: FnDecl { decreases: measure, ..open.sig.clone() }, ..open.clone() };
            // Each has the steps of a declaration, but the searches in all of them share what a failure may cost.
            let budget = self.budget.again();
            let how = Attempt { by: Some(by.clone()), quiet: true, again: true, ..Attempt::new(budget.clone()) };
            if let (Ok(checked), false) = (self.terminating(open, how), budget.spent()) {
                return Ok(checked);
            }
        }
        // Once more for the message, with the cases of the first induction.
        let by = if failed { Some(tries.swap_remove(0)) } else { None };
        self.terminating(open.clone(), Attempt { by, again: true, ..Attempt::new(self.budget.again()) })
    }

    fn check_fn(&mut self, f: &FnDecl) -> Result<Decl, Vec<Diag>> {
        let arity = f.params.len();
        let is_proc = f.kind == FnKind::Proc;
        let lemma = f.has_unfold().then(|| unfold_name(&f.name));
        if let Some(l) = lemma.as_ref().filter(|l| self.globals.contains_key(l)) {
            return Err(vec![redeclared(l, f.span)]);
        }
        let signed = self.check_signature(f)?;
        let open = self.register(signed);
        let (elab, rec_arg) = self.check_proof(&open)?;
        let lemma = elab.has_unfold().then(|| unfold_name(&f.name));
        self.check_ownership(&elab)?;
        self.check_compile(&elab)?;
        let mut elab = self.settled(elab, &ends::Group::default())?;
        self.settle_limits(std::slice::from_mut(&mut elab))?;
        self.settle_assumed(std::slice::from_mut(&mut elab))?;
        let rc = Rc::new(Decl::Fn(elab.clone()));
        self.within_budget(f.span)?;
        if let Some(lemma) = lemma {
            // The lemma says the whole body once more, and that is a check of its own.
            let ty = self.on_own_budget(f.span, |env| env.lemma_type(&elab))?;
            let g = Global { ty, kind: Kind::Opaque, decl: Some(rc.clone()), checked: true };
            self.globals.insert(lemma.clone(), g);
            self.derived.insert(lemma);
        }
        if let Some(g) = self.globals.get_mut(&f.name) {
            if !is_proc {
                // A `decreases` function never unfolds.
                let body = if elab.decreases.is_some() { None } else { Some(elab.body.clone()) };
                g.kind = Kind::Fn { arity, body, rec_arg, group: None };
            }
            g.decl = Some(rc);
            g.checked = true;
        }
        Ok(Decl::Fn(elab))
    }

    /// The type of the lemma `f.unfold` of the checked function `f`, whose name is declared.
    fn lemma_type(&self, f: &FnDecl) -> Result<V, Vec<Diag>> {
        let ty = unfold_lemma(f);
        let mut ck = Checker::with_budget(&self.globals, false, self.budget.clone());
        let r = ck.check_type(&mut Ctx::default(), &ty);
        if r.is_err() || !ck.diags.is_empty() {
            let mut diags = vec![Diag::new(E_INTERNAL, f.span, format!("the lemma `{}` does not type-check", unfold_name(&f.name)))];
            diags.extend(ck.diags);
            return Err(diags);
        }
        let ty = ck.ev.eval(&[], &ty);
        self.within_budget(f.span)?;
        Ok(ty)
    }

    /// `f`, a function that checked, with what is known about its end (LANGUAGE.md 5.12). `group` is that of `f`, or empty.
    fn settled(&self, f: FnDecl, group: &ends::Group) -> Result<FnDecl, Vec<Diag>> {
        if f.kind == FnKind::Total {
            return Ok(f);
        }
        match ends::settle(&f, ends::endless(&self.globals, &f, group)) {
            Ok(ends) => Ok(FnDecl { ends, ..f }),
            Err(place) => {
                let said = if f.ends == Ends::Forever { "goes on only in loops that say `forever`" } else { "ends" };
                let d = Diag::new(E_ENDS, place.span, format!("cannot show that `{}` {said}: it {}", f.name, place.what));
                Err(vec![if place.hint.is_empty() { d } else { d.note(place.hint) }])
            }
        }
    }

    /// The places in the proc `name`, which checked, that may go on for ever, in their order; none if it ends.
    pub fn endless(&self, name: &str) -> Vec<Endless> {
        let Some(Decl::Fn(f)) = self.decl(name).filter(|d| d.fns().any(|f| f.kind == FnKind::Proc)) else { return Vec::new() };
        let alone = ends::Group::default();
        let group = match self.globals.get(name).map(|g| &g.kind) {
            Some(Kind::Proc { group: Some(group), .. }) => group,
            _ => &alone,
        };
        ends::endless(&self.globals, f, group)
    }

    /// `rec { .. }` (LANGUAGE.md 5.9): functions whose bodies may call every member of the group.
    ///
    /// Procs are sound for the reason a proc may call itself. A proc never unfolds and no type, proof or
    /// `fn` can call one, so its signature is only the claim "when a call returns, the result
    /// has this type". A result comes from a run with finitely many calls in it; by induction
    /// on their number each of those returned what its signature claims, because each body
    /// was checked with nothing assumed but these signatures. What needs care is that
    ///
    /// - every member is a proc, or every member is a `fn` with a measure. A `fn` that calls itself through
    ///   another one would prove anything if nothing decreased: where `f` calls `g`, from which calls lead
    ///   back to `f`, the measure of `g` at the arguments is at least 0 and less than that of `f`. An endless
    ///   chain of calls would stay on one such circle at last, so there is none. An `==` and a `?` may
    ///   call a member that nobody names, so the bodies are checked until all calls in what was made of
    ///   them were known. The second checker reads the circles from these same bodies, and finds the same.
    ///   No member unfolds, and the lemmas `f.unfold` come after all bodies;
    /// - the signatures are checked while no member is declared, so none depends on a claim
    ///   that is not established yet;
    /// - no member counts as checked before all bodies and their ownership are: a failure
    ///   leaves every member declared by its signature only, like a single failed proc.
    fn check_rec(&mut self, r: &RecDecl) -> Result<Decl, Vec<Diag>> {
        let mut names = HashSet::new();
        for f in r.members() {
            group_member(r, f).map_err(|d| vec![d])?;
            for n in std::iter::once(f.name.clone()).chain(f.has_unfold().then(|| unfold_name(&f.name))) {
                if self.globals.contains_key(&n) || !names.insert(n.clone()) {
                    return Err(vec![redeclared(&n, f.span)]);
                }
            }
        }
        let (mut signed, mut diags) = (Vec::new(), Vec::new());
        for f in r.members() {
            match self.on_own_budget(f.span, |env| env.check_signature(f)) {
                Ok(s) => signed.push(s),
                Err(ds) => diags.extend(ds),
            }
        }
        let complete = diags.is_empty();
        let open: Vec<Open> = signed.into_iter().map(|s| self.register(s)).collect();
        if !complete {
            return Err(known_after(r, once(diags)));
        }
        let measured = open.iter().filter_map(|o| Some((o.sig.name.clone(), o.sig.params.len(), o.sig.decreases.clone()?)));
        let measured: Vec<(Name, usize, TermRef)> = measured.collect();
        // Only a call that can come back needs a smaller measure. Which can is read from the bodies as they were written; but `x == y`
        // may be a call of `A.eq` and a `?` one of `H.free`, which are only there afterwards. So the bodies are checked again until
        // all measures were asked for that the calls in them need. Each time it is one more, and there are finitely many.
        let mut calls = ends::Group::new(&r.members().collect::<Vec<_>>());
        let asked = |calls: &ends::Group| -> Vec<Vec<(Name, usize, TermRef)>> {
            let others = |o: &Open| {
                let circle = if o.sig.decreases.is_some() { calls.circle(&o.sig.name) } else { HashSet::new() };
                measured.iter().filter(|(n, ..)| *n != o.sig.name && circle.contains(n)).cloned().collect()
            };
            open.iter().map(others).collect()
        };
        let mut others = asked(&calls);
        let shown = self.watch.as_ref().map_or(0, |w| w.passed.borrow().len());
        let (mut members, mut group) = loop {
            let mut members = Vec::new();
            for (o, others) in open.iter().zip(&others) {
                let checked = self.on_own_budget(o.sig.span, |env| {
                    let elab = env.check_body(o.clone(), Attempt { group: others.clone(), ..Attempt::new(env.budget.clone()) })?;
                    env.check_ownership(&elab)?;
                    Ok(elab)
                });
                match checked {
                    Ok(elab) => members.push(elab),
                    Err(ds) => diags.extend(ds),
                }
            }
            // As everybody reads it who gets the finished group.
            let group = ends::Group::new(&members.iter().collect::<Vec<_>>());
            calls.add(&group);
            if !diags.is_empty() {
                // One failed. What the others say about their end is looked at with all calls that are known.
                break (members, calls);
            }
            let now = asked(&calls);
            let many = |all: &[Vec<(Name, usize, TermRef)>]| all.iter().map(|o| o.len()).collect::<Vec<_>>();
            // There are only more calls than before, so as many are the same.
            if many(&now) == many(&others) {
                break (members, group);
            }
            others = now;
            // The next time finds the same `?` again.
            if let Some(w) = &self.watch {
                w.passed.borrow_mut().truncate(shown);
            }
        };
        for i in group.order() {
            let Some(f) = members.iter_mut().find(|f| group.is(i, &f.name)) else { continue };
            match self.settled(f.clone(), &group) {
                Ok(done) => {
                    group.settled(&done.name, done.ends);
                    *f = done;
                }
                Err(ds) => diags.extend(ds),
            }
        }
        if !diags.is_empty() {
            return Err(known_after(r, once(diags)));
        }
        self.settle_limits(&mut members).map_err(|ds| known_after(r, once(ds)))?;
        self.settle_assumed(&mut members).map_err(|ds| known_after(r, once(ds)))?;
        let mut lemmas = Vec::new();
        for elab in members.iter().filter(|f| f.has_unfold()) {
            lemmas.push(self.on_own_budget(elab.span, |env| env.lemma_type(elab))?);
        }
        let mut lemmas = lemmas.into_iter();
        let group = Rc::new(group);
        for elab in &members {
            let decl = Some(Rc::new(Decl::Fn(elab.clone())));
            if let Some(ty) = elab.has_unfold().then(|| lemmas.next()).flatten() {
                let lemma = unfold_name(&elab.name);
                self.globals.insert(lemma.clone(), Global { ty, kind: Kind::Opaque, decl: decl.clone(), checked: true });
                self.derived.insert(lemma);
            }
            if let Some(g) = self.globals.get_mut(&elab.name) {
                let (arity, group) = (elab.params.len(), Some(group.clone()));
                g.kind = match elab.kind {
                    FnKind::Proc => Kind::Proc { arity, group },
                    FnKind::Total => Kind::Fn { arity, body: None, rec_arg: None, group },
                };
                g.decl = decl;
                g.checked = true;
            }
        }
        let mut members = members.into_iter();
        match members.next() {
            Some(first) => Ok(Decl::Rec(RecDecl { first, rest: members.collect(), span: r.span })),
            None => Err(failed(Vec::new(), r.span)),
        }
    }

    fn check_extern(&mut self, e: &ExternDecl) -> Result<Decl, Vec<Diag>> {
        if e.link != Link::Builtin && e.kind != FnKind::Proc {
            return Err(vec![Diag::new(E_EXTERN_LINK, e.span, "a function implemented by the host must be a proc")]);
        }
        let mut ck = Checker::with_budget(&self.globals, false, self.budget.clone());
        let mut ctx = Ctx::default();
        let params = check_params(&mut ck, &mut ctx, &e.params, true);
        let ret = match &params {
            Some(_) => ck.check_type(&mut ctx, &e.ret).ok(),
            None => None,
        };
        let (Some(params), Some((ret, _))) = (params, ret) else {
            return Err(failed(ck.diags, e.span));
        };
        if !ck.diags.is_empty() {
            return Err(ck.diags);
        }
        let ty = ck.ev.eval(&[], &pis(&params, false, ret.clone()));
        let retv = ck.eval(&ctx, &ret);
        ck.lent_result(&ctx, (&e.lends, &params, e.link != Link::Builtin), &retv, e.ret.span())?;
        let arity = params.len();
        // Neither kind ever unfolds: a total one is a `fn` without a body. `Ev::unfold` computes the
        // length of a string literal.
        let kind = match e.kind {
            FnKind::Total => Kind::Fn { arity, body: None, rec_arg: None, group: None },
            FnKind::Proc => Kind::Proc { arity, group: None },
        };
        let elab = Decl::Extern(ExternDecl { params, ret, ..e.clone() });
        self.within_budget(e.span)?;
        let g = Global { ty, kind, decl: Some(Rc::new(elab.clone())), checked: true };
        self.globals.insert(e.name.clone(), g);
        Ok(elab)
    }

    fn check_type_const(&mut self, c: &TypeConstDecl) -> Result<Decl, Vec<Diag>> {
        let mut ck = Checker::with_budget(&self.globals, false, self.budget.clone());
        let mut ctx = Ctx::default();
        let params = check_params(&mut ck, &mut ctx, &c.params, false);
        if let Sort::Type(l) = c.sort {
            if crate::check::level_succ(l).is_none() {
                ck.diags.push(Diag::new(E_UNIVERSE_OVERFLOW, c.span, "universe level too large"));
            }
        }
        let params = match params {
            Some(p) if ck.diags.is_empty() => p,
            _ => return Err(failed(ck.diags, c.span)),
        };
        let ty = ck.ev.eval(&[], &pis(&params, false, sort_term(c.sort)));
        let elab = Decl::TypeConst(TypeConstDecl { params, ..c.clone() });
        self.within_budget(c.span)?;
        let g = Global { ty, kind: Kind::Opaque, decl: Some(Rc::new(elab.clone())), checked: true };
        self.globals.insert(c.name.clone(), g);
        Ok(elab)
    }

    fn check_data(&mut self, d: &DataDecl) -> Result<Decl, Vec<Diag>> {
        let mut diags = Vec::new();
        for (i, c) in d.ctors.iter().enumerate() {
            let full = format!("{}.{}", d.name, c.name);
            if self.globals.contains_key(full.as_str()) || d.ctors[..i].iter().any(|o| o.name == c.name) {
                diags.push(redeclared(&full, c.span));
            }
        }
        if !diags.is_empty() {
            return Err(diags);
        }
        // Header.
        let mut ck = Checker::with_budget(&self.globals, false, self.budget.clone());
        let mut ctx = Ctx::default();
        let params = check_params(&mut ck, &mut ctx, &d.params, false);
        if let Sort::Type(l) = d.sort {
            if crate::check::level_succ(l).is_none() {
                ck.diags.push(Diag::new(E_UNIVERSE_OVERFLOW, d.span, "universe level too large"));
            }
        }
        let params = match params {
            Some(p) if ck.diags.is_empty() => p,
            _ => return Err(failed(ck.diags, d.span)),
        };
        let lvl = level(d.sort);
        let ty = ck.ev.eval(&[], &pis(&params, false, sort_term(d.sort)));
        let np = params.len();
        // Register the type by its header, opaque and without constructors, so fields may
        // mention it. If a constructor fails it stays that way.
        self.within_budget(d.span)?;
        let g = Global { ty, kind: Kind::Opaque, decl: None, checked: false };
        self.globals.insert(d.name.clone(), g);
        // Constructors.
        let former = |n: &str| globals::former(&self.globals, n);
        let positive = structural::Fields { data: &d.name, nparams: np, former: &former };
        let mut ck = Checker::with_budget(&self.globals, false, self.budget.clone());
        let mut ctors = Vec::new();
        let mut ends = Vec::new();
        for (at, c) in d.ctors.iter().enumerate() {
            let mut cctx = ctx.clone();
            let mut fields = Vec::new();
            for (i, f) in c.fields.iter().enumerate() {
                let Ok((e, k)) = ck.check_type(&mut cctx, &f.ty) else { break };
                // The type as it was understood, which is what everything after this sees: a type
                // that was left out, as in `let y = x`, is written out in it.
                if !positive.positive(&e, i) {
                    let msg = format!("`{}` may not occur here in its own constructor", d.name);
                    let mut diag = Diag::new(E_POSITIVITY, f.ty.span(), msg);
                    diag.notes.push(format!(
                        "applied to its parameters in order, `{}` may be the whole type of a field, an element of a \
                         `vec.Vec`, or an argument of a type that only contains values of it, as `list.List` does",
                        d.name
                    ));
                    diag.notes.push("a function over it, or a type with a proof about such a value, does more than contain it".into());
                    ck.diags.push(diag);
                    break;
                }
                if level(k) > lvl {
                    ck.diags.push(Diag::new(
                        E_FIELD_UNIVERSE,
                        f.ty.span(),
                        format!("field `{}` lives in {} but `{}` is in {}", f.name, sort_name(k), d.name, sort_name(d.sort)),
                    ));
                    break;
                }
                let Ok(mult) = ck.binder_mult(f.mult, k, false, f.span) else { break };
                if mult == Mult::Linear && d.sort != Sort::Own {
                    ck.diags.push(Diag::new(
                        E_LINEAR_FIELD,
                        f.ty.span(),
                        format!(
                            "field `{}` has a linear type but `{}` is in {}; only a data type of sort Own may own linear values (a ghost field may mention one)",
                            f.name,
                            d.name,
                            sort_name(d.sort)
                        ),
                    ));
                    break;
                }
                let v = ck.eval(&cctx, &e);
                cctx.push_var(f.name.clone(), mult, v);
                if mult != Mult::Ghost && ck.diags.is_empty() && !refine::is_refinement(d) {
                    ends.extend(ck.ends_of_field(&mut cctx, &e).map(|of| narrow::between(at, i, of)));
                }
                fields.push(Param { mult, ty: e, ..f.clone() });
            }
            let c = CtorDecl { fields, ..c.clone() };
            if ck.diags.is_empty() && c.fields.len() == d.ctors[0].fields.len() && refine::is_refinement(d) {
                ends.extend(ck.ends_of(&mut cctx, &c).map(|of| narrow::between(at, 0, of)));
            }
            ctors.push(c);
        }
        if !ck.diags.is_empty() {
            return Err(ck.diags);
        }
        let elab = DataDecl { params, ctors, ends, ..d.clone() };
        // `D(params)` under the parameters and `k` fields.
        let self_ty = |k: usize| (0..np).fold(global(&d.name), |t, j| app(t, var(u32::try_from(k + np - 1 - j).unwrap_or(u32::MAX))));
        let ctor_tys: Vec<_> = elab
            .ctors
            .iter()
            .map(|c| {
                let t = pis(&elab.params, true, pis(&c.fields, false, self_ty(c.fields.len())));
                ck.ev.eval(&[], &t)
            })
            .collect();
        let carried = structural::carried(&elab, &former);
        let rc = Rc::new(Decl::Data(elab.clone()));
        self.within_budget(d.span)?;
        for (at, (c, ty)) in elab.ctors.iter().zip(ctor_tys).enumerate() {
            let kind = Kind::Ctor { data: d.name.clone(), bare: c.name.clone(), at, params: np, fields: c.fields.len() };
            let name: Name = format!("{}.{}", d.name, c.name).into();
            self.globals.insert(name, Global { ty, kind, decl: Some(rc.clone()), checked: true });
        }
        if let Some(g) = self.globals.get_mut(&d.name) {
            g.kind = Kind::Data { params: np, carried };
            g.decl = Some(rc);
            g.checked = true;
        }
        Ok(Decl::Data(elab))
    }
}
