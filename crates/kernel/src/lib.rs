//! The trusted kernel of Vow: a bidirectional dependent type checker for the core terms
//! of `docs/LANGUAGE.md` sections 5 to 8 and 11, with normalisation by evaluation.
//!
//! Module map:
//! - `value`: values, evaluation, quotation and conversion (NbE);
//! - `check`: the bidirectional checker with modes, proc placement, loops, `auto` and
//!   `decreases` obligations;
//! - `auto`: translation of normal forms into the facts of the arithmetic solver;
//! - `place`: borrowing a part of a value, and field access;
//! - `procs`: functions with effects as arguments;
//! - `signature`: what a diagnostic about a call says of the function;
//! - `look`: what the checker knows at a place in the text, for editors;
//! - `structural`: termination and positivity;
//! - `pretty`, `hash`, `codes`: printing, hashing and diagnostic codes;
//! - `stack`: every public entry point runs on a thread with a large stack.

mod assume;
mod auto;
mod check;
pub mod codes;
mod globals;
mod hash;
mod laws;
mod look;
mod place;
mod pretty;
mod procs;
mod rest;
mod signature;
mod stack;
mod structural;
mod term_util;
mod value;

use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use vow_core::builtins::*;
use vow_core::{
    AxiomDecl, CtorDecl, DataDecl, Decl, Diag, ExternDecl, FnDecl, FnKind, Link, Mult, Name, Param, Sort, Span, Term,
    TermRef, TypeConstDecl,
};

use check::{level, Checker, Ctx, Mode, Pos, RecInfo};
use codes::*;
use globals::{Global, Globals, Kind, Op};
use term_util::{app, global, mk, pi, pis, var};
use value::{vglobal, vvar, Budget, Ev, Val, V, STEP_LIMIT};

pub use auto::facts as arith_facts;
pub use hash::{decl_hash, deps, sha256, KERNEL_VERSION};
pub use look::{Look, Shown, Variable};
pub use pretty::pretty;
pub use stack::with_big_stack;

/// The checked declarations so far. A clone shares the terms, so it costs one table.
#[derive(Clone)]
pub struct Env {
    globals: Globals,
    axioms: Vec<Name>,
    /// Names the kernel declared itself: the `f.unfold` lemma of each `decreases` function.
    derived: HashSet<Name>,
    tainted: bool,
    /// The work left to the declaration being checked (`value::Budget`).
    budget: Rc<Budget>,
    /// The place that [`Env::look`] looks at; `None` in every other environment.
    watch: Option<Rc<look::Watch>>,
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
    vec![Diag::new(E_GAVE_UP, span, msg)]
}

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
}

impl vow_linear::Signatures for Sigs<'_> {
    fn params(&self, global: &str) -> Option<Vec<Mult>> {
        if *self.current.name == *global {
            return Some(self.current.params.iter().map(|p| p.mult).collect());
        }
        self.env.param_mults(global)
    }

    fn field(&self, ctor: &str, index: usize) -> Option<Param> {
        let g = self.env.globals.get(ctor)?;
        let (Kind::Ctor { bare, .. }, Some(Decl::Data(d))) = (&g.kind, g.decl.as_deref()) else { return None };
        d.ctors.iter().find(|c| c.name == *bare)?.fields.get(index).cloned()
    }

    fn projection(&self, global: &str) -> bool {
        let ck = Checker::with_budget(&self.env.globals, false, self.env.budget.clone());
        ck.projection(global).is_some()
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

/// A variable of the context given to [`Env::normalize_in`], its type and definition in
/// scope of the ones before it.
pub struct Binding {
    pub name: Name,
    pub ty: TermRef,
    pub def: Option<TermRef>,
}

impl Env {
    /// An environment containing the builtins of LANGUAGE.md section 5.2.
    pub fn new() -> Env {
        let mut env = Env { globals: HashMap::new(), axioms: Vec::new(), derived: HashSet::new(), tainted: false, budget: Budget::new(STEP_LIMIT), watch: None };
        let i64g = Global { ty: Rc::new(Val::Type(0)), kind: Kind::Opaque, decl: None, checked: true };
        env.globals.insert(I64.into(), i64g);
        // `proc : (T: Own) -> Type(0)`, about which nothing else is known.
        let own = mk(Term::Own { span: Span::NONE });
        let ty = Ev::new(&env.globals).eval(&[], &pi(Mult::Many, "T", own, mk(Term::Type { level: 0, span: Span::NONE })));
        env.globals.insert(PROC.into(), Global { ty, kind: Kind::Opaque, decl: None, checked: true });
        let ctor = |name: &str| CtorDecl { name: name.into(), fields: Vec::new(), span: Span::NONE };
        for (name, ctors) in [(BOOL, vec![ctor("true"), ctor("false")]), (UNIT, vec![ctor("unit")])] {
            let d = DataDecl { name: name.into(), params: Vec::new(), sort: Sort::Type(0), ctors, span: Span::NONE };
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
        ];
        for (name, op, ty) in ops {
            let ty = Ev::new(&env.globals).eval(&[], &ty);
            env.globals.insert(name.into(), Global { ty, kind: Kind::Builtin(op), decl: None, checked: true });
        }
        let print = pi(Mult::Many, "x", i64t(), global(UNIT));
        let ty = Ev::new(&env.globals).eval(&[], &print);
        let g = Global { ty, kind: Kind::Proc { arity: 1 }, decl: None, checked: true };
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
        stack::on_big_stack(|| self.check_decl_here(decl))
    }

    fn check_decl_here(&mut self, decl: &Decl) -> Result<Decl, Vec<Diag>> {
        self.budget = Budget::watching(STEP_LIMIT, self.watch.clone());
        let deepest = hash::decl_terms(decl).into_iter().map(stack::nesting).max().unwrap_or(0);
        let r = if deepest > stack::MAX_NESTING {
            let msg = format!("terms nested {deepest} deep; the kernel supports {}", stack::MAX_NESTING);
            Err(vec![Diag::new(E_TOO_DEEP, decl.span(), msg)])
        } else if self.globals.contains_key(&**decl.name()) {
            Err(vec![redeclared(decl.name(), decl.span())])
        } else {
            match decl {
                Decl::Data(d) => self.check_data(d),
                Decl::Fn(f) => self.check_fn(f),
                Decl::Axiom(a) => self.check_axiom(a),
                Decl::Extern(e) => self.check_extern(e),
                Decl::TypeConst(c) => self.check_type_const(c),
            }
        };
        // Running out is always a rejection, whatever the checker concluded from the
        // ill-formed values it was handed once the budget was spent. (Nothing is
        // registered as checked after that point: see `within_budget`.)
        let r = if self.budget.spent() { Err(gave_up(&self.budget, decl.span())) } else { r };
        if r.is_err() {
            self.tainted = true;
        }
        r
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

    /// Whether any declaration failed to check.
    pub fn has_errors(&self) -> bool {
        self.tainted
    }

    /// The elaborated declaration of a checked global, by its global name. For a
    /// constructor name such as `Nat.succ` this returns the data declaration, and for the
    /// lemma `f.unfold` of a `decreases` function the declaration of `f`. Primitive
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
        self.globals.get(name).is_some_and(|g| g.checked)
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
        self.axioms.clone()
    }

    /// Whether `name` was declared by the kernel itself rather than by a declaration: the
    /// lemma `f.unfold` of a function `f` with a `decreases` measure, which is proved by
    /// the well-founded recursion the kernel checked, not assumed.
    pub fn is_derived(&self, name: &str) -> bool {
        self.derived.contains(name)
    }

    /// Every declaration that checked completely, once each (not once per constructor or
    /// derived lemma), sorted by name. Read only: lowering uses it to find `export`s and
    /// `extern`s that `main` does not reach.
    pub fn decls(&self) -> Vec<&Decl> {
        let mut out: Vec<&Decl> = self
            .globals
            .iter()
            .filter(|(name, g)| g.checked && g.decl.as_ref().is_some_and(|d| **d.name() == ***name))
            .filter_map(|(_, g)| g.decl.as_deref())
            .collect();
        out.sort_by(|a, b| a.name().cmp(b.name()));
        out
    }

    /// The parameter multiplicities of a global function, extern, builtin or constructor,
    /// as the ownership checker sees them.
    fn param_mults(&self, name: &str) -> Option<Vec<Mult>> {
        let g = self.globals.get(name)?;
        let of = |ps: &[Param]| ps.iter().map(|p| p.mult).collect::<Vec<_>>();
        if self.derived.contains(name) {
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
            (Kind::Fn { arity, .. } | Kind::Proc { arity }, None) => pi_mults(&Ev::new(&self.globals), &g.ty, *arity),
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
        self.axioms.push(a.name.clone());
        Ok(elab)
    }

    fn check_fn(&mut self, f: &FnDecl) -> Result<Decl, Vec<Diag>> {
        let arity = f.params.len();
        let is_proc = f.kind == FnKind::Proc;
        if f.decreases.is_some() && is_proc {
            return Err(vec![Diag::new(E_DECREASES, f.span, "only a fn may have a `decreases` measure")]);
        }
        let lemma = f.decreases.as_ref().map(|_| unfold_name(&f.name));
        if let Some(l) = lemma.as_ref().filter(|l| self.globals.contains_key(&***l)) {
            return Err(vec![redeclared(l, f.span)]);
        }
        // Signature, and the measure in scope of the parameters. The function is not
        // declared yet, so neither may mention it.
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
        let retv = ck.eval(&ctx, &ret);
        // Register the name by its signature, opaque, so the body may refer to it.
        let kind = if is_proc { Kind::Proc { arity } } else { Kind::Fn { arity, body: None, rec_arg: None } };
        let sig = FnDecl { params, ret, decreases: measure.clone(), ..f.clone() };
        // The signature is kept as the declaration, unchecked: if the body fails, callers
        // still see which parameters are `ref` (the type erases that), so the ownership
        // checker does not report spurious errors in them. `decl()`, `decls()` and
        // unfolding ignore an unchecked declaration.
        self.within_budget(f.span)?;
        let g = Global { ty, kind, decl: Some(Rc::new(Decl::Fn(sig.clone()))), checked: false };
        self.globals.insert(f.name.clone(), g);
        // Body.
        let mut ck = Checker::with_budget(&self.globals, is_proc, self.budget.clone());
        ck.rec = measure.map(|measure| Rc::new(RecInfo { name: f.name.clone(), arity, measure }));
        let pos = if is_proc { Pos::Stmt } else { Pos::Other };
        let body = ck.check(&mut ctx, &f.body, &retv, Mode::Runtime, pos);
        if body.is_err() {
            ck.show_false_fact(&ctx, &f.body, &retv, &ctx.env, &sig.ret);
        }
        let body = match body {
            Ok(b) if ck.diags.is_empty() => b,
            _ => return Err(failed(ck.diags, f.span)),
        };
        // A `decreases` function terminates by its measure instead of structurally.
        let rec_arg = if is_proc || lemma.is_some() {
            None
        } else {
            match structural::find_rec_arg(&f.name, arity, &body) {
                Ok(r) => r,
                Err(()) => {
                    return Err(vec![Diag::new(
                        E_TERMINATION,
                        f.span,
                        format!(
                            "cannot show that `{}` terminates: no parameter decreases structurally in every recursive call, or a recursive call is not fully applied",
                            f.name
                        ),
                    )])
                }
            }
        };
        let elab = FnDecl { body: body.clone(), ..sig };
        // Ownership (LANGUAGE.md 7.2).
        let own = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            vow_linear::check_decl(&Decl::Fn(elab.clone()), &Sigs { env: self, current: &elab })
        }));
        match own {
            Ok(diags) if diags.is_empty() => {}
            Ok(diags) => return Err(once(diags)),
            Err(_) => return Err(vec![Diag::new(E_INTERNAL, f.span, "the ownership checker failed")]),
        }
        let rc = Rc::new(Decl::Fn(elab.clone()));
        self.within_budget(f.span)?;
        if let Some(lemma) = lemma {
            let ty = unfold_lemma(&elab);
            let mut ck = Checker::with_budget(&self.globals, false, self.budget.clone());
            let r = ck.check_type(&mut Ctx::default(), &ty);
            if r.is_err() || !ck.diags.is_empty() {
                let mut diags = vec![Diag::new(E_INTERNAL, f.span, format!("the lemma `{lemma}` does not type-check"))];
                diags.extend(ck.diags);
                return Err(diags);
            }
            let ty = ck.ev.eval(&[], &ty);
            self.within_budget(f.span)?;
            let g = Global { ty, kind: Kind::Opaque, decl: Some(rc.clone()), checked: true };
            self.globals.insert(lemma.clone(), g);
            self.derived.insert(lemma);
        }
        if let Some(g) = self.globals.get_mut(&f.name) {
            if !is_proc {
                // A `decreases` function never unfolds.
                let body = if f.decreases.is_some() { None } else { Some(body) };
                g.kind = Kind::Fn { arity, body, rec_arg };
            }
            g.decl = Some(rc);
            g.checked = true;
        }
        Ok(Decl::Fn(elab))
    }

    fn check_extern(&mut self, e: &ExternDecl) -> Result<Decl, Vec<Diag>> {
        if matches!(e.link, Link::Import { .. }) && e.kind != FnKind::Proc {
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
        let arity = params.len();
        // Neither kind ever unfolds: a total one is a `fn` without a body.
        let kind = match e.kind {
            FnKind::Total => Kind::Fn { arity, body: None, rec_arg: None },
            FnKind::Proc => Kind::Proc { arity },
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
        // The builtin type, not a declaration of the program that has its name.
        let is_vec = |n: &str| n == VEC && matches!(self.globals.get(n).and_then(|g| g.decl.as_deref()), Some(Decl::TypeConst(_)));
        let mut ck = Checker::with_budget(&self.globals, false, self.budget.clone());
        let mut ctors = Vec::new();
        for c in &d.ctors {
            let mut cctx = ctx.clone();
            let mut fields = Vec::new();
            for (i, f) in c.fields.iter().enumerate() {
                if !structural::positive(&f.ty, &d.name, np, i, &is_vec) {
                    ck.diags.push(Diag::new(
                        E_POSITIVITY,
                        f.ty.span(),
                        format!(
                            "`{}` may occur in its own constructors only as the whole type of a field, applied to its parameters in order, or as the element type of a `vec.Vec` that is the type of a field",
                            d.name
                        ),
                    ));
                    break;
                }
                let Ok((e, k)) = ck.check_type(&mut cctx, &f.ty) else { break };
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
                fields.push(Param { mult, ty: e, ..f.clone() });
            }
            ctors.push(CtorDecl { fields, ..c.clone() });
        }
        if !ck.diags.is_empty() {
            return Err(ck.diags);
        }
        let elab = DataDecl { params, ctors, ..d.clone() };
        // `D(params)` under the parameters and `k` fields.
        let self_ty = |k: usize| {
            (0..np).fold(global(&d.name), |t, j| {
                app(t, var(u32::try_from(k + np - 1 - j).unwrap_or(u32::MAX)))
            })
        };
        let ctor_tys: Vec<_> = elab
            .ctors
            .iter()
            .map(|c| {
                let t = pis(&elab.params, true, pis(&c.fields, false, self_ty(c.fields.len())));
                ck.ev.eval(&[], &t)
            })
            .collect();
        let rc = Rc::new(Decl::Data(elab.clone()));
        self.within_budget(d.span)?;
        for (c, ty) in elab.ctors.iter().zip(ctor_tys) {
            let kind = Kind::Ctor { data: d.name.clone(), bare: c.name.clone(), params: np, fields: c.fields.len() };
            let name: Name = format!("{}.{}", d.name, c.name).into();
            self.globals.insert(name, Global { ty, kind, decl: Some(rc.clone()), checked: true });
        }
        if let Some(g) = self.globals.get_mut(&d.name) {
            g.kind = Kind::Data { params: np };
            g.decl = Some(rc);
            g.checked = true;
        }
        Ok(Decl::Data(elab))
    }
}
