//! An independent second checker for Vow's kernel output.
//!
//! [`Rechecker::add`] takes declarations *as the kernel returns them* (fully elaborated:
//! every `Let.ty`, `Match.scrut_ty`, `Match.motive` and `Arm.mults` filled in, every
//! binder multiplicity final) and re-verifies them, in dependency order, against
//! `docs/LANGUAGE.md` sections 5 to 8. It was written from the specification,
//! not from the kernel's algorithms, and deliberately differs in design:
//!
//! - terms stay de Bruijn trees ([`vow_core::Term`]); reduction is weak-head reduction by
//!   explicit substitution (no values, closures or quotation);
//! - definitional equality is an *untyped* conversion check on weak-head normal forms,
//!   with eta for functions (both lambdas and under-applied unfoldable `fn`s);
//! - it is a pure checker: it never fills anything in, and a missing or wrong annotation
//!   is an error (`E2621`, `E2634`, `E2618`) rather than something to recompute;
//! - positivity, structural recursion, universes and the arithmetic-fact translation are
//!   written from the spec text.
//!
//! # What is re-checked
//!
//! - Typing of every declaration: universes without cumulativity (`Type(n) : Type(n+1)`,
//!   `Own : Type(1)`, Pi at the maximum level with `Own` as level 0), Pi, lambda,
//!   application, `let` (transparent, or opaque when its value calls a proc or runs a
//!   loop), `i64` literals and primitives (computed on literals, wrapping, `div`/`rem`
//!   by zero stuck), strings, `Eq`/`refl`/`Eq.elim` (motive into `Type(k)` or `Own`),
//!   `match` with motive, coverage, field binders and the `with` equation.
//! - Data types: parameters, field universes (`k <= n`, `Own` as 0), no non-ghost linear
//!   field outside a data type of sort `Own`, strict positivity checked syntactically.
//! - Modes: ghost variables unused at run time; every type, motive, ghost argument,
//!   ghost let value, ghost loop variable and the special forms' type/proof parts in
//!   ghost mode; no proc in ghost mode or in a `fn` body; proc calls saturated and only
//!   in the statement positions of 5.7; loops only there in a proc body; `continue` and
//!   `break` only in loop tail positions with every loop tail one of them (6.6).
//! - Groups `rec { .. }`: all procs, or all `fn`s with a measure; the signatures and measures checked before any member is
//!   declared, and at each call of a member its measure smaller than that of the caller.
//! - Termination: structural recursion on a parameter (first parameter that works);
//!   `decreases` measures (type `i64`, every recursive occurrence a full call whose two
//!   obligations `m' < m` and `0 <= m'` the solver proves from the facts in scope); such
//!   functions never unfold, and `f.unfold : (ghost params) -> Eq(R, f(params), body)` is
//!   declared beside them after checking that it is a type.
//! - `auto`: the goal and hypotheses are translated by this crate's own code into solver
//!   facts (LANGUAGE.md 8.1): first in shorter forms that are equal to the normal forms by
//!   definition, then in normal form (`facts.rs`). `vow_arith::certificate` gives a proof with
//!   every step of it, and `certificate.rs` follows the steps with code of its own.
//! - Multiplicities (7.1): every non-ghost binder (parameter, Pi, lambda, let, field,
//!   loop variable, arm binder) is `linear` when its type has sort `Own`, and only then or
//!   when that sort is `Type(0)`; `ref` only on parameters of functions, function types and
//!   lambdas, of linear type; arm binders take the field's multiplicity (`ref` for a linear
//!   field when the match borrows, `many` for a field whose type may be copied in this
//!   instance).
//! - `Type(0)` stands for `Own` where a term is checked against `Own` (LANGUAGE.md 7.1).
//! - Places (docs/LANGUAGE.md 7.3): a projection gives a linear value only as a `ref`
//!   argument or as what is matched on, and a match is marked as borrowing when that is a
//!   place (`E2650`, `E2651`).
//! - The marks of `par let` and `spawn` (docs/THREADS.md): complete calls, a spawned proc
//!   that owns its arguments (`E2538`). A branch is checked in the context without the
//!   results of the branches before it.
//! - Ownership (7.2 to 7.4 and docs/THREADS.md 1 and 2; own.rs, `E41xx`): what is linear is
//!   consumed once on every path, what is borrowed is not consumed, a borrow does not outlive
//!   what it borrows, and nothing is borrowed and consumed by one call or `par let`.
//! - Holes are rejected; `builtin`/`extern` declarations and axioms are accepted as
//!   assumptions and listed by [`Rechecker::assumptions`]; `extern fn` is rejected.
//!
//! # What is not re-checked
//!
//! - Which file a `builtin` declaration comes from (only the standard library may write
//!   them), `export` signatures (9.4), and every lowering/runtime rule (E3xxx).
//! - Anything that runs out of the reduction budget or the nesting limit: that is
//!   reported as `E2691`/`E2690`, which means *not verified*, never accepted.
//!
//! A failed declaration is not added. Primitive builtins (`i64`, `Bool`, `Unit`, the
//! `i64.*` operations and `io.print_i64`) are part of [`Rechecker::new`] and are not
//! listed as assumptions; they are fixed by section 5.2. [`Rechecker::assume`] registers
//! a declaration accepted earlier (by a proof cache entry both checkers verified) without
//! checking it, leaving the state `add` would.

mod body;
mod by;
mod cases;
#[doc(hidden)]
pub mod certificate;
mod check;
mod chosen;
pub mod codes;
mod compile;
mod computed;
mod decide;
#[doc(hidden)]
pub use decide::certificates_from;
mod ends;
mod env;
mod eval;
mod facts;
mod foreign;
mod forms;
/// What an `e?` frees.
pub mod freeing;
mod given;
mod hidden;
mod interfaces;
mod kept;
mod known;
mod machine;
mod made;
mod member;
mod narrow;
mod normal;
#[doc(hidden)]
pub mod numbers;
mod own;
mod par;
mod place;
#[doc(hidden)]
pub mod print;
mod procs;
mod question;
mod read;
mod shown;
mod single;
pub mod statement;
mod termination;
mod text;
mod wide;

use std::rc::Rc;

use vow_core::builtins::*;
use vow_core::later::Later;
use vow_core::written::Reasons;
use vow_core::{
    AxiomDecl, CtorDecl, DataDecl, Decl, Diag, Ends, ExternDecl, FnDecl, FnKind, Lends, Link, Mult, Name, Param, RecDecl, Sort, Span, Term,
    TermRef, TypeConstDecl,
};

use check::{Checker, Mode, Pos, Rec};
use codes::*;
use env::*;
use machine::{Ctx, Machine, R};

/// Deepest term nesting accepted in a declaration.
pub const MAX_NESTING: usize = 20_000;
/// Reduction steps allowed per declaration before giving up.
pub const FUEL: u64 = 40_000_000;
const STACK_SIZE: usize = vow_core::stack::STACK_SIZE;

/// The declarations re-verified so far. Cloning is cheap (terms are shared), so a
/// checker loaded with the standard library can be reused for several programs.
#[derive(Clone)]
pub struct Rechecker {
    core: Core,
}

thread_local! {
    /// The thread with a large stack that runs the checks of every rechecker used from
    /// this thread, started on first use and stopped when this thread ends.
    static WORKER: std::cell::RefCell<Option<Worker>> = const { std::cell::RefCell::new(None) };
}

#[derive(Clone)]
struct Core {
    globals: Globals,
    /// Each with the number of those that [`Rechecker::assume_later`] had given when it was declared.
    assumptions: Vec<(usize, Name)>,
    /// How many steps the body of the last function took.
    steps: std::sync::Arc<std::sync::atomic::AtomicU64>,
}

impl Default for Rechecker {
    fn default() -> Self {
        Rechecker::new()
    }
}

/// A value handed to the worker thread and back.
struct Carry<T>(T);
// SAFETY: a `Carry` crosses to the worker only inside `Worker::run`, which blocks the
// calling thread until the worker has finished with it and answered; the `Rc`s it
// reaches are therefore never touched by two threads at once, and the channel
// operations order every access.
unsafe impl<T> Send for Carry<T> {}

type Answer = Result<(), Vec<Diag>>;
/// The rechecker state, the declaration, and whether to assume it (`true`) or check it.
type Job = Carry<(*mut Core, *const Decl, bool)>;

/// Assumes or checks `decl` on this thread, whose stack is large. A panic is an answer, too:
/// not verified.
fn answer(core: &mut Core, decl: &Decl, assume: bool) -> Answer {
    std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        if assume { core.assume_here(decl) } else { core.add_here(decl) }.map_err(|d| vec![d])
    }))
    .unwrap_or_else(|_| Err(vec![Diag::new(E_INTERNAL, decl.span(), "the rechecker panicked; not verified")]))
}

/// One long-lived thread with a large stack per calling thread that has none, so that deep
/// recursion is safe and no thread is started per declaration or per rechecker.
struct Worker {
    jobs: Option<std::sync::mpsc::Sender<Job>>,
    answers: std::sync::mpsc::Receiver<Carry<Answer>>,
    handle: Option<std::thread::JoinHandle<()>>,
}

impl Worker {
    fn start() -> Option<Worker> {
        let (jtx, jrx) = std::sync::mpsc::channel::<Job>();
        let (atx, arx) = std::sync::mpsc::channel::<Carry<Answer>>();
        let handle = std::thread::Builder::new()
            .name("vow-recheck".into())
            .stack_size(STACK_SIZE)
            .spawn(move || {
                while let Ok(job) = jrx.recv() {
                    let (core, decl, assume) = job.0;
                    // SAFETY: see `Carry`; both pointers come from live borrows held by
                    // the caller blocked in `run`.
                    let (core, decl) = unsafe { (&mut *core, &*decl) };
                    if atx.send(Carry(answer(core, decl, assume))).is_err() {
                        break;
                    }
                }
            })
            .ok()?;
        Some(Worker { jobs: Some(jtx), answers: arx, handle: Some(handle) })
    }

    fn run(&mut self, core: &mut Core, decl: &Decl, assume: bool) -> Answer {
        let span = decl.span();
        let lost = || Err(vec![Diag::new(E_INTERNAL, span, "the rechecker thread stopped; not verified")]);
        let Some(jobs) = &self.jobs else { return lost() };
        if jobs.send(Carry((core as *mut Core, decl as *const Decl, assume))).is_err() {
            return lost();
        }
        // Blocks until the worker is done with `core` and `decl`.
        match self.answers.recv() {
            Ok(a) => a.0,
            Err(_) => lost(),
        }
    }
}

impl Drop for Worker {
    fn drop(&mut self) {
        self.jobs = None;
        if let Some(h) = self.handle.take() {
            let _ = h.join();
        }
    }
}

fn decl_terms(d: &Decl) -> Vec<&Term> {
    let mut out: Vec<&Term> = Vec::new();
    fn ps<'a>(ps: &'a [Param], out: &mut Vec<&'a Term>) {
        out.extend(ps.iter().map(|p| &*p.ty));
    }
    match d {
        Decl::Data(d) => {
            ps(&d.params, &mut out);
            for c in &d.ctors {
                ps(&c.fields, &mut out);
            }
        }
        Decl::Fn(_) | Decl::Rec(_) => {
            for f in d.fns() {
                ps(&f.params, &mut out);
                out.push(&f.ret);
                out.push(&f.body);
                out.extend(f.decreases.as_deref());
            }
        }
        Decl::Axiom(a) => out.push(&a.ty),
        Decl::Extern(e) => {
            ps(&e.params, &mut out);
            out.push(&e.ret);
        }
        Decl::TypeConst(c) => ps(&c.params, &mut out),
    }
    out
}

fn err<T>(code: &'static str, span: Span, msg: impl Into<String>) -> R<T> {
    Err(Diag::new(code, span, msg))
}

impl Rechecker {
    /// The builtins of LANGUAGE.md 5.2.
    pub fn new() -> Self {
        Rechecker { core: Core::new() }
    }

    /// From here on this rechecker notes why each `auto` that it accepts holds, for [`Rechecker::reasons`].
    pub fn note_reasons(&mut self) {
        self.core.globals.reasons = Some(Default::default());
    }

    /// The reasons that were noted so far. The addresses in them are those of terms in the declarations that [`Rechecker::add`] was given.
    pub fn reasons(&mut self) -> Reasons {
        self.core.globals.reasons.as_ref().map(|r| r.take()).unwrap_or_default()
    }

    /// How many steps the body of the last function took, for tests.
    #[doc(hidden)]
    pub fn steps(&self) -> u64 {
        self.core.steps.load(std::sync::atomic::Ordering::Relaxed)
    }

    /// Checks one elaborated declaration against those already added. On success it is
    /// added (with its constructors, or its derived `f.unfold` lemma).
    pub fn add(&mut self, decl: &Decl) -> Result<(), Vec<Diag>> {
        self.on_big_stack(decl, false)
    }

    /// **Trusted.** Registers `elaborated` without checking it: the analogue of the
    /// kernel's `Env::assume_decl`, for a declaration this checker accepted earlier (for
    /// example one a proof cache stored after both checkers verified it). Afterwards the
    /// rechecker is in the state a successful [`Rechecker::add`] would have left it in:
    /// the declaration is declared with its constructors or its derived `f.unfold` lemma,
    /// a recursive `fn` unfolds on the same structurally decreasing parameter, and axioms,
    /// builtins and externs are listed by [`Rechecker::assumptions`]. Its argument is
    /// believed, so only feed it declarations this rechecker version accepted against
    /// dependencies of the same meaning. Refuses, changing nothing, a term that is not elaborated or nested
    /// too deep, a name (or constructor or lemma name) already declared, a mention of a
    /// global not declared before it, a host `extern fn`, and a recursive `fn` with no
    /// structurally decreasing parameter.
    pub fn assume(&mut self, elaborated: &Decl) -> Result<(), Vec<Diag>> {
        // Only finding the decreasing parameter of a recursive `fn` recurses over terms;
        // everything else is walked with explicit stacks, so it runs on this thread (a
        // round trip to the worker costs more than the walk).
        let recursive = matches!(elaborated, Decl::Fn(f)
            if f.kind == FnKind::Total && f.decreases.is_none() && termination::mentions(&f.body, &f.name));
        if recursive {
            return self.on_big_stack(elaborated, true);
        }
        let deepest = decl_terms(elaborated).into_iter().map(nesting).max().unwrap_or(0);
        if deepest > MAX_NESTING {
            let msg = format!("terms nested {deepest} deep; limit {MAX_NESTING}");
            return Err(vec![Diag::new(E_TOO_DEEP, elaborated.span(), msg)]);
        }
        self.core.assume_here(elaborated).map_err(|d| vec![d])
    }

    /// **Trusted.** [`Rechecker::assume`] for all declarations of `later`, each at the moment when it is first looked
    /// up. They come before everything that is declared here, so this is for a new rechecker.
    pub fn assume_later(&mut self, later: Rc<dyn Later>) {
        self.core.globals.stored(later);
    }

    /// Checks (`assume == false`) or assumes `decl` with a large stack: here if this thread
    /// has one (`vow_core::stack`, as in a compiler that made one for its whole run, which
    /// then needs no second), else on the worker thread.
    fn on_big_stack(&mut self, decl: &Decl, assume: bool) -> Result<(), Vec<Diag>> {
        let span = decl.span();
        let deepest = decl_terms(decl).into_iter().map(nesting).max().unwrap_or(0);
        if deepest > MAX_NESTING {
            return Err(vec![Diag::new(E_TOO_DEEP, span, format!("terms nested {deepest} deep; limit {MAX_NESTING}"))]);
        }
        let core = &mut self.core;
        if vow_core::stack::is_big_stack() {
            return answer(core, decl, assume);
        }
        let r = WORKER.try_with(|w| {
            let Ok(mut w) = w.try_borrow_mut() else { return None };
            if w.is_none() {
                *w = Worker::start();
            }
            Some(w.as_mut()?.run(core, decl, assume))
        });
        match r {
            Ok(Some(answer)) => answer,
            // The system gives no such thread, as under a limit on the address space: the
            // stack there is has to do, as for the kernel (`vow_core::stack`).
            _ => answer(core, decl, assume),
        }
    }

    /// Names of declarations accepted without proof (axioms, builtins, externs), in the order of the program. Those that
    /// [`Rechecker::assume_later`] gave are among them whether they were looked up or not.
    pub fn assumptions(&self) -> Vec<String> {
        let all = vow_core::later::in_order(&self.core.globals.assumed(), &self.core.assumptions);
        all.iter().map(|n| n.to_string()).collect()
    }
}

/// What `decl` declares in the environment `around`, without checks ([`Rechecker::assume`]). `None` if it is refused.
fn assumed(around: Globals, decl: &Decl) -> Option<Globals> {
    if decl_terms(decl).into_iter().any(|t| nesting(t) > MAX_NESTING) {
        return None;
    }
    let mut core = Core { globals: around, assumptions: Vec::new(), steps: Default::default() };
    core.assume_here(decl).ok()?;
    Some(core.globals)
}

/// How a function without a body reduces.
fn extern_kind(e: &ExternDecl) -> Kind {
    let is = |t: &TermRef, name: &str| matches!(&**t, Term::Global { name: n, .. } if **n == *name);
    let arity = e.params.len();
    match (e.kind, &e.params[..]) {
        (FnKind::Proc, _) => Kind::Proc { arity, body: false, ends: ends::of_extern(e) },
        (_, [s]) if &*e.name == STR_LEN && e.link == Link::Builtin && is(&s.ty, STR) && is(&e.ret, I64) => Kind::Length,
        (_, [s, i, _, _]) if &*e.name == STR_BYTE && e.link == Link::Builtin && is(&s.ty, STR) && is(&i.ty, I64) && is(&e.ret, I64) => {
            Kind::ByteAt
        }
        _ => Kind::BuiltinFn { arity },
    }
}

impl Core {
    fn new() -> Self {
        let mut rc = Core { globals: Globals::default(), assumptions: Vec::new(), steps: Default::default() };
        rc.globals.insert(
            I64.into(),
            Global { ty: sort_term(Sort::Type(0)), kind: Kind::Opaque, lends: None, assumes: Vec::new(), limits: Vec::new() },
        );
        let effect =
            Term::Pi { mult: Mult::Many, name: "_".into(), dom: sort_term(Sort::Own), cod: sort_term(Sort::Type(0)), span: Span::NONE };
        rc.globals.insert(PROC.into(), Global { ty: mk(effect), kind: Kind::Opaque, lends: None, assumes: Vec::new(), limits: Vec::new() });
        for (name, ctors) in [(BOOL, &["true", "false"][..]), (UNIT, &["unit"][..])] {
            let ctors = ctors.iter().map(|c| CtorDecl { name: (*c).into(), fields: Vec::new(), span: Span::NONE });
            let d = DataDecl {
                name: name.into(),
                params: Vec::new(),
                sort: Sort::Type(0),
                ctors: ctors.collect(),
                ends: Vec::new(),
                span: Span::NONE,
            };
            // Closed and well formed: cannot fail.
            let _ = rc.check_data(&d);
        }
        let i64t = || global(I64);
        let pi = |m: Mult, dom: TermRef, cod: TermRef| mk(Term::Pi { mult: m, name: "_".into(), dom, cod, span: Span::NONE });
        let bin = |res: &str| pi(Mult::Many, i64t(), pi(Mult::Many, i64t(), global(res)));
        let nz = mk(Term::Eq {
            ty: global(BOOL),
            lhs: apps(global(I64_EQ), &[var(0), mk(Term::Int { value: 0, span: Span::NONE })]),
            rhs: global(BOOL_FALSE),
            span: Span::NONE,
        });
        let div = pi(Mult::Many, i64t(), pi(Mult::Many, i64t(), pi(Mult::Ghost, nz, i64t())));
        let prims = [
            (I64_ADD, Prim::Add, bin(I64)),
            (I64_SUB, Prim::Sub, bin(I64)),
            (I64_MUL, Prim::Mul, bin(I64)),
            (I64_DIV, Prim::Div, div.clone()),
            (I64_REM, Prim::Rem, div),
            (I64_AND, Prim::And, bin(I64)),
            (I64_OR, Prim::Or, bin(I64)),
            (I64_XOR, Prim::Xor, bin(I64)),
            (I64_SHL, Prim::ShiftLeft, bin(I64)),
            (I64_SHR_U, Prim::ShiftRight, bin(I64)),
            (I64_SHR_S, Prim::ShiftRightSigned, bin(I64)),
            (I64_EQ, Prim::Eq, bin(BOOL)),
            (I64_LT, Prim::Lt, bin(BOOL)),
            (I64_LE, Prim::Le, bin(BOOL)),
            (I64_CTZ, Prim::TrailingZeros, pi(Mult::Many, i64t(), i64t())),
        ];
        // `i64.add_exact(a, b, fits)` has the proof `fits : i64.add_fits(a, b) = true`.
        let with_proof = |fits: &str| {
            let fits = apps(global(fits), &[var(1), var(0)]);
            let fits = mk(Term::Eq { ty: global(BOOL), lhs: fits, rhs: global(BOOL_TRUE), span: Span::NONE });
            pi(Mult::Many, i64t(), pi(Mult::Many, i64t(), pi(Mult::Ghost, fits, i64t())))
        };
        let overflowing = [
            (I64_ADD_FITS, Prim::SumFits, bin(BOOL)),
            (I64_SUB_FITS, Prim::DifferenceFits, bin(BOOL)),
            (I64_MUL_FITS, Prim::ProductFits, bin(BOOL)),
            (I64_ADD_EXACT, Prim::Same { of: I64_ADD, proof: true }, with_proof(I64_ADD_FITS)),
            (I64_SUB_EXACT, Prim::Same { of: I64_SUB, proof: true }, with_proof(I64_SUB_FITS)),
            (I64_MUL_EXACT, Prim::Same { of: I64_MUL, proof: true }, with_proof(I64_MUL_FITS)),
            (I64_ADD_OR_STOP, Prim::Same { of: I64_ADD, proof: false }, bin(I64)),
            (I64_SUB_OR_STOP, Prim::Same { of: I64_SUB, proof: false }, bin(I64)),
            (I64_MUL_OR_STOP, Prim::Same { of: I64_MUL, proof: false }, bin(I64)),
        ];
        for (name, op, ty) in prims.into_iter().chain(overflowing) {
            rc.globals.insert(name.into(), Global { ty, kind: Kind::Prim(op), lends: None, assumes: Vec::new(), limits: Vec::new() });
        }
        let print = pi(Mult::Many, i64t(), global(UNIT));
        rc.globals.insert(
            IO_PRINT_I64.into(),
            Global {
                ty: print,
                kind: Kind::Proc { arity: 1, body: false, ends: Ends::Always },
                lends: None,
                assumes: Vec::new(),
                limits: Vec::new(),
            },
        );
        rc
    }

    fn add_here(&mut self, decl: &Decl) -> R<()> {
        if let Some((code, span, what)) = member::unelaborated(&self.globals, decl) {
            return err(code, if span == Span::NONE { decl.span() } else { span }, what);
        }
        if self.globals.contains_key(decl.name()) {
            return err(E_REDECLARED, decl.span(), format!("`{}` is already declared", decl.name()));
        }
        match decl {
            Decl::Data(d) => self.check_data(d),
            Decl::Fn(f) => self.check_fn(f),
            Decl::Rec(r) => self.check_rec(r),
            Decl::Axiom(a) => self.check_axiom(a),
            Decl::Extern(e) => self.check_extern(e),
            Decl::TypeConst(c) => self.check_type_const(c),
        }
    }

    fn believes(&mut self, name: &Name) {
        self.assumptions.push((self.globals.assumed_so_far(), name.clone()));
    }

    fn checker(&self, span: Span, in_proc: bool) -> Checker<'_> {
        Checker::new(Machine::new(&self.globals, FUEL, span), in_proc)
    }

    /// The sort of a declared data type or builtin type must itself be a type.
    fn sort_ok(&self, s: Sort, span: Span) -> R<()> {
        let mut ck = self.checker(span, false);
        ck.check_type(&mut Ctx::default(), &sort_term(s)).map(|_| ())
    }

    fn check_axiom(&mut self, a: &AxiomDecl) -> R<()> {
        self.checker(a.span, false).check_type(&mut Ctx::default(), &a.ty)?;
        self.globals
            .insert(a.name.clone(), Global { ty: a.ty.clone(), kind: Kind::Opaque, lends: None, assumes: Vec::new(), limits: Vec::new() });
        self.believes(&a.name);
        Ok(())
    }

    fn check_type_const(&mut self, c: &TypeConstDecl) -> R<()> {
        self.sort_ok(c.sort, c.span)?;
        params(&mut self.checker(c.span, false), &mut Ctx::default(), &c.params, false)?;
        let ty = pis(&c.params, false, sort_term(c.sort));
        self.globals.insert(c.name.clone(), Global { ty, kind: Kind::BuiltinType, lends: None, assumes: Vec::new(), limits: Vec::new() });
        self.believes(&c.name);
        Ok(())
    }

    fn check_extern(&mut self, e: &ExternDecl) -> R<()> {
        if e.link != Link::Builtin && e.kind != FnKind::Proc {
            return err(E_EXTERN_FN, e.span, "a function implemented by the host must be a proc");
        }
        {
            let mut ck = self.checker(e.span, false);
            let mut ctx = Ctx::default();
            params(&mut ck, &mut ctx, &e.params, true)?;
            let sort = ck.check_type(&mut ctx, &e.ret)?;
            lent_result(&e.lends, &e.params, sort, e.link != Link::Builtin, e.span)?;
        }
        let kind = extern_kind(e);
        self.globals.insert(
            e.name.clone(),
            Global { ty: pis(&e.params, false, e.ret.clone()), kind, lends: e.lends.clone(), assumes: Vec::new(), limits: Vec::new() },
        );
        self.believes(&e.name);
        Ok(())
    }

    fn check_data(&mut self, d: &DataDecl) -> R<()> {
        let ctor_names: Vec<String> = d.ctors.iter().map(|c| format!("{}.{}", d.name, c.name)).collect();
        for (i, n) in ctor_names.iter().enumerate() {
            if self.globals.contains_key(n) || ctor_names[..i].contains(n) {
                return err(E_REDECLARED, d.ctors[i].span, format!("`{n}` is already declared"));
            }
        }
        self.sort_ok(d.sort, d.span)?;
        params(&mut self.checker(d.span, false), &mut Ctx::default(), &d.params, false)?;
        let ty = pis(&d.params, false, sort_term(d.sort));
        self.globals.insert(d.name.clone(), Global { ty, kind: Kind::DataPending, lends: None, assumes: Vec::new(), limits: Vec::new() });
        if let Err(e) = self.check_ctors(d) {
            self.globals.remove(&d.name);
            return Err(e);
        }
        self.declare_data(d);
        Ok(())
    }

    /// Declares a data type whose constructors are known, and its constructors.
    fn declare_data(&mut self, d: &DataDecl) {
        let np = d.params.len();
        let rc = Rc::new(d.clone());
        let ty = pis(&d.params, false, sort_term(d.sort));
        let held = termination::held(&self.globals, d);
        self.globals.insert(
            d.name.clone(),
            Global { ty, kind: Kind::Data { decl: rc.clone(), held }, lends: None, assumes: Vec::new(), limits: Vec::new() },
        );
        for (i, c) in d.ctors.iter().enumerate() {
            let k = c.fields.len();
            let self_ty = (0..np).fold(global(&d.name), |t, j| app(t, var(u32::try_from(k + np - 1 - j).unwrap_or(u32::MAX))));
            let ty = pis(&d.params, true, pis(&c.fields, false, self_ty));
            let n = format!("{}.{}", d.name, c.name);
            self.globals.insert(
                n.into(),
                Global { ty, kind: Kind::Ctor { data: rc.clone(), index: i }, lends: None, assumes: Vec::new(), limits: Vec::new() },
            );
        }
    }

    /// See [`Rechecker::assume`]: what the `check_*` methods declare on success, without
    /// their checks.
    fn assume_here(&mut self, decl: &Decl) -> R<()> {
        let span = decl.span();
        let name = decl.name();
        if let Some((code, span, what)) = member::unelaborated(&self.globals, decl) {
            return err(code, if span == Span::NONE { decl.span() } else { span }, what);
        }
        let mut introduced: Vec<String> = decl.names().map(|n| n.to_string()).collect();
        match decl {
            Decl::Data(d) => introduced.extend(d.ctors.iter().map(|c| format!("{}.{}", d.name, c.name))),
            Decl::Fn(_) | Decl::Rec(_) => {
                let measured = decl.fns().filter(|f| f.has_unfold());
                introduced.extend(measured.map(|f| format!("{}{}", f.name, UNFOLD_SUFFIX)));
            }
            _ => {}
        }
        for (i, n) in introduced.iter().enumerate() {
            if self.globals.contains_key(n) || introduced[..i].contains(n) {
                return err(E_REDECLARED, span, format!("`{n}` is already declared"));
            }
        }
        let mut unknown = None;
        for t in decl_terms(decl) {
            let found = any_node(t, &mut |n| match n {
                Term::Global { name: g, .. } if !decl.names().any(|n| n == g) && !self.globals.contains_key(g) => {
                    unknown = Some(g.clone());
                    true
                }
                _ => false,
            });
            if found {
                break;
            }
        }
        if let Some(g) = unknown {
            return err(E_UNKNOWN_GLOBAL, span, format!("`{name}` mentions `{g}`, which is not declared"));
        }
        match decl {
            Decl::Data(d) => self.declare_data(d),
            Decl::Fn(f) => {
                if f.kind == FnKind::Proc {
                    self.declare_proc(f);
                    return Ok(());
                }
                let arity = f.params.len();
                let ty = pis(&f.params, false, f.ret.clone());
                let mut rec_arg = None;
                if f.decreases.is_none() && termination::mentions(&f.body, &f.name) {
                    // As in `check_fn`: declared, but not unfoldable, while the decreasing
                    // parameter is found.
                    let kind = Kind::Fn { arity, body: None, rec_arg: None, constant: false, member: f.member.clone() };
                    self.globals.insert(
                        f.name.clone(),
                        Global { ty: ty.clone(), kind, lends: f.lends.clone(), assumes: f.assumes.clone(), limits: f.limits.clone() },
                    );
                    let found = termination::rec_arg(&Machine::new(&self.globals, FUEL, f.span), &f.name, arity, &f.body);
                    rec_arg = match found {
                        Ok(Some(p)) => Some(p),
                        Ok(None) => {
                            self.globals.remove(&f.name);
                            let msg = format!("no parameter of `{}` decreases structurally at every recursive occurrence", f.name);
                            return err(E_TERMINATION, f.span, msg);
                        }
                        Err(e) => {
                            self.globals.remove(&f.name);
                            return Err(e);
                        }
                    };
                }
                let body = if f.decreases.is_some() { None } else { Some(f.body.clone()) };
                let kind = Kind::Fn { arity, body, rec_arg, constant: f.constant, member: f.member.clone() };
                self.globals.insert(
                    f.name.clone(),
                    Global { ty, kind, lends: f.lends.clone(), assumes: f.assumes.clone(), limits: f.limits.clone() },
                );
                if f.decreases.is_some() {
                    let lemma = format!("{}{}", f.name, UNFOLD_SUFFIX);
                    self.globals.insert(
                        lemma.into(),
                        Global { ty: unfold_lemma(f), kind: Kind::Opaque, lends: None, assumes: Vec::new(), limits: Vec::new() },
                    );
                }
            }
            Decl::Rec(r) => {
                one_kind(r)?;
                r.members().for_each(|f| self.declare_member(f));
                self.declare_lemmas(r);
            }
            Decl::Axiom(a) => {
                self.globals.insert(
                    a.name.clone(),
                    Global { ty: a.ty.clone(), kind: Kind::Opaque, lends: None, assumes: Vec::new(), limits: Vec::new() },
                );
                self.believes(&a.name);
            }
            Decl::Extern(e) => {
                if e.link != Link::Builtin && e.kind != FnKind::Proc {
                    return err(E_EXTERN_FN, e.span, "a function implemented by the host must be a proc");
                }
                let kind = extern_kind(e);
                self.globals.insert(
                    e.name.clone(),
                    Global {
                        ty: pis(&e.params, false, e.ret.clone()),
                        kind,
                        lends: e.lends.clone(),
                        assumes: Vec::new(),
                        limits: Vec::new(),
                    },
                );
                self.believes(&e.name);
            }
            Decl::TypeConst(c) => {
                let ty = pis(&c.params, false, sort_term(c.sort));
                self.globals
                    .insert(c.name.clone(), Global { ty, kind: Kind::BuiltinType, lends: None, assumes: Vec::new(), limits: Vec::new() });
                self.believes(&c.name);
            }
        }
        Ok(())
    }

    fn check_ctors(&self, d: &DataDecl) -> R<()> {
        let np = d.params.len();
        let mut ck = self.checker(d.span, false);
        let mut answers = 0;
        for (at, c) in d.ctors.iter().enumerate() {
            let mut ctx = Ctx::default();
            for p in &d.params {
                ctx.push(p.name.clone(), p.ty.clone(), p.mult);
            }
            for (i, f) in c.fields.iter().enumerate() {
                if !termination::positive(&self.globals, &f.ty, &d.name, np, i) {
                    return err(
                        E_POSITIVITY,
                        f.span,
                        format!(
                            "`{}` occurs in field `{}` other than as its whole type on its parameters or as a type that is held there",
                            d.name, f.name
                        ),
                    );
                }
                let k = ck.check_type(&mut ctx, &f.ty)?;
                if level(k) > level(d.sort) {
                    return err(E_FIELD_UNIVERSE, f.span, format!("field `{}` lives in a higher universe than `{}`", f.name, d.name));
                }
                ck.binder_ok(f.mult, k, false, f.span)?;
                if f.mult == Mult::Linear && d.sort != Sort::Own {
                    return err(E_LINEAR_FIELD, f.span, format!("linear field `{}` in a data type of sort Type", f.name));
                }
                ctx.push(f.name.clone(), f.ty.clone(), f.mult);
                // What a refinement says about its number is known behind the proof.
                let field = match (statement::is_refinement(d), i) {
                    (true, 0) => continue,
                    (true, _) => 0,
                    _ => i,
                };
                for of in d.ends.iter().filter(|b| (b.ctor as usize, b.field as usize) == (at, field)) {
                    ck.ends_hold(&ctx, d, of)?;
                    answers += 1;
                }
            }
        }
        if answers != d.ends.len() {
            return err(E_AUTO_UNPROVED, d.span, format!("`{}` was said to have the ends of a field that it does not have", d.name));
        }
        Ok(())
    }

    /// Signature and measure, while the function (and every other of its group) is not declared yet.
    fn check_signature(&self, f: &FnDecl) -> R<()> {
        let mut ck = self.checker(f.span, false);
        let mut ctx = Ctx::default();
        params(&mut ck, &mut ctx, &f.params, true)?;
        let sort = ck.check_type(&mut ctx, &f.ret)?;
        lent_result(&f.lends, &f.params, sort, f.export, f.span)?;
        ck.has_type_of_member(f)?;
        if let Some(m) = &f.decreases {
            ck.check(&mut ctx, m, &global(I64), Mode::Ghost, Pos::Other)?;
        }
        Ok(())
    }

    fn declare_proc(&mut self, f: &FnDecl) {
        let kind = Kind::Proc { arity: f.params.len(), body: true, ends: f.ends };
        self.globals.insert(
            f.name.clone(),
            Global {
                ty: pis(&f.params, false, f.ret.clone()),
                kind,
                lends: f.lends.clone(),
                assumes: f.assumes.clone(),
                limits: f.limits.clone(),
            },
        );
    }

    /// A member of a group: a proc, or a `fn` that never unfolds.
    fn declare_member(&mut self, f: &FnDecl) {
        self.declare_proc(f);
        if let (FnKind::Total, Some(g)) = (f.kind, self.globals.get_mut(&f.name)) {
            g.kind = Kind::Fn { arity: f.params.len(), body: None, rec_arg: None, constant: false, member: f.member.clone() };
        }
    }

    /// The lemmas `f.unfold` of the members with a measure, whose names are free.
    fn declare_lemmas(&mut self, r: &RecDecl) {
        r.members().filter(|f| f.has_unfold()).for_each(|f| self.declare_lemma(f));
    }

    fn declare_lemma(&mut self, f: &FnDecl) {
        let lemma = format!("{}{}", f.name, UNFOLD_SUFFIX);
        self.globals
            .insert(lemma.into(), Global { ty: unfold_lemma(f), kind: Kind::Opaque, lends: None, assumes: Vec::new(), limits: Vec::new() });
    }

    /// `rec { .. }` (5.9): every signature and measure with no member declared, then every body with all of
    /// them. Of procs only the signatures are ever known. For `fn`s each call on a circle needs a smaller
    /// measure, so no chain of calls through the group is endless; none unfolds, and the lemmas come last.
    fn check_rec(&mut self, r: &RecDecl) -> R<()> {
        one_kind(r)?;
        let mut names = std::collections::HashSet::new();
        for f in r.members() {
            let lemma = f.has_unfold().then(|| format!("{}{}", f.name, UNFOLD_SUFFIX));
            for n in std::iter::once(f.name.to_string()).chain(lemma) {
                if self.globals.contains_key(&n) || names.contains(&n) {
                    return err(E_REDECLARED, f.span, format!("`{n}` is already declared"));
                }
                names.insert(n);
            }
        }
        r.members().try_for_each(|f| self.check_signature(f))?;
        r.members().for_each(|f| self.declare_member(f));
        let group: Vec<&FnDecl> = r.members().collect();
        let circles = ends::circles(&group);
        let bodies = group.iter().zip(&circles).try_for_each(|(f, on)| {
            let circle: Vec<&FnDecl> = group.iter().zip(&circles).filter(|(_, o)| *o == on).map(|(f, _)| *f).collect();
            self.check_fn_body(f, f.kind == FnKind::Proc, &group, &circle)?;
            own::check(&self.globals, f)?;
            self.check_kept(f)
        });
        if bodies.is_err() {
            r.members().for_each(|f| {
                self.globals.remove(&f.name);
            });
        }
        bodies.map(|()| self.declare_lemmas(r))
    }

    /// Its steps are steps for the body, for [`Rechecker::steps`].
    fn check_kept(&self, f: &FnDecl) -> R<()> {
        self.steps.fetch_add(kept::check(&self.globals, f)?, std::sync::atomic::Ordering::Relaxed);
        Ok(())
    }

    fn check_fn(&mut self, f: &FnDecl) -> R<()> {
        let is_proc = f.kind == FnKind::Proc;
        if f.constant && (is_proc || !f.params.is_empty()) {
            return err(E_PROJECTION, f.span, format!("the constant `{}` is a proc or has parameters", f.name));
        }
        let lemma_name: Option<String> = f.has_unfold().then(|| format!("{}{}", f.name, UNFOLD_SUFFIX));
        if let Some(l) = &lemma_name {
            if self.globals.contains_key(l.as_str()) {
                return err(E_REDECLARED, f.span, format!("`{l}` is already declared"));
            }
        }
        self.check_signature(f)?;
        let arity = f.params.len();
        let kind = if is_proc {
            Kind::Proc { arity, body: true, ends: f.ends }
        } else {
            Kind::Fn { arity, body: None, rec_arg: None, constant: false, member: f.member.clone() }
        };
        self.globals.insert(
            f.name.clone(),
            Global {
                ty: pis(&f.params, false, f.ret.clone()),
                kind,
                lends: f.lends.clone(),
                assumes: f.assumes.clone(),
                limits: f.limits.clone(),
            },
        );
        let r = self.check_fn_body(f, is_proc, &[f], &[f]).and_then(|found| {
            own::check(&self.globals, f)?;
            self.check_kept(f)?;
            if f.compile {
                compile::check(&self.globals, &self.checker(f.span, false).m, f)?;
            }
            Ok(found)
        });
        let (rec_arg, lemma) = match r {
            Ok(x) => x,
            Err(e) => {
                self.globals.remove(&f.name);
                return Err(e);
            }
        };
        if let Some(g) = self.globals.get_mut(&f.name) {
            if !is_proc {
                let body = if f.decreases.is_some() { None } else { Some(f.body.clone()) };
                g.kind = Kind::Fn { arity, body, rec_arg, constant: f.constant, member: f.member.clone() };
            }
        }
        if let (Some(l), Some(ty)) = (lemma_name, lemma) {
            self.globals.insert(l.into(), Global { ty, kind: Kind::Opaque, lends: None, assumes: Vec::new(), limits: Vec::new() });
        }
        Ok(())
    }

    /// `circle` has the members of `group` that calls lead to from `f` and back, and `f`.
    fn check_fn_body(&self, f: &FnDecl, is_proc: bool, group: &[&FnDecl], circle: &[&FnDecl]) -> R<(Option<usize>, Option<TermRef>)> {
        let arity = f.params.len();
        let mut ck = self.checker(f.span, is_proc);
        let mut ctx = Ctx::default();
        for p in &f.params {
            ctx.push(p.name.clone(), p.ty.clone(), p.mult);
        }
        ck.rec = f.decreases.as_ref().map(|m| {
            // Only a call that can come back needs a smaller measure.
            let others = circle.iter().filter(|o| o.name != f.name);
            let others = others.filter_map(|o| Some((o.name.clone(), o.params.len(), o.decreases.clone()?))).collect();
            Rec { name: f.name.clone(), arity, measure: m.clone(), others }
        });
        let pos = match (is_proc, f.lends.is_some()) {
            (true, false) => Pos::Stmt,
            (true, true) => Pos::PlaceStmt,
            (false, true) => Pos::Place,
            (false, false) => Pos::Other,
        };
        ck.check(&mut ctx, &f.body, &f.ret, Mode::Runtime, pos)?;
        self.steps.store(FUEL - ck.m.left(), std::sync::atomic::Ordering::Relaxed);
        ends::check(&self.globals, &ck.m, f, group, circle)?;
        let mut rec_arg = None;
        if !is_proc && f.decreases.is_none() && termination::mentions(&f.body, &f.name) {
            rec_arg = termination::rec_arg(&ck.m, &f.name, arity, &f.body)?;
            if rec_arg.is_none() {
                return err(
                    E_TERMINATION,
                    f.span,
                    format!("no parameter of `{}` decreases structurally at every recursive occurrence", f.name),
                );
            }
        }
        let mut lemma = None;
        if f.has_unfold() {
            let ty = unfold_lemma(f);
            self.checker(f.span, false).check_type(&mut Ctx::default(), &ty)?;
            lemma = Some(ty);
        }
        Ok((rec_arg, lemma))
    }
}

/// `-> ref T`: a part of at least one parameter, all of them `ref`, and of a type `T` with an owner. `host`:
/// the function is called by the host or by C, or is one of theirs. They know nothing of borrowing, so there is no view.
fn lent_result(lends: &Lends, params: &[Param], sort: Sort, host: bool, span: Span) -> R<()> {
    let Some(of) = lends else { return Ok(()) };
    let lent = |i: &u32| params.get(*i as usize).is_some_and(|p| p.mult == Mult::Ref);
    if host || sort != Sort::Own || of.is_empty() || !of.iter().all(lent) {
        return err(E_REF, span, "`-> ref` of what cannot be a part of the parameters it names");
    }
    Ok(())
}

/// Refuses a group whose members are not all procs or all `fn`s with a measure.
fn one_kind(r: &RecDecl) -> R<()> {
    let right =
        |f: &&FnDecl| f.kind == r.first.kind && !f.constant && f.member.is_none() && (f.kind == FnKind::Proc || f.decreases.is_some());
    match r.members().find(|f| !right(f)) {
        Some(f) => {
            let what = "is a `fn` without a measure, not of the same kind, or a member of an instance";
            err(E_REC_MEMBER, f.span, format!("`{}` in a `rec` group {what}", f.name))
        }
        None => Ok(()),
    }
}

/// The type of the lemma `f.unfold` of a `decreases` function:
/// `(ghost params) -> Eq(R, f(params), body)` (8.1).
fn unfold_lemma(f: &FnDecl) -> TermRef {
    let arity = f.params.len();
    let call = (0..arity).fold(global(&f.name), |t, j| app(t, var(u32::try_from(arity - 1 - j).unwrap_or(u32::MAX))));
    let eq = mk(Term::Eq { ty: f.ret.clone(), lhs: call, rhs: f.body.clone(), span: Span::NONE });
    pis(&f.params, true, eq)
}

/// Checks parameter types left to right, pushing each onto `ctx`.
fn params(ck: &mut Checker, ctx: &mut Ctx, ps: &[Param], allow_ref: bool) -> R<()> {
    for p in ps {
        let s = ck.check_type(ctx, &p.ty)?;
        ck.binder_ok(p.mult, s, allow_ref, p.span)?;
        ctx.push(p.name.clone(), p.ty.clone(), p.mult);
    }
    Ok(())
}
