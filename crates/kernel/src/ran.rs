//! A sum that did not end the program fitted (docs/LANGUAGE.md 5.13).
//!
//! In a proc the test of `a + b` is written in front of the statement that computes the sum, as a call of its own:
//!
//! ```text
//! let c = a + b; rest   =>   let _ = i64.add_must_fit(a, b); let c = i64.add_exact(a, b, _); rest
//! ```
//!
//! `i64.add_must_fit` is a `builtin proc` whose result is the proof that `a + b` fits. So there is no rule about what has run: the proof
//! is a variable like every other result of a proc, in scope of what comes behind the call and of nothing else, and `auto`
//! uses it as it uses any fact in scope. A proc is never called in ghost code, nor in a `fn`, which a proof may call where nothing
//! runs; so a `fn` has none of this. Both checkers check the term that is written here like one of the program.
//!
//! While the statement is checked, `auto` tries the facts in scope alone, and only when they are not enough those of the tests as well. A test
//! that no proof needed stays where it was, in `i64.add_or_stop(a, b)`: then the term is the same as if there were none of this.
//!
//! What this file decides is only that the program does the same as with `i64.add_or_stop(a, b)` in the place of the sum. A test is
//! written in front only if the statement always computes the sum, and before it does anything that can be seen: not from an arm, the
//! right side of a `&&`, a lambda or a branch of a `par let`, nor what `sure.rs` finds to be left out or to come behind something that may
//! end the program.

use std::cell::Cell;
use std::collections::HashSet;
use std::rc::Rc;

use vow_arith::Fact;
use vow_core::builtins::{Overflowing, BOOL, BOOL_TRUE, I64, OVERFLOWING};
use vow_core::{Decl, Link, Mult, Name, Run, Span, Term, TermRef};

use crate::auto::{self, atoms_of, Atoms};
use crate::check::{Checker, Ctx, Mode, Pos, R};
use crate::globals::Kind;
use crate::hash::term_bytes;
use crate::term_util::{global, map_terms, mk, spine, unshift};
use crate::value::{NUMBERED, V};

/// The most tests in front of one statement. Each sum has the ones before it inside of it, so many would make a long term.
const MOST_TESTS: usize = 8;

/// The most nodes of the operands together, which are written down once more.
const MOST_NODES: u32 = 48;

/// The most nodes of a fact when everything in it is computed. Every proof behind the test reads it, and a number that a calendar has
/// computed has thousands.
const MOST_COMPUTED: usize = 160;

/// The steps of the solver for a question with tests among the facts.
pub(crate) const MAX_WORK: u64 = 8_000;

/// The same for one about a sum, which keeps its test otherwise. In `apps/vsed` most of those that are proved take less than 70.
const SUM_WORK: u64 = 100;

/// The tests that such a question is about: the last ones. Each has to be written out for it, so with all of them the time for a long
/// proc would grow with the square of its length.
const LAST_TESTS: usize = 8;

/// A sum that is tested in front of the statement that is being checked.
#[derive(Clone)]
pub(crate) struct Ran {
    /// The number of variables in scope of the statement.
    at: usize,
    /// That the sum fits.
    pub fact: V,
    of: &'static Overflowing,
    /// `i64.add_or_stop(a, b)` as it stands in the statement.
    sum: TermRef,
    /// Whether a proof needed it.
    used: Rc<Cell<bool>>,
}

/// The facts of variables, each with the level of its variable, ascending.
#[derive(Default)]
pub(crate) struct Facts {
    pub facts: Vec<Fact>,
    pub levels: Vec<usize>,
}

impl Facts {
    /// Those for which `take` holds.
    pub(crate) fn only(&self, take: impl Fn(&Fact, usize) -> bool) -> Facts {
        let taken = self.facts.iter().zip(&self.levels).filter(|(f, l)| take(f, **l));
        let (facts, levels) = taken.map(|(f, l)| (f.clone(), *l)).unzip();
        Facts { facts, levels }
    }
}

/// A goal with the facts of the variables in scope, for the solver.
pub(crate) struct Known<'g> {
    pub goal: Fact,
    pub facts: Facts,
    atoms: Atoms<'g>,
}

/// The fact of a test, for the solver.
pub(crate) struct Test {
    /// Its place in `Ctx::ran`.
    ran: usize,
    /// The number of variables in front of it.
    at: usize,
    fact: Fact,
}

impl Ran {
    pub(crate) fn is_used(&self) -> bool {
        self.used.get()
    }

    pub(crate) fn span(&self) -> Span {
        self.sum.span()
    }
}

impl Ctx {
    /// The same with each fact of a test as the type of a variable, for who looks at the types of all.
    pub(crate) fn with_ran(&self) -> Ctx {
        let mut out = self.clone();
        for r in std::mem::take(&mut out.ran) {
            out.push_var("_".into(), Mult::Ghost, r.fact);
        }
        out
    }

    /// The same without the facts of the tests.
    pub(crate) fn without_ran(&self) -> Ctx {
        let mut out = self.clone();
        out.ran.clear();
        out
    }
}

impl Checker<'_> {
    /// Whether `t` is a statement that tests may stand in front of: one in a proc, that is not the value of a `let` which the type of
    /// something else computes with, and not a part of another one.
    #[inline]
    pub(crate) fn begins(&self, t: &Term, mode: Mode, pos: Pos) -> bool {
        self.in_proc
            && self.statement.is_none()
            && self.tests
            && mode == Mode::Runtime
            && self.lam_depth == 0
            && matches!(pos, Pos::Stmt | Pos::LetStmt | Pos::LendStmt | Pos::LoopTail)
            && match t {
                Term::Let { mult, run, .. } => *mult != Mult::Ghost && *run == Run::Here,
                Term::Match { .. }
                | Term::App { .. }
                | Term::ByType { .. }
                | Term::Loop { .. }
                | Term::Continue { .. }
                | Term::Break { .. }
                | Term::Field { .. } => true,
                _ => false,
            }
    }

    /// The statement that `check` elaborates, with its tests in front.
    #[inline(never)]
    pub(crate) fn behind_tests(
        &mut self,
        ctx: &mut Ctx,
        t: &Term,
        check: impl FnMut(&mut Self, &mut Ctx) -> R<(TermRef, V)>,
    ) -> R<(TermRef, V)> {
        let before = ctx.ran.len();
        self.statement = Some(ctx.depth());
        let r = match t {
            // The value and what is matched on are looked at before what comes behind them.
            Term::Let { .. } | Term::Match { .. } | Term::Loop { .. } => self.unless_left_out(ctx, t, check),
            _ => self.surely(ctx, check),
        };
        self.statement = None;
        let mut ran = ctx.ran.split_off(before);
        let (e, ty) = r?;
        // Those before one that stands in front do too: they may be in its operands, and the first that does not fit is reported.
        let used = ran.iter().rposition(|r| r.used.get()).map_or(0, |i| i + 1);
        ran.truncate(used);
        Ok((if ran.is_empty() { e } else { in_front(&ran, &e) }, ty))
    }

    /// Checks a part of the statement that may not run, or runs beside others.
    pub(crate) fn apart<T>(&mut self, check: impl FnOnce(&mut Self) -> T) -> T {
        let statement = self.statement.take();
        let r = check(self);
        self.statement = statement;
        r
    }

    /// Notes that `sum`, `i64.add_or_stop(a, b)`, is computed by the statement around it, so `fact` holds from here on. Nothing if it
    /// cannot stand in front of it.
    pub(crate) fn runs_here(&self, ctx: &mut Ctx, of: &'static Overflowing, sum: &TermRef, fact: &V) {
        let Some(at) = self.statement.filter(|at| self.notes && *at == ctx.depth()) else { return };
        if sum.span() == Span::NONE || self.unsure.contains(&sum.span()) {
            return;
        }
        if ctx.ran.iter().filter(|r| r.at == at).count() >= MOST_TESTS || !self.returns(of) {
            return;
        }
        let mut nodes = MOST_NODES;
        if spine(sum).1.iter().all(|(t, _)| self.repeatable(ctx, t, &mut nodes)) {
            ctx.ran.push(Ran { at, fact: fact.clone(), of, sum: sum.clone(), used: Rc::default() });
        }
    }

    /// Whether `goal` follows from `facts`, those of the variables in scope, or from them and those of the tests.
    pub(crate) fn follows(&self, ctx: &Ctx, facts: &Facts, goal: &Fact, atoms: &mut Atoms) -> bool {
        if auto::prove(&facts.facts, goal) {
            return true;
        }
        let tests = self.tests(ctx, atoms);
        let proved = !tests.is_empty() && with_tests(facts, &tests, goal, MAX_WORK);
        if proved {
            note_used(ctx, facts, tests, goal, MAX_WORK);
        }
        proved
    }

    /// `follows`, where the tests are looked at only if one of them is about a number of `goal`. Most goals that are asked here are false.
    pub(crate) fn follows_nearby(&self, ctx: &Ctx, facts: &Facts, goal: &Fact, atoms: &mut Atoms) -> bool {
        if auto::prove(&facts.facts, goal) {
            return true;
        }
        let about: HashSet<u32> = atoms_of(goal).into_iter().collect();
        let mut tests = self.tests(ctx, atoms);
        tests.retain(|t| atoms_of(&t.fact).iter().any(|a| about.contains(a)));
        let proved = !tests.is_empty() && with_tests(facts, &tests, goal, MAX_WORK);
        if proved {
            note_used(ctx, facts, tests, goal, MAX_WORK);
        }
        proved
    }

    /// Whether the sum of which `known.goal` says that it fits does so because of tests before it. Most sums that keep their test
    /// come here in vain, so this is one short question about the facts next to it.
    pub(crate) fn fits_after(&self, ctx: &Ctx, mut known: Known<'_>) -> bool {
        if ctx.ran.is_empty() {
            return false;
        }
        let mut tests = self.folding(ctx, || self.last_tests(ctx, LAST_TESTS, &mut known.atoms));
        // The second test of the same sum is left out by the code generator, and a proof that is in scope makes others slower.
        if tests.iter().any(|t| t.fact == known.goal) {
            return false;
        }
        let about: HashSet<u32> = atoms_of(&known.goal).into_iter().collect();
        let near = |f: &Fact| atoms_of(f).iter().any(|a| about.contains(a));
        tests.retain(|t| near(&t.fact));
        if tests.is_empty() {
            return false;
        }
        let facts = known.facts.only(|f, _| near(f));
        if !with_tests(&facts, &tests, &known.goal, SUM_WORK) {
            return false;
        }
        let used = needed(&facts, tests, &known.goal, SUM_WORK);
        // The second checker has every fact in scope, and tries at most two tests at a time. More facts can be too many for the solver.
        let all = known.facts.facts.len() == facts.facts.len();
        let again = used.len() <= 2 && (all || with_tests(&known.facts, &used, &known.goal, MAX_WORK));
        if again {
            used.iter().for_each(|t| ctx.ran[t.ran].used.set(true));
        }
        again
    }

    /// The facts of the tests, each with its place in `ctx.ran` and the number of variables in front of it, written as `hypotheses`
    /// writes the others.
    pub(crate) fn tests(&self, ctx: &Ctx, atoms: &mut Atoms) -> Vec<Test> {
        self.last_tests(ctx, usize::MAX, atoms)
    }

    /// `tests` of the last `n`.
    fn last_tests(&self, ctx: &Ctx, n: usize, atoms: &mut Atoms) -> Vec<Test> {
        // The conditions of a law are tried by the dozen.
        if self.in_laws > 0 && !self.searching {
            return Vec::new();
        }
        let mut large = None;
        let mut out = Vec::new();
        for (ran, r) in ctx.ran.iter().enumerate().skip(ctx.ran.len().saturating_sub(n)) {
            if large == Some(r.at) {
                continue;
            }
            // Those behind one that is too large would take it with them in front of the statement.
            let Some(t) = self.ev.quote_max(ctx.depth(), &r.fact, MOST_COMPUTED) else {
                large = Some(r.at);
                continue;
            };
            let t = if self.ev.form() == NUMBERED { self.ev.quote_fact(ctx.depth(), &r.fact) } else { Some(t) };
            let Some(t) = t else { continue };
            out.extend(auto::fact(&t, atoms).map(|fact| Test { ran, at: r.at, fact }));
        }
        out
    }

    /// Whether `of.must_fit` is a builtin proc of `(a: i64, b: i64)` that returns a proof that the sum of `a` and `b` fits.
    fn returns(&self, of: &Overflowing) -> bool {
        let Some(g) = self.ev.g.get(of.must_fit).filter(|g| g.checked && matches!(g.kind, Kind::Proc { arity: 2, .. })) else {
            return false;
        };
        let Some(Decl::Extern(e)) = g.decl.as_deref().filter(|d| matches!(d, Decl::Extern(e) if matches!(e.link, Link::Builtin))) else {
            return false;
        };
        let is = |t: &Term, name: &str| matches!(t, Term::Global { name: n, .. } if **n == *name);
        let Term::Eq { ty, lhs, rhs, .. } = &*e.ret else { return false };
        let ((f, args), numbers) = (spine(lhs), e.params.iter().all(|p| p.mult == Mult::Many && is(&p.ty, I64)));
        let own = args.iter().map(|(a, _)| if let Term::Var { idx, .. } = &***a { *idx } else { u32::MAX }).eq([1, 0]);
        numbers && is(ty, BOOL) && is(f, of.fits) && own && is(rhs, BOOL_TRUE)
    }

    /// Whether `t`, an elaborated number, may be written once more and in front of what stands before it: it only reads, and uses
    /// nothing up.
    fn repeatable(&self, ctx: &Ctx, t: &Term, nodes: &mut u32) -> bool {
        let Some(left) = nodes.checked_sub(1) else { return false };
        *nodes = left;
        match t {
            Term::Int { .. } => true,
            Term::Var { idx, .. } => mult_of(ctx, *idx) == Some(Mult::Many),
            Term::App { .. } => {
                let (Term::Global { name, .. }, args) = spine(t) else { return false };
                let Some(g) = self.ev.g.get(name) else { return false };
                // A sum in it that is not tested in front would be tested twice.
                let tests = OVERFLOWING.iter().any(|o| **name == *o.or_stop);
                if tests && !ctx.ran.iter().any(|r| self.statement == Some(r.at) && term_bytes(&r.sum) == term_bytes(t)) {
                    return false;
                }
                let mults: Vec<Mult> = match (&g.kind, g.decl.as_deref()) {
                    (Kind::Fn { .. }, Some(Decl::Fn(f))) => f.params.iter().map(|p| p.mult).collect(),
                    (Kind::Builtin(_), None) => [Mult::Many, Mult::Many, Mult::Ghost].into_iter().take(args.len()).collect(),
                    (Kind::Fn { .. }, Some(Decl::Extern(e))) => e.params.iter().map(|p| p.mult).collect(),
                    _ => return false,
                };
                mults.len() == args.len()
                    && args.iter().zip(mults).all(|((a, _), m)| match m {
                        Mult::Ghost => true,
                        Mult::Ref => self.is_read(ctx, a, nodes),
                        Mult::Many => self.repeatable(ctx, a, nodes),
                        Mult::Linear => false,
                    })
            }
            Term::Match { .. } => self.is_read(ctx, t, nodes),
            _ => false,
        }
    }

    /// Whether `t` is a variable or a field of one, at any depth, that is only looked at.
    fn is_read(&self, ctx: &Ctx, t: &Term, nodes: &mut u32) -> bool {
        let Some(left) = nodes.checked_sub(1) else { return false };
        *nodes = left;
        match t {
            Term::Var { idx, .. } => mult_of(ctx, *idx).is_some_and(|m| m != Mult::Ghost),
            Term::Match { scrut, arms, borrow, .. } => {
                let [arm] = arms.as_slice() else { return false };
                let Term::Var { idx, .. } = &*arm.body else { return false };
                let field = arm.binders.len().checked_sub(1 + *idx as usize).and_then(|i| arm.mults.get(i));
                let looks = match field {
                    Some(Mult::Many) => true,
                    Some(Mult::Ref) => *borrow,
                    _ => false,
                };
                looks && if *borrow { self.is_read(ctx, scrut, nodes) } else { self.repeatable(ctx, scrut, nodes) }
            }
            _ => false,
        }
    }
}

/// Whether `goal` follows from `facts` and `tests`, in the order that they have for the second checker, where each test is a variable.
pub(crate) fn with_tests(facts: &Facts, tests: &[Test], goal: &Fact, work: u64) -> bool {
    if tests.is_empty() {
        return auto::prove(&facts.facts, goal);
    }
    let mut tests = tests.iter().peekable();
    let mut all = Vec::with_capacity(facts.facts.len() + tests.len());
    for (f, l) in facts.facts.iter().zip(&facts.levels) {
        while let Some(t) = tests.next_if(|t| t.at <= *l) {
            all.push(t.fact.clone());
        }
        all.push(f.clone());
    }
    all.extend(tests.map(|t| t.fact.clone()));
    auto::prove_counted(&all, goal, work).0
}

/// Notes which of `tests` the proof of `goal` from them and `facts` needs. The facts alone are not enough.
pub(crate) fn note_used(ctx: &Ctx, facts: &Facts, tests: Vec<Test>, goal: &Fact, work: u64) {
    for t in needed(facts, tests, goal, work) {
        ctx.ran[t.ran].used.set(true);
    }
}

/// Those of `tests` that the proof of `goal` from them and `facts` needs, at least one.
fn needed(facts: &Facts, mut tests: Vec<Test>, goal: &Fact, work: u64) -> Vec<Test> {
    for i in (0..tests.len()).rev() {
        if tests.len() == 1 {
            break;
        }
        let t = tests.remove(i);
        if !with_tests(facts, &tests, goal, work) {
            tests.insert(i, t);
        }
    }
    tests
}

impl<'g> Checker<'g> {
    /// `goal` and the facts of the variables in scope, as the solver takes them.
    pub(crate) fn for_solver(&self, ctx: &Ctx, goal: &V) -> Option<Known<'g>> {
        let mut atoms = Atoms::new(self.ev.g);
        let goal = auto::fact(&*self.ev.quote(ctx.depth(), goal)?, &mut atoms)?;
        Some(Known { goal, facts: self.hypotheses(ctx, &mut atoms), atoms })
    }
}

fn mult_of(ctx: &Ctx, idx: u32) -> Option<Mult> {
    ctx.depth().checked_sub(1 + idx as usize).map(|l| ctx.mults[l])
}

/// `t`, a term in the scope of the statement, behind the first `n` tests.
fn behind(ran: &[Ran], n: usize, t: &TermRef, k: u32) -> TermRef {
    let up = n as u32;
    map_terms(t, k, &|x, k| match &**x {
        Term::Var { idx, span } if *idx >= k => Some(mk(Term::Var { idx: idx + up, span: *span })),
        Term::App { span, .. } => {
            let i = ran[..n].iter().position(|r| is_sum(r, x, k))?;
            let (_, args) = spine(x);
            let args = args.iter().map(|(a, _)| behind(ran, n, a, k));
            let proof = mk(Term::Var { idx: k + up - 1 - i as u32, span: *span });
            Some(args.chain([proof]).fold(global(ran[i].of.exact), |fun, arg| mk(Term::App { fun, arg, span: *span })))
        }
        _ => None,
    })
}

/// Whether `x`, below `k` binders, is the sum that `r` tests. What was put together since then may be a copy.
pub(crate) fn is_sum(r: &Ran, x: &TermRef, k: u32) -> bool {
    Rc::ptr_eq(&r.sum, x)
        || r.sum.span() == x.span()
            && matches!(spine(x).0, Term::Global { name, .. } if &**name == r.of.or_stop)
            && unshift(x, k).is_ok_and(|x| term_bytes(&x) == term_bytes(&r.sum))
}

/// `e` with `ran` in front of it.
fn in_front(ran: &[Ran], e: &TermRef) -> TermRef {
    let last = behind(ran, ran.len(), e, 0);
    ran.iter().enumerate().rev().fold(last, |body, (i, r)| {
        let span: Span = r.sum.span();
        let (_, args) = spine(&r.sum);
        let args: Vec<TermRef> = args.iter().map(|(a, _)| behind(ran, i, a, 0)).collect();
        let call = |f: &str| {
            let f = mk(Term::Global { name: f.into(), span });
            args.iter().fold(f, |fun, a| mk(Term::App { fun, arg: a.clone(), span }))
        };
        let ty = mk(Term::Eq { ty: global(BOOL), lhs: call(r.of.fits), rhs: global(BOOL_TRUE), span });
        mk(Term::Let { mult: Mult::Many, name: Name::from("_"), ty: Some(ty), val: call(r.of.must_fit), body, span, run: Run::Here })
    })
}
