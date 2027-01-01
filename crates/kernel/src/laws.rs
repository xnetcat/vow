//! What `auto` knows about the values of functions, and what it says when it fails
//! (LANGUAGE.md 8.1 and 8.2).
//!
//! **Laws.** When the facts in scope do not prove a goal, `auto` looks at the unknowns in
//! the goal and the facts. For an unknown `f(a, ..)` it uses the declarations `f_nonneg`,
//! `f_lo`, `f_hi` and `f_is`, if they exist and `f_nonneg(a, ..)` is a proof; and for a
//! variable `x` of a type `D(n, ..)` where `n` is one of the unknowns, `D.len_nonneg(n, .., x)`.
//! So `Str.len(s)` is known not to be negative, because `Str.len_nonneg` says so. For an
//! unknown `f(.., g(a, ..))` whose last argument is a call, or a variable that a `let` bound to
//! one, it uses `f_h_is(a, ..)`, or `f_h(a, ..)` if there is no such law, where `h` is
//! the last part of the name of `g`, and `auto` for the facts that this needs beyond the
//! arguments of `g`: `vec.len_push_is` says how long `vec.push(T, v, x)` is. A law must
//! be declared before the goal, in the file of the goal or in the file of the function or type
//! it is about: so what is proved in a file does not depend on what else a program contains.
//!
//! **Fields.** When an unknown is a field of `x`, or contains one, the fields of `x` that are
//! facts are known: with `type Pos { pos(v: i64, ghost ok: Eq(Bool, 0 < v, true)) }`, a goal
//! about `x.v` is proved with `x.ok`. They are used like laws.
//!
//! **Equations.** With `is: Eq(D, x, b)` in scope, for a variable `x` of any type but `i64` and
//! `Bool`, whose equations are facts themselves, an unknown `t` that mentions `x` is equal to
//! `t` with `b` in place of `x`, by `Eq.elim`. In the arm `c(a, b)` of a `match x`, this says
//! what `x.a` or `f(x)` is.
//!
//! The kernel checks each such proof like one that the program contains, and puts it into
//! the elaborated term: `auto` becomes `{ ghost let _ = Str.len_nonneg(s); auto }`. So this is
//! nothing that has to be trusted, and the second checker sees an ordinary term.

use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use vow_arith::{explain, Exact, Expr, Fact, Rel, Unknown, MAX_STEPS};
use vow_core::builtins::{BOOL, BOOL_FALSE, BOOL_TRUE, I64};
use vow_core::{Decl, Diag, Mult, Name, Run, Span, Term, TermRef};

use crate::auto::{self, Atoms};
use crate::check::{Checker, Ctx, Mode, Pos, R};
use crate::codes::*;
use crate::globals::Fast;
use crate::hash::term_bytes;
use crate::pretty::{render as pretty, unique_names};
use crate::ran::{note_used, with_tests, Facts, MAX_WORK};
use crate::rest::is_fact;
use crate::suggest::false_when;
use crate::term_util::{app, global, has_var, has_variables, map_free, mk, shift, spine, var, walk};
use crate::value::{vglobal, vvar, Head, Val, V};

/// What the name of a law adds to that of the function it is about.
pub(crate) const LAWS: [&str; 4] = ["nonneg", "lo", "hi", "is"];
/// Laws used for one goal.
const MAX_LAWS: usize = 32;
/// Laws shown when a goal was not proved, those nearest to it.
pub(crate) const LAWS_SHOWN: usize = 8;
/// Uses of equations for one goal.
const MAX_REWRITES: usize = 16;
/// The most nodes of a term that the use of an equation makes: chains such as `x = c(y, y)`,
/// `y = c(z, z)`, .. double it with each.
const MAX_REWRITTEN: usize = 4096;
/// Unknowns shown in a counterexample.
const MAX_SHOWN: usize = 8;

/// Said of a goal that computes to a false one.
pub(crate) const GOAL_FALSE: &str = "the goal is false";
/// Where a fact comes from that nothing in scope implies.
const HOW_TO_KNOW: &str =
    "hint: `auto` knows the conditions of the `if`s around it, `ghost` parameters, loop invariants and lemmas in scope; let one of them say what is missing";

/// The nodes of `t`, and how often the variable `x` stands in it.
fn size(t: &Term, x: u32) -> (usize, usize) {
    let mut n = (0, 0);
    walk(t, 0, &mut |c, under| {
        n.0 += 1;
        n.1 += usize::from(matches!(c, Term::Var { idx, .. } if u64::from(*idx) == u64::from(x) + u64::from(under)));
    });
    n
}

/// A proof that `auto` found by its name, in scope of the context of the goal.
#[derive(Clone)]
pub(crate) struct Law {
    name: Name,
    pub proof: TermRef,
    ty: TermRef,
    pub fact: V,
    /// The same fact about the variable that stands in the goal, for diagnostics.
    shown: V,
}

/// What came of the calls that were tried as laws for one goal, by how far inside the check of
/// another law, all in one context, which has `depth` variables. The proofs in the arguments
/// of a law need laws themselves, most of them the same ones again.
pub(crate) struct Tried {
    depth: usize,
    laws: HashMap<(u8, Vec<u8>), Option<Law>, Fast>,
}

/// What a proof is given to.
pub(crate) enum Of {
    Call(TermRef),
    /// A loop, as the initial value of a variable.
    Start,
    /// `continue`.
    Next,
}

/// The parameter or loop variable that a proof is for, for diagnostics.
pub(crate) struct Param {
    pub of: Of,
    pub name: Name,
    /// Counted from 1.
    pub position: usize,
    /// The call, the loop or the `continue`.
    pub whole: Span,
    /// The arguments before it, of a call: their values and places.
    pub before: Vec<(V, Span)>,
}

/// `{ ghost let _ = law1; ghost let _ = law2; body }`.
pub(crate) fn under_laws(laws: &[Law], body: TermRef, span: Span) -> TermRef {
    let up = |t: &TermRef, n: usize| shift(t, u32::try_from(n).unwrap_or(u32::MAX));
    laws.iter().enumerate().rev().fold(up(&body, laws.len()), |body, (i, l)| {
        mk(Term::Let { mult: Mult::Ghost, name: Name::from("_"), ty: Some(up(&l.ty, i)), val: up(&l.proof, i), body, run: Run::Here, span })
    })
}

/// `ctx` with the facts of `laws`.
pub(crate) fn extended(ctx: &Ctx, laws: &[Law]) -> Ctx {
    let mut ctx = ctx.clone();
    for l in laws {
        ctx.push_var(l.name.clone(), Mult::Ghost, l.fact.clone());
    }
    ctx
}

/// `ctx` with the facts of `laws` as a reader of the program would write them.
pub(crate) fn told(ctx: &Ctx, laws: &[Law]) -> Ctx {
    let mut ctx = ctx.clone();
    for l in laws {
        ctx.push_var(l.name.clone(), Mult::Ghost, l.shown.clone());
    }
    ctx
}

impl Checker<'_> {
    /// The laws among `laws` that a proof of `goal` needs, when they and the facts in scope
    /// prove it, all written shortly (`folding`) or in normal form. The caller knows that the facts alone, without those of tests
    /// (ran.rs), do not. `tests`: whether these may help.
    pub(crate) fn needed(&self, ctx: &Ctx, laws: &[Law], goal: &V, shortly: bool, tests: bool) -> Option<Vec<Law>> {
        let may_test = tests && !ctx.ran.is_empty();
        if laws.is_empty() && !may_test {
            return None;
        }
        let known = extended(ctx, laws);
        let written = || {
            let mut atoms = self.question();
            let goal = auto::fact(&*self.ev.quote_fact(known.depth(), goal)?, &mut atoms)?;
            Some((self.hypotheses(&known, &mut atoms), goal, atoms))
        };
        let (facts, goal, mut atoms) = if shortly { self.folding(&known, written) } else { written() }?;
        let of = |used: &[bool]| facts.only(|_, l| l.checked_sub(ctx.depth()).is_none_or(|i| used.get(i) == Some(&true)));
        let mut used = vec![true; laws.len()];
        let mut tests = Vec::new();
        if laws.is_empty() || !auto::prove(&facts.facts, &goal) {
            if !may_test {
                return None;
            }
            let mut write = || self.tests(&known, &mut atoms);
            tests = if shortly { self.folding(&known, write) } else { write() };
            if tests.is_empty() || !with_tests(&facts, &tests, &goal, MAX_WORK) {
                return None;
            }
        }
        let proved = |used: &[bool]| with_tests(&of(used), &tests, &goal, MAX_WORK);
        for i in (0..laws.len()).rev() {
            used[i] = false;
            used[i] = !used.contains(&true) || !proved(&used);
        }
        if !tests.is_empty() {
            note_used(ctx, &of(&used), tests, &goal, MAX_WORK);
        }
        Some(laws.iter().zip(used).filter(|(_, u)| *u).map(|(l, _)| l.clone()).collect())
    }

    /// The laws about the unknowns of `goals`, facts or numbers, and of the facts in scope.
    /// None while a law of a law is being checked. Those about a function of a call, such as
    /// the length after a push, are among them only when asked for with `of_calls`: few goals
    /// need one, and there may be many.
    pub(crate) fn laws(&mut self, ctx: &Ctx, goals: &[V], of_calls: bool, span: Span) -> Vec<Law> {
        let mut laws: Vec<Law> = Vec::new();
        // A law about `Str.byte(s, i)` needs that `i` is in bounds, which may need a law itself.
        if self.in_laws > 1 {
            return laws;
        }
        if self.in_laws == 0 && !of_calls {
            self.tried = Some(Tried { depth: ctx.depth(), laws: HashMap::default() });
        }
        self.in_laws += 1;
        let mut seen: HashSet<Vec<u8>, Fast> = HashSet::default();
        let (mut calls, mut rewrites) = (0, 0);
        // Each round finds what the laws of the one before say something about.
        loop {
            let known: Vec<V> = goals.iter().cloned().chain(laws.iter().map(|l| l.shown.clone())).collect();
            let before = laws.len();
            for (call, about) in self.law_calls(ctx, &known, of_calls, span) {
                let (used, max) = match &*call {
                    Term::EqElim { .. } => (&mut rewrites, MAX_REWRITES),
                    _ => (&mut calls, MAX_LAWS),
                };
                if *used < max && seen.insert(term_bytes(&call)) {
                    if let Some(mut l) = self.law(ctx, &call, span) {
                        *used += 1;
                        if let (Some(t), Val::Eq(a, x, b)) = (about, &*l.fact) {
                            let t = self.ev.eval(&ctx.env, &t);
                            if self.conv(ctx, &t, x) {
                                l.shown = Rc::new(Val::Eq(a.clone(), t, b.clone()));
                            }
                        }
                        laws.push(l);
                    }
                }
            }
            if laws.len() == before {
                break;
            }
        }
        self.in_laws -= 1;
        laws
    }

    /// Whether `law` is declared where a goal at `span` may use it as a law about `about`.
    pub(crate) fn is_law(&self, law: &str, about: &str, span: Span) -> bool {
        let file = |name: &str| self.ev.g.get(name)?.decl.as_ref().map(|d| d.span().file);
        let Some(here) = file(law).filter(|_| !self.left_out(law)) else { return false };
        self.ev.g.get(law).is_some_and(|g| g.checked) && (here == span.file || file(about) == Some(here))
    }

    /// `call` as a law, if it proves a fact.
    fn law(&mut self, ctx: &Ctx, call: &TermRef, span: Span) -> Option<Law> {
        let key = (self.in_laws, term_bytes(call));
        // Below a binder in an argument the context is another one.
        let here = self.tried.as_ref().is_some_and(|t| t.depth == ctx.depth());
        if let Some(known) = self.tried.as_ref().filter(|_| here).and_then(|t| t.laws.get(&key)) {
            return known.clone();
        }
        let found = self.try_law(ctx, call, span);
        if let Some(tried) = self.tried.as_mut().filter(|_| here) {
            tried.laws.insert(key, found.clone());
        }
        found
    }

    fn try_law(&mut self, ctx: &Ctx, call: &TermRef, span: Span) -> Option<Law> {
        let reported = self.diags.len();
        let r = self.infer(&mut ctx.clone(), call, Mode::Ghost, Pos::Other);
        let r = r.and_then(|(proof, fact)| {
            let ty = self.quote(ctx, &fact, span)?;
            let name = match (spine(call), &**call) {
                ((Term::Global { name, .. }, _), _) => name.clone(),
                (_, Term::Field { .. }) => pretty(call, &ctx.names).into(),
                (_, Term::EqElim { .. }) => Name::from("_"),
                _ => return Err(()),
            };
            Ok(Law { name, proof, ty, shown: fact.clone(), fact })
        });
        self.diags.truncate(reported);
        r.ok().filter(|l| matches!(&*l.fact, Val::Eq(..)))
    }

    /// The applications that may be laws about the unknowns of `goals` and of the facts in
    /// scope, those of the goals first and then those of the nearest facts. With each the unknown
    /// that it is about, where the law says something about what a variable in it stands for.
    fn law_calls(&self, ctx: &Ctx, goals: &[V], of_calls: bool, span: Span) -> Vec<(TermRef, Option<TermRef>)> {
        self.folding(ctx, || {
            let d = ctx.depth();
            let mut atoms = Atoms::new(self.ev.g);
            for v in goals {
                let Some(t) = self.ev.quote(d, v) else { continue };
                if matches!(&**v, Val::Eq(..)) {
                    let _ = auto::fact(&t, &mut atoms);
                } else {
                    let _ = auto::expr(&t, &mut atoms);
                }
            }
            self.quoted.borrow_mut().each(&self.ev, ctx, true, |_, t| {
                let _ = auto::whole_fact(t, &mut atoms);
            });
            let known = |law: &str, about: &str| self.is_law(law, about, span);
            let (mut out, mut proofs) = (Vec::new(), Vec::new());
            for t in atoms.terms() {
                self.facts_of_fields(t, span, &mut proofs);
                out.extend(proofs.drain(..).map(|p| (p, None)));
                let (Term::Global { name, .. }, args) = spine(t) else { continue };
                if !args.is_empty() {
                    self.ev.g.sought.usual(name);
                }
                for law in LAWS {
                    let law = format!("{name}_{law}");
                    if !args.is_empty() && known(&law, name) {
                        out.push((args.iter().fold(global(&law), |f, (a, _)| app(f, (*a).clone())), None));
                    }
                }
                let Some((made, given)) = args.last().filter(|_| of_calls).and_then(|(a, _)| self.made_by(ctx, a)) else { continue };
                let law = format!("{name}_{}", made.rsplit('.').next().unwrap_or(&made));
                // The law that says what the value is in every case has no condition that a chain of calls would have to prove again
                // for each of them.
                let asked = |law: &str| {
                    self.ev.g.sought.name(name, law);
                    known(law, name)
                };
                if let Some(law) = [format!("{law}_is"), law].into_iter().find(|law| asked(law)) {
                    let beyond = self.facts_beyond(&law, given.len());
                    let call = given.into_iter().fold(global(&law), app);
                    let call = (0..beyond).fold(call, |f, _| app(f, mk(Term::Auto { span })));
                    out.push((call, args.last().filter(|(a, _)| matches!(&***a, Term::Var { .. })).map(|_| t.clone())));
                }
            }
            for (l, ty) in ctx.tys.iter().enumerate() {
                let Val::Neu(Head::Global(name), args) = &**ty else { continue };
                let law = format!("{name}.len_nonneg");
                if args.is_empty() {
                    continue;
                }
                self.ev.g.sought.name(name, &law);
                if !known(&law, name) {
                    continue;
                }
                let Some(args) = args.iter().map(|a| self.ev.quote(d, a)).collect::<Option<Vec<_>>>() else { continue };
                if args.iter().any(|a| atoms.terms().any(|t| term_bytes(t) == term_bytes(a))) {
                    let x = u32::try_from(d - 1 - l).unwrap_or(u32::MAX);
                    let f = args.into_iter().fold(global(&law), app);
                    out.push((app(f, var(x)), None));
                }
            }
            self.rewrites(ctx, &atoms, span, &mut proofs);
            out.extend(proofs.into_iter().map(|p| (p, None)));
            out
        })
    }

    /// The function and the arguments of the call that `t` is, or that the variable `t` stands for because of a `let`.
    fn made_by(&self, ctx: &Ctx, t: &TermRef) -> Option<(Name, Vec<TermRef>)> {
        if let (Term::Global { name, .. }, args) = spine(t) {
            return Some((name.clone(), args.into_iter().map(|(a, _)| a.clone()).collect()));
        }
        let Term::Var { idx, .. } = &**t else { return None };
        let d = ctx.depth();
        let level = d.checked_sub(1)?.checked_sub(*idx as usize)?;
        let (name, args, more): (_, &[V], &[V]) = match &**ctx.env.get(level)? {
            Val::Neu(Head::Global(name), args) => (name, args, &[]),
            Val::Neu(Head::Match(m), more) => m.call.as_ref().map(|(name, args)| (name, &**args, &**more))?,
            _ => return None,
        };
        Some((name.clone(), args.iter().chain(more).map(|a| self.ev.quote(d, a)).collect::<Option<_>>()?))
    }

    /// How many parameters of `law` after the first `given` are facts, up to one that is not.
    fn facts_beyond(&self, law: &str, given: usize) -> usize {
        let Some(mut ty) = self.ev.g.get(law).map(|g| g.ty.clone()) else { return 0 };
        let mut n = 0;
        while let Val::Pi(_, _, dom, rest) = &*ty {
            if n >= given && !matches!(&**dom, Val::Eq(..)) {
                break;
            }
            let next = self.ev.inst(rest, vvar(n));
            ty = next;
            n += 1;
        }
        n.saturating_sub(given)
    }

    /// For an equation `is: Eq(D, x, b)` in scope and an unknown `t: B` that mentions the
    /// variable `x`, the proof `Eq.elim(D, x, b, fn(y: D, _: Eq(D, x, y)) => Eq(B, t, t'), is,
    /// refl(B, t))` of `Eq(B, t, t[x := b])`, where `t'` is `t` with `y` for `x`.
    fn rewrites(&self, ctx: &Ctx, atoms: &Atoms, span: Span, out: &mut Vec<TermRef>) {
        let d = ctx.depth();
        let index = |l: usize| u32::try_from(d - 1 - l).unwrap_or(u32::MAX);
        for (l, ty) in ctx.tys.iter().enumerate().rev() {
            let Val::Eq(a, x, b) = &**ty else { continue };
            let Val::Neu(Head::Var(x), args) = &**x else { continue };
            if !args.is_empty() || !matches!(&**a, Val::Neu(Head::Global(n), _) if !matches!(&**n, BOOL | I64)) {
                continue;
            }
            let x = index(*x);
            let mut sides = None;
            for (of, t) in atoms.typed_terms().filter(|(_, t)| has_var(t, x)) {
                let sides = sides.get_or_insert_with(|| Some((self.ev.quote(d, a)?, self.ev.quote(d, b)?)));
                let Some((a, b)) = sides else { break };
                let ((own, uses), (new, _)) = (size(t, x), size(b, x));
                if uses.saturating_mul(new).saturating_add(own) > MAX_REWRITTEN {
                    continue;
                }
                let eq = |ty: TermRef, lhs: TermRef, rhs: TermRef| mk(Term::Eq { ty, lhs, rhs, span });
                let lam =
                    |name: &str, ty: TermRef, body: TermRef| mk(Term::Lam { mult: Mult::Ghost, name: name.into(), dom: ty, body, span });
                let changed = map_free(t, 0, &|j| if j == x { 1 } else { j.saturating_add(2) });
                let same = eq(shift(a, 1), var(x.saturating_add(1)), var(0));
                out.push(mk(Term::EqElim {
                    ty: a.clone(),
                    lhs: var(x),
                    rhs: b.clone(),
                    motive: lam("y", a.clone(), lam("_", same, eq(global(of), shift(t, 2), changed))),
                    proof: var(index(l)),
                    base: mk(Term::Refl { ty: global(of), val: t.clone(), span }),
                    span,
                }));
            }
        }
    }

    /// `x.f` for every value `x` of which a field stands in `t`, and every field `f` of `x`
    /// that is a fact.
    fn facts_of_fields(&self, t: &TermRef, span: Span, out: &mut Vec<TermRef>) {
        walk(t, 0, &mut |n, under| {
            let Term::Match { scrut, scrut_ty: Some(ty), arms, .. } = n else { return };
            let ([arm], (Term::Global { name, .. }, _)) = (arms.as_slice(), spine(ty)) else { return };
            // Not where it depends on variables that are bound in `t`.
            if under > 0 || !matches!(&*arm.body, Term::Var { idx, .. } if (*idx as usize) < arm.binders.len()) {
                return;
            }
            let Some(Decl::Data(d)) = self.ev.g.get(name).and_then(|g| g.decl.as_deref()) else { return };
            for f in d.ctors.iter().filter(|c| c.name == arm.ctor).flat_map(|c| &c.fields) {
                if is_fact(f) {
                    out.push(mk(Term::Field { scrut: scrut.clone(), field: f.name.clone(), span }));
                }
            }
        });
    }

    /// Reports `d`, which says that `failed` does not follow from the facts in scope, with these
    /// facts and what would help. It is to be proved for `argument`. `false_for` are values that make it false, if some are known,
    /// and `left` is what `what_is_left` says.
    pub(crate) fn unproved<T>(&mut self, ctx: &Ctx, mut d: Diag, failed: &V, why: Unproved<'_>) -> R<T> {
        let (argument, false_for, (case, lemma)) = why;
        let ctx = &ctx.with_ran();
        let names = unique_names(&ctx.names);
        let is_law = |l: usize| self.ev.g.contains_key(&ctx.names[l]);
        let problem = || {
            let mut atoms = Atoms::new(self.ev.g);
            let goal = self.ev.quote(ctx.depth(), failed).and_then(|t| auto::fact(&t, &mut atoms));
            (self.hypotheses(ctx, &mut atoms), goal, atoms)
        };
        let (facts, goal, atoms) = self.folding(ctx, problem);
        let mut laws = 0;
        for l in &facts.levels {
            laws += usize::from(is_law(*l));
            if is_law(*l) && laws > LAWS_SHOWN {
                continue;
            }
            let ty = self.show_fact(ctx, &ctx.tys[*l]);
            d = d.note(match &*ctx.names[*l] {
                "_" => format!("fact: {ty}"),
                n if is_law(*l) => format!("fact: {n}: {ty}"),
                // The condition of a refinement type has no name.
                _ if names[*l].ends_with("._") => format!("fact: {ty}"),
                _ => format!("fact: {}: {ty}", names[*l]),
            });
        }
        if laws > LAWS_SHOWN {
            d = d.note(format!("and {} more laws", laws - LAWS_SHOWN));
        }
        if let Some(values) = false_for {
            d = d.note(false_when(if facts.facts.is_empty() { "" } else { ", and the facts hold," }, &values));
            d.values = values;
            self.diags.push(d);
            return Err(());
        }
        // Then the goal is true, and values that the solver finds for the unknowns in it say nothing.
        if let Some((lemma, true)) = lemma {
            d.notes.extend(case);
            self.diags.push(d.note(lemma));
            return Err(());
        }
        let Some(goal) = goal else {
            self.diags.push(d.note("the goal is too large for the solver".to_string()));
            return Err(());
        };
        // A function of the program about whose value the goal is.
        let called = |goal: &Fact, atoms: &Atoms| {
            auto::unknowns(goal).into_iter().filter_map(|u| atoms.term(u)).find_map(|t| match spine(t) {
                (Term::Global { name, .. }, args) if !args.is_empty() && self.has_body(name) => Some(name.clone()),
                _ => None,
            })
        };
        // The values that matter are then those its body depends on.
        let (facts, goal, atoms) = match called(&goal, &atoms).and_then(|_| {
            let (facts, goal, atoms) = self.ev.in_full(problem);
            goal.map(|goal| (facts, goal, atoms))
        }) {
            Some(open) => open,
            None => (facts, goal, atoms),
        };
        let Facts { facts, levels: read } = facts;
        let found = std::panic::catch_unwind(|| explain(&facts, &goal)).unwrap_or_default();
        let own = auto::unknowns(&goal);
        let show = |u: Unknown| atoms.term(u).map(|t| pretty(t, &ctx.names));
        // A term without variables has one value, and what the solver has for it is a guess.
        let fixed = own.iter().filter_map(|u| atoms.term(*u)).find(|t| !has_variables(t));
        let mut wraps = false;
        if let Some(mut values) = found.counterexample {
            // Equations that the solver does not read and that do not hold by computing, with these values for the variables.
            let mut env = ctx.env.clone();
            for (u, x) in &values {
                let Some(Term::Var { idx, .. }) = atoms.term(*u).map(|t| &**t) else { continue };
                let value = match u {
                    Unknown::Atom(_) => Rc::new(Val::Int(*x)),
                    Unknown::Flag(_) => vglobal(if *x == 1 { BOOL_TRUE } else { BOOL_FALSE }),
                };
                if let Some(v) = ctx.depth().checked_sub(*idx as usize + 1).and_then(|l| env.get_mut(l)) {
                    *v = value;
                }
            }
            let holds = |ty: &V| match self.ev.quote(ctx.depth(), ty).map(|t| self.ev.eval(&env, &t)).as_deref() {
                Some(Val::Eq(_, x, y)) => self.ev.conv(ctx.depth(), x, y),
                _ => false,
            };
            let unread: Vec<usize> =
                (0..ctx.depth()).filter(|l| matches!(&*ctx.tys[*l], Val::Eq(..)) && !read.contains(l) && !holds(&ctx.tys[*l])).collect();
            // Those of the goal, and the others as far as there is room.
            values.sort_by_key(|(u, _)| !own.contains(u));
            let hidden = values.len().saturating_sub(MAX_SHOWN);
            let mut shown = Vec::new();
            for (u, x) in values.iter().take(MAX_SHOWN) {
                let Some(t) = show(*u) else { continue };
                let value = match u {
                    Unknown::Atom(_) => x.to_string(),
                    Unknown::Flag(_) => (*x == 1).to_string(),
                };
                shown.push(format!("{t} = {value}"));
                d.values.push((t, value));
            }
            let more = if hidden > 0 { format!(", and {hidden} more values") } else { String::new() };
            let holding = if facts.is_empty() { "" } else { ", and the facts hold," };
            if shown.is_empty() {
                d = d.note(GOAL_FALSE.to_string());
            } else {
                let shown = format!("{}{more}", shown.join(", "));
                let except = unread.first().map(|l| {
                    let more = if unread.len() > 1 { format!(" and {} more facts", unread.len() - 1) } else { String::new() };
                    format!("; it did not look at `{}`{more}", self.show_fact(ctx, &ctx.tys[*l]))
                });
                if except.is_some() || fixed.is_some() || called(&goal, &atoms).is_some() {
                    d.values.clear();
                    let except = except.unwrap_or_default();
                    d = d.note(format!("the solver cannot exclude {shown}, for which the goal is false{except}"));
                    if let Some(t) = fixed {
                        d = d.note(format!("`{}` is not computed here, so its value is unknown", pretty(t, &ctx.names)));
                    }
                } else {
                    d = d.note(format!("the goal is false{holding} when {shown}"));
                }
                wraps = found.wraps.is_some();
                if let Some((t, x)) = found.wraps.and_then(|(e, x)| Some((term(&e, &atoms)?, x))) {
                    d = d.note(format!("`{}` does not fit into an `i64` then: it wraps around to {x}", pretty(&t, &ctx.names)));
                }
            }
        } else {
            let (_, steps) = vow_arith::prove_within(&facts, &goal, MAX_STEPS);
            d = d.note(if steps >= MAX_STEPS {
                format!("the solver stopped after {steps} steps; no values were found that make the goal false")
            } else {
                "no values were found that make the goal false, so it may be true and need a step in between: `ghost let step: Eq(Bool, .., true) = auto;`"
                    .to_string()
            });
        }
        let missing: Option<Vec<String>> = found.missing.iter().map(|f| written(f, &atoms).map(|t| pretty(&t, &ctx.names))).collect();
        let missing = missing.filter(|fs| !fs.is_empty()).map(|fs| fs.join(" && "));
        if let Some(fs) = &missing {
            d = d.note(format!("it would follow from `{fs}`"));
        }
        if let (true, Some(fs)) = (wraps, &missing) {
            d = d.note(format!(
                "hint: test it first, `if {fs} {{ .. }}`, or compare without adding: `i < n - 2`, where `i + 2 < n` wraps around"
            ));
        }
        // A variable for the result of a loop or a proc.
        let result = own.iter().filter_map(|u| atoms.term(*u)).find_map(|t| {
            let Term::Var { idx, .. } = &**t else { return None };
            let l = ctx.depth().checked_sub(*idx as usize + 1)?;
            let opaque = ctx.lets[l] && matches!(&*ctx.env[l], Val::Neu(Head::Var(v), args) if *v == l && args.is_empty());
            opaque.then(|| names[l].clone())
        });
        if let Some(x) = &result {
            d = d.note(format!(
                "`{x}` is the result of a loop or a proc, of which only its type is known: test it with `if`, or let its type have a `ghost` field that says it"
            ));
        }
        d.notes.extend(case);
        if let Some((lemma, _)) = lemma {
            d = d.note(lemma);
        } else if !d.notes.iter().any(|n| n == GOAL_FALSE) && (result.is_none() || argument.is_some()) {
            let by_hand = match argument {
                Some(Param { of: Of::Start, .. }) => "; or write a proof after `=`".to_string(),
                Some(p) => format!("; or write a proof as argument {}", p.position),
                None => String::new(),
            };
            d = d.note(match called(&goal, &atoms) {
                Some(f) => format!(
                    "hint: `auto` knows no more about `{f}` than what it computes to; a lemma about it, declared \
                     before and named `{f}_..`, is used by itself{by_hand}"
                ),
                None => format!("{HOW_TO_KNOW}{by_hand}"),
            });
        }
        self.diags.push(d);
        Err(())
    }

    fn has_body(&self, name: &str) -> bool {
        matches!(self.ev.g.get(name).and_then(|g| g.decl.as_deref()), Some(Decl::Fn(_)))
    }

    /// A fact as it is written, short where a value has a name.
    pub(crate) fn show_fact(&self, ctx: &Ctx, ty: &V) -> String {
        match self.folding(ctx, || self.ev.quote_max(ctx.depth(), ty, crate::check::SHOW_LIMIT)) {
            Some(t) => pretty(&t, &ctx.names),
            None => crate::check::TOO_LARGE.to_string(),
        }
    }

    /// How a message calls the parameter `p`: a condition without a name is what it says.
    pub(crate) fn called(&self, p: &Param) -> String {
        match (&*p.name, &p.of) {
            ("_", Of::Call(f)) => self.condition(f, p.position - 1).map_or_else(|| "a condition".to_string(), |c| format!("`{c}`")),
            (name, _) => format!("`{name}`"),
        }
    }

    /// The first line of the diagnostic for an `auto` at `span` that is for `argument`.
    pub(crate) fn auto_failed(&self, ctx: &Ctx, argument: &Option<Param>, goal: &V, span: Span) -> Diag {
        // An `auto` that the program does not write has no text.
        let left_out = span.start == span.end && span != Span::NONE;
        let text = match argument {
            Some(p) => {
                let end = if left_out { ", which was left out" } else { "" };
                let place = match &p.of {
                    Of::Call(f) => format!("argument {} of `{}`{end}", p.position, pretty(f, &ctx.names)),
                    Of::Next => format!("argument {} of `continue`{end}", p.position),
                    Of::Start => "which has to hold when the loop starts".to_string(),
                };
                format!("the arithmetic solver could not prove {}, {place}", self.called(p))
            }
            None => "the arithmetic solver could not prove the goal of `auto`".to_string(),
        };
        Diag::new(E_AUTO_UNPROVED, span, text).note(format!("goal: {}", self.show_fact(ctx, goal)))
    }
}

/// The argument that the goal is for, values that make it false, and what `what_is_left` says.
pub(crate) type Unproved<'a> = (&'a Option<Param>, Option<Vec<(String, String)>>, (Option<String>, Option<(String, bool)>));

/// The number `e` as a term, when it is made of unknowns, literals, sums and products.
fn term(e: &Expr, atoms: &Atoms) -> Option<TermRef> {
    let op = |name: &str, a: &Expr, b: &Expr| Some(app(app(global(name), term(a, atoms)?), term(b, atoms)?));
    match e {
        Expr::Const(c) => Some(mk(Term::Int { value: *c, span: Span::NONE })),
        Expr::Atom(a) => atoms.term(Unknown::Atom(*a)).cloned(),
        Expr::Add(a, b) => op(vow_core::builtins::I64_ADD, a, b),
        Expr::Sub(a, b) => op(vow_core::builtins::I64_SUB, a, b),
        Expr::Mul(a, b) => op(vow_core::builtins::I64_MUL, a, b),
        _ => None,
    }
}

/// The condition that states `f`, when its terms are those of [`term`].
fn written(f: &Fact, atoms: &Atoms) -> Option<TermRef> {
    let test = |holds: bool, c: TermRef| {
        if holds {
            return c;
        }
        let arm =
            |ctor: &str, v: &str| vow_core::Arm { ctor: ctor.into(), binders: vec![], mults: vec![], body: global(v), span: Span::NONE };
        mk(Term::Match {
            scrut: c,
            scrut_ty: Some(global(BOOL)),
            eq_name: None,
            motive: None,
            arms: vec![arm("true", BOOL_FALSE), arm("false", BOOL_TRUE)],
            borrow: false,
            span: Span::NONE,
        })
    };
    if let Expr::Flag(a) = f.lhs {
        return Some(test(f.rhs == Expr::Const(1), atoms.term(Unknown::Flag(a))?.clone()));
    }
    let (lhs, rhs) = (term(&f.lhs, atoms)?, term(&f.rhs, atoms)?);
    let op = match f.rel {
        Rel::Eq => vow_core::builtins::I64_EQ,
        Rel::Lt => vow_core::builtins::I64_LT,
        Rel::Le => vow_core::builtins::I64_LE,
        Rel::Fits(Exact::Add) => vow_core::builtins::I64_ADD_FITS,
        Rel::Fits(Exact::Sub) => vow_core::builtins::I64_SUB_FITS,
        Rel::Fits(Exact::Mul) => vow_core::builtins::I64_MUL_FITS,
    };
    Some(test(f.holds, app(app(global(op), lhs), rhs)))
}
