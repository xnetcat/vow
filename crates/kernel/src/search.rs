//! `auto` for what the solver alone does not prove: equations of any type, and what follows by unfolding, by a lemma, by cases
//! and by induction (LANGUAGE.md 8.3).
//!
//! The search works in rounds on the equal terms of `closure`. In each round
//! - the solver is asked which way an `if` or a `match` on a `Bool` goes, and whether two numbers are equal that are all that
//!   two calls of a function differ in;
//! - a call of a function with `decreases`, which never unfolds by itself, is equal to its body by the lemma `f.unfold`, when it is
//!   known which way the body goes;
//! - a lemma is used whose name is that of a function here followed by `_` and more, that is declared where a law may be
//!   (`laws`), and that has a result that is an equation. A call in it that mentions the parameters, or one in a condition when
//!   it has none, is matched with the terms here. So is a function in scope that returns an equation, `(ghost k: i64) -> p(k)`.
//!
//! If the goal does not follow then, the search goes on in each case of an `if` or a `match` in the goal that is still open.
//!
//! **Induction.** While the body of a lemma is checked, the lemma itself is among those that are used, for arguments that are
//! smaller. The checks of termination, structural or by a measure, are those of every recursive function.
//!
//! What is found is a term, made of `Eq.elim`, `match`, calls of lemmas and `auto` for facts. It is checked by the rules for
//! terms, here and in the second checker, so nothing in this file has to be trusted. All limits count work, not time.

use std::cell::{Cell, OnceCell, RefCell};
use std::collections::{BTreeSet, HashMap, HashSet};
use std::rc::Rc;

use vow_core::builtins::{BOOL, I64, I64_EQ, I64_LE, I64_LT};
use vow_core::{Arm, Decl, Motive, Mult, Name, Span, Term, TermRef};

use crate::auto::is_global;
use crate::build::{self, instantiate};
use crate::check::{Checker, Ctx, Mode, Pos};
use crate::closure::{Arg, Closure, Function, Need, Role, Why};
use crate::globals::{Fast, Global, Kind};
use crate::hash::term_bytes;
use crate::laws::Law;
use crate::suggest::Values;
use crate::term_util::{global, made_binders, mk, shift, spine, tree_size, unshift, var, walk};
use crate::unfold_name;
use crate::value::{Budget, Head, Val, V};

/// The steps that one search may take (`value::Budget`): about twice what the longest proof in `std/` needs.
const SEARCH_LIMIT: u64 = 1_000_000;
/// The same when a declaration is tried again, with an induction or for the message.
pub(crate) const AGAIN_LIMIT: u64 = 150_000;
/// The steps that the searches of one declaration may take that find nothing. What finds a proof does not count.
const FAILED_LIMIT: u64 = 1_500_000;
/// What a search may take in any case, so that a wrong proof does not take away the right ones after it.
const LEAST: u64 = 50_000;
const ROUNDS: usize = 8;
/// Uses of lemmas in one case.
const MAX_USES: usize = 64;
/// Calls that are replaced by the body of the function in one case.
const MAX_UNFOLDED: usize = 64;
/// How many cases may be inside each other, and how many there may be in all.
const MAX_NESTED: u8 = 4;
const MAX_CASES: u32 = 32;
/// The constructors of a type that is split into its cases.
const MAX_ARMS: usize = 12;
/// Ways to match one term with a pattern.
const MAX_MATCHES: usize = 8;
/// Measures and arguments that are tried for induction.
const MAX_INDUCTIONS: usize = 4;

/// How much a case of a message counts, in nodes of a term.
const CASE_LENGTH: u64 = 8;

/// What gets smaller when a lemma uses itself.
#[derive(Clone)]
pub(crate) enum By {
    /// The argument of this number, a field of the one that the lemma was called with.
    Argument(usize),
    /// A number, in scope of the parameters.
    Measure(TermRef),
}

/// What the searches of one declaration did so far.
#[derive(Default)]
pub(crate) struct Searches {
    /// The steps of those that found nothing.
    failed: Cell<u64>,
    /// The places where one found a proof.
    found: RefCell<HashSet<Span>>,
    /// The statements for which values were looked for that make them false (`suggest.rs`), and what was found.
    pub refuted: RefCell<HashMap<Vec<u8>, Values>>,
    /// Whether a value of a type in scope proves something (`suggest.rs`), by the place of the type, which is kept so that it stays there.
    pub says: RefCell<HashMap<*const Val, (V, bool)>>,
    /// The work for the notes on what does not check, once there was some.
    pub notes: OnceCell<Rc<Budget>>,
    /// The same for the guesses of a more general lemma, and whether one is being tried.
    pub guesses: OnceCell<Rc<Budget>>,
    pub generalises: Cell<bool>,
}

impl Searches {
    /// Whether the last search had as much work to do as one for a message has.
    pub(crate) fn had_time(&self) -> bool {
        self.failed.get() <= FAILED_LIMIT - AGAIN_LIMIT
    }
}

/// The lemma that is being checked, when it may use itself.
pub(crate) struct Induction {
    pub name: Name,
    pub arity: usize,
    pub by: By,
}

/// A case in which a search did not find a proof: the context with what is known in it, how many variables the case adds, and the
/// goal as it is there, an equation in scope of `ctx`, with what is known to be equal put in.
pub(crate) struct Left {
    pub ctx: Ctx,
    pub added: usize,
    pub goal: TermRef,
}

impl Left {
    /// How much there is to read.
    fn length(&self) -> u64 {
        let cases = self.ctx.tys[self.ctx.depth() - self.added..].iter().filter(|ty| matches!(&***ty, Val::Eq(..))).count();
        tree_size(&self.goal, u64::from(u32::MAX)) + CASE_LENGTH * cases as u64
    }
}

/// A function whose result is an equation.
struct Lemma {
    head: TermRef,
    f: Rc<Function>,
    /// The type and the two sides, in scope of the parameters.
    says: [TermRef; 3],
    trigger: Option<TermRef>,
    /// It is the one that is being checked.
    own: bool,
}

impl Lemma {
    /// Its type, up to names.
    fn statement(&self) -> Vec<u8> {
        let parts = self.f.params.iter().chain([&self.f.result]).map(|t| term_bytes(t));
        parts.flat_map(|p| (p.len() as u64).to_le_bytes().into_iter().chain(p)).collect()
    }
}

#[derive(Clone)]
enum Bound {
    Node(usize),
    Term(TermRef),
}

type Bounds = Vec<Option<Bound>>;

struct Search<'s, 'g> {
    ck: &'s Checker<'g>,
    laws: &'s [Law],
    /// The variables in scope of the goal.
    depth: usize,
    span: Span,
    cases: u32,
    left: Option<Left>,
}

impl Checker<'_> {
    /// The most steps for a search at `span`.
    pub(crate) fn work_for(&self, span: Span) -> Rc<Budget> {
        let all = &self.ev.budget.searches;
        let most = if self.again && !all.found.borrow().contains(&span) { AGAIN_LIMIT } else { SEARCH_LIMIT };
        Budget::new(most.min(FAILED_LIMIT.saturating_sub(all.failed.get())).max(LEAST))
    }

    /// Counts a search at `span` that took what `work` says.
    pub(crate) fn searched(&self, span: Span, work: &Budget, found: bool) {
        let all = &self.ev.budget.searches;
        if found {
            all.found.borrow_mut().insert(span);
        } else {
            all.failed.set(all.failed.get() + work.used());
        }
    }

    /// A term that may prove `goal`, or the case that is left. `self` is for this alone. Whoever asks has to check the term.
    pub(crate) fn propose(&self, ctx: &Ctx, goal: &V, laws: &[Law], span: Span) -> (Option<TermRef>, Option<Box<Left>>) {
        let mut s = Search { ck: self, laws, depth: ctx.depth(), span, cases: MAX_CASES, left: None };
        let found = s.under_parameters(ctx, goal, &mut |s, ctx, goal| {
            let proof = s.prove(ctx, goal, 0)?;
            s.at_run_time(ctx, goal, proof)
        });
        (found, s.left.take().map(Box::new))
    }

    /// What a lemma with the parameters `ctx` and the result `goal` may be proved by induction on.
    pub(crate) fn inductions(&self, ctx: &Ctx, goal: &V, span: Span) -> Vec<By> {
        let mut out: Vec<By> = Vec::new();
        let Val::Eq(a, x, y) = &**goal else { return out };
        let Some(mut c) = Closure::new(self, ctx, span) else { return out };
        if c.add(x, a, true).and(c.add(y, a, true)).is_none() {
            return out;
        }
        c.close();
        let mut seen = HashSet::new();
        for n in &c.nodes {
            let Some((call, name)) = n.call.as_ref().and_then(|c| Some((c, c.f.name.as_ref()?))) else { continue };
            let Some(g) = self.ev.g.get(name) else { continue };
            let by = match (&g.kind, g.decl.as_deref()) {
                (Kind::Fn { rec_arg: Some(r), .. }, _) => match call.vals.get(*r).map(|v| &**v) {
                    Some(Val::Neu(Head::Var(l), args)) if args.is_empty() => By::Argument(*l),
                    _ => continue,
                },
                (Kind::Fn { .. }, Some(Decl::Fn(f))) if call.args.len() == f.params.len() => match &f.decreases {
                    Some(m) => By::Measure(instantiate(m, &call.args, 0)),
                    None => continue,
                },
                _ => continue,
            };
            let key = match &by {
                By::Argument(l) => l.to_le_bytes().to_vec(),
                By::Measure(m) => term_bytes(m),
            };
            if seen.insert(key) && out.len() < MAX_INDUCTIONS {
                out.push(by);
            }
        }
        out
    }
}

fn is_number(ty: &Term) -> bool {
    is_global(ty, I64) || is_global(ty, BOOL)
}

/// What one case has done so far.
#[derive(Default)]
struct Done {
    /// Questions that had no answer, with how much the solver knew then.
    open: HashSet<(usize, usize, usize), Fast>,
    /// Nodes with their unfolded bodies.
    bodies: Vec<(usize, Option<usize>)>,
    looked: HashSet<usize, Fast>,
    told: HashSet<usize, Fast>,
    records: HashSet<usize, Fast>,
    lemmas: Vec<Lemma>,
    /// What those of `lemmas` say that were found by their names.
    statements: HashSet<Vec<u8>, Fast>,
    heads: BTreeSet<Name>,
    tried: HashSet<Vec<u8>, Fast>,
    uses: usize,
    goal_asked: Option<usize>,
    /// Conditions that were all that kept a lemma from saying something about the goal.
    wanted: Vec<V>,
}

impl<'s, 'g> Search<'s, 'g> {
    /// A function for `goal`, whose body is what `prove` gives for the result. It is that itself for a goal without parameters.
    fn under_parameters(&mut self, ctx: &Ctx, goal: &V, prove: &mut dyn FnMut(&mut Self, &Ctx, &V) -> Option<TermRef>) -> Option<TermRef> {
        let (mut inner, mut goal, mut params) = (ctx.clone(), goal.clone(), Vec::new());
        while let Val::Pi(mult, name, dom, rest) = &*goal {
            let v = crate::value::vvar(inner.depth());
            params.push((*mult, name.clone(), self.ck.ev.quote_folded(inner.depth(), &[], &[], dom)?));
            inner.push_var(name.clone(), *mult, dom.clone());
            goal = self.ck.ev.inst(rest, v);
        }
        let body = prove(self, &inner, &goal)?;
        let span = self.span;
        Some(params.into_iter().rev().fold(body, |body, (mult, name, dom)| mk(Term::Lam { mult, name, dom, body, span })))
    }

    /// `proof` of `goal` as a term that can stand where a program runs: the proof is for the checker alone, and what is left of
    /// it is `refl`.
    fn at_run_time(&self, ctx: &Ctx, goal: &V, proof: TermRef) -> Option<TermRef> {
        let says = Closure::new(self.ck, ctx, self.span)?.write(goal)?;
        let Term::Eq { ty, lhs, rhs, .. } = &*says else { return None };
        let last = if is_number(ty) {
            build::auto(self.span)
        } else {
            let (ty, lhs, rhs) = (shift(ty, 1), shift(lhs, 1), shift(rhs, 1));
            let motive = build::eq(&shift(&ty, 2), &shift(&lhs, 2), &var(1));
            build::elim(&ty, &lhs, &rhs, motive, var(0), build::refl(&ty, &lhs))
        };
        let run = vow_core::Run::Here;
        let whole = Term::Let { mult: Mult::Ghost, name: "_".into(), ty: Some(says.clone()), val: proof, body: last, span: self.span, run };
        Some(mk(whole))
    }

    /// A proof of `goal`, an equation in `ctx`, in which `nested` cases around it are fixed.
    fn prove(&mut self, ctx: &Ctx, goal: &V, nested: u8) -> Option<TermRef> {
        let Val::Eq(a, x, y) = &**goal else { return None };
        let mut c = Closure::new(self.ck, ctx, self.span)?;
        let sides = [c.add(x, a, true)?, c.add(y, a, true)?];
        c.assume_context();
        let deeper = u32::try_from(ctx.depth() - self.depth).ok()?;
        // What a law says may have proofs in it that take other laws: the type of a field is made of the fields in front of it.
        let says: Vec<Option<TermRef>> = self.laws.iter().map(|l| c.write(&l.fact)).collect();
        for with_proofs in [false, true] {
            if with_proofs && says.iter().flatten().any(has_auto) {
                c.needs = says.iter().flatten().filter(|s| !has_auto(s)).filter_map(|s| c.ask(s)).collect();
            }
            for (l, says) in self.laws.iter().zip(&says).filter(|(_, s)| s.as_ref().is_some_and(has_auto) == with_proofs) {
                let (Val::Eq(a, x, y), Some(_)) = (&*l.fact, says) else { continue };
                if let (Some(x), Some(y)) = (c.add(x, a, false), c.add(y, a, false)) {
                    c.merge(x, y, Why::Lemma(shift(&l.proof, deeper), Vec::new(), Vec::new()));
                }
            }
        }
        c.needs = Rc::from([]);
        let mut done = Done::default();
        for _ in 0..ROUNDS {
            c.close();
            if let Some(proof) = self.finished(&mut c, &mut done, sides) {
                return Some(proof);
            }
            let before = (c.nodes.len(), c.joined());
            self.decide(&mut c, &mut done);
            self.unfold(&mut c, &mut done);
            self.same_numbers(&mut c, &mut done);
            self.fields(&mut c, &mut done);
            self.use_lemmas(&mut c, &mut done);
            if (c.nodes.len(), c.joined()) == before || self.ck.ev.budget.spent() {
                break;
            }
        }
        // Nothing is left to show where the facts contradict each other.
        let never = build::eq(&global(BOOL), &build::truth(true), &build::truth(false));
        if let Some(need) = c.ask(&never) {
            c.supply(&need)?;
            let p = c.step(never, build::auto(self.span));
            return self.of_nothing(&c, sides, p);
        }
        // A condition holds if it does not fail.
        if is_global(&c.nodes[sides[0]].ty, BOOL) && self.own_argument(&c, ctx).is_none() {
            let (known, open): (Vec<usize>, Vec<usize>) = sides.iter().partition(|s| c.made(**s).is_some());
            if let ([_], [open]) = (&known[..], &open[..]) {
                let found = self.split(&c, ctx, goal, *open, nested);
                // What is left is `false == true`, so the message is about the goal as it is here.
                self.left = if found.is_some() { None } else { Some(self.left_of(&c, ctx, sides)) };
                return found;
            }
        }
        if let Some(scrut) = self.open_case(&mut c, &mut done, ctx, sides).filter(|_| nested < MAX_NESTED) {
            let found = self.split(&c, ctx, goal, scrut, nested + 1);
            if found.is_none() {
                // Cases inside of cases make the goal simpler, or go on for as long as values can be large. Of the cases of values
                // inside each other the first are what an induction leaves.
                let here = self.left_of(&c, ctx, sides);
                let value = |ty: &V| matches!(&**ty, Val::Eq(a, ..) if !is_global_value(a, BOOL));
                let inside = !is_global(&c.nodes[scrut].ty, BOOL) && ctx.tys[self.depth..].iter().any(value);
                if self.left.as_ref().is_none_or(|l| inside || (here.added > 0 && here.length() <= l.length())) {
                    self.left = Some(here);
                }
            }
            return found;
        }
        if nested < MAX_NESTED {
            if let Some(proof) = self.extensional(&mut c, ctx, sides, nested) {
                return Some(proof);
            }
        }
        self.stuck(&c, ctx, sides)
    }

    fn stuck(&mut self, c: &Closure, ctx: &Ctx, sides: [usize; 2]) -> Option<TermRef> {
        if self.left.is_none() {
            self.left = Some(self.left_of(c, ctx, sides));
        }
        None
    }

    fn left_of(&self, c: &Closure, ctx: &Ctx, [l, r]: [usize; 2]) -> Left {
        Left { ctx: ctx.clone(), added: ctx.depth() - self.depth, goal: build::eq(&c.nodes[l].ty, &c.shortest(l), &c.shortest(r)) }
    }

    /// The goal, when it follows from what is equal now.
    fn finished(&self, c: &mut Closure, done: &mut Done, [l, r]: [usize; 2]) -> Option<TermRef> {
        if c.same(l, r) {
            let p = c.explain(l, r)?;
            return Some(c.with_steps(&p));
        }
        if let Some((x, y)) = c.clash {
            let p = c.explain(x, y)?;
            let (nx, ny) = (&c.nodes[x], &c.nodes[y]);
            let (data, ctor) = nx.ctor.clone()?;
            let false_ = build::different(c.data(&data)?, &nx.ty, [&nx.t, &ny.t], ctor, p);
            return self.of_nothing(c, [l, r], false_);
        }
        let says = build::eq(&c.nodes[l].ty, &c.nodes[l].t, &c.nodes[r].t);
        if is_number(&c.nodes[l].ty) && done.goal_asked != Some(c.told()) {
            done.goal_asked = Some(c.told());
            let need = c.ask(&says)?;
            c.supply(&need)?;
            return Some(c.with_steps(&build::auto(self.span)));
        }
        None
    }

    /// The goal from `p`, which proves `true = false`.
    fn of_nothing(&self, c: &Closure, [l, r]: [usize; 2], p: TermRef) -> Option<TermRef> {
        let (l, r) = (&c.nodes[l], &c.nodes[r]);
        Some(c.with_steps(&build::absurd(&l.ty, &l.t, &r.t, true, p)))
    }

    /// Asks which way the open `match`es on a `Bool` go.
    fn decide(&self, c: &mut Closure, done: &mut Done) {
        for of_goal in [true, false] {
            for i in 0..c.nodes.len() {
                let n = &c.nodes[i];
                let Some(s) = n.choice.as_ref().map(|c| c.scrut).filter(|_| !n.reduced && n.of_goal == of_goal) else { continue };
                if c.made(s).is_some() || !is_global(&c.nodes[s].ty, BOOL) || !done.open.insert((s, s, c.told())) {
                    continue;
                }
                let found = [true, false].into_iter().find_map(|value| {
                    let says = build::eq(&global(BOOL), &c.nodes[s].t, &build::truth(value));
                    c.ask(&says).map(|need| c.merge(s, c.truth[usize::from(value)], Why::Solver(need)))
                });
                // The solver looks at both ways by itself.
                if found.is_none() && is_number(&c.nodes[i].ty) && done.told.insert(i) {
                    c.tell_body(i);
                }
            }
        }
    }

    /// Joins calls of functions with `decreases` with their bodies, where it is known which way these go.
    fn unfold(&self, c: &mut Closure, done: &mut Done) {
        for i in 0..c.nodes.len() {
            if done.looked.contains(&i) || done.bodies.len() >= MAX_UNFOLDED {
                continue;
            }
            done.looked.insert(i);
            if let Some(body) = self.body(c, i) {
                done.bodies.push((i, Some(body)));
            }
        }
        for (i, body) in &mut done.bodies {
            let Some(b) = *body else { continue };
            let open = c.nodes[b].choice.as_ref().is_some_and(|m| c.made(m.scrut).is_none());
            if open {
                continue;
            }
            *body = None;
            let Some(call) = &c.nodes[*i].call else { continue };
            let Some(name) = &call.f.name else { continue };
            let args = call.args.iter().map(|a| Arg::Term(a.clone())).collect();
            c.merge(*i, b, Why::Lemma(global(&unfold_name(name)), args, Vec::new()));
        }
    }

    /// The node of the body of the function that the node `i` calls.
    fn body(&self, c: &mut Closure, i: usize) -> Option<usize> {
        let call = c.nodes[i].call.as_ref()?;
        let g = self.ck.ev.g.get(&unfold_name(call.f.name.as_ref()?)).filter(|g| g.checked)?;
        let mut ty = g.ty.clone();
        for v in &call.vals {
            let Val::Pi(_, _, _, rest) = &*ty else { return None };
            ty = self.ck.ev.inst(rest, v.clone());
        }
        let Val::Eq(a, _, body) = &*ty else { return None };
        let of_goal = c.nodes[i].of_goal;
        c.add(body, a, of_goal)
    }

    /// Asks whether the numbers are equal that are all that two calls differ in.
    fn same_numbers(&self, c: &mut Closure, done: &mut Done) {
        let calls: Vec<usize> = (0..c.nodes.len())
            .filter(|i| c.nodes[*i].call.as_ref().is_some_and(|f| f.f.name.as_ref().is_none_or(|n| !c.is_operation(n))))
            .collect();
        let mut pairs: Vec<(usize, usize)> = Vec::new();
        for (k, &i) in calls.iter().enumerate() {
            pairs.extend(calls[k + 1..].iter().map(|&j| (i, j)));
        }
        // Those in the goal first, as there is a limit to what is asked.
        pairs.sort_by_key(|(i, j)| !(c.nodes[*i].of_goal || c.nodes[*j].of_goal));
        for (i, j) in pairs {
            {
                if c.same(i, j) || done.open.contains(&(i, j, c.told())) {
                    continue;
                }
                let Some(pairs) = differing(c, i, j) else { continue };
                done.open.insert((i, j, c.told()));
                let mut needs = Vec::new();
                for &(x, y) in &pairs {
                    let says = build::eq(&c.nodes[x].ty, &c.nodes[x].t, &c.nodes[y].t);
                    let Some(need) = c.ask(&says) else { break };
                    needs.push((x, y, need));
                }
                if needs.len() == pairs.len() {
                    needs.into_iter().for_each(|(x, y, need)| {
                        c.merge(x, y, Why::Solver(need));
                    });
                }
            }
        }
    }

    // ----- Lemmas -----

    /// The fields that are proofs, of the values with one constructor that are in scope or that something here is a field of: equations,
    /// and functions that return some, which are used like lemmas.
    fn fields(&self, c: &mut Closure, done: &mut Done) {
        if done.records.is_empty() {
            for l in (0..c.ctx.depth()).rev() {
                let (v, ty) = (&c.ctx.env[l], &c.ctx.tys[l]);
                if matches!(self.ck.data_type(ty), Some((_, d, _)) if matches!(&d.ctors[..], [c] if c.fields.iter().any(|f| states(&f.ty))))
                {
                    c.add(v, ty, false);
                }
            }
        }
        for i in 0..c.nodes.len() {
            let ty = c.nodes[i].tyv.clone();
            let Some((_, d, _)) = self.ck.data_type(&ty) else { continue };
            let [ctor] = &d.ctors[..] else { continue };
            if c.made(i).is_some() || !done.records.insert(i) {
                continue;
            }
            for f in ctor.fields.iter().filter(|f| states(&f.ty) && &*f.name != "_") {
                let t = Term::Field { scrut: c.nodes[i].t.clone(), field: f.name.clone(), span: self.span };
                let Ok((t, ty)) = self.ck.for_search().infer(&mut c.ctx.clone(), &t, Mode::Ghost, Pos::Other) else { continue };
                if let Val::Eq(a, x, y) = &*ty {
                    if let (Some(x), Some(y)) = (c.add(x, a, false), c.add(y, a, false)) {
                        c.merge(x, y, Why::Lemma(t, Vec::new(), Vec::new()));
                    }
                } else if let Some(head) = c.write(&c.eval(&t)) {
                    done.lemmas.extend(self.lemma(c, &head, false));
                }
            }
        }
    }

    fn use_lemmas(&self, c: &mut Closure, done: &mut Done) {
        self.find_lemmas(c, done);
        let nodes = c.nodes.len();
        for k in 0..done.lemmas.len() {
            if (0..done.lemmas[k].f.params.len()).all(|p| is_condition(&done.lemmas[k].f, p)) {
                self.use_lemma(c, done, k, vec![None; done.lemmas[k].f.params.len()], true);
                continue;
            }
            for i in 0..nodes {
                let l = &done.lemmas[k];
                let Some(trigger) = &l.trigger else { break };
                // A class is looked at once for each of the calls in it.
                let mut found = Vec::new();
                call_matches(c, trigger, i, l.f.params.len(), &vec![None; l.f.params.len()], &mut found);
                for bounds in found {
                    if done.uses >= MAX_USES || self.ck.ev.budget.spent() {
                        return;
                    }
                    self.use_lemma(c, done, k, bounds, c.nodes[i].of_goal);
                }
            }
            let Some(Induction { by: By::Argument(p), arity, .. }) = self.ck.induction.as_deref().filter(|_| done.lemmas[k].own) else {
                continue;
            };
            for s in smaller(c.ctx, *arity, *p) {
                let mut bounds: Bounds = vec![None; *arity];
                bounds[*p] = Some(Bound::Term(variable(c, s)));
                self.use_lemma(c, done, k, bounds, true);
            }
        }
    }

    /// The lemmas about the functions in `c` that are not in `done` yet.
    fn find_lemmas(&self, c: &mut Closure, done: &mut Done) {
        let first = done.heads.is_empty();
        let mut new: BTreeSet<Name> = BTreeSet::new();
        for n in &c.nodes {
            if let Some(name) = n.call.as_ref().and_then(|c| c.f.name.as_ref()).filter(|n| !c.is_operation(n)) {
                if !done.heads.contains(name) {
                    new.insert(name.clone());
                }
            }
        }
        if first {
            // Something that no name is equal to, so that this happens once.
            done.heads.insert("".into());
            for name in self.ck.told.iter().flat_map(|t| &t.uses) {
                if let Some(l) = self.lemma(c, &global(name), false).filter(|l| done.statements.insert(l.statement())) {
                    done.lemmas.push(l);
                }
            }
            if let Some(i) = self.ck.induction.as_ref().filter(|i| !self.ck.left_out(&i.name)) {
                done.lemmas.extend(self.lemma(c, &global(&i.name), true));
            }
            for l in (0..c.ctx.depth()).rev().filter(|l| matches!(&*c.ctx.tys[*l], Val::Pi(..))) {
                done.lemmas.extend(self.lemma(c, &variable(c, l), false));
            }
        }
        if new.is_empty() {
            return;
        }
        new.iter().for_each(|f| self.ck.ev.g.sought.lemmas(f));
        let mut names: Vec<&Name> = Vec::new();
        for law in self.ck.ev.g.names() {
            let last = law.rfind('.').map_or(0, |at| at + 1);
            let heads = || law[last..].match_indices('_').filter_map(|(at, _)| new.get(&law[..last + at]));
            // Most names are no law, and looking one up can mean to read it.
            if heads().next().is_none() {
                continue;
            }
            let states = |g: &Global| matches!(&*g.ty, Val::Pi(..)) && matches!(g.kind, Kind::Axiom | Kind::Fn { .. });
            if self.ck.ev.g.get(law).is_some_and(states) && heads().any(|f| self.ck.is_law(law, f, self.span)) {
                names.push(law);
            }
        }
        names.sort_unstable();
        for lemma in names.into_iter().filter_map(|n| self.lemma(c, &global(n), false)) {
            // One that says the same as another adds nothing, and would use up what a search may do.
            if done.statements.insert(lemma.statement()) {
                done.lemmas.push(lemma);
            }
        }
        done.heads.append(&mut new);
    }

    fn lemma(&self, c: &mut Closure, head: &TermRef, own: bool) -> Option<Lemma> {
        let n = c.arity(head)?;
        let f = c.function(head, n)?;
        let Term::Eq { ty, lhs, rhs, .. } = &*f.result else { return None };
        let says = [ty.clone(), lhs.clone(), rhs.clone()];
        let mut trigger: Option<(usize, usize, TermRef)> = None;
        // `T.eq_true(a, b, h: T.eq(a, b)) -> Eq(T, a, b)` has a call only in its condition.
        let conditions = (0..n).filter_map(|p| match &*f.params[p] {
            Term::Eq { lhs, .. } => Some(shift(lhs, u32::try_from(n - p).ok()?)),
            _ => None,
        });
        let sides: Vec<TermRef> = says[1..].iter().cloned().chain(conditions).collect();
        for (i, side) in sides.iter().enumerate() {
            if i >= 2 && trigger.is_some() {
                break;
            }
            let mut calls = Vec::new();
            calls_in(side, &mut calls);
            for t in calls {
                let mut covers = BTreeSet::new();
                if !pattern(c, &t, n, &mut covers) || covers.is_empty() {
                    continue;
                }
                let mut size = 0;
                walk(&t, 0, &mut |_, _| size += 1);
                let better =
                    trigger.as_ref().is_none_or(|(covered, s, _)| covers.len() > *covered || (covers.len() == *covered && size < *s));
                if better {
                    trigger = Some((covers.len(), size, t));
                }
            }
        }
        Some(Lemma { head: head.clone(), f, says, trigger: trigger.map(|t| t.2), own })
    }

    /// Joins the two sides of the lemma number `k` for `bounds`, if its conditions hold. A parameter that `bounds` does not say is
    /// looked for in the conditions: `rel(a, b)`, `rel(b, c)` say what `b` is.
    fn use_lemma(&self, c: &mut Closure, done: &mut Done, k: usize, bounds: Bounds, of_goal: bool) {
        let f = done.lemmas[k].f.clone();
        let n = f.params.len();
        let mut all = vec![bounds];
        for i in 0..n {
            let Term::Eq { lhs, rhs, .. } = &*f.params[i] else { continue };
            let sides = [lhs, rhs].map(|t| shift(t, u32::try_from(n - i).unwrap_or(0)));
            let mut next = Vec::new();
            for b in all {
                if (0..i).all(|p| b[p].is_some() || is_condition(&f, p)) || done.lemmas[k].own {
                    next.push(b);
                    continue;
                }
                for (one, other) in [(&sides[0], &sides[1]), (&sides[1], &sides[0])] {
                    let before = next.len();
                    for node in 0..c.nodes.len() {
                        let mut left = Vec::new();
                        call_matches(c, one, node, n, &b, &mut left);
                        left.iter().for_each(|b| matches(c, other, node, n, b, &mut next));
                        if next.len() >= MAX_MATCHES {
                            break;
                        }
                    }
                    if next.len() > before {
                        break;
                    }
                }
            }
            all = next;
        }
        for b in all {
            self.use_lemma_for(c, done, k, b, of_goal);
        }
    }

    fn use_lemma_for(&self, c: &mut Closure, done: &mut Done, k: usize, bounds: Bounds, of_goal: bool) -> Option<()> {
        let l = &done.lemmas[k];
        let mut key = k.to_le_bytes().to_vec();
        let mut terms: Vec<Option<TermRef>> = Vec::new();
        for (p, b) in bounds.iter().enumerate() {
            let t = match b {
                Some(Bound::Node(i)) => Some(c.nodes[*i].t.clone()),
                Some(Bound::Term(t)) => Some(t.clone()),
                None if is_condition(&l.f, p) => None,
                None if l.own => Some(variable(c, p)),
                None => return None,
            };
            if let Some(t) = &t {
                key.extend(term_bytes(t));
            }
            terms.push(t);
        }
        let mut now = key.clone();
        now.extend(c.told().to_le_bytes());
        if done.tried.contains(&key) || !done.tried.insert(now) {
            return None;
        }
        let (mut args, mut why) = (Vec::new(), Vec::new());
        for (p, t) in terms.into_iter().enumerate() {
            let arg = match t {
                Some(t) => Arg::Term(t),
                None => {
                    let ty = instantiate(&l.f.params[p], &args, 0);
                    let arg = self.condition(c, &ty);
                    if let (None, true, Val::Eq(a, x, _)) = (&arg, of_goal, &*c.eval(&ty)) {
                        if is_global_value(a, BOOL) {
                            done.wanted.push(x.clone());
                        }
                    }
                    arg?
                }
            };
            args.push(if let Arg::Term(t) = &arg { t.clone() } else { build::auto(self.span) });
            why.push(arg);
        }
        let needs = if l.own { self.is_smaller(c, &args)? } else { Vec::new() };
        let [ty, lhs, rhs] = l.says.each_ref().map(|t| c.eval(&instantiate(t, &args, 0)));
        // The new terms may have the proofs of the conditions in them.
        let taken = why.iter().filter_map(|a| if let Arg::Auto(need) = a { Some(need.clone()) } else { None });
        let before = std::mem::replace(&mut c.needs, taken.collect());
        let sides = (c.add(&lhs, &ty, of_goal), c.add(&rhs, &ty, of_goal));
        c.needs = before;
        let (lhs, rhs) = (sides.0?, sides.1?);
        done.tried.insert(key);
        if c.merge(lhs, rhs, Why::Lemma(l.head.clone(), why, needs)) {
            done.uses += 1;
        }
        Some(())
    }

    /// A proof of `ty`, an equation.
    fn condition(&self, c: &mut Closure, ty: &TermRef) -> Option<Arg> {
        let v = c.eval(ty);
        let t = c.write(&v)?;
        if let Some(need) = c.ask(&t) {
            return Some(Arg::Auto(need));
        }
        let Val::Eq(a, x, y) = &*v else { return None };
        let (x, y) = (c.add(x, a, false)?, c.add(y, a, false)?);
        c.same(x, y).then_some(Arg::Same(x, y))
    }

    /// That the lemma may use itself for `args`: the facts that this takes.
    fn is_smaller(&self, c: &mut Closure, args: &[TermRef]) -> Option<Vec<Need>> {
        let i = self.ck.induction.as_deref()?;
        match &i.by {
            By::Argument(p) => {
                let Term::Var { idx, .. } = &**args.get(*p)? else { return None };
                let level = c.depth().checked_sub(*idx as usize + 1)?;
                smaller(c.ctx, i.arity, *p).contains(&level).then(Vec::new)
            }
            By::Measure(m) => {
                let vals: Vec<V> = args.iter().map(|a| c.eval(a)).collect();
                let (now, next) = (self.ck.ev.eval(c.ctx.env.get(..i.arity)?, m), self.ck.ev.eval(&vals, m));
                let zero = Rc::new(Val::Int(0));
                let test = |op: &str, a: V, b: V| {
                    let v = [a, b].into_iter().fold(self.ck.ev.eval(&[], &global(op)), |f, a| self.ck.ev.apply(&f, a));
                    Some(build::eq(&global(BOOL), &c.write(&v)?, &build::truth(true)))
                };
                let tests = [test(I64_LT, next.clone(), now)?, test(I64_LE, zero, next)?];
                tests.iter().map(|t| c.ask(t)).collect()
            }
        }
    }

    // ----- Cases -----

    /// How many cases the node `i` has, if it is of a data type and it is not known which it is.
    fn cases_of(&self, c: &Closure, i: usize) -> Option<usize> {
        let (_, d, _) = self.ck.data_type(&c.nodes[i].tyv)?;
        Some(d.ctors.len()).filter(|n| c.made(i).is_none() && (1..=MAX_ARMS).contains(n))
    }

    /// The parameter that gets smaller, before its cases were looked at.
    fn own_argument(&self, c: &Closure, ctx: &Ctx) -> Option<usize> {
        let Some(Induction { by: By::Argument(p), arity, .. }) = self.ck.induction.as_deref() else { return None };
        if !smaller(ctx, *arity, *p).is_empty() {
            return None;
        }
        let x = term_bytes(&variable(c, *p));
        (0..c.nodes.len()).find(|i| term_bytes(&c.nodes[*i].t) == x && self.cases_of(c, *i).is_some())
    }

    /// What an open `match` or function in the goal looks at.
    fn open_case(&self, c: &mut Closure, done: &mut Done, ctx: &Ctx, sides: [usize; 2]) -> Option<usize> {
        self.open_match(c, ctx, sides).or_else(|| self.not_equal(c)).or_else(|| self.wanted(c, done))
    }

    /// The condition of a lemma about the goal that is neither known to hold nor to fail: whether an index is in front of the
    /// end, or the one that was written.
    fn wanted(&self, c: &mut Closure, done: &mut Done) -> Option<usize> {
        for b in std::mem::take(&mut done.wanted) {
            let Some(i) = c.add(&b, &crate::value::vglobal(BOOL), false) else { continue };
            let open = |c: &mut Closure, is: bool| {
                let t = build::eq(&global(BOOL), &c.nodes[i].t.clone(), &build::truth(is));
                c.ask(&t).is_none()
            };
            if self.cases_of(c, i).is_some() && open(c, true) && open(c, false) {
                return Some(i);
            }
        }
        None
    }

    /// `x == y` for two numbers that are all that two calls with different results differ in.
    fn not_equal(&self, c: &mut Closure) -> Option<usize> {
        let calls: Vec<usize> = (0..c.nodes.len()).filter(|i| c.nodes[*i].call.is_some() && c.nodes[*i].ctor.is_none()).collect();
        let mut found = Vec::new();
        for (k, &i) in calls.iter().enumerate() {
            for &j in &calls[k + 1..] {
                let (Some(x), Some(y)) = (c.made(i), c.made(j)) else { continue };
                if c.same(x, y) || c.nodes[x].ctor == c.nodes[y].ctor {
                    continue;
                }
                if let Some([(x, y)]) = differing(c, i, j).as_deref() {
                    if is_global(&c.nodes[*x].ty, I64) {
                        found.push((*x, *y));
                    }
                }
            }
        }
        for (x, y) in found {
            let test = self.ck.ev.eval(&[], &global(I64_EQ));
            let test = [x, y].iter().fold(test, |f, i| self.ck.ev.apply(&f, c.nodes[*i].v.clone()));
            let i = c.add(&test, &crate::value::vglobal(BOOL), false)?;
            if self.cases_of(c, i).is_some() {
                return Some(i);
            }
        }
        None
    }

    fn open_match(&self, c: &Closure, ctx: &Ctx, sides: [usize; 2]) -> Option<usize> {
        let data = |i: usize| self.cases_of(c, i).map(|_| i);
        let by = self.ck.induction.as_deref();
        if let Some(own) = self.own_argument(c, ctx) {
            return Some(own);
        }
        let open = |n: &crate::closure::Node| {
            if n.reduced {
                return None;
            }
            if let Some(m) = &n.choice {
                return data(m.scrut);
            }
            let call = n.call.as_ref()?;
            let Kind::Fn { rec_arg: Some(r), .. } = self.ck.ev.g.get(call.f.name.as_ref()?)?.kind else { return None };
            let kid = (*call.kids.get(r)?)?;
            by.and(data(kid))
        };
        let goal = c.nodes.iter().filter(|n| n.of_goal).find_map(open);
        // Of the facts, only those that say what an open `match` is: some of its arms are something else.
        let known = |i: &usize| !c.nodes[*i].of_goal && c.made(*i).is_some() && !is_global(&c.nodes[*i].ty, BOOL);
        // A value of a type with one constructor is that of its fields.
        let one = || sides.into_iter().find(|i| self.cases_of(c, *i) == Some(1));
        goal.or_else(|| (0..c.nodes.len()).filter(known).find_map(|i| open(&c.nodes[i]))).or_else(one)
    }

    /// The goal, an equation of the type `D`, by the lemma `D.ext`, which says when two values are the same: vectors are when
    /// they have the same length and the same elements.
    fn extensional(&mut self, c: &mut Closure, ctx: &Ctx, [l, r]: [usize; 2], nested: u8) -> Option<TermRef> {
        let Val::Neu(Head::Global(of), _) = &*c.nodes[l].tyv else { return None };
        // `vec.ext` is about `vec.Vec`.
        let module = of.rfind('.').map_or(&**of, |at| &of[..at]);
        let known = |law: &String| {
            self.ck.ev.g.sought.name(of, law);
            self.ck.is_law(law, of, self.span)
        };
        let law = [format!("{of}.ext"), format!("{module}.ext")].into_iter().find(known)?;
        let lemma = self.lemma(c, &global(&law), false)?;
        let n = lemma.f.params.len();
        let (mut left, mut both) = (Vec::new(), Vec::new());
        matches(c, &lemma.says[1], l, n, &vec![None; n], &mut left);
        left.iter().for_each(|b| matches(c, &lemma.says[2], r, n, b, &mut both));
        let bounds = both.into_iter().next()?;
        // The type is not among the arguments of the sides.
        let bounds = match &c.nodes[l].tyv.clone().as_ref() {
            Val::Neu(_, args) if bounds[..args.len().min(n)].iter().all(Option::is_none) => {
                let mut b = bounds;
                for (b, a) in b.iter_mut().zip(args) {
                    *b = Some(Bound::Term(c.write(a)?));
                }
                b
            }
            _ => bounds,
        };
        let (mut args, mut why) = (Vec::new(), Vec::new());
        for (p, b) in bounds.iter().enumerate() {
            let ty = instantiate(&lemma.f.params[p], &args, 0);
            let arg = match b {
                Some(Bound::Node(i)) => Arg::Term(c.nodes[*i].t.clone()),
                Some(Bound::Term(t)) => Arg::Term(t.clone()),
                None if is_condition(&lemma.f, p) => self.condition(c, &ty)?,
                None => Arg::Term(self.under_parameters(ctx, &c.eval(&ty), &mut |s, ctx, goal| s.prove(ctx, goal, nested + 1))?),
            };
            args.push(if let Arg::Term(t) = &arg { t.clone() } else { build::auto(self.span) });
            why.push(arg);
        }
        c.merge(l, r, Why::Lemma(lemma.head, why, Vec::new()));
        let p = c.explain(l, r)?;
        Some(c.with_steps(&p))
    }

    /// The goal by the cases of the node `scrut`.
    fn split(&mut self, c: &Closure, ctx: &Ctx, goal: &V, scrut: usize, nested: u8) -> Option<TermRef> {
        let s = &c.nodes[scrut];
        let (data, decl, args) = self.ck.data_type(&s.tyv)?;
        self.cases = self.cases.checked_sub(u32::try_from(decl.ctors.len()).ok()?)?;
        let mut arms = Vec::new();
        for ctor in &decl.ctors {
            let mut ctx = ctx.clone();
            let mut fields = args.to_vec();
            for f in &ctor.fields {
                let (ty, v) = (self.ck.ev.eval(&fields, &f.ty), crate::value::vvar(ctx.depth()));
                ctx.push_var(f.name.clone(), f.mult, ty);
                fields.push(v);
            }
            let made = Rc::new(Val::Neu(Head::Global(format!("{data}.{}", ctor.name).into()), fields));
            ctx.push_var("_".into(), Mult::Ghost, Rc::new(Val::Eq(s.tyv.clone(), s.v.clone(), made)));
            let body = self.prove(&ctx, goal, nested)?;
            let binders = made_binders(&ctor.fields, &body, 1);
            arms.push(Arm { ctor: ctor.name.clone(), binders, mults: Vec::new(), body, span: self.span });
        }
        let says = c.write(goal)?;
        Some(mk(Term::Match {
            scrut: s.t.clone(),
            scrut_ty: None,
            eq_name: Some("_".into()),
            motive: Some(Motive { name: "_".into(), body: shift(&says, 1) }),
            arms,
            borrow: false,
            span: self.span,
        }))
    }
}

fn is_global_value(v: &V, name: &str) -> bool {
    matches!(&**v, Val::Neu(Head::Global(n), args) if &**n == name && args.is_empty())
}

/// The variable of the level `l`.
fn variable(c: &Closure, l: usize) -> TermRef {
    var(u32::try_from(c.depth() - 1 - l).unwrap_or(u32::MAX))
}

/// The variables that are fields of the parameter `p` of a function with `arity` parameters, or fields of those.
fn smaller(ctx: &Ctx, arity: usize, p: usize) -> Vec<usize> {
    let mut out = Vec::new();
    for (l, ty) in ctx.tys.iter().enumerate().skip(arity) {
        let Val::Eq(_, x, made) = &**ty else { continue };
        let (Val::Neu(Head::Var(x), none), Val::Neu(Head::Global(_), fields)) = (&**x, &**made) else { continue };
        if none.is_empty() && (*x == p || out.contains(x)) {
            for f in fields {
                match &**f {
                    Val::Neu(Head::Var(f), none) if none.is_empty() && (arity..l).contains(f) => out.push(*f),
                    _ => {}
                }
            }
        }
    }
    out
}

/// Whether `ty` is an equation, or a function that returns one.
fn states(ty: &Term) -> bool {
    match ty {
        Term::Pi { cod, .. } => states(cod),
        _ => matches!(ty, Term::Eq { .. }),
    }
}

/// The numbers in which the calls `i` and `j` of one function differ, when that is all they differ in.
fn differing(c: &Closure, i: usize, j: usize) -> Option<Vec<(usize, usize)>> {
    let (a, b) = (c.nodes[i].call.as_ref()?, c.nodes[j].call.as_ref()?);
    if a.f.key != b.f.key || a.args.len() != b.args.len() {
        return None;
    }
    let mut out = Vec::new();
    for (k, role) in a.f.roles.iter().enumerate() {
        match (role, a.kids[k], b.kids[k]) {
            (Role::Proof, ..) => {}
            (Role::Value, Some(x), Some(y)) if c.same(x, y) => {}
            (Role::Value, Some(x), Some(y)) if is_number(&c.nodes[x].ty) => out.push((x, y)),
            (Role::Value, ..) => return None,
            _ if term_bytes(&a.args[k]) == term_bytes(&b.args[k]) => {}
            _ => return None,
        }
    }
    (!out.is_empty()).then_some(out)
}

/// Whether the parameter `p` is a proof, which the search finds, and no other argument has to say what it is.
fn is_condition(f: &Function, p: usize) -> bool {
    matches!(&*f.params[p], Term::Eq { .. })
}

/// The calls in `t` that are not under a binder.
fn calls_in(t: &TermRef, out: &mut Vec<TermRef>) {
    match &**t {
        Term::App { .. } => {
            out.push(t.clone());
            for (a, _) in spine(t).1 {
                calls_in(a, out);
            }
        }
        Term::Match { scrut, .. } => calls_in(scrut, out),
        _ => {}
    }
}

pub(crate) fn has_auto(t: &TermRef) -> bool {
    let mut found = false;
    walk(t, 0, &mut |t, _| found |= matches!(t, Term::Auto { .. }));
    found
}

/// Whether one of the `n` innermost variables is in `t`.
fn mentions(t: &Term, n: usize) -> bool {
    let mut found = false;
    walk(t, 0, &mut |t, k| {
        if let Term::Var { idx, .. } = t {
            found |= idx.checked_sub(k).is_some_and(|j| (j as usize) < n);
        }
    });
    found
}

/// The head of a call in a pattern with `n` parameters, in the context of the goal.
fn pattern_head(head: &Term, n: usize) -> Option<TermRef> {
    match head {
        Term::Global { name, .. } => Some(global(name)),
        _ => unshift(&mk(head.clone()), u32::try_from(n).ok()?).ok(),
    }
}

/// Whether `t`, a call, can be found by `matches`, and which of the `n` parameters it then says.
fn pattern(c: &mut Closure, t: &TermRef, n: usize, covers: &mut BTreeSet<u32>) -> bool {
    fn inside(c: &mut Closure, t: &TermRef, n: usize, covers: &mut BTreeSet<u32>) -> bool {
        match &**t {
            Term::Var { idx, .. } if (*idx as usize) < n => {
                covers.insert(*idx);
                true
            }
            Term::App { .. } => {
                let (head, args) = spine(t);
                let Some(f) = pattern_head(head, n).and_then(|h| c.function(&h, args.len())) else { return !mentions(t, n) };
                args.iter().zip(&f.roles).all(|((a, _), role)| *role == Role::Proof || inside(c, a, n, covers))
            }
            _ => !mentions(t, n),
        }
    }
    // Not `a + b`, which is written in many ways, nor a constructor or a type.
    if let (Term::Global { name, .. }, _) = spine(t) {
        if !matches!(c.ck.ev.g.get(name).map(|g| &g.kind), Some(Kind::Fn { .. } | Kind::Axiom | Kind::Opaque)) {
            return false;
        }
    }
    inside(c, t, n, covers)
}

/// Adds to `out` what the `n` parameters are when `pat` is equal to the node `at`, as far as `bounds` does not say it.
fn matches(c: &Closure, pat: &TermRef, at: usize, n: usize, bounds: &Bounds, out: &mut Vec<Bounds>) {
    if let Term::Var { idx, .. } = &**pat {
        if let Some(p) = n.checked_sub(*idx as usize + 1) {
            let fits = match &bounds[p] {
                None => true,
                Some(Bound::Node(b)) => c.same(*b, at),
                Some(Bound::Term(t)) => c.class(at).any(|m| term_bytes(&c.nodes[m].t) == term_bytes(t)),
            };
            if fits {
                let mut bounds = bounds.clone();
                bounds[p].get_or_insert(Bound::Node(at));
                out.push(bounds);
            }
            return;
        }
    }
    if !mentions(pat, n) {
        let key = unshift(pat, u32::try_from(n).unwrap_or(0)).map(|t| term_bytes(&t));
        if c.class(at).any(|m| key.as_ref().is_ok_and(|k| *k == term_bytes(&c.nodes[m].t))) {
            out.push(bounds.clone());
        }
        return;
    }
    for m in c.class(at) {
        call_matches(c, pat, m, n, bounds, out);
    }
}

/// `matches` for a call and this node, not those equal to it.
fn call_matches(c: &Closure, pat: &TermRef, at: usize, n: usize, bounds: &Bounds, out: &mut Vec<Bounds>) {
    let (head, args) = spine(pat);
    let Some(call) = c.nodes[at].call.as_ref().filter(|c| c.args.len() == args.len()) else { return };
    if pattern_head(head, n).is_none_or(|h| term_bytes(&h) != *call.f.key) {
        return;
    }
    let mut found = vec![bounds.clone()];
    for (k, (a, _)) in args.iter().enumerate() {
        let mut next = Vec::new();
        for b in &found {
            match (call.f.roles[k], call.kids[k]) {
                (Role::Proof, _) => next.push(b.clone()),
                (_, Some(kid)) => matches(c, a, kid, n, b, &mut next),
                (_, None) => next.extend(same_text(c, a, &call.args[k], n, b)),
            }
        }
        next.truncate(MAX_MATCHES);
        found = next;
    }
    out.append(&mut found);
}

/// `matches` for a type or another term that only its text identifies.
fn same_text(c: &Closure, pat: &TermRef, t: &TermRef, n: usize, bounds: &Bounds) -> Option<Bounds> {
    if let Term::Var { idx, .. } = &**pat {
        if let Some(p) = n.checked_sub(*idx as usize + 1) {
            let mut bounds = bounds.clone();
            let known = match bounds[p].get_or_insert_with(|| Bound::Term(t.clone())) {
                Bound::Node(b) => &c.nodes[*b].t,
                Bound::Term(b) => b,
            };
            return (term_bytes(known) == term_bytes(t)).then_some(bounds);
        }
    }
    if let (Term::App { fun: f, arg: a, .. }, Term::App { fun: g, arg: b, .. }) = (&**pat, &**t) {
        let bounds = same_text(c, f, g, n, bounds)?;
        return same_text(c, a, b, n, &bounds);
    }
    let pat = unshift(pat, u32::try_from(n).ok()?).ok()?;
    (term_bytes(&pat) == term_bytes(t)).then(|| bounds.clone())
}

#[cfg(test)]
mod tests {
    use crate::Env;
    use vow_syntax::{parse_file, Globals, ParseOptions};

    /// The steps that searches and messages took for the last declaration of `src`, and whether it checks.
    fn work(src: &str) -> (u64, bool) {
        let (mut globals, mut env) = (Globals::with_builtins(), Env::new());
        let builtins = concat!(env!("CARGO_MANIFEST_DIR"), "/../../std/builtins.vow");
        let builtins = std::fs::read_to_string(builtins).expect("std/builtins.vow");
        let mut last = false;
        for (file, text) in [&*builtins, src].into_iter().enumerate() {
            let options = ParseOptions { allow_builtin: file == 0, visible: None };
            for d in parse_file(&mut globals, file as u32, text, &options).unwrap_or_else(|e| panic!("{e:?}")) {
                last = env.check_decl(&d).is_ok();
            }
        }
        let all = &env.budget.searches;
        (all.failed.get() + all.notes.get().map_or(0, |n| n.used()), last)
    }

    /// A program that is being written has many goals that do not hold or that need a lemma. The time of a step is about 0.2 µs.
    /// Where small values make the goal false, there is no search (`Checker::soon_false`).
    #[test]
    fn a_failure_costs_little() {
        const SUM: &str = "fn s(n: i64) -> i64 decreases n { if n <= 0 { 0 } else { s(n - 1) + n } }\n";
        const LIST: &str = "type L { nil, cons(h: i64, t: L) }
            fn app(a: L, b: L) -> L { match a { nil => b, cons(h, t) => L.cons(h, app(t, b)) } }
            fn rev(a: L) -> L { match a { nil => L.nil, cons(h, t) => app(rev(t), L.cons(h, L.nil)) } }\n";
        const ACK: &str = "fn ack(m: i64, n: i64, f: i64) -> i64 decreases f { if f <= 0 { 0 } else { if m <= 0 { n + 1 } else {
            if n <= 0 { ack(m - 1, 1, f - 1) } else { ack(m - 1, ack(m, n - 1, f - 1), f - 1) } } } }\n";
        let wrong: String = (1..9).map(|i| format!("  ghost let _: s(n) < s(n + m) + {i} = auto;\\n").replace("\\n", "\n")).collect();
        for (goal, most) in [
            (format!("{SUM}fn bad(n: i64, m: i64) -> s(n) + s(m) < s(n + m) + 1 where 0 <= n, 0 <= m {{ auto }}"), 800_000),
            (format!("{SUM}fn bad(n: i64) -> s(n) < 5 {{ auto }}"), 0),
            (format!("{LIST}fn bad(a: L) -> Eq(L, rev(rev(a)), a) {{ auto }}"), 60_000),
            (format!("{ACK}fn bad(m: i64, n: i64, f: i64) -> n < ack(m, n, f) where 0 <= n, 0 <= m, 9 < f {{ auto }}"), 0),
            (format!("{SUM}proc bad(n: i64, m: i64) -> i64 {{\n{wrong}  0\n}}"), 0),
        ] {
            let (steps, checks) = crate::with_big_stack({
                let goal = goal.clone();
                move || work(&goal)
            });
            assert!(!checks && steps <= most, "{steps} steps, checks: {checks}\n{goal}");
        }
    }
}
