//! What a failed `auto` says besides its goal: small values for which the goal is false, the case that is left, and a lemma to
//! write. Nothing here takes part in a proof. A lemma is written down only when the goal follows with it, and it says so
//! when `auto` proves the lemma itself.

use std::cell::RefCell;
use std::collections::{BTreeSet, HashMap, HashSet, VecDeque};
use std::rc::Rc;

use vow_core::builtins::{BOOL_FALSE, BOOL_TRUE, I64, REFINED};
use vow_core::{Decl, Ends, FnDecl, FnKind, Mult, Name, Param, Span, Term, TermRef};

use crate::auto::is_global;
use crate::check::{Checker, Ctx};
use crate::globals::{Fast, Global, Globals, Kind};
use crate::hash::term_bytes;
use crate::pretty::{render, unique_names};
use crate::refine::is_refinement;
use crate::search::{By, Induction, Left, AGAIN_LIMIT};
use crate::term_util::{map_free, mk, spine, walk};
use crate::value::{vglobal, vvar, Budget, Head, Val, V};

mod general;

/// Work for all notes on one declaration, and the most for one of them.
const NOTES_LIMIT: u64 = 600_000;
const NOTE_LIMIT: u64 = AGAIN_LIMIT;
/// Work for values that make a goal false, before a search for its proof.
const SOON_LIMIT: u64 = 10_000;
/// Nodes of a goal that a lemma is written for.
const MAX_STATED: usize = 120;
/// Facts that a lemma has as conditions.
const MAX_CONDITIONS: usize = 6;
/// Assignments that are tried on a goal, and values for one variable.
const MAX_TRIED: usize = 10_000;
const MAX_VALUES: usize = 24;
/// Numbers that are tried for every variable, and how many of those in the program are tried as well.
const SMALL: [i64; 5] = [0, 1, 2, -1, 3];
const MAX_NUMBERS: usize = 12;
/// A variable that is in no context, for a value of which nothing is known.
const UNKNOWN: usize = usize::MAX / 2;
/// Functions that are looked at for those that a goal reaches.
const MAX_REACHED: usize = 500;
/// Types inside of a type that are looked at for one that proves something.
const MAX_TYPES: usize = 32;

/// The numbers and the globals in a term, each once, in the order in which they first stand in it.
#[derive(Default)]
pub(crate) struct Mentions {
    numbers: Vec<i64>,
    names: Vec<Name>,
}

impl Mentions {
    fn of(t: &Term) -> Mentions {
        let (mut numbers, mut names): (HashSet<i64>, HashSet<Name, Fast>) = Default::default();
        let mut out = Mentions::default();
        walk(t, 0, &mut |t, _| match t {
            Term::Int { value, .. } if numbers.insert(*value) => out.numbers.push(*value),
            Term::Global { name, .. } if !names.contains(name) => {
                names.insert(name.clone());
                out.names.push(name.clone());
            }
            _ => {}
        });
        out
    }
}

/// Values, and the steps that making them took.
type Made = (Rc<[V]>, u64);

/// What the values are made of that are tried in place of the variables of one statement.
struct Samples {
    numbers: Vec<i64>,
    /// The values of each type without arguments that were made, by its name and how deep they may be, and the steps that it took. They are
    /// asked for again for each variable and for each value of those before it. What is made depends on the type, the depth, the numbers
    /// and the globals, and the last two are the same for the whole statement. A type with arguments is made anew: they are what it is
    /// about. The steps are taken again, so that the work that a statement may take is over at the same one; after that nothing is found
    /// ([`Checker::refute`]), so a list that was cut short by it does no harm.
    made: RefCell<HashMap<(Name, usize), Made, Fast>>,
}

/// The [`Mentions`] of the bodies of functions. Each search asks what its goal reaches ([`Checker::that_run`]), and a body can be as large
/// as that of a checker. Who reads them goes by what it has seen, so that something stands there a second time changes nothing: a name
/// that was seen is passed over, and of a number that was not taken nothing is taken later, as the numbers only get more. So what follows
/// from the mentions is what follows from the body.
///
/// A body is known by the address of its declaration, which does not change and is held here, so that no other one can have that address.
/// Whatever name it has, and in whatever copy of the globals, it says the same.
#[derive(Default)]
pub(crate) struct Mentioned(RefCell<HashMap<*const Decl, Known, Fast>>);

type Known = (Rc<Decl>, Rc<Mentions>);

impl Mentioned {
    /// Those of `body`, which is the body of the function `d`.
    fn of(&self, d: &Rc<Decl>, body: &Term) -> Rc<Mentions> {
        let at = Rc::as_ptr(d);
        if let Some((_, known)) = self.0.borrow().get(&at) {
            return known.clone();
        }
        let found = Rc::new(Mentions::of(body));
        self.0.borrow_mut().insert(at, (d.clone(), found.clone()));
        found
    }
}

/// The variables of a statement with the values that make it false, as text.
pub(crate) type Values = Option<Vec<(String, String)>>;

/// A goal on its own: its variables, the facts about them, and what it says.
struct Statement {
    names: Vec<Name>,
    /// Each in scope of those before it.
    tys: Vec<TermRef>,
    /// The first of them are variables, the others facts.
    params: usize,
    goal: TermRef,
}

/// See [`Checker::says`].
#[derive(Clone, Copy, PartialEq)]
enum Says {
    Nothing,
    /// Nothing, but it takes a value of a type around it to make one.
    Itself,
    Something,
}

impl Statement {
    /// The same for the same statement about variables with the same names.
    fn key(&self) -> Vec<u8> {
        let mut out = Vec::new();
        let texts = self.names.iter().map(|n| n.as_bytes().to_vec());
        for part in texts.chain(self.tys.iter().chain([&self.goal]).map(|t| term_bytes(t))) {
            out.extend((part.len() as u64).to_le_bytes());
            out.extend(part);
        }
        out
    }
}

impl Checker<'_> {
    /// `f` with a part of the work for notes, which is counted apart from the work of checking: what is said when a proof fails does
    /// not change what checks.
    fn for_a_note<T>(&self, f: impl FnOnce(Rc<Budget>) -> T) -> T {
        let searches = &self.ev.budget.searches;
        // The guesses of general.rs come last, and would find nothing left.
        let all = if searches.generalises.get() { &searches.guesses } else { &searches.notes };
        let all = all.get_or_init(|| Budget::new(NOTES_LIMIT));
        let part = Budget::new(NOTE_LIMIT.min(all.limit() - all.used()));
        let r = f(part.clone());
        all.charge(part.used());
        r
    }

    /// Values of the variables for which `goal` computes to something false while every fact in scope computes to something true.
    /// There are none where a fact cannot be computed: it may be what excludes them.
    pub(crate) fn false_for(&self, ctx: &Ctx, goal: &V) -> Option<Vec<(String, String)>> {
        self.refuted(&self.in_scope(ctx, goal)?)
    }

    /// Whether [`Checker::false_for`] finds something soon: then nothing proves `goal`, and a search would only take its whole time.
    /// This is done before every search, also before those that find a proof, so it may take little, and nothing of what checking and
    /// the notes may take: `SOON_LIMIT` is for all of it, and when that is spent the goal is not said to be false.
    pub(crate) fn soon_false(&self, ctx: &Ctx, goal: &V) -> bool {
        let work = self.ev.budget.part(SOON_LIMIT);
        let scope = Checker::with_budget(self.ev.g, false, work.clone()).in_scope(ctx, goal);
        let Some(s) = scope.filter(|_| !work.spent()) else { return false };
        let key = s.key();
        let known = self.ev.budget.searches.refuted.borrow().get(&key).map(Option::is_some);
        known.unwrap_or_else(|| {
            let found = self.refuted_within(&s, work);
            let is_false = found.is_some();
            // Nothing found in so little time says nothing.
            if is_false {
                self.ev.budget.searches.refuted.borrow_mut().insert(key, found);
            }
            is_false
        })
    }

    /// Values of the variables that make `s` false.
    fn refuted(&self, s: &Statement) -> Values {
        let (key, known) = (s.key(), &self.ev.budget.searches.refuted);
        if let Some(found) = known.borrow().get(&key) {
            return found.clone();
        }
        let found = self.for_a_note(|budget| self.refuted_within(s, budget));
        known.borrow_mut().insert(key, found.clone());
        found
    }

    fn refuted_within(&self, s: &Statement, budget: Rc<Budget>) -> Values {
        let (running, numbers) = self.that_run(s);
        let globals = running.as_ref().unwrap_or(self.ev.g);
        let ck = Checker::with_budget(globals, false, budget).for_search();
        // The values are small, and all of them are shown, also when finding them took all steps.
        let shows = Checker::with_budget(globals, false, Budget::new(NOTES_LIMIT));
        let samples = Samples { numbers, made: RefCell::default() };
        let mut tried = 0;
        (1..4).find_map(|depth| {
            let mut env = Vec::new();
            ck.refute(s, &mut env, (depth, &samples), &mut tried).then(|| {
                let shown = env.iter().zip(&s.names).filter(|(v, _)| !matches!(&***v, Val::Refl(..) | Val::Neu(Head::Var(_), _)));
                shown.filter_map(|(v, n)| Some((n.to_string(), render(&*shows.ev.quote(0, &shows.as_written(v))?, &[])))).collect()
            })
        })
    }

    /// `v`, which is made of constructors, with the value of a refinement written without its proof: `12`, not `Month.of(12, ..)`.
    fn as_written(&self, v: &V) -> V {
        let Val::Neu(head @ Head::Global(name), args) = &**v else { return v.clone() };
        let of = name.strip_suffix(REFINED).and_then(|n| n.strip_suffix('.'));
        let decl = of.and_then(|n| self.ev.g.get(n)).and_then(|g| g.decl.as_deref());
        match (decl, args.as_slice()) {
            (Some(Decl::Data(d)), [.., value, _]) if is_refinement(d) => self.as_written(value),
            _ => Rc::new(Val::Neu(head.clone(), args.iter().map(|a| self.as_written(a)).collect())),
        }
    }

    /// The globals in which the functions with `decreases` that `s` reaches compute too, as their `f.unfold` says; `None` when
    /// there are none. Only for values: a call of an unknown would unfold for ever. And the numbers in `s` and in what it reaches,
    /// with those next to them, which are where a comparison changes.
    fn that_run(&self, s: &Statement) -> (Option<Globals>, Vec<i64>) {
        let mut runs: Vec<(Name, Global)> = Vec::new();
        let mut numbers: Vec<i64> = Vec::new();
        let mut seen: HashSet<Name, Fast> = HashSet::default();
        let own = [&s.goal].into_iter().chain(&s.tys).map(|t| Rc::new(Mentions::of(t)));
        let mut todo: VecDeque<Rc<Mentions>> = own.collect();
        while let Some(m) = todo.pop_front() {
            for value in &m.numbers {
                for x in [*value, value.wrapping_add(1), value.wrapping_sub(1)] {
                    if numbers.len() < MAX_NUMBERS && !SMALL.contains(&x) && !numbers.contains(&x) {
                        numbers.push(x);
                    }
                }
            }
            for name in &m.names {
                if seen.len() >= MAX_REACHED || !seen.insert(name.clone()) {
                    continue;
                }
                let Some(g) = self.ev.g.get(name).filter(|g| g.checked) else { continue };
                let (Kind::Fn { arity, .. }, Some(d)) = (&g.kind, &g.decl) else { continue };
                let Decl::Fn(f) = &**d else { continue };
                if f.kind != FnKind::Total {
                    continue;
                }
                todo.push_back(self.ev.g.mentioned.of(d, &f.body));
                if f.has_unfold() {
                    let kind = Kind::Fn { arity: *arity, body: Some(f.body.clone()), rec_arg: None, group: None };
                    runs.push((name.clone(), Global { ty: g.ty.clone(), kind, decl: g.decl.clone(), checked: true }));
                }
            }
        }
        let all = (!runs.is_empty()).then(|| {
            let mut all = self.ev.g.clone();
            runs.into_iter().for_each(|(name, g)| all.insert(name, g));
            all
        });
        (all, numbers)
    }

    /// Looks for values of the variables after `env` that make `s` false.
    fn refute(&self, s: &Statement, env: &mut Vec<V>, size: (usize, &Samples), tried: &mut usize) -> bool {
        let Some(ty) = s.tys.get(env.len()) else {
            let Val::Eq(_, x, y) = &*self.ev.eval(env, &s.goal) else { return false };
            let mut seen = HashSet::new();
            // Without steps nothing is the same as anything, which says nothing about the goal.
            return self.closed(x, &mut seen) && self.closed(y, &mut seen) && !self.ev.conv(0, x, y) && !self.ev.budget.spent();
        };
        for v in &*self.values(&self.ev.eval(env, ty), size) {
            *tried += 1;
            if *tried >= MAX_TRIED || self.ev.budget.spent() {
                return false;
            }
            env.push(v.clone());
            if self.refute(s, env, size, tried) {
                return true;
            }
            env.pop();
        }
        false
    }

    /// Some values of the type `ty`, small ones first, with the numbers of `samples`; none for a type that has no small values.
    fn values(&self, ty: &V, (depth, samples): (usize, &Samples)) -> Rc<[V]> {
        let Val::Neu(Head::Global(n), args) = &**ty else { return self.new_values(ty, (depth, samples)).into() };
        if !args.is_empty() {
            return self.new_values(ty, (depth, samples)).into();
        }
        let key = (n.clone(), depth);
        if let Some((known, steps)) = samples.made.borrow().get(&key) {
            self.ev.budget.charge(*steps);
            return known.clone();
        }
        let before = self.ev.budget.used();
        let made: Rc<[V]> = self.new_values(ty, (depth, samples)).into();
        samples.made.borrow_mut().insert(key, (made.clone(), self.ev.budget.used() - before));
        made
    }

    fn new_values(&self, ty: &V, (depth, samples): (usize, &Samples)) -> Vec<V> {
        if let Val::Eq(a, x, y) = &**ty {
            // A fact about values holds by computing, or not at all.
            return if self.ev.conv(0, x, y) { vec![Rc::new(Val::Refl(a.clone(), x.clone()))] } else { Vec::new() };
        }
        if matches!(&**ty, Val::Own | Val::Type(0)) {
            return vec![vglobal(I64)];
        }
        if matches!(&**ty, Val::Neu(Head::Global(n), args) if &**n == I64 && args.is_empty()) {
            return SMALL.iter().take(depth + 2).chain(&samples.numbers).map(|x| Rc::new(Val::Int(*x))).collect();
        }
        if let Some(args) = self.array_type(ty) {
            let has = |a: &V| match &**a {
                Val::Int(n) => *n >= 0,
                _ => !self.values(a, (depth, samples)).is_empty(),
            };
            // Some array: nothing that looks into it has a value.
            return if args.iter().all(has) { vec![vvar(UNKNOWN)] } else { Vec::new() };
        }
        let Some((data, decl, args)) = self.data_type(ty) else { return Vec::new() };
        let mut out = Vec::new();
        for c in decl.ctors.iter().filter(|c| c.fields.is_empty() || depth > 0) {
            let mut made = vec![args.to_vec()];
            for f in &c.fields {
                let mut longer = Vec::new();
                for env in &made {
                    // No more are made than are taken.
                    if longer.len() == MAX_VALUES {
                        break;
                    }
                    let values = self.values(&self.ev.eval(env, &f.ty), (depth - 1, samples));
                    longer.extend(values.iter().take(MAX_VALUES - longer.len()).map(|v| env.iter().chain([v]).cloned().collect()));
                }
                made = longer;
            }
            let head = Head::Global(format!("{data}.{}", c.name).into());
            let left = (2 * MAX_VALUES).saturating_sub(out.len());
            out.extend(made.into_iter().take(left).map(|args| Rc::new(Val::Neu(head.clone(), args))));
        }
        out
    }

    /// Whether `v` is computed: literals and constructors all the way. `seen`: the parts that were looked at. A value that a program
    /// uses twice is there once, and following it each time would take twice as long for each level.
    fn closed(&self, v: &V, seen: &mut HashSet<*const Val>) -> bool {
        if !seen.insert(Rc::as_ptr(v)) {
            return true;
        }
        match &**v {
            Val::Int(_) => true,
            Val::Neu(Head::Global(n), args) => match self.ev.g.get(n).map(|g| &g.kind) {
                Some(Kind::Ctor { params, .. }) => args.iter().skip(*params).all(|a| matches!(&**a, Val::Refl(..)) || self.closed(a, seen)),
                _ => false,
            },
            _ => false,
        }
    }

    /// The case that `left` is and what is left to prove in it, if that is not just `goal`.
    pub(crate) fn case_left(&self, ctx: &Ctx, goal: &V, left: &Left) -> Option<String> {
        let at = &left.ctx;
        let cases = at.tys[at.depth() - left.added..].iter().filter_map(|ty| {
            let Val::Eq(_, x, made) = &**ty else { return None };
            Some(match &**made {
                Val::Neu(Head::Global(n), _) if &**n == BOOL_TRUE => format!("`{}`", self.show_fact(at, x)),
                Val::Neu(Head::Global(n), _) if &**n == BOOL_FALSE => format!("not `{}`", self.show_fact(at, x)),
                _ => format!("`{}` is `{}`", self.show_fact(at, x), self.show_fact(at, made)),
            })
        });
        let cases: Vec<String> = cases.collect();
        let says = self.show_fact(at, &self.eval(at, &left.goal));
        if cases.is_empty() && says == self.show_fact(ctx, goal) {
            return None;
        }
        let place = if cases.is_empty() { String::new() } else { format!(" when {}", cases.join(", ")) };
        Some(format!("left to prove{place}: {says}"))
    }

    /// A lemma from which `goal` follows, as text, and whether `auto` proves it; `left` is what a search left of the goal.
    pub(crate) fn lemma_for(&self, ctx: &Ctx, goal: &V, left: Option<&Left>, span: Span) -> Option<(String, bool)> {
        let recursive = |n: &Name| match self.ev.g.get(n).map(|g| (&g.kind, g.decl.as_deref())) {
            Some((Kind::Fn { rec_arg: Some(_), .. }, _)) => true,
            Some((_, Some(Decl::Fn(f)))) => f.has_unfold(),
            _ => false,
        };
        let mut open = None;
        // A case of the same goal says nothing about the values in it.
        let in_case = left.map(|l| (&l.ctx, self.eval(&l.ctx, &l.goal), true));
        let in_case = in_case.filter(|(at, says, _)| self.show_fact(at, says) != self.show_fact(ctx, goal));
        for (at, says, rest) in std::iter::once((ctx, goal.clone(), false)).chain(in_case) {
            let mut before = None;
            // Without conditions if it is proved like that.
            for facts in [false, true] {
                let Some(s) = self.statement(at, &says, facts) else { break };
                if self.refuted(&s).is_some() {
                    continue;
                }
                let Some(f) = self.as_lemma(&s, span) else { break };
                let text = written(&f, s.params);
                let helps = if before.as_ref() == Some(&text) { true } else { self.follows_with(&f, ctx, goal, span) };
                // Without what else is in scope the goal is not easier than it was for the search that failed.
                let searched = !rest && self.ev.budget.searches.had_time();
                let new = !(searched && self.is_own_goal(ctx, goal));
                if helps && new && before.as_ref() != Some(&text) && self.proves(&f, span, searched) {
                    return Some((format!("hint: declare this lemma before, which `auto` proves and then uses here: {text}"), true));
                }
                // The lemma that is being checked is not one to write, and neither is one that says the goal again when there is
                // nothing in it that takes an induction.
                if helps && (rest || self.induction.is_none()) && self.functions_in(&s.goal).iter().any(recursive) {
                    open = Some(text.clone());
                }
                before = helps.then_some(text);
            }
        }
        if let Some(text) = self.statement(ctx, goal, false).and_then(|s| self.generalised(ctx, goal, &s, span)) {
            return Some((format!("hint: declare this lemma before, which `auto` proves and then uses here: {text}"), true));
        }
        open.map(|text| {
            let hint = "hint: it follows from this lemma, which `auto` uses here when it is declared before; its proof has to be written";
            (format!("{hint}: {text}"), false)
        })
    }

    /// The globals with the lemma `f`, checked or being checked.
    fn with_lemma(&self, f: &FnDecl, checked: bool, span: Span) -> Globals {
        let pi = |cod: TermRef, p: &Param| mk(Term::Pi { mult: p.mult, name: p.name.clone(), dom: p.ty.clone(), cod, span });
        let ty = f.params.iter().rev().fold(f.ret.clone(), pi);
        let ty = self.eval(&Ctx::default(), &ty);
        let mut g = self.ev.g.clone();
        g.insert(f.name.clone(), Global { ty, kind: Kind::Axiom, decl: Some(Rc::new(Decl::Fn(f.clone()))), checked });
        g
    }

    /// Whether `auto` proves `goal` when the lemma `f` is declared before it.
    fn follows_with(&self, f: &FnDecl, ctx: &Ctx, goal: &V, span: Span) -> bool {
        let g = self.with_lemma(f, true, span);
        self.for_a_note(|budget| {
            let mut ck = Checker::with_budget(&g, false, budget.clone());
            ck.induction = self.induction.clone();
            ck.again = true;
            ck.search_within(ctx, goal, (&[], &[]), span, budget).is_ok()
        })
    }

    /// Whether `goal` is what the lemma that is being checked says, about its parameters, and every induction was tried for it: that
    /// is so when it does not say itself what decreases. Not if there is a fact in scope: without it the goal says more, and an
    /// induction does not have to prove it for each smaller value.
    fn is_own_goal(&self, ctx: &Ctx, goal: &V) -> bool {
        let Some(own) = self.induction.as_ref().filter(|i| i.arity == ctx.depth() && self.rec.is_none()) else { return false };
        let Some(g) = self.ev.g.get(&own.name) else { return false };
        if ctx.tys.iter().any(|ty| self.says(ctx.depth(), ty)) {
            return false;
        }
        let mut says = g.ty.clone();
        for l in 0..own.arity {
            let Val::Pi(.., rest) = &*says else { return false };
            says = self.ev.inst(rest, vvar(l));
        }
        self.ev.conv(ctx.depth(), &says, goal)
    }

    /// Whether `auto` proves the lemma `f`, perhaps by induction; only by induction if `searched` says that it has no other proof.
    fn proves(&self, f: &FnDecl, span: Span, searched: bool) -> bool {
        let g = self.with_lemma(f, false, span);
        let stated = |budget: Rc<Budget>| {
            let mut ck = Checker::with_budget(&g, false, budget);
            ck.again = true;
            let mut ctx = Ctx::default();
            for p in &f.params {
                let ty = ck.eval(&ctx, &p.ty);
                ctx.push_var(p.name.clone(), p.mult, ty);
            }
            let goal = ck.eval(&ctx, &f.ret);
            (ck, ctx, goal)
        };
        let prove = |by: Option<By>, budget: Rc<Budget>| {
            let (mut ck, ctx, goal) = stated(budget.clone());
            ck.induction = by.map(|by| Rc::new(Induction { name: f.name.clone(), arity: f.params.len(), by }));
            ck.search_within(&ctx, &goal, (&[], &[]), span, budget).is_ok()
        };
        let tries = |budget: Rc<Budget>| {
            let (ck, ctx, goal) = stated(budget);
            ck.inductions(&ctx, &goal, span)
        };
        (!searched && self.for_a_note(|budget| prove(None, budget)))
            || self.for_a_note(tries).into_iter().any(|by| self.for_a_note(|budget| prove(Some(by), budget)))
    }

    /// `goal` with the variables that it mentions, and with `facts` the facts that are about these alone.
    fn statement(&self, ctx: &Ctx, goal: &V, facts: bool) -> Option<Statement> {
        let d = ctx.depth();
        let goal = self.stated(d, goal)?;
        let need = self.closed_over(ctx, free(&goal, d))?;
        let is_fact = |l: &usize| !need.contains(l) && matches!(&*ctx.tys[*l], Val::Eq(..));
        let about = |l: &usize| self.stated(d, &ctx.tys[*l]).map(|t| free(&t, d)).is_some_and(|f| !f.is_empty() && f.is_subset(&need));
        let conditions: Vec<usize> = (0..d).filter(|l| facts && is_fact(l) && about(l)).take(MAX_CONDITIONS).collect();
        let (params, all) = (need.len(), need.iter().copied().chain(conditions).collect::<Vec<usize>>());
        self.stating(ctx, &goal, &all, params)
    }

    /// `goal` with every fact in scope and the variables in them. Each fact stands as soon as its variables are there. `None` if there is a
    /// fact that is a function, or one that is too large, and for a goal about numbers alone: the solver finds the values for that.
    fn in_scope(&self, ctx: &Ctx, goal: &V) -> Option<Statement> {
        let ctx = &ctx.with_ran();
        let d = ctx.depth();
        let goal = self.stated(d, goal)?;
        self.functions_in(&goal).first()?;
        let mut all = free(&goal, d);
        for (l, ty) in ctx.tys.iter().enumerate() {
            match &**ty {
                Val::Pi(..) if self.says(d, ty) => return None,
                _ if self.says(d, ty) => {
                    all.insert(l);
                }
                _ => {}
            }
        }
        let mut left = self.closed_over(ctx, all)?;
        let mut order: Vec<usize> = Vec::new();
        while let Some(first) = left.first().copied() {
            let ready = |l: &usize| {
                matches!(&*ctx.tys[*l], Val::Eq(..)) && self.stated(d, &ctx.tys[*l]).is_some_and(|t| free(&t, d).is_disjoint(&left))
            };
            let next = left.iter().copied().find(ready).unwrap_or(first);
            left.remove(&next);
            order.push(next);
        }
        self.stating(ctx, &goal, &order, order.len())
    }

    /// Whether a value of the type `ty` proves something: an equation, or a type that has one in it, or that may have no value. `false`
    /// only when it is known not to: what is overlooked here makes `auto` give up on a goal that it could prove (`soon_false`).
    fn says(&self, d: usize, ty: &V) -> bool {
        let known = &self.ev.budget.searches.says;
        if let Some((_, says)) = known.borrow().get(&Rc::as_ptr(ty)) {
            return *says;
        }
        let says = self.says_of(d, ty, &mut Vec::new()) != Says::Nothing;
        // Without steps the answer says nothing.
        if !self.ev.budget.spent() {
            known.borrow_mut().insert(Rc::as_ptr(ty), (ty.clone(), says));
        }
        says
    }

    /// `seen`: the types that were looked at, each with its arguments, and whether it is one that `ty` is a part of. After many, a type
    /// is said to prove something, which is the safe answer.
    fn says_of(&self, d: usize, ty: &V, seen: &mut Vec<(V, bool)>) -> Says {
        match &**ty {
            // A type variable stands for any type, also for one with values.
            Val::Type(_) | Val::Own | Val::Neu(Head::Var(_), _) => Says::Nothing,
            Val::Pi(.., rest) => self.says_of(d, &self.ev.inst(rest, vvar(UNKNOWN)), seen),
            Val::Neu(Head::Global(n), _) => match self.ev.g.get(n).map(|g| &g.kind) {
                Some(Kind::Data { .. }) => {
                    let Some((_, decl, args)) = self.data_type(ty) else { return Says::Something };
                    if seen.len() >= MAX_TYPES {
                        return Says::Something;
                    }
                    if let Some((_, inside)) = seen.iter().find(|(t, _)| self.ev.conv(d, t, ty)) {
                        return if *inside { Says::Itself } else { Says::Nothing };
                    }
                    let at = seen.len();
                    seen.push((ty.clone(), true));
                    // A value that can only be made of another one of its type cannot be made.
                    let mut made = false;
                    for c in &decl.ctors {
                        let (mut env, mut first) = (args.to_vec(), true);
                        for f in &c.fields {
                            match self.says_of(d, &self.ev.eval(&env, &f.ty), seen) {
                                Says::Something => return Says::Something,
                                Says::Itself => first = false,
                                Says::Nothing => {}
                            }
                            env.push(vvar(UNKNOWN));
                        }
                        made |= first;
                    }
                    seen[at].1 = false;
                    if made {
                        Says::Nothing
                    } else {
                        Says::Something
                    }
                }
                Some(Kind::Opaque) if self.array_type(ty).is_none() => Says::Nothing,
                // What a function computes for an unknown may be an equation, and an axiom may be a type without values.
                _ => Says::Something,
            },
            _ => Says::Something,
        }
    }

    /// The arguments of the array type `ty`, `Bytes(n)` or `Array(T, n)`. These are the `builtin type`s with parameters (std/builtins.vow).
    /// Each has a value when no number among them is negative and the type of the elements has one.
    fn array_type<'a>(&self, ty: &'a V) -> Option<&'a [V]> {
        let Val::Neu(Head::Global(n), args) = &**ty else { return None };
        let is_const = matches!(self.ev.g.get(n)?.decl.as_deref(), Some(Decl::TypeConst(_)));
        (is_const && !args.is_empty()).then_some(args)
    }

    /// `v` as it is stated in a context of `d` variables, if it is not too long.
    fn stated(&self, d: usize, v: &V) -> Option<TermRef> {
        self.ev.folding(&[], &[], false, || self.ev.quote_max(d, v, MAX_STATED))
    }

    /// `some` with the variables in their types.
    fn closed_over(&self, ctx: &Ctx, mut some: BTreeSet<usize>) -> Option<BTreeSet<usize>> {
        let d = ctx.depth();
        let mut need = BTreeSet::new();
        while let Some(l) = some.pop_last() {
            if need.insert(l) {
                some.extend(free(&*self.stated(d, &ctx.tys[l])?, d));
            }
        }
        Some(need)
    }

    /// `goal` in scope of the variables `all`, of which the first `params` have names.
    fn stating(&self, ctx: &Ctx, goal: &TermRef, all: &[usize], params: usize) -> Option<Statement> {
        let d = ctx.depth();
        let moved = |t: &TermRef, to: usize| {
            map_free(t, 0, &|j| {
                let place = d.checked_sub(j as usize + 1).and_then(|l| all.iter().position(|x| *x == l));
                place.and_then(|p| u32::try_from(to.checked_sub(p + 1)?).ok()).unwrap_or(u32::MAX)
            })
        };
        let names = unique_names(&ctx.names);
        Some(Statement {
            names: all.iter().enumerate().map(|(p, l)| if p < params { names[*l].as_str().into() } else { "_".into() }).collect(),
            tys: all.iter().enumerate().map(|(p, l)| Some(moved(&self.stated(d, &ctx.tys[*l])?, p))).collect::<Option<_>>()?,
            params,
            goal: moved(goal, all.len()),
        })
    }

    /// The functions that are called in `t`, without the operations on numbers, in the order in which they are written.
    fn functions_in(&self, t: &Term) -> Vec<Name> {
        let mut out: Vec<Name> = Vec::new();
        walk(t, 0, &mut |t, _| {
            let Term::App { .. } = t else { return };
            let (Term::Global { name, .. }, _) = spine(t) else { return };
            let ours = matches!(self.ev.g.get(name).map(|g| &g.kind), Some(Kind::Fn { .. } | Kind::Axiom));
            if ours && !out.contains(name) {
                out.push(name.clone());
            }
        });
        out
    }

    /// `s` as a lemma, named after the functions that it is about so that `auto` finds it. `None` when it is about none.
    fn as_lemma(&self, s: &Statement, span: Span) -> Option<FnDecl> {
        let about = self.functions_in(&s.goal);
        let first = about.first()?;
        let second = about.get(1).map_or("is", |n| n.rsplit('.').next().unwrap_or("is"));
        let name = format!("{first}_{second}");
        let free = |n: &String| !self.ev.g.contains_key(n.as_str());
        let name = std::iter::once(name.clone()).chain((2..100).map(|i| format!("{name}{i}"))).find(free)?;
        // A parameter hides the function of its name, also where the lemma calls it.
        let mut called = BTreeSet::new();
        for t in s.tys.iter().chain([&s.goal]) {
            walk(t, 0, &mut |t, _| {
                if let Term::Global { name, .. } = t {
                    called.insert(name.clone());
                }
            });
        }
        let mut names: Vec<Name> = Vec::with_capacity(s.names.len());
        for n in &s.names {
            let free = |x: &Name| !called.contains(x) && !names.contains(x) && !s.names.contains(x);
            let other = || (1..).map(|i| Name::from(format!("{n}{i}"))).find(free);
            names.push(if called.contains(n) { other()? } else { n.clone() });
        }
        let param = |(n, ty): (&Name, &TermRef)| Param { mult: Mult::Ghost, name: n.clone(), ty: ty.clone(), span };
        Some(FnDecl {
            kind: FnKind::Total,
            name: name.into(),
            params: names.iter().zip(&s.tys).map(param).collect(),
            ret: s.goal.clone(),
            body: crate::build::auto(span),
            export: false,
            compile: false,
            constant: false,
            member: None,
            decreases: None,
            ends: Ends::Unsaid,
            assumes: Vec::new(),
            limits: Vec::new(),
            span,
            lends: None,
        })
    }
}

/// The levels of the variables of `t`, a term in scope of `d`.
fn free(t: &Term, d: usize) -> BTreeSet<usize> {
    let mut out = BTreeSet::new();
    walk(t, 0, &mut |t, k| {
        if let Term::Var { idx, .. } = t {
            out.extend(idx.checked_sub(k).and_then(|i| d.checked_sub(i as usize + 1)));
        }
    });
    out
}

/// The note that the goal is false for `values`; `facts` says that the facts hold then.
pub(crate) fn false_when(facts: &str, values: &[(String, String)]) -> String {
    if values.is_empty() {
        return "the goal is false: its two sides compute to different values".to_string();
    }
    let values: Vec<String> = values.iter().map(|(x, v)| format!("{x} = {v}")).collect();
    format!("the goal is false{facts} when {}", values.join(", "))
}

/// The lemma `f` in the syntax of LANGUAGE.md, whose parameters after the first `params` are conditions.
fn written(f: &FnDecl, params: usize) -> String {
    let names: Vec<Name> = f.params.iter().map(|p| p.name.clone()).collect();
    // `Eq(Bool, c, false)` is shown as `not c`, which is no text of a program.
    let says = |t: &Term, names: &[Name]| match t {
        Term::Eq { lhs, rhs, .. } if is_global(rhs, BOOL_FALSE) => format!("Eq(Bool, !({}), true)", render(lhs, names)),
        _ => render(t, names),
    };
    let shown = |p: usize| says(&f.params[p].ty, &names[..p]);
    let vars: Vec<String> = (0..params).map(|p| format!("ghost {}: {}", names[p], shown(p))).collect();
    let conditions: Vec<String> = (params..names.len()).map(shown).collect();
    let conditions = if conditions.is_empty() { String::new() } else { format!(" where {}", conditions.join(", ")) };
    format!("`fn {}({}) -> {}{conditions} {{ auto }}`", f.name, vars.join(", "), says(&f.ret, &names))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::Env;
    use vow_syntax::{parse_file, Globals as Names, ParseOptions};

    const ADD: &str = "type N { zero, succ(n: N) } fn add(a: N, b: N) -> N { match a { zero => b, succ(n) => N.succ(add(n, b)) } }\n";

    /// The environment after `src`, and the statement of its last `fn`.
    fn stated(src: &str) -> (Env, Statement) {
        let (mut names, mut env) = (Names::with_builtins(), Env::new());
        let builtins = std::fs::read_to_string(concat!(env!("CARGO_MANIFEST_DIR"), "/../../std/builtins.vow")).expect("std/builtins.vow");
        let mut last = None;
        for (file, text) in [&*builtins, src].into_iter().enumerate() {
            let options = ParseOptions { allow_builtin: file == 0, visible: None };
            for d in parse_file(&mut names, file as u32, text, &options).unwrap_or_else(|e| panic!("{e:?}")) {
                last = env.check_decl(&d).ok();
            }
        }
        let Some(Decl::Fn(f)) = last else { panic!("the last declaration does not check") };
        let tys: Vec<TermRef> = f.params.iter().map(|p| p.ty.clone()).collect();
        (env, Statement { names: f.params.iter().map(|p| p.name.clone()).collect(), params: tys.len(), tys, goal: f.ret })
    }

    /// The values that make `s` false, found with at most `steps`, and whether all were taken.
    fn within(env: &Env, s: &Statement, steps: u64) -> (Option<Vec<(String, String)>>, bool) {
        let budget = Budget::new(steps);
        let found = Checker::new(&env.globals, false).refuted_within(s, budget.clone());
        (found, budget.spent())
    }

    /// Whatever step is the last one, a true goal is not said to be false: `auto` would stop looking for a proof.
    #[test]
    fn no_goal_is_false_because_the_steps_run_out() {
        let (env, s) = stated(&format!("{ADD}fn law(a: N, b: N, c: N) -> Eq(N, add(add(a, b), c), add(a, add(b, c))) {{ auto }}"));
        for steps in 0..3000 {
            assert_eq!(within(&env, &s, steps).0, None, "with {steps} steps");
        }
        assert!(within(&env, &s, 3000).1, "the goal takes more steps than were tried");
    }

    /// A goal that is false is either not said to be, or with all its values.
    #[test]
    fn a_goal_that_is_false_is_shown_with_all_values() {
        let (env, mut s) = stated(&format!("{ADD}fn law(a: N, b: N) -> Eq(N, add(N.succ(a), b), N.succ(add(a, b))) {{ auto }}"));
        let Term::Eq { ty, lhs, span, .. } = &*s.goal else { panic!("an equation") };
        s.goal = mk(Term::Eq { ty: ty.clone(), lhs: lhs.clone(), rhs: mk(Term::Var { idx: 0, span: *span }), span: *span });
        let all = |v: &str| Some(vec![("a".to_string(), v.to_string()), ("b".to_string(), v.to_string())]);
        let found: Vec<_> = (0..200).map(|steps| within(&env, &s, steps).0).collect();
        assert_eq!((found[0].clone(), found[199].clone()), (None, all("N.zero")));
        assert!(found.iter().all(|f| f.is_none() || *f == all("N.zero")), "{found:?}");
    }

    /// What a goal reaches, found by going through each body, each time.
    fn walked(ck: &Checker, s: &Statement) -> (BTreeSet<Name>, Vec<i64>) {
        let (mut runs, mut numbers, mut seen) = (BTreeSet::new(), Vec::new(), BTreeSet::new());
        let mut todo: VecDeque<TermRef> = [s.goal.clone()].into_iter().chain(s.tys.iter().cloned()).collect();
        while let Some(t) = todo.pop_front() {
            walk(&t, 0, &mut |t, _| {
                if let Term::Int { value, .. } = t {
                    for x in [*value, value.wrapping_add(1), value.wrapping_sub(1)] {
                        if numbers.len() < MAX_NUMBERS && !SMALL.contains(&x) && !numbers.contains(&x) {
                            numbers.push(x);
                        }
                    }
                }
                let Term::Global { name, .. } = t else { return };
                if seen.len() >= MAX_REACHED || !seen.insert(name.clone()) {
                    return;
                }
                let Some(Decl::Fn(f)) = ck.ev.g.get(name).filter(|g| g.checked).and_then(|g| g.decl.as_deref()) else { return };
                if f.kind == FnKind::Total {
                    todo.push_back(f.body.clone());
                    if f.has_unfold() {
                        runs.insert(name.clone());
                    }
                }
            });
        }
        (runs, numbers)
    }

    /// What a body mentions is found once for a declaration. Another one of the same name, in globals that share what was found, has its
    /// own.
    #[test]
    fn what_a_body_mentions_belongs_to_one_declaration() {
        let src = |n: i64| {
            format!(
                "{ADD}fn far(x: i64) -> i64 {{ if x == {n} {{ x + {n} }} else {{ {} }} }}
                 fn count(x: i64) -> i64 decreases x {{ if 0 < x {{ count(x - 1) + far(x) }} else {{ 77 }} }}
                 fn law(x: i64, a: N, h: count(x) == 500, k: far(500) == x) -> count(x) == 500 {{ h }}",
                n + 3000
            )
        };
        let (one, s) = stated(&src(1000));
        let (two, _) = stated(&src(5000));
        let mut mixed = one.globals.clone();
        mixed.insert("far".into(), two.globals.get("far").expect("declared").clone());
        for _ in 0..2 {
            let mut all = Vec::new();
            for g in [&one.globals, &mixed] {
                let ck = Checker::new(g, false);
                let (runs, numbers) = ck.that_run(&s);
                let (names, by_hand) = walked(&ck, &s);
                assert_eq!(numbers, by_hand);
                let changed = runs.expect("one is about a number that gets less");
                let rec = |g: &Globals, n: &Name| matches!(g.get(n).map(|g| &g.kind), Some(Kind::Fn { body: Some(_), rec_arg: None, .. }));
                assert_eq!(names.iter().map(|n| &**n).collect::<Vec<_>>(), ["count"]);
                assert!(rec(&changed, &"count".into()));
                all.push(numbers);
            }
            assert!(all[0].contains(&1000) && !all[0].contains(&5000), "{all:?}");
            assert!(all[1].contains(&5000) && !all[1].contains(&1000), "{all:?}");
        }
    }

    /// Values that were made for a type are those that would be made again: not for other arguments of it, nor for another depth. They take
    /// the same steps.
    #[test]
    fn values_that_were_made_are_the_same_as_new_ones() {
        let src = format!(
            "{ADD}type Opt(T: Type) {{ none, some(x: T) }} type Two {{ two(a: N, b: Bool) }} type Nest {{ tip, nest(o: Opt(N), n: Nest) }}
             fn law(a: N, b: Two, c: Opt(N), d: Opt(Bool), e: Opt(Two), f: Nest, g: i64, h: Opt(i64), i: Bool) -> Eq(N, a, a) {{ auto }}"
        );
        let (env, s) = stated(&src);
        let ck = Checker::new(&env.globals, false);
        let fresh = |numbers: &[i64]| Samples { numbers: numbers.to_vec(), made: RefCell::default() };
        let shown = |made: &[V]| made.iter().map(|v| format!("{:?}", ck.ev.quote(0, v))).collect::<Vec<_>>();
        let steps = |f: &dyn Fn() -> Vec<String>| {
            let before = ck.ev.budget.used();
            (f(), ck.ev.budget.used() - before)
        };
        let samples = fresh(&[40, 41]);
        let mut differ = HashSet::new();
        for _ in 0..2 {
            for (depth, ty) in (0..4).flat_map(|d| s.tys.iter().map(move |ty| (d, ty))) {
                let ty = ck.ev.eval(&[], ty);
                // Writing a value takes steps too, the same for both.
                let kept = steps(&|| shown(&ck.values(&ty, (depth, &samples))));
                let new = steps(&|| shown(&ck.new_values(&ty, (depth, &fresh(&[40, 41])))));
                assert_eq!(kept, new);
                differ.insert(kept.0);
            }
        }
        assert!(samples.made.borrow().len() > 8 && differ.len() > 20, "{} and {}", samples.made.borrow().len(), differ.len());
    }

    /// A guess puts a variable for one argument of one call. Where the same call stands twice and is one term, the guesses are those for a
    /// goal in which it is written twice.
    #[test]
    fn a_call_that_is_one_term_in_two_places_is_two() {
        let src = format!(
            "{ADD}fn onto(a: N, b: N) -> N {{ match a {{ zero => b, succ(n) => onto(n, N.succ(b)) }} }}
             fn law(a: N) -> Eq(N, add(onto(a, N.zero), onto(a, N.zero)), add(onto(a, N.zero), onto(a, N.zero))) {{ auto }}"
        );
        let (env, mut s) = stated(&src);
        let ck = Checker::new(&env.globals, false);
        let guesses = |s: &Statement| ck.guesses(s).iter().map(|g| format!("{:?}", g.goal)).collect::<Vec<_>>();
        s.goal = tree(&s.goal);
        let apart = guesses(&s);
        s.goal = ck.ev.shared.whole(s.goal.clone());
        let Term::Eq { lhs, rhs, .. } = &*s.goal else { panic!("an equation") };
        assert!(Rc::ptr_eq(lhs, rhs), "the whole side stands there twice");
        assert!(!apart.is_empty());
        assert_eq!(guesses(&s), apart);
    }

    /// `t` without places in the source, and no node of it twice.
    fn tree(t: &TermRef) -> TermRef {
        crate::term_util::map_terms(t, 0, &|t, _| match &**t {
            Term::Var { idx, .. } => Some(crate::term_util::var(*idx)),
            Term::Global { name, .. } => Some(crate::term_util::global(name)),
            Term::App { fun, arg, .. } => Some(crate::term_util::app(tree(fun), tree(arg))),
            _ => None,
        })
    }
}
