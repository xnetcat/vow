//! Normalisation by evaluation: values with closures, evaluation, quotation back to
//! normal-form terms, and conversion checking with eta for functions.
//!
//! Termination of evaluation on well-typed terms rests on these rules:
//! - a recursive `fn` unfolds only when its structural argument is a fully applied
//!   constructor, and the termination checker guarantees that every recursive call in
//!   its body passes a field of that constructor (a strictly smaller finite value);
//! - a non-recursive `fn` unfolds when saturated and declarations are ordered, so the
//!   unfolding depth is bounded by the declaration order;
//! - `proc`s, axioms, opaque constants and functions without a checked body never unfold;
//! - a match reduces only on a constructor, `Eq.elim` only on `refl`;
//! - eta expansion only adds arguments up to a function's arity;
//! - a `fn` with `decreases`, a `builtin fn` and every other body-less function never
//!   unfold, but for the builtin `Str.len`, which is a number on a literal;
//! - loops, `continue` and `break` evaluate to an inert value: they occur only in proc
//!   bodies, and every `let` bound to a term containing a loop is opaque, so the checker
//!   never needs their value.

use std::cell::{Cell, RefCell};
use std::collections::HashMap;
use std::rc::Rc;

use vow_core::builtins::{Overflowing, BOOL, BOOL_FALSE, BOOL_TRUE, I64, OVERFLOWING, STR, STR_BYTE, STR_LEN};
use vow_core::{canonical_f64, Arith, Arm, Decl, Link, Motive, Mult, Name, Span, Term, TermRef};

use crate::globals::{Constant, Fast, Global, Globals, Kind, Op};
use crate::instances::{is_member, is_member_name, Law};
use crate::look::{Finds, Watch};
use crate::numbered::{Calls, Numbers, NAMING};
use crate::same::{Sieve, Table};
use crate::search::Searches;
use crate::shared::Shared;

pub(crate) type V = Rc<Val>;

/// A term waiting for the values of its innermost binders.
#[derive(Clone)]
pub(crate) struct Clo {
    pub env: Vec<V>,
    pub body: TermRef,
}

/// The values of the variables of a term that is evaluated: those that it was given and, behind them, those that were bound on the way.
pub(crate) struct Here<'e> {
    outer: &'e [V],
    own: Vec<V>,
}

impl Here<'_> {
    /// The value of the variable with de Bruijn index `idx`.
    pub(crate) fn get(&self, idx: usize) -> Option<&V> {
        let from_end = |of: &[V], i: usize| of.len().checked_sub(i + 1);
        match idx.checked_sub(self.own.len()) {
            None => self.own.get(from_end(&self.own, idx)?),
            Some(idx) => self.outer.get(from_end(self.outer, idx)?),
        }
    }
}

pub(crate) enum Val {
    Type(u32),
    /// The sort of linear types.
    Own,
    /// A string literal.
    Str(Rc<[u8]>),
    Pi(Mult, Name, V, Clo),
    Lam(Mult, Name, V, Clo),
    Int(i64),
    Eq(V, V, V),
    Refl(V, V),
    /// A head applied to arguments. Data types, constructors and stuck calls are
    /// neutrals with a `Global` head.
    Neu(Head, Vec<V>),
    /// A float literal, by its canonical bits. No operation on `f64` reduces, not even on
    /// literals: a stuck call is a neutral like any other.
    Float(u64),
}

impl Val {
    /// Whether this is the variable of the level `l` itself.
    pub(crate) fn is_variable(&self, l: usize) -> bool {
        matches!(self, Val::Neu(Head::Var(of), sp) if *of == l && sp.is_empty())
    }
}

#[derive(Clone)]
pub(crate) enum Head {
    /// A variable, by de Bruijn level.
    Var(usize),
    Global(Name),
    Match(Rc<Stuck>),
    /// `Eq.elim(A, a, b, P, h, d)` stuck on `h`.
    Elim(Rc<[V; 6]>),
    /// A hole written in the source. Convertible with anything so that one hole does
    /// not cause a cascade of errors; a declaration containing a hole is always rejected.
    Hole,
    /// The result of evaluating an ill-formed term (or a loop). Convertible with nothing.
    Bad,
    /// An `auto` proof. All `auto` proofs are convertible with each other: `auto` only
    /// inhabits equations, and in the set model the kernel's theory has (no univalence,
    /// equality proofs are unique) every equation has at most one proof.
    Auto,
    /// A law of an instance in its short form (instances.rs).
    Law(Rc<Law>),
}

/// A match whose scrutinee is not a constructor.
pub(crate) struct Stuck {
    /// The call this match is the value of, when it came from unfolding a `fn`: the
    /// function and its arguments. It says nothing new, only how to write the same value
    /// down shortly (`quote_folded`).
    pub call: Option<(Name, Vec<V>)>,
    /// Whether the call took an arm of another `match` before it came to this one. Then the `match` says more than the call.
    pub decided: bool,
    /// The last call that came to this one before any took an arm, if `call` is another. This `match` is the value of that one, too.
    pub inner: Option<Box<(Name, Vec<V>)>>,
    pub scrut: V,
    pub scrut_ty: V,
    pub eq_name: Option<Name>,
    pub motive_name: Name,
    pub motive: Clo,
    pub arms: Vec<StuckArm>,
    pub borrow: bool,
}

pub(crate) struct StuckArm {
    pub ctor: Name,
    pub binders: Vec<Name>,
    pub mults: Vec<Mult>,
    pub span: Span,
    pub body: Clo,
}

pub(crate) fn vvar(level: usize) -> V {
    Rc::new(Val::Neu(Head::Var(level), Vec::new()))
}

pub(crate) fn vglobal(name: &str) -> V {
    Rc::new(Val::Neu(Head::Global(name.into()), Vec::new()))
}

pub(crate) fn vbad() -> V {
    Rc::new(Val::Neu(Head::Bad, Vec::new()))
}

pub(crate) fn is_hole(v: &Val) -> bool {
    matches!(v, Val::Neu(Head::Hole, _))
}

/// The largest normal form, in term nodes, that `quote` writes out. Values share
/// structure but terms do not, so a small value can have an exponentially large normal
/// form; beyond this limit the kernel reports `E2025` instead of running out of memory.
pub(crate) const QUOTE_LIMIT: usize = 1_000_000;

/// The form of facts ([`Ev::form`]) in which everything that is no arithmetic is a number (numbered.rs).
pub(crate) const NUMBERED: usize = 3;

/// The most nodes that `quote` makes for the elaborated declaration, which holds them all. Those of a type that stands in it several times
/// count once (`same.rs`). It is deterministic, as the steps are. The largest in the library has 55,000.
pub(crate) const KEPT_LIMIT: usize = 1_000_000;

/// Pointer pairs compared, whether they are convertible, and the values, pinned so addresses stay unique.
type Memo = HashMap<(usize, usize), (bool, V, V), Fast>;

/// Steps that one declaration may take: one per call of `eval`, `conv` and `quote` on a
/// value, and one per environment entry copied into a closure (so the memory those copies can hold is bounded by the budget
/// too: a step that copies a thousand-entry environment costs a thousand). Evaluation terminates on well-typed terms, but it can take astronomically long
/// (comparing two numerals of size `2^40`), so the kernel counts work deterministically
/// and gives up, rejecting the declaration with `E2038`, when it runs out.
pub(crate) const STEP_LIMIT: u64 = 20_000_000;

/// The deepest nesting of `eval`, `conv` and `quote` calls. Values can be far deeper
/// than any term (a numeral built by recursion), and these functions recurse on them;
/// the limit keeps the recursion within the kernel thread's stack, on top of a checker
/// recursing through a term nested `stack::MAX_NESTING` deep.
pub(crate) const DEPTH_LIMIT: u32 = 100_000;

/// The most parts of all values of constants that are kept, for an evaluator and in the globals, where the types in them count, too, and
/// the deepest nesting of one.
const MOST_PARTS: u32 = 400_000;
const DEEPEST: u32 = 4_000;

/// The arguments of a partial call, the parameters of a constructor and the like that are copied as part of a step. Each one more is a
/// step, as an entry that is copied into a closure is.
const FEW: usize = 8;

/// How many arms, fields or parts of a type are gone through for one step more.
const PER_STEP: usize = 32;

/// The arm for the constructor `name`, and how many arms were looked at beside it. It is mostly at the place `at`, that of the constructor
/// in its type.
fn arm_of<A>(arms: &[A], at: usize, name: &Name, ctor: impl Fn(&A) -> &Name) -> (Option<usize>, usize) {
    if arms.get(at).is_some_and(|a| ctor(a) == name) {
        return (Some(at), 0);
    }
    let found = arms.iter().position(|a| ctor(a) == name);
    (found, found.unwrap_or(arms.len()))
}

/// The work left to one declaration. Shared by every evaluator working on it; once
/// `spent`, evaluation returns ill-formed values, conversion fails and quotation gives
/// up, and the declaration must be rejected (see `Env::check_decl`).
pub(crate) struct Budget {
    left: Cell<u64>,
    pub(crate) depth: Cell<u32>,
    /// The deepest level so far.
    deepest: Cell<u32>,
    spent: Cell<bool>,
    limit: u64,
    /// What the searches for proofs did in the whole declaration (`search.rs`), also in the tries of it before this one.
    pub searches: Rc<Searches>,
    /// What `Env::look` and `Env::proofs` take notes of; `None` in every other check.
    pub watch: Option<Rc<Watch>>,
    /// Where `Env::found` notes what is left out; `None` in every other check.
    pub finds: Option<Finds>,
    /// The deepest type whose member of an interface was asked for: how deep it is nested, the interface and the type.
    pub nested: RefCell<(usize, String, String)>,
}

impl Budget {
    pub fn new(limit: u64) -> Rc<Budget> {
        Budget::watching(limit, None, None)
    }

    pub fn watching(limit: u64, watch: Option<Rc<Watch>>, finds: Option<Finds>) -> Rc<Budget> {
        Budget::with(limit, watch, finds, Rc::default())
    }

    /// All the steps again for another try to check the same declaration, whose searches go on with what is left to them.
    pub fn again(&self) -> Rc<Budget> {
        Budget::with(self.limit, self.watch.clone(), self.finds.clone(), self.searches.clone())
    }

    /// `limit` steps that are not taken from this one, for work on the same declaration.
    pub fn part(&self, limit: u64) -> Rc<Budget> {
        Budget::with(limit, None, None, self.searches.clone())
    }

    /// What is left of this one, from the level that it is at, for a value that is computed apart.
    fn rest(&self) -> Rc<Budget> {
        let rest = Budget::with(self.left.get(), self.watch.clone(), self.finds.clone(), self.searches.clone());
        rest.depth.set(self.depth.get());
        rest.deepest.set(self.depth.get());
        rest.spent.set(self.spent.get());
        rest
    }

    fn with(limit: u64, watch: Option<Rc<Watch>>, finds: Option<Finds>, searches: Rc<Searches>) -> Rc<Budget> {
        let (left, depth, deepest, spent) = (Cell::new(limit), Cell::new(0), Cell::new(0), Cell::new(false));
        Rc::new(Budget { left, depth, deepest, spent, limit, searches, watch, finds, nested: RefCell::default() })
    }

    /// Whether the budget ran out (of steps or of depth).
    pub fn spent(&self) -> bool {
        self.spent.get()
    }

    /// The steps taken so far.
    pub fn used(&self) -> u64 {
        self.limit - self.left.get()
    }

    /// Counts as spent from now on, whatever is left.
    pub fn stop(&self) {
        self.spent.set(true);
    }

    pub fn limit(&self) -> u64 {
        self.limit
    }

    /// Takes one step one level deeper; `false`, and spent for good, when out.
    pub(crate) fn enter(&self) -> bool {
        if self.spent.get() {
            return false;
        }
        match (self.left.get().checked_sub(1), self.depth.get() < DEPTH_LIMIT) {
            (Some(left), true) => {
                self.left.set(left);
                let depth = self.depth.get() + 1;
                self.depth.set(depth);
                if depth > self.deepest.get() {
                    self.deepest.set(depth);
                }
                true
            }
            _ => {
                self.spent.set(true);
                false
            }
        }
    }

    /// Whether `steps` more and `levels` more are left.
    fn has(&self, steps: u64, levels: u32) -> bool {
        steps <= self.left.get() && self.depth.get().saturating_add(levels) <= DEPTH_LIMIT
    }

    /// What `f` gives, and how many levels it went down from here.
    pub fn measured<T>(&self, f: impl FnOnce() -> T) -> (T, u32) {
        let before = self.deepest.replace(self.depth.get());
        let r = f();
        let levels = self.deepest.get() - self.depth.get();
        self.deepest.set(self.deepest.get().max(before));
        (r, levels)
    }

    /// As if `levels` more had been entered, and left again.
    pub fn deep(&self, levels: u32) {
        let depth = self.depth.get().saturating_add(levels);
        if depth > DEPTH_LIMIT {
            self.spent.set(true);
        }
        self.deepest.set(self.deepest.get().max(depth));
    }

    pub(crate) fn leave(&self) {
        self.depth.set(self.depth.get().saturating_sub(1));
    }

    /// Charges for copying `n` environment entries, one step each; spent for good when
    /// that is more than is left.
    fn copied(&self, n: usize) {
        self.charge(n as u64);
    }

    /// Charges for copying `n` arguments, of which a few are part of the step that does it.
    fn copied_args(&self, n: usize) {
        self.copied(n.saturating_sub(FEW));
    }

    /// Charges for going through `n` arms, fields or parts.
    fn passed(&self, n: usize) {
        self.charge((n / PER_STEP) as u64);
    }

    /// Takes `n` steps; spent for good when that is more than is left.
    pub fn charge(&self, n: u64) {
        match self.left.get().checked_sub(n) {
            Some(left) => self.left.set(left),
            None => {
                self.left.set(0);
                self.spent.set(true);
            }
        }
    }
}

/// What the comparison of two values comes to.
enum Same<'v> {
    Is(bool),
    /// They are equal if these two are, and unequal if these are.
    If(&'v V, &'v V),
}

pub(crate) struct Ev<'g> {
    pub g: &'g Globals,
    /// Pairs of values that the current top-level `conv` call compared, by
    /// address. The values themselves are kept alive with them so that an address
    /// cannot be reused by another value while it is in the table.
    memo: RefCell<Memo>,
    /// Term nodes `quote` may still produce.
    pub(crate) fuel: Cell<usize>,
    /// How deep (`Budget::depth`) `quote_small` may go now.
    pub(crate) deepest: Cell<u32>,
    /// Set during `folding`: the values that have a name, by address, with the level
    /// of the variable. Its caller keeps those values alive.
    named: RefCell<Option<HashMap<usize, usize>>>,
    /// With these, during `folding` for the solver: those that are calls of a global.
    pub(crate) calls: RefCell<Calls>,
    /// The steps left for finding them ([`Ev::call_with_name`]).
    pub(crate) naming: Cell<usize>,
    /// Set during `opening`: a call that took an arm before it came to a stop is written as what it came to.
    open: Cell<bool>,
    /// Whether there was one, or was one that could have been.
    pub opened: Cell<bool>,
    /// Set during `in_full`.
    whole: Cell<bool>,
    pub(crate) numbers: RefCell<Numbers>,
    /// The nodes that `q` may still make. One of a type that was written before is not made again.
    may_make: Cell<usize>,
    /// The same for all that `quote_kept` still writes.
    may_keep: Cell<usize>,
    /// The terms that `quote` wrote.
    pub shared: Shared,
    pub budget: Rc<Budget>,
    /// `false` and `true`.
    bools: [Name; 2],
    /// Globals that were asked for, each at a place that its name has by its address: a loop asks for the same few again and again. The
    /// name is held here, so that no other one can get its address.
    recent: RefCell<Vec<Option<(Name, &'g Global)>>>,
    /// How many were not found there since it has its size.
    missed: Cell<usize>,
    /// Empty lists that were used and can be used again.
    spare: RefCell<Vec<Vec<V>>>,
    /// The values of functions without parameters that were asked for, `None` for one that is not kept, and how many parts they have.
    kept: RefCell<HashMap<Name, Option<V>>>,
    parts: Cell<u32>,
    /// The types that were written (same.rs), and the addresses of their terms.
    pub(crate) same: RefCell<Table>,
    pub(crate) sieve: Sieve,
}

/// The places of `Ev::recent` at first and at most, both a power of two. Many evaluators ask for a few globals only.
const RECENT: (usize, usize) = (16, 1024);

/// The most lists in `Ev::spare`, and the largest one.
const SPARE: usize = 64;

/// The most `let`s that [`only_auto`] looks behind, more than a proof by the solver has laws. A longer proof is evaluated as it stands.
const MAX_BEHIND: usize = 64;

/// Whether the first `match` in the function body `t`, if there is one, is the one that `m` is.
fn starts_at(mut t: &Term, m: &Stuck) -> bool {
    loop {
        match t {
            Term::Let { body, .. } => t = body,
            Term::Match { arms, .. } => return matches!((&arms[..], &m.arms[..]), ([a, ..], [b, ..]) if Rc::ptr_eq(&a.body, &b.body.body)),
            _ => return true,
        }
    }
}

/// Whether `t` is `auto` behind ghost `let`s: what the solver proved, with the laws that it used. It has the same value in every
/// environment, whatever the laws are.
fn only_auto(mut t: &Term) -> bool {
    for _ in 0..MAX_BEHIND {
        match t {
            Term::Let { mult: Mult::Ghost, body, .. } => t = body,
            _ => return matches!(t, Term::Auto { .. }),
        }
    }
    false
}

impl<'g> Ev<'g> {
    /// An evaluator with a budget of its own.
    pub fn new(g: &'g Globals) -> Self {
        Ev::with_budget(g, Budget::new(STEP_LIMIT))
    }

    /// An evaluator drawing on `budget`, shared with others working on one declaration.
    pub fn with_budget(g: &'g Globals, budget: Rc<Budget>) -> Self {
        let bools = [BOOL_FALSE.into(), BOOL_TRUE.into()];
        Ev {
            g,
            memo: RefCell::default(),
            fuel: Cell::new(0),
            deepest: Cell::new(u32::MAX),
            named: RefCell::new(None),
            calls: RefCell::default(),
            naming: Cell::new(NAMING),
            open: Cell::new(false),
            opened: Cell::new(false),
            whole: Cell::new(false),
            numbers: RefCell::default(),
            may_make: Cell::new(usize::MAX),
            may_keep: Cell::new(KEPT_LIMIT),
            shared: Shared::default(),
            budget,
            bools,
            recent: RefCell::default(),
            missed: Cell::new(0),
            spare: RefCell::default(),
            kept: RefCell::default(),
            parts: Cell::new(0),
            same: RefCell::default(),
            sieve: Sieve::default(),
        }
    }

    /// The value of `t`; an ill-formed value once the budget is spent.
    pub(crate) fn global(&self, name: &Name) -> Option<&'g Global> {
        let number = Rc::as_ptr(name).cast::<u8>() as usize >> 4;
        let mut recent = self.recent.borrow_mut();
        // No place while it is empty.
        let place = number & recent.len().wrapping_sub(1);
        if let Some(Some((n, g))) = recent.get(place) {
            if Rc::ptr_eq(n, name) {
                return Some(g);
            }
        }
        // Nothing here evaluates: that a global is read for the first time does not ask this evaluator.
        let g = self.g.get(name)?;
        let missed = self.missed.replace(self.missed.get() + 1);
        if missed >= recent.len() && recent.len() < RECENT.1 {
            let more = (recent.len() * 4).max(RECENT.0);
            recent.clear();
            recent.resize(more, None);
            self.missed.set(0);
        }
        let place = number & (recent.len() - 1);
        recent[place] = Some((name.clone(), g));
        Some(g)
    }

    /// An empty list, to be given back by `done`.
    fn list(&self) -> Vec<V> {
        self.spare.borrow_mut().pop().unwrap_or_else(|| Vec::with_capacity(16))
    }

    fn done(&self, mut list: Vec<V>) {
        list.clear();
        let mut spare = self.spare.borrow_mut();
        if spare.len() < SPARE && (1..=SPARE).contains(&list.capacity()) {
            spare.push(list);
        }
    }

    pub fn eval(&self, env: &[V], t: &Term) -> V {
        self.eval_with(env, self.list(), t)
    }

    /// `own`: the values of the innermost variables, behind those of `outer`.
    fn eval_with(&self, outer: &[V], own: Vec<V>, t: &Term) -> V {
        let mut env = Here { outer, own };
        let v = self.eval_in(&mut env, t);
        self.done(env.own);
        v
    }

    pub(crate) fn eval_in(&self, env: &mut Here, t: &Term) -> V {
        if !self.budget.enter() {
            return vbad();
        }
        let v = self.eval_here(env, t);
        self.budget.leave();
        v
    }

    fn eval_here(&self, env: &mut Here, t: &Term) -> V {
        match t {
            Term::Var { idx, .. } => env.get(*idx as usize).cloned().unwrap_or_else(vbad),
            Term::Global { name, .. } => self.unfold(name.clone(), Vec::new()),
            Term::App { .. } => match self.value_once(env, t) {
                Some(v) => v,
                None => self.boxed(self.eval_call(env, t)),
            },
            Term::Int { value, .. } => Rc::new(Val::Int(*value)),
            Term::Str { bytes, .. } => Rc::new(Val::Str(bytes.clone())),
            Term::Auto { .. } => Rc::new(Val::Neu(Head::Auto, Vec::new())),
            // The laws, which may be long proofs themselves, are not evaluated for that.
            Term::Let { .. } if only_auto(t) => Rc::new(Val::Neu(Head::Auto, Vec::new())),
            Term::Let { val, body, .. } => {
                let v = self.eval_in(env, val);
                let before = env.own.len();
                env.own.push(v);
                let v = self.eval_in(env, body);
                env.own.truncate(before);
                v
            }
            Term::Match { scrut, eq_name, arms, .. } => {
                let s = self.got(env, scrut);
                let before = env.own.len();
                if let Got::Truth(b) = s {
                    if let Some(arm) = arms.iter().find(|a| &*a.ctor == if b { "true" } else { "false" }) {
                        if eq_name.is_some() {
                            env.own.push(self.fact(b));
                        }
                        let v = self.eval_in(env, &arm.body);
                        env.own.truncate(before);
                        return v;
                    }
                }
                let s = self.boxed(s);
                if let Some(body) = self.reduce_match(env, &s, eq_name.is_some(), arms) {
                    drop(s);
                    let v = self.eval_in(env, body);
                    env.own.truncate(before);
                    return v;
                }
                self.stuck_match(env, s, t)
            }
            _ => self.eval_other(env, t),
        }
    }

    /// The same as `eval_in`, but a number or a truth value that a builtin computes is not made a value of its own.
    fn got(&self, env: &mut Here, t: &Term) -> Got {
        let easy = match t {
            Term::Int { value, .. } => Some(Got::Int(*value)),
            Term::Var { idx, .. } => {
                env.get(*idx as usize).map(|v| if let Val::Int(n) = &**v { Got::Int(*n) } else { Got::Other(v.clone()) })
            }
            Term::App { .. } => None,
            _ => return Got::Other(self.eval_in(env, t)),
        };
        if !self.budget.enter() {
            return Got::Other(vbad());
        }
        let v = easy.unwrap_or_else(|| self.eval_call(env, t));
        self.budget.leave();
        v
    }

    fn boxed(&self, got: Got) -> V {
        match got {
            Got::Int(n) => Rc::new(Val::Int(n)),
            Got::Truth(b) => Rc::new(Val::Neu(Head::Global(self.bools[usize::from(b)].clone()), Vec::new())),
            Got::Other(v) => v,
        }
    }

    /// The proof that `b` is `b`, for the arm of a match that names the equation.
    fn fact(&self, b: bool) -> V {
        Rc::new(Val::Refl(vglobal(BOOL), self.boxed(Got::Truth(b))))
    }

    /// The call `t`. The arguments of a global are gathered before it is looked at, so that a call of five arguments does not go by way
    /// of five values.
    fn eval_call(&self, env: &mut Here, t: &Term) -> Got {
        let Term::App { fun, arg, .. } = t else { return Got::Other(vbad()) };
        let (mut head, mut count) = (&**fun, 1);
        while let Term::App { fun, .. } = head {
            (head, count) = (&**fun, count + 1);
        }
        let Term::Global { name, .. } = head else {
            let f = self.eval_in(env, fun);
            let a = self.eval_in(env, arg);
            return Got::Other(self.apply(&f, a));
        };
        let kind = self.global(name).map(|g| &g.kind);
        let (arity, computes) = match kind {
            Some(Kind::Fn { arity, body, .. }) => (*arity, body.is_some()),
            Some(Kind::Builtin(op)) => (op.arity(), true),
            _ => (count, false),
        };
        let mut args = if computes { self.list() } else { Vec::with_capacity(count) };
        match (kind, &**fun) {
            (Some(Kind::Builtin(op)), Term::App { arg: first, .. }) if arity == 2 && count == 2 => {
                let (a, b) = (self.got(env, first), self.got(env, arg));
                if let (Some(a), Some(b)) = (a.number(), b.number()) {
                    if let Some(v) = computed(*op, a, b) {
                        self.done(args);
                        return v;
                    }
                }
                args.extend([self.boxed(a), self.boxed(b)]);
            }
            (Some(Kind::Builtin(op)), Term::App { fun: rest, arg: second, .. }) if arity == 3 && count == 3 => {
                let Term::App { arg: first, .. } = &**rest else { return Got::Other(vbad()) };
                let (a, b) = (self.got(env, first), self.got(env, second));
                // It does not rely on the proof.
                if let (Some(a), Some(b)) = (a.number(), b.number()) {
                    if let Some(v) = computed(*op, a, b) {
                        self.done(args);
                        return v;
                    }
                }
                args.extend([self.boxed(a), self.boxed(b), self.eval_in(env, arg)]);
            }
            (Some(Kind::Fn { body: None, .. }), _) if count == 1 && &**name == STR_LEN => {
                let s = self.eval_in(env, arg);
                if let Some(n) = self.length(name, &s) {
                    return Got::Int(n);
                }
                args.push(s);
            }
            (Some(Kind::Fn { body: None, .. }), Term::App { fun: rest, arg: low, .. }) if count == 4 && &**name == STR_BYTE => {
                let Term::App { fun: rest, arg: i, .. } = &**rest else { return Got::Other(vbad()) };
                let Term::App { arg: s, .. } = &**rest else { return Got::Other(vbad()) };
                let (s, i) = (self.eval_in(env, s), self.got(env, i));
                // It does not rely on the two proofs.
                if let Some(b) = i.number().and_then(|i| self.byte(name, &s, i)) {
                    return Got::Int(b);
                }
                args.extend([s, self.boxed(i), self.eval_in(env, low), self.eval_in(env, arg)]);
            }
            _ => {
                args.push(self.eval_in(env, arg));
                let mut rest = fun;
                while let Term::App { fun, arg, .. } = &**rest {
                    args.push(self.eval_in(env, arg));
                    rest = fun;
                }
                args.reverse();
            }
        }
        if arity >= count {
            return Got::Other(self.unfold(name.clone(), args));
        }
        let more = args.split_off(arity);
        Got::Other(more.into_iter().fold(self.unfold(name.clone(), args), |f, a| self.apply(&f, a)))
    }

    /// The terms that a computation seldom meets.
    #[inline(never)]
    fn eval_other(&self, env: &mut Here, t: &Term) -> V {
        match t {
            Term::Type { level, .. } => Rc::new(Val::Type(*level)),
            Term::Pi { mult, name, dom, cod, .. } => {
                Rc::new(Val::Pi(*mult, name.clone(), self.eval_in(env, dom), Clo { env: self.capture_here(env), body: cod.clone() }))
            }
            Term::Lam { mult, name, dom, body, .. } => {
                Rc::new(Val::Lam(*mult, name.clone(), self.eval_in(env, dom), Clo { env: self.capture_here(env), body: body.clone() }))
            }
            Term::Eq { ty, lhs, rhs, .. } => Rc::new(Val::Eq(self.eval_in(env, ty), self.eval_in(env, lhs), self.eval_in(env, rhs))),
            Term::Refl { ty, val, .. } => Rc::new(Val::Refl(self.eval_in(env, ty), self.eval_in(env, val))),
            Term::EqElim { ty, lhs, rhs, motive, proof, base, .. } => {
                let h = self.eval_in(env, proof);
                if let Val::Refl(..) = &*h {
                    return self.eval_in(env, base);
                }
                let [ty, lhs, rhs, motive] = [ty, lhs, rhs, motive].map(|t| self.eval_in(env, t));
                Rc::new(Val::Neu(Head::Elim(Rc::new([ty, lhs, rhs, motive, h, self.eval_in(env, base)])), Vec::new()))
            }
            Term::Hole { .. } => Rc::new(Val::Neu(Head::Hole, Vec::new())),
            Term::Own { .. } => Rc::new(Val::Own),
            Term::Float { bits, .. } => Rc::new(Val::Float(canonical_f64(*bits))),
            Term::Field { field, .. } if is_member_name(field) => self.law(env, t),
            _ => vbad(),
        }
    }

    /// The value of the match `t`, whose scrutinee has the value `scrut`, which is no constructor.
    #[inline(never)]
    fn stuck_match(&self, env: &mut Here, scrut: V, t: &Term) -> V {
        let Term::Match { scrut_ty: Some(st), eq_name, motive: Some(m), arms, borrow, .. } = t else {
            // Only unelaborated input lacks these; the checker never evaluates it.
            return vbad();
        };
        let stuck = Stuck {
            call: None,
            decided: false,
            inner: None,
            borrow: *borrow,
            scrut,
            scrut_ty: self.eval_in(env, st),
            eq_name: eq_name.clone(),
            motive_name: m.name.clone(),
            motive: Clo { env: self.capture_here(env), body: m.body.clone() },
            arms: arms
                .iter()
                .map(|a| StuckArm {
                    ctor: a.ctor.clone(),
                    binders: a.binders.clone(),
                    mults: a.mults.clone(),
                    span: a.span,
                    body: Clo { env: self.capture_here(env), body: a.body.clone() },
                })
                .collect(),
        };
        Rc::new(Val::Neu(Head::Match(Rc::new(stuck)), Vec::new()))
    }

    /// The constructor of a fully applied constructor value: its data type, bare name
    /// and number of parameters.
    fn as_ctor<'v>(&self, v: &'v Val) -> Option<(&'g Name, &'g Name, usize, &'v [V])> {
        self.placed(v).map(|(data, bare, _, params, args)| (data, bare, params, args))
    }

    /// The same, with the place of the constructor in its type before the number of parameters.
    fn placed<'v>(&self, v: &'v Val) -> Option<(&'g Name, &'g Name, usize, usize, &'v [V])> {
        let Val::Neu(Head::Global(c), args) = v else { return None };
        match self.global(c).map(|g| &g.kind) {
            Some(Kind::Ctor { data, bare, at, params, fields }) if args.len() == params + fields => Some((data, bare, *at, *params, args)),
            _ => None,
        }
    }

    /// A copy of `env` for a closure, charged to the budget.
    pub fn capture(&self, env: &[V]) -> Vec<V> {
        self.budget.copied(env.len());
        env.to_vec()
    }

    fn capture_here(&self, env: &Here) -> Vec<V> {
        self.budget.copied(env.outer.len() + env.own.len());
        env.outer.iter().chain(&env.own).cloned().collect()
    }

    pub fn is_ctor_app(&self, v: &Val) -> bool {
        self.as_ctor(v).is_some()
    }

    /// The body of the arm for the constructor `s`, whose fields are put into `env`.
    fn reduce_match<'t>(&self, env: &mut Here, s: &V, has_eq: bool, arms: &'t [Arm]) -> Option<&'t Term> {
        let (data, bare, at, params, args) = self.placed(s)?;
        let (arm, passed) = arm_of(arms, at, bare, |a| &a.ctor);
        self.budget.passed(passed);
        let arm = &arms[arm?];
        self.budget.passed(args.len() - params);
        env.own.extend(args[params..].iter().cloned());
        if has_eq {
            self.budget.copied_args(params);
            let dty = Rc::new(Val::Neu(Head::Global(data.clone()), args[..params].to_vec()));
            env.own.push(Rc::new(Val::Refl(dty, s.clone())));
        }
        Some(&arm.body)
    }

    pub fn inst(&self, c: &Clo, v: V) -> V {
        self.inst_n(c, &[v])
    }

    pub fn inst_n(&self, c: &Clo, vs: &[V]) -> V {
        let mut own = self.list();
        own.extend_from_slice(vs);
        self.eval_with(&c.env, own, &c.body)
    }

    pub fn apply(&self, f: &V, a: V) -> V {
        match &**f {
            Val::Lam(_, _, _, c) => self.inst(c, a),
            Val::Neu(h, sp) => {
                self.budget.copied_args(sp.len());
                let mut sp = sp.clone();
                sp.push(a);
                match h {
                    Head::Global(n) => self.unfold(n.clone(), sp),
                    _ => Rc::new(Val::Neu(h.clone(), sp)),
                }
            }
            _ => vbad(),
        }
    }

    /// `name` applied to `sp`, unfolded when the rules allow it.
    fn unfold(&self, name: Name, sp: Vec<V>) -> V {
        match self.global(&name).map(|g| &g.kind) {
            Some(Kind::Fn { arity, body: Some(body), rec_arg, .. }) if sp.len() == *arity => {
                let go = match rec_arg {
                    None => true,
                    Some(i) => sp.get(*i).is_some_and(|a| self.is_ctor_app(a)),
                };
                if go {
                    let mut v = if *arity == 0 { self.constant(&name, body) } else { self.eval(&sp, body) };
                    // Only a match made by this very evaluation is marked: a value that is
                    // also reachable from elsewhere (an argument the function returned)
                    // could otherwise be made to contain itself.
                    if let Some(Val::Neu(Head::Match(m), rest)) = Rc::get_mut(&mut v) {
                        if let (Some(m), true) = (Rc::get_mut(m), rest.is_empty()) {
                            let inner = m.call.replace((name, sp));
                            if !m.decided && !starts_at(body, m) {
                                m.decided = true;
                                m.inner = inner.map(Box::new);
                            }
                            return v;
                        }
                    }
                    self.done(sp);
                    return v;
                }
            }
            // Both are the operation itself: the one has a proof beside it, which no value depends on, and when
            // the other stops the program there is no value to speak of.
            Some(Kind::Builtin(op @ (Op::Exact(of) | Op::OrStop(of)))) if sp.len() == op.arity() => {
                let mut operands = sp;
                operands.truncate(2);
                return self.unfold(overflowing(*of).wraps.into(), operands);
            }
            Some(Kind::Builtin(op)) if sp.len() == op.arity() => {
                let number = |v: &V| if let Val::Int(n) = &**v { Some(*n) } else { None };
                let v = match &sp[..] {
                    // 64 for 0.
                    [a] => number(a).map(|a| Got::Int(i64::from(a.trailing_zeros()))),
                    // Division has a proof behind the two numbers, which this does not rely on.
                    [a, b, ..] => number(a).zip(number(b)).and_then(|(a, b)| computed(*op, a, b)),
                    _ => None,
                };
                if let Some(v) = v {
                    self.done(sp);
                    return self.boxed(v);
                }
            }
            Some(Kind::Fn { body: None, .. }) if &*name == STR_LEN => {
                if let Some(n) = sp.first().filter(|_| sp.len() == 1).and_then(|s| self.length(&name, s)) {
                    return Rc::new(Val::Int(n));
                }
            }
            Some(Kind::Fn { body: None, .. }) if &*name == STR_BYTE => {
                // The string, the position and two proofs, which this does not rely on.
                if let [s, i, _, _] = &sp[..] {
                    let i = if let Val::Int(i) = &**i { Some(*i) } else { None };
                    if let Some(b) = i.and_then(|i| self.byte(&name, s, i)) {
                        return Rc::new(Val::Int(b));
                    }
                }
            }
            _ => {}
        }
        Rc::new(Val::Neu(Head::Global(name), sp))
    }

    /// The length of the string `s`, if it is a literal and `name` is the builtin that asks for it.
    fn length(&self, name: &Name, s: &V) -> Option<i64> {
        let Val::Str(bytes) = &**s else { return None };
        i64::try_from(bytes.len()).ok().filter(|_| self.global(name).is_some_and(measures_strings))
    }

    /// Its byte number `i`, likewise.
    fn byte(&self, name: &Name, s: &V, i: i64) -> Option<i64> {
        let Val::Str(bytes) = &**s else { return None };
        let byte = bytes.get(usize::try_from(i).ok()?)?;
        self.global(name).is_some_and(reads_strings).then_some(i64::from(*byte))
    }

    /// The value of the function `name` without parameters, whose body is `body`. The first time that this evaluator asks for it, it pays
    /// all steps and levels that it takes to compute the value where nothing is known yet, also when the globals have the value already.
    /// So what a declaration takes does not depend on others. After that the value is there, if it is one of data alone and all that this
    /// evaluator has have at most `MOST_PARTS` parts.
    fn constant(&self, name: &Name, body: &Term) -> V {
        let known = self.kept.borrow().get(name).cloned();
        match known {
            Some(Some(v)) => return v,
            Some(None) => return self.eval(&[], body),
            None => {}
        }
        // Where it does not fit it is computed again, to come to its stop at the same step.
        let c = self.g.constant(name).filter(|c| self.budget.has(c.steps, c.depth)).unwrap_or_else(|| self.compute(name, body));
        self.budget.deep(c.depth);
        self.budget.charge(c.steps);
        if self.budget.spent() {
            return vbad();
        }
        let parts = self.parts.get() + c.parts;
        let keep = c.parts > 0 && parts <= MOST_PARTS;
        if keep {
            self.parts.set(parts);
        }
        self.kept.borrow_mut().insert(name.clone(), keep.then(|| c.value.clone()));
        c.value
    }

    /// The value for `constant`, computed with the steps and levels that are left here. It has 0 parts when it is not to be kept.
    fn compute(&self, name: &Name, body: &Term) -> Constant {
        let own = Ev::with_budget(self.g, self.budget.rest());
        let value = own.eval(&[], body);
        let parts = Cell::new(0);
        let keep = !own.budget.spent() && own.is_data(&value, 0, &parts);
        // Looking at them is work, too.
        own.budget.charge(u64::from(parts.get()));
        // This declaration has paid for all that the value holds, and frees it at its end. In the globals it stays.
        let all = Cell::new(0);
        let small = keep && own.is_small(&value, 0, &all);
        own.budget.passed(all.get() as usize);
        let depth = own.budget.deepest.get() - self.budget.depth.get();
        if own.budget.spent() {
            self.budget.stop();
        }
        let c = Constant { value, steps: own.budget.used(), depth, parts: if keep { parts.get() } else { 0 }, all: all.get() };
        if small && !own.budget.spent() {
            self.g.keep(name, &c, MOST_PARTS);
        }
        c
    }

    /// Whether `v` is made of constructors, numbers and strings alone, at most `MOST_PARTS` of them.
    fn is_data(&self, v: &V, deep: u32, parts: &Cell<u32>) -> bool {
        parts.set(parts.get() + 1);
        if deep > DEEPEST || parts.get() > MOST_PARTS {
            return false;
        }
        match &**v {
            Val::Int(_) | Val::Str(_) => true,
            v => self.as_ctor(v).is_some_and(|(_, _, params, args)| args[params..].iter().all(|a| self.is_data(a, deep + 1, parts))),
        }
    }

    /// Whether `v`, which is data or a parameter of a constructor in it, has at most `MOST_PARTS` parts with all such parameters. Each
    /// cell of a list of `T` can have a `T` of its own, as large as that type is. A type with a function in it is taken for too large: it
    /// holds the variables around it.
    fn is_small(&self, v: &V, deep: u32, parts: &Cell<u32>) -> bool {
        parts.set(parts.get() + 1);
        if deep > DEEPEST || parts.get() > MOST_PARTS {
            return false;
        }
        match &**v {
            Val::Type(_) | Val::Own | Val::Int(_) | Val::Str(_) | Val::Float(_) => true,
            Val::Eq(ty, a, b) => [ty, a, b].iter().all(|a| self.is_small(a, deep + 1, parts)),
            Val::Neu(Head::Global(_), args) => args.iter().all(|a| self.is_small(a, deep + 1, parts)),
            _ => false,
        }
    }

    /// Whether `v` is a function that conversion should eta-expand: a lambda, or a
    /// partially applied non-recursive `fn` (which unfolds once saturated).
    fn lamlike(&self, v: &Val) -> bool {
        match v {
            Val::Lam(..) => true,
            Val::Neu(Head::Global(n), sp) => matches!(
                self.g.get(n).map(|g| &g.kind),
                Some(Kind::Fn { arity, body: Some(_), rec_arg: None, .. }) if sp.len() < *arity
            ),
            _ => false,
        }
    }

    /// Reads a value back as a term in normal form, in a context of `d` variables.
    /// `None` when the normal form has more than `QUOTE_LIMIT` nodes.
    pub fn quote(&self, d: usize, v: &V) -> Option<TermRef> {
        self.quote_max(d, v, QUOTE_LIMIT)
    }

    /// `quote` with a node limit of `limit`.
    pub fn quote_max(&self, d: usize, v: &V, limit: usize) -> Option<TermRef> {
        let saved = self.fuel.replace(limit);
        let r = self.q(d, v);
        self.fuel.set(saved);
        r
    }

    /// What `write` writes with `quote`, for the elaborated declaration. `None` also when that has more than `KEPT_LIMIT` nodes then.
    pub fn quote_kept(&self, write: impl FnOnce() -> Option<TermRef>) -> Option<TermRef> {
        let saved = self.may_make.replace(self.may_keep.get());
        let r = write();
        self.may_keep.set(self.may_make.replace(saved));
        r
    }

    /// Whether `quote_kept` gives nothing more.
    pub fn kept_too_much(&self) -> bool {
        self.may_keep.get() == 0
    }

    /// `quote_max` for a value that is nested at most `levels` deep: a look at one that may be large, from somewhere with little stack
    /// left.
    pub fn quote_small(&self, d: usize, v: &V, limit: usize, levels: u32) -> Option<TermRef> {
        let saved = self.deepest.replace(self.budget.depth.get().saturating_add(levels));
        let r = self.quote_max(d, v, limit);
        self.deepest.set(saved);
        r
    }

    /// The stuck match `m` as a `match`, also when it is the value of a call and `quote` writes that during `folding`.
    pub fn quote_opened(&self, d: usize, m: &Rc<Stuck>, limit: usize) -> Option<TermRef> {
        let saved = self.fuel.replace(limit);
        let r = self.quote_head(d, &Head::Match(m.clone()));
        self.fuel.set(saved);
        r
    }

    /// A term with the value `v` in a context of `d` variables: not in normal form but short.
    /// A value that a variable of `env` was defined as is written as that variable, and a
    /// match that is the stuck body of a `fn` as the call. Both are equal to the normal form
    /// by definition, since evaluating the variable or the call gives the very same value.
    /// Without this the type of the tenth version of a map, `m9` updated, would contain the
    /// bodies of ten updates, one inside the other.
    ///
    /// Two equal values can be written differently, so this is only for terms that are
    /// evaluated again, or where it is no harm that two equal ones are taken for different.
    /// `env` and `tys` are the values and the types of the variables, or of the outermost
    /// ones: then only those are used as names.
    pub fn quote_folded(&self, d: usize, env: &[V], tys: &[V], v: &V) -> Option<TermRef> {
        self.folding(env, tys, false, || self.quote(d, v))
    }

    /// Runs `f`, in which `quote` writes what `quote_folded` describes. With `numbers`, a
    /// variable of type `i64` is not used as a name, so that sums stay visible, and a call that is equal to
    /// one that a variable was defined as, of another type than `Bool`, is written as this variable, too, also if it was computed apart from it.
    pub fn folding<T>(&self, env: &[V], tys: &[V], numbers: bool, f: impl FnOnce() -> T) -> T {
        let (mut named, mut calls) = (HashMap::new(), Calls::default());
        for (level, (x, ty)) in env.iter().zip(tys).enumerate() {
            // Types and functions stay written out: what comes after the kernel reads them.
            let short = !matches!(**ty, Val::Type(_) | Val::Own | Val::Pi(..))
                && !(numbers && matches!(&**ty, Val::Neu(Head::Global(n), _) if **n == *I64))
                && match &**x {
                    Val::Neu(Head::Match(_) | Head::Elim(_), _) => true,
                    Val::Neu(Head::Global(_), args) => !args.is_empty(),
                    _ => false,
                };
            if short {
                named.entry(Rc::as_ptr(x) as usize).or_insert(level);
                // A truth value is not taken for the variable: it may be a comparison, which the solver reads.
                if numbers && !matches!(&**ty, Val::Neu(Head::Global(n), _) if **n == *BOOL) {
                    calls.add(level, x);
                }
            }
        }
        let saved = (self.named.replace(Some(named)), self.calls.replace(calls));
        let r = f();
        self.named.replace(saved.0);
        self.calls.replace(saved.1);
        r
    }

    /// Runs `f`, which is within `folding`. In it, a call that took an arm of a `match` before it came to a stop at another is written as that
    /// one, with its parts still written shortly: `eq(P.p(a, b), P.p(c, d))` as `eq(a, c) && eq(b, d)`, and not as all that the two calls
    /// in it stand for. If the arm is a call that took none, it is written as that: `eq(P.q(a), P.q(b))` as `eq(a, b)`. `opened` says
    /// afterwards whether there was such a call; without one `f` gives what it gives without this.
    pub fn opening<T>(&self, f: impl FnOnce() -> T) -> T {
        self.open.set(true);
        let r = f();
        self.open.set(false);
        r
    }

    /// How facts are written now: 0 in full, 1 during `folding`, 2 during `opening` too, and [`NUMBERED`].
    pub fn form(&self) -> usize {
        let full = if self.whole.get() { 0 } else { NUMBERED };
        self.named.borrow().as_ref().map_or(full, |_| 1 + usize::from(self.open.get()))
    }

    /// Runs `f`, in which facts that are not written shortly are written in full, for who reads their parts.
    pub fn in_full<T>(&self, f: impl FnOnce() -> T) -> T {
        let saved = self.whole.replace(true);
        let r = f();
        self.whole.set(saved);
        r
    }

    fn mk(&self, t: Term) -> TermRef {
        self.shared.term(t)
    }

    fn app(&self, fun: TermRef, arg: TermRef) -> TermRef {
        self.mk(Term::App { fun, arg, span: Span::NONE })
    }

    fn var(&self, idx: u32) -> TermRef {
        self.mk(Term::Var { idx, span: Span::NONE })
    }

    fn name(&self, name: &Name) -> TermRef {
        self.mk(Term::Global { name: name.clone(), span: Span::NONE })
    }

    /// The variable or the call that `v` is written as during `folding`.
    fn folded(&self, d: usize, v: &V) -> Option<Option<TermRef>> {
        let named = self.named.borrow();
        let level = named.as_ref()?.get(&(Rc::as_ptr(v) as usize)).copied();
        drop(named);
        if let Some(l) = level {
            return Some(Some(self.var(u32::try_from(d - 1 - l).unwrap_or(u32::MAX))));
        }
        if let Val::Neu(Head::Global(_), _) = &**v {
            let level = self.call_with_name(v)?;
            return Some(Some(self.var(u32::try_from(d - 1 - level).unwrap_or(u32::MAX))));
        }
        let Val::Neu(Head::Match(m), sp) = &**v else { return None };
        let mut call = m.call.as_ref()?;
        if m.decided {
            self.opened.set(true);
            if self.open.get() {
                call = m.inner.as_deref()?;
            }
        }
        let (name, args) = call;
        let mut t = self.name(name);
        for a in args.iter().chain(sp) {
            match self.q(d, a) {
                Some(a) => t = self.app(t, a),
                None => return Some(None),
            }
        }
        Some(Some(t))
    }

    fn q(&self, d: usize, v: &V) -> Option<TermRef> {
        if self.budget.depth.get() > self.deepest.get() || !self.budget.enter() {
            return None;
        }
        let t = self.q_here(d, v);
        self.budget.leave();
        t
    }

    fn q_here(&self, d: usize, v: &V) -> Option<TermRef> {
        let fuel = self.fuel.get().checked_sub(1)?;
        self.fuel.set(fuel);
        self.may_make.set(self.may_make.get().checked_sub(1)?);
        if let Some(t) = self.folded(d, v) {
            return t;
        }
        if let Val::Neu(Head::Global(n), sp) = &**v {
            return self.quote_call(d, v, n, sp);
        }
        Some(match &**v {
            Val::Type(level) => self.mk(Term::Type { level: *level, span: Span::NONE }),
            Val::Own => self.mk(Term::Own { span: Span::NONE }),
            Val::Str(bytes) => {
                // A literal costs fuel in proportion to its length, so that the printed
                // size of a normal form stays bounded by the limit.
                let extra = bytes.len() / 16;
                self.fuel.set(self.fuel.get().checked_sub(extra)?);
                self.mk(Term::Str { bytes: bytes.clone(), span: Span::NONE })
            }
            Val::Pi(mult, name, dom, c) => self.mk(Term::Pi {
                mult: *mult,
                name: name.clone(),
                dom: self.q(d, dom)?,
                cod: self.q(d + 1, &self.inst(c, vvar(d)))?,
                span: Span::NONE,
            }),
            Val::Lam(mult, name, dom, c) => self.mk(Term::Lam {
                mult: *mult,
                name: name.clone(),
                dom: self.q(d, dom)?,
                body: self.q(d + 1, &self.inst(c, vvar(d)))?,
                span: Span::NONE,
            }),
            Val::Int(value) => self.mk(Term::Int { value: *value, span: Span::NONE }),
            Val::Eq(a, x, y) => self.mk(Term::Eq { ty: self.q(d, a)?, lhs: self.q(d, x)?, rhs: self.q(d, y)?, span: Span::NONE }),
            Val::Refl(a, x) => self.mk(Term::Refl { ty: self.q(d, a)?, val: self.q(d, x)?, span: Span::NONE }),
            Val::Neu(h, sp) => {
                let mut t = self.quote_head(d, h)?;
                for a in sp {
                    t = self.app(t, self.q(d, a)?);
                }
                t
            }
            Val::Float(bits) => self.mk(Term::Float { bits: *bits, span: Span::NONE }),
        })
    }

    /// `v`, the global `n` applied to `sp`.
    fn quote_call(&self, d: usize, v: &V, n: &Name, sp: &[V]) -> Option<TermRef> {
        if sp.is_empty() {
            return Some(self.name(n));
        }
        if !self.plain_head(n, sp.len()) {
            return sp.iter().try_fold(self.name(n), |t, a| Some(self.app(t, self.q(d, a)?)));
        }
        if let Some(s) = self.written_before(d, v) {
            let (size, levels) = s.extent();
            if self.budget.depth.get().saturating_add(levels - 1) > self.deepest.get().saturating_add(1) || !self.pay(&s) {
                return None;
            }
            self.fuel.set(self.fuel.get().checked_sub(size as usize - 1)?);
            return Some(s.term.clone());
        }
        let args = sp.iter().map(|a| self.q(d, a)).collect::<Option<Vec<_>>>()?;
        Some(self.written_once(d, v, n, sp, args))
    }

    fn quote_head(&self, d: usize, h: &Head) -> Option<TermRef> {
        Some(match h {
            Head::Var(l) if *l < d => self.var(u32::try_from(d - 1 - l).unwrap_or(u32::MAX)),
            Head::Var(_) | Head::Hole | Head::Bad => self.mk(Term::Hole { span: Span::NONE }),
            Head::Global(n) => self.name(n),
            Head::Auto => self.mk(Term::Auto { span: Span::NONE }),
            Head::Law(l) => self.quoted_law(d, l)?,
            Head::Elim(p) => self.mk(Term::EqElim {
                ty: self.q(d, &p[0])?,
                lhs: self.q(d, &p[1])?,
                rhs: self.q(d, &p[2])?,
                motive: self.q(d, &p[3])?,
                proof: self.q(d, &p[4])?,
                base: self.q(d, &p[5])?,
                span: Span::NONE,
            }),
            Head::Match(m) => {
                let has_eq = m.eq_name.is_some();
                let mut arms = Vec::new();
                for a in &m.arms {
                    let k = a.binders.len() + usize::from(has_eq);
                    let vars: Vec<V> = (0..k).map(|i| vvar(d + i)).collect();
                    arms.push(Arm {
                        ctor: a.ctor.clone(),
                        binders: a.binders.clone(),
                        mults: a.mults.clone(),
                        body: self.q(d + k, &self.inst_n(&a.body, &vars))?,
                        span: a.span,
                    });
                }
                self.mk(Term::Match {
                    scrut: self.q(d, &m.scrut)?,
                    scrut_ty: Some(self.q(d, &m.scrut_ty)?),
                    eq_name: m.eq_name.clone(),
                    motive: Some(Motive { name: m.motive_name.clone(), body: self.q(d + 1, &self.inst(&m.motive, vvar(d)))? }),
                    arms,
                    borrow: m.borrow,
                    span: Span::NONE,
                })
            }
        })
    }

    /// Definitional equality of two values in a context of `d` variables.
    pub fn conv(&self, d: usize, a: &V, b: &V) -> bool {
        let r = self.conv_in(d, a, b);
        self.memo.borrow_mut().clear();
        r
    }

    /// Values share structure, so conversion must too: comparing two values built from
    /// the same shared parts would otherwise walk them as trees, which can take
    /// exponential time. Within one top-level call every value reachable here has a
    /// fixed meaning (the fresh variables of a sibling scope are distinct objects), so an
    /// identical pointer, or a pointer pair already proved equal, is equal. A pair that is not equal comes again, too, where two calls
    /// have unequal arguments (`same_call`).
    ///
    /// Two calls whose other arguments are equal are equal if their last ones are. Those are compared here and not one level deeper, so a
    /// number like `succ(succ(..))` or a list takes no stack for its length: a page has little of it.
    fn conv_in(&self, d: usize, a: &V, b: &V) -> bool {
        let (mut a, mut b) = (a, b);
        // The pairs whose answer is that for the one that is compared now.
        let mut before = Vec::new();
        let r = loop {
            if Rc::ptr_eq(a, b) {
                break true;
            }
            let key = (Rc::as_ptr(a) as usize, Rc::as_ptr(b) as usize);
            if let Some((known, _, _)) = self.memo.borrow().get(&key) {
                break *known;
            }
            if !self.budget.enter() {
                break false;
            }
            let same = self.conv_step(d, a, b);
            self.budget.leave();
            match same {
                Same::Is(r) => {
                    self.memo.borrow_mut().insert(key, (r, a.clone(), b.clone()));
                    break r;
                }
                Same::If(x, y) => {
                    before.push((key, a, b));
                    (a, b) = (x, y);
                }
            }
        };
        if !before.is_empty() {
            self.memo.borrow_mut().extend(before.into_iter().map(|(key, a, b)| (key, (r, a.clone(), b.clone()))));
        }
        r
    }

    fn conv_step<'v>(&self, d: usize, a: &'v V, b: &'v V) -> Same<'v> {
        if is_hole(a) || is_hole(b) {
            return Same::Is(true);
        }
        if self.same_call(d, a, b) {
            return Same::Is(true);
        }
        if self.lamlike(a) || self.lamlike(b) {
            let x = vvar(d);
            return Same::Is(self.conv_in(d + 1, &self.apply(a, x.clone()), &self.apply(b, x)));
        }
        Same::Is(match (&**a, &**b) {
            (Val::Type(i), Val::Type(j)) => i == j,
            (Val::Int(i), Val::Int(j)) => i == j,
            (Val::Own, Val::Own) => true,
            (Val::Str(x), Val::Str(y)) => x == y,
            (Val::Float(x), Val::Float(y)) => x == y,
            // Whether the function takes its argument as ghost, borrowed or owned is part of
            // its type. `Many` and `Linear` are not told apart: which of the two a binder is
            // follows from its type, and the domains are compared next.
            (Val::Pi(m1, _, a1, c1), Val::Pi(m2, _, a2, c2)) => {
                (*m1 == Mult::Ghost) == (*m2 == Mult::Ghost)
                    && (*m1 == Mult::Ref) == (*m2 == Mult::Ref)
                    && self.conv_in(d, a1, a2)
                    && self.conv_clo(d, c1, c2)
            }
            (Val::Eq(a1, x1, y1), Val::Eq(a2, x2, y2)) => self.conv_in(d, a1, a2) && self.conv_in(d, x1, x2) && self.conv_in(d, y1, y2),
            (Val::Refl(a1, x1), Val::Refl(a2, x2)) => self.conv_in(d, a1, a2) && self.conv_in(d, x1, x2),
            (Val::Neu(h1, s1), Val::Neu(h2, s2)) => {
                if s1.len() != s2.len() || !self.conv_head(d, h1, h2) {
                    return Same::Is(false);
                }
                let (Some((x, s1)), Some((y, s2))) = (s1.split_last(), s2.split_last()) else { return Same::Is(true) };
                if s1.iter().zip(s2).all(|(x, y)| self.conv_in(d, x, y)) {
                    return Same::If(x, y);
                }
                false
            }
            _ => false,
        })
    }

    /// Whether `a` and `b` are calls of the same function with equal arguments: of a member of an instance, or of one whose body came to a
    /// stop at a `match`. Then they are equal, and the body need not be looked at. For nested types it has the body of the next one in
    /// it, and so on. Where this says no, the bodies decide.
    ///
    /// Out of line, like all that only values with members need: `conv_in` is in itself once for each level of a value,
    /// and what it has on the stack decides how deep a value can be in a browser.
    #[inline(never)]
    fn same_call(&self, d: usize, a: &V, b: &V) -> bool {
        // The function, its arguments, and whether the value is what its body came to.
        fn call(v: &Val) -> Option<(&Name, &[V], bool)> {
            match v {
                Val::Neu(Head::Global(n), sp) => Some((n, sp, false)),
                Val::Neu(Head::Match(m), sp) if sp.is_empty() => m.call.as_ref().map(|(n, sp)| (n, &sp[..], true)),
                _ => None,
            }
        }
        let (Some((f, x, s)), Some((g, y, t))) = (call(a), call(b)) else { return false };
        f == g && x.len() == y.len() && (s && t || is_member(self.g, f)) && x.iter().zip(y).all(|(x, y)| self.conv_in(d, x, y))
    }

    #[inline(never)]
    fn same_law(&self, d: usize, a: &Law, b: &Law) -> bool {
        a.name == b.name && a.args.len() == b.args.len() && a.args.iter().zip(&b.args).all(|(x, y)| self.conv_in(d, x, y))
    }

    #[inline(never)]
    fn quoted_law(&self, d: usize, l: &Law) -> Option<TermRef> {
        let args = l.args.iter().map(|a| self.q(d, a)).collect::<Option<_>>()?;
        Some(self.written_law(l, args, Span::NONE))
    }

    fn conv_clo(&self, d: usize, c1: &Clo, c2: &Clo) -> bool {
        let x = vvar(d);
        self.conv_in(d + 1, &self.inst(c1, x.clone()), &self.inst(c2, x))
    }

    fn conv_head(&self, d: usize, h1: &Head, h2: &Head) -> bool {
        match (h1, h2) {
            (Head::Var(a), Head::Var(b)) => a == b,
            (Head::Global(a), Head::Global(b)) => a == b,
            (Head::Auto, Head::Auto) => true,
            (Head::Law(a), Head::Law(b)) => self.same_law(d, a, b),
            (Head::Elim(p1), Head::Elim(p2)) => p1.iter().zip(p2.iter()).all(|(x, y)| self.conv_in(d, x, y)),
            (Head::Match(m1), Head::Match(m2)) => {
                self.conv_in(d, &m1.scrut, &m2.scrut)
                    && self.conv_in(d, &m1.scrut_ty, &m2.scrut_ty)
                    && self.conv_clo(d, &m1.motive, &m2.motive)
                    && m1.arms.len() == m2.arms.len()
                    && m1.arms.iter().enumerate().all(|(i, a1)| {
                        let (a2, passed) = arm_of(&m2.arms, i, &a1.ctor, |a| &a.ctor);
                        self.budget.passed(passed);
                        a2.map(|i| &m2.arms[i]).is_some_and(|a2| {
                            // The proof of the equation comes last. An arm that has it and
                            // does not use it has the value of the same arm without it.
                            let k = a1.binders.len();
                            let vars: Vec<V> = (0..=k).map(|i| vvar(d + i)).collect();
                            let (n1, n2) = (k + usize::from(m1.eq_name.is_some()), k + usize::from(m2.eq_name.is_some()));
                            k == a2.binders.len()
                                && self.conv_in(d + k + 1, &self.inst_n(&a1.body, &vars[..n1]), &self.inst_n(&a2.body, &vars[..n2]))
                        })
                    })
            }
            _ => false,
        }
    }
}

/// The result of a computation with a number or a truth value that has no place of its own.
enum Got {
    Int(i64),
    Truth(bool),
    Other(V),
}

impl Got {
    fn number(&self) -> Option<i64> {
        match self {
            Got::Int(n) => Some(*n),
            Got::Other(v) => {
                if let Val::Int(n) = &**v {
                    Some(*n)
                } else {
                    None
                }
            }
            Got::Truth(_) => None,
        }
    }
}

/// Computes an `i64` builtin of two numbers. Division and remainder by zero stay stuck: they are only reachable with a false proof of
/// non-zeroness.
fn computed(op: Op, a: i64, b: i64) -> Option<Got> {
    Some(match op {
        Op::Add | Op::Exact(Arith::Add) | Op::OrStop(Arith::Add) => Got::Int(a.wrapping_add(b)),
        Op::Sub | Op::Exact(Arith::Sub) | Op::OrStop(Arith::Sub) => Got::Int(a.wrapping_sub(b)),
        Op::Mul | Op::Exact(Arith::Mul) | Op::OrStop(Arith::Mul) => Got::Int(a.wrapping_mul(b)),
        Op::Div if b != 0 => Got::Int(a.wrapping_div(b)),
        Op::Rem if b != 0 => Got::Int(a.wrapping_rem(b)),
        Op::And => Got::Int(a & b),
        Op::Or => Got::Int(a | b),
        Op::Xor => Got::Int(a ^ b),
        // The count modulo 64: `as u32` keeps its low 32 bits, and `wrapping_sh*` the low six of those.
        Op::Shl => Got::Int(a.wrapping_shl(b as u32)),
        Op::ShrU => Got::Int((a as u64).wrapping_shr(b as u32) as i64),
        Op::ShrS => Got::Int(a.wrapping_shr(b as u32)),
        Op::Eq => Got::Truth(a == b),
        Op::Lt => Got::Truth(a < b),
        Op::Le => Got::Truth(a <= b),
        Op::Fits(Arith::Add) => Got::Truth(a.checked_add(b).is_some()),
        Op::Fits(Arith::Sub) => Got::Truth(a.checked_sub(b).is_some()),
        Op::Fits(Arith::Mul) => Got::Truth(a.checked_mul(b).is_some()),
        Op::Div | Op::Rem | Op::Ctz => return None,
    })
}

/// Whether `g`, declared as `Str.len`, is the builtin of that name: `(ref s: Str) -> i64`. A
/// literal exists only where `Str` is the builtin type.
fn measures_strings(g: &Global) -> bool {
    let named = |t: &Term, name: &str| matches!(t, Term::Global { name: n, .. } if **n == *name);
    match g.decl.as_deref() {
        Some(Decl::Extern(e)) => e.link == Link::Builtin && matches!(&e.params[..], [s] if named(&s.ty, STR)) && named(&e.ret, I64),
        _ => false,
    }
}

/// Whether `g`, declared as `Str.byte`, is the builtin of that name: `(ref s: Str, i: i64, lo, hi) -> i64`.
fn reads_strings(g: &Global) -> bool {
    let named = |t: &Term, name: &str| matches!(t, Term::Global { name: n, .. } if **n == *name);
    match g.decl.as_deref() {
        Some(Decl::Extern(e)) => {
            let [s, i, _, _] = &e.params[..] else { return false };
            e.link == Link::Builtin && named(&s.ty, STR) && named(&i.ty, I64) && named(&e.ret, I64)
        }
        _ => false,
    }
}

/// The functions of `op`.
pub(crate) fn overflowing(op: Arith) -> &'static Overflowing {
    &OVERFLOWING[match op {
        Arith::Add => 0,
        Arith::Sub => 1,
        Arith::Mul => 2,
    }]
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::term_util::{app, global, mk};

    /// `body` behind `n` lets of the multiplicity `mult`, each with a value that takes many steps.
    fn behind(n: usize, mult: Mult, body: Term) -> TermRef {
        let int = |value| mk(Term::Int { value, span: Span::NONE });
        let sum = (0..100).fold(int(0), |s, i| app(app(global("i64.add"), s), int(i)));
        (0..n).fold(mk(body), |body, _| {
            let (ty, val) = (Some(global(I64)), sum.clone());
            mk(Term::Let { mult, name: "_".into(), ty, val, body, span: Span::NONE, run: Default::default() })
        })
    }

    #[test]
    fn the_laws_behind_auto_are_not_evaluated() {
        let auto = || Term::Auto { span: Span::NONE };
        let globals = crate::Env::new().globals;
        let steps = |t: &TermRef| {
            let ev = Ev::new(&globals);
            let v = ev.eval(&[], t);
            (ev.budget.used(), matches!(&*v, Val::Neu(Head::Auto, sp) if sp.is_empty()))
        };
        assert_eq!(steps(&behind(0, Mult::Ghost, auto())), (1, true));
        assert_eq!(steps(&behind(32, Mult::Ghost, auto())), (1, true));
        // The same value where they are evaluated: behind too many, and behind one that the program runs.
        for t in [behind(MAX_BEHIND + 1, Mult::Ghost, auto()), behind(1, Mult::Many, auto())] {
            let (n, is_auto) = steps(&t);
            assert!(n > 100 && is_auto, "{n} steps");
        }
        // What is not `auto` has the values of the lets.
        let last = behind(1, Mult::Ghost, Term::Var { idx: 0, span: Span::NONE });
        assert!(matches!(&*Ev::new(&globals).eval(&[], &last), Val::Int(4950)));
    }

    /// A number like `succ(succ(..))` and a list are as deep as they are long, and a page has little stack.
    #[test]
    fn a_long_chain_is_compared_on_one_level() {
        let globals = crate::Env::new().globals;
        let chain = |last: i64| (0..1000).fold(Rc::new(Val::Int(last)), |v: V, _| Rc::new(Val::Neu(Head::Global("succ".into()), vec![v])));
        for (last, equal) in [(1, true), (2, false)] {
            let ev = Ev::new(&globals);
            let (a, b) = (chain(1), chain(last));
            let (same, levels) = ev.budget.measured(|| ev.conv(0, &a, &b));
            assert_eq!((same, levels), (equal, 1));
            // Each pair is a step, so a comparison without end is given up.
            assert!(ev.budget.used() >= 1000, "{}", ev.budget.used());
        }
    }

    /// Values that are kept have one limit for all of them, and are of the globals where they were computed.
    #[test]
    fn kept_values_are_few_and_of_one_place() {
        let g0 = crate::Env::new().globals;
        let mut g = g0.clone();
        let c = |parts| Constant { value: Rc::new(Val::Int(1)), steps: 7, depth: 2, parts: 1, all: parts };
        let there = |g: &Globals| ["a", "b", "c"].map(|n| g.constant(n).is_some());
        for (name, parts) in [("a", 60), ("b", 50), ("c", 40)] {
            g.keep(&name.into(), &c(parts), 100);
        }
        assert_eq!(there(&g), [true, false, true]);
        assert_eq!(there(&g.clone()), [false; 3]);
        let one = || g0.get("i64.add").cloned().unwrap();
        g.insert("new".into(), one());
        assert_eq!(there(&g), [true, false, true]);
        g.insert("new".into(), one());
        assert_eq!(there(&g), [false; 3]);
        g.keep(&"b".into(), &c(100), 100);
        g.remove("new");
        assert_eq!(there(&g), [false; 3]);
    }

    /// What stays in the globals has few parts with the types in it, too. The declaration that computes it can have it all the same.
    #[test]
    fn a_value_with_large_types_does_not_stay() {
        let tree = |n: usize| (0..n).fold("T.leaf".to_string(), |t, _| format!("dbl({t})"));
        let src = |n: usize| {
            format!(
                "type T {{ leaf, two(a: T, b: T) }}
fn dbl(t: T) -> T {{ T.two(t, t) }}
type P(A: Type, B: Type) {{ p(a: A, b: B) }}
type W(A: Type) {{ nil, cons(n: i64, w: W(A)) }}
fn ty(t: T) -> Type {{ match t {{ leaf => i64, two(a, b) => P(ty(a), ty(b)) }} }}
fn rep(t: T, d: T, w: W(ty(d))) -> W(ty(d)) {{ match t {{ leaf => W.cons(1, w), two(a, b) => rep(b, d, rep(a, d, w)) }} }}
fn num(d: T, w: W(ty(d))) -> i64 {{ match w {{ nil => 0, cons(n, r) => n }} }}
fn c() -> W(ty({d})) {{ rep({}, {d}, W.nil()) }}
fn u() -> Eq(i64, num({d}, c()), 1) {{ refl(i64, 1) }}",
                tree(8),
                d = tree(n)
            )
        };
        for (n, stays) in [(2, true), (12, false)] {
            let (mut names, mut env) = (vow_syntax::Globals::with_builtins(), crate::Env::new());
            let builtins =
                std::fs::read_to_string(concat!(env!("CARGO_MANIFEST_DIR"), "/../../std/builtins.vow")).expect("std/builtins.vow");
            for (file, text) in [builtins, src(n)].iter().enumerate() {
                let options = vow_syntax::ParseOptions { allow_builtin: file == 0, visible: None };
                for d in vow_syntax::parse_file(&mut names, file as u32, text, &options).unwrap_or_else(|e| panic!("{e:?}")) {
                    env.check_decl(&d).unwrap_or_else(|e| panic!("{n}: {}: {}", d.name(), e[0].message));
                }
            }
            assert_eq!(env.globals.constant("c").is_some(), stays, "{n}");
        }
    }
}
