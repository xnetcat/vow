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
use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use vow_core::builtins::{Overflowing, BOOL_FALSE, BOOL_TRUE, I64, OVERFLOWING, STR, STR_BYTE, STR_LEN};
use vow_core::{canonical_f64, Arith, Arm, Decl, Link, Motive, Mult, Name, Span, Term, TermRef};

use crate::globals::{Global, Globals, Kind, Op};
use crate::look::{Finds, Watch};
use crate::search::Searches;
use crate::term_util::{app, global, mk, var};

pub(crate) type V = Rc<Val>;

/// A term waiting for the values of its innermost binders.
#[derive(Clone)]
pub(crate) struct Clo {
    pub env: Vec<V>,
    pub body: TermRef,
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
}

/// A match whose scrutinee is not a constructor.
pub(crate) struct Stuck {
    /// The call this match is the value of, when it came from unfolding a `fn`: the
    /// function and its arguments. It says nothing new, only how to write the same value
    /// down shortly (`quote_folded`).
    pub call: Option<(Name, Vec<V>)>,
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

/// Pointer pairs proved convertible, with the values pinned so addresses stay unique.
type Memo = (HashSet<(usize, usize)>, Vec<(V, V)>);

/// Steps that one declaration may take: one per call of `eval`, `conv` and `quote` on a
/// value, and one per environment entry copied into a closure or an extended
/// environment (so the memory those copies can hold is bounded by the budget too: a step
/// that copies a thousand-entry environment costs a thousand). Evaluation terminates on well-typed terms, but it can take astronomically long
/// (comparing two numerals of size `2^40`), so the kernel counts work deterministically
/// and gives up, rejecting the declaration with `E2038`, when it runs out.
pub(crate) const STEP_LIMIT: u64 = 20_000_000;

/// The deepest nesting of `eval`, `conv` and `quote` calls. Values can be far deeper
/// than any term (a numeral built by recursion), and these functions recurse on them;
/// the limit keeps the recursion within the kernel thread's stack, on top of a checker
/// recursing through a term nested `stack::MAX_NESTING` deep.
pub(crate) const DEPTH_LIMIT: u32 = 100_000;

/// The work left to one declaration. Shared by every evaluator working on it; once
/// `spent`, evaluation returns ill-formed values, conversion fails and quotation gives
/// up, and the declaration must be rejected (see `Env::check_decl`).
pub(crate) struct Budget {
    left: Cell<u64>,
    depth: Cell<u32>,
    spent: Cell<bool>,
    limit: u64,
    /// What the searches for proofs did in the whole declaration (`search.rs`), also in the tries of it before this one.
    pub searches: Rc<Searches>,
    /// What `Env::look` and `Env::proofs` take notes of; `None` in every other check.
    pub watch: Option<Rc<Watch>>,
    /// Where `Env::found` notes what is left out; `None` in every other check.
    pub finds: Option<Finds>,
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

    fn with(limit: u64, watch: Option<Rc<Watch>>, finds: Option<Finds>, searches: Rc<Searches>) -> Rc<Budget> {
        let (left, depth, spent) = (Cell::new(limit), Cell::new(0), Cell::new(false));
        Rc::new(Budget { left, depth, spent, limit, searches, watch, finds })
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
    fn enter(&self) -> bool {
        if self.spent.get() {
            return false;
        }
        match (self.left.get().checked_sub(1), self.depth.get() < DEPTH_LIMIT) {
            (Some(left), true) => {
                self.left.set(left);
                self.depth.set(self.depth.get() + 1);
                true
            }
            _ => {
                self.spent.set(true);
                false
            }
        }
    }

    fn leave(&self) {
        self.depth.set(self.depth.get().saturating_sub(1));
    }

    /// Charges for copying `n` environment entries, one step each; spent for good when
    /// that is more than is left.
    fn copied(&self, n: usize) {
        self.charge(n as u64);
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

pub(crate) struct Ev<'g> {
    pub g: &'g Globals,
    /// Pairs of values proved convertible during the current top-level `conv` call, by
    /// address. The values themselves are kept alive in the vector so that an address
    /// cannot be reused by another value while it is in the set.
    memo: RefCell<Memo>,
    /// Term nodes `quote` may still produce.
    fuel: Cell<usize>,
    /// How deep (`Budget::depth`) `quote_small` may go now.
    deepest: Cell<u32>,
    /// Set during `folding`: the values that have a name, by address, with the level
    /// of the variable. Its caller keeps those values alive.
    named: RefCell<Option<HashMap<usize, usize>>>,
    pub budget: Rc<Budget>,
}

/// The most `let`s that [`only_auto`] looks behind, more than a proof by the solver has laws. A longer proof is evaluated as it stands.
const MAX_BEHIND: usize = 64;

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
        Ev {
            g,
            memo: RefCell::new((HashSet::new(), Vec::new())),
            fuel: Cell::new(0),
            deepest: Cell::new(u32::MAX),
            named: RefCell::new(None),
            budget,
        }
    }

    /// The value of `t`; an ill-formed value once the budget is spent.
    pub fn eval(&self, env: &[V], t: &Term) -> V {
        if !self.budget.enter() {
            return vbad();
        }
        let v = self.eval_here(env, t);
        self.budget.leave();
        v
    }

    fn eval_here(&self, env: &[V], t: &Term) -> V {
        match t {
            Term::Var { idx, .. } => {
                let i = *idx as usize;
                if i < env.len() {
                    env[env.len() - 1 - i].clone()
                } else {
                    vbad()
                }
            }
            Term::Global { name, .. } => self.unfold(name.clone(), Vec::new()),
            Term::Type { level, .. } => Rc::new(Val::Type(*level)),
            Term::Pi { mult, name, dom, cod, .. } => {
                Rc::new(Val::Pi(*mult, name.clone(), self.eval(env, dom), Clo { env: self.capture(env), body: cod.clone() }))
            }
            Term::Lam { mult, name, dom, body, .. } => {
                Rc::new(Val::Lam(*mult, name.clone(), self.eval(env, dom), Clo { env: self.capture(env), body: body.clone() }))
            }
            Term::App { fun, arg, .. } => {
                let f = self.eval(env, fun);
                let a = self.eval(env, arg);
                self.apply(&f, a)
            }
            Term::Auto { .. } => Rc::new(Val::Neu(Head::Auto, Vec::new())),
            // The laws, which may be long proofs themselves, are not evaluated for that.
            Term::Let { .. } if only_auto(t) => Rc::new(Val::Neu(Head::Auto, Vec::new())),
            Term::Let { val, body, .. } => {
                let v = self.eval(env, val);
                self.eval(&self.extend(env, [v]), body)
            }
            Term::Int { value, .. } => Rc::new(Val::Int(*value)),
            Term::Eq { ty, lhs, rhs, .. } => Rc::new(Val::Eq(self.eval(env, ty), self.eval(env, lhs), self.eval(env, rhs))),
            Term::Refl { ty, val, .. } => Rc::new(Val::Refl(self.eval(env, ty), self.eval(env, val))),
            Term::EqElim { ty, lhs, rhs, motive, proof, base, .. } => {
                let h = self.eval(env, proof);
                if let Val::Refl(..) = &*h {
                    return self.eval(env, base);
                }
                let parts = [self.eval(env, ty), self.eval(env, lhs), self.eval(env, rhs), self.eval(env, motive), h, self.eval(env, base)];
                Rc::new(Val::Neu(Head::Elim(Rc::new(parts)), Vec::new()))
            }
            Term::Match { scrut, scrut_ty, eq_name, motive, arms, borrow, .. } => {
                let s = self.eval(env, scrut);
                if let Some(v) = self.reduce_match(env, &s, eq_name.is_some(), arms) {
                    return v;
                }
                let (Some(st), Some(m)) = (scrut_ty, motive) else {
                    // Only unelaborated input lacks these; the checker never evaluates it.
                    return vbad();
                };
                let stuck = Stuck {
                    call: None,
                    borrow: *borrow,
                    scrut: s,
                    scrut_ty: self.eval(env, st),
                    eq_name: eq_name.clone(),
                    motive_name: m.name.clone(),
                    motive: Clo { env: self.capture(env), body: m.body.clone() },
                    arms: arms
                        .iter()
                        .map(|a| StuckArm {
                            ctor: a.ctor.clone(),
                            binders: a.binders.clone(),
                            mults: a.mults.clone(),
                            span: a.span,
                            body: Clo { env: self.capture(env), body: a.body.clone() },
                        })
                        .collect(),
                };
                Rc::new(Val::Neu(Head::Match(Rc::new(stuck)), Vec::new()))
            }
            Term::Hole { .. } => Rc::new(Val::Neu(Head::Hole, Vec::new())),
            Term::Own { .. } => Rc::new(Val::Own),
            Term::Str { bytes, .. } => Rc::new(Val::Str(bytes.clone())),
            Term::Float { bits, .. } => Rc::new(Val::Float(canonical_f64(*bits))),
            Term::Loop { .. }
            | Term::Continue { .. }
            | Term::Break { .. }
            | Term::Field { .. }
            | Term::LeftOut { .. }
            | Term::ByType { .. } => vbad(),
        }
    }

    /// The constructor of a fully applied constructor value: its data type, bare name
    /// and number of parameters.
    fn as_ctor<'v>(&self, v: &'v Val) -> Option<(&'g Name, &'g Name, usize, &'v [V])> {
        let Val::Neu(Head::Global(c), args) = v else { return None };
        match self.g.get(c).map(|g| &g.kind) {
            Some(Kind::Ctor { data, bare, params, fields }) if args.len() == params + fields => Some((data, bare, *params, args)),
            _ => None,
        }
    }

    /// A copy of `env` for a closure, charged to the budget.
    pub fn capture(&self, env: &[V]) -> Vec<V> {
        self.budget.copied(env.len());
        env.to_vec()
    }

    /// `env` followed by `extra`, charged to the budget.
    fn extend(&self, env: &[V], extra: impl IntoIterator<Item = V>) -> Vec<V> {
        let mut e = self.capture(env);
        e.extend(extra);
        e
    }

    pub fn is_ctor_app(&self, v: &Val) -> bool {
        self.as_ctor(v).is_some()
    }

    fn reduce_match(&self, env: &[V], s: &V, has_eq: bool, arms: &[Arm]) -> Option<V> {
        let (data, bare, params, args) = self.as_ctor(s)?;
        let arm = arms.iter().find(|a| a.ctor == *bare)?;
        let mut e = self.extend(env, args[params..].iter().cloned());
        if has_eq {
            let dty = Rc::new(Val::Neu(Head::Global(data.clone()), args[..params].to_vec()));
            e.push(Rc::new(Val::Refl(dty, s.clone())));
        }
        Some(self.eval(&e, &arm.body))
    }

    pub fn inst(&self, c: &Clo, v: V) -> V {
        self.eval(&self.extend(&c.env, [v]), &c.body)
    }

    pub fn inst_n(&self, c: &Clo, vs: &[V]) -> V {
        self.eval(&self.extend(&c.env, vs.iter().cloned()), &c.body)
    }

    pub fn apply(&self, f: &V, a: V) -> V {
        match &**f {
            Val::Lam(_, _, _, c) => self.inst(c, a),
            Val::Neu(h, sp) => {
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
        match self.g.get(&name).map(|g| &g.kind) {
            Some(Kind::Fn { arity, body: Some(body), rec_arg, .. }) if sp.len() == *arity => {
                let go = match rec_arg {
                    None => true,
                    Some(i) => sp.get(*i).is_some_and(|a| self.is_ctor_app(a)),
                };
                if go {
                    let mut v = self.eval(&sp, body);
                    // Only a match made by this very evaluation is marked: a value that is
                    // also reachable from elsewhere (an argument the function returned)
                    // could otherwise be made to contain itself.
                    if let Some(Val::Neu(Head::Match(m), rest)) = Rc::get_mut(&mut v) {
                        if let (Some(m), true) = (Rc::get_mut(m), rest.is_empty()) {
                            m.call = Some((name, sp));
                        }
                    }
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
                if let Some(v) = compute(*op, &sp) {
                    return v;
                }
            }
            Some(Kind::Fn { body: None, .. }) if &*name == STR_LEN => {
                let literal = sp.first().and_then(|s| if let Val::Str(bytes) = &**s { Some(bytes.len()) } else { None });
                if let Some(n) = literal.and_then(|n| i64::try_from(n).ok()) {
                    if sp.len() == 1 && self.g.get(&name).is_some_and(measures_strings) {
                        return Rc::new(Val::Int(n));
                    }
                }
            }
            Some(Kind::Fn { body: None, .. }) if &*name == STR_BYTE => {
                // The string, the position and two proofs, which this does not rely on.
                if let [s, i, _, _] = &sp[..] {
                    if let (Val::Str(bytes), Val::Int(i)) = (&**s, &**i) {
                        let byte = usize::try_from(*i).ok().and_then(|i| bytes.get(i)).copied();
                        if let Some(b) = byte.filter(|_| self.g.get(&name).is_some_and(reads_strings)) {
                            return Rc::new(Val::Int(i64::from(b)));
                        }
                    }
                }
            }
            _ => {}
        }
        Rc::new(Val::Neu(Head::Global(name), sp))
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
    /// variable of type `i64` is not used as a name, so that sums stay visible.
    pub fn folding<T>(&self, env: &[V], tys: &[V], numbers: bool, f: impl FnOnce() -> T) -> T {
        let mut named = HashMap::new();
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
            }
        }
        let saved = self.named.replace(Some(named));
        let r = f();
        self.named.replace(saved);
        r
    }

    /// The variable or the call that `v` is written as during `folding`.
    fn folded(&self, d: usize, v: &V) -> Option<Option<TermRef>> {
        let named = self.named.borrow();
        let level = named.as_ref()?.get(&(Rc::as_ptr(v) as usize)).copied();
        drop(named);
        if let Some(l) = level {
            return Some(Some(var(u32::try_from(d - 1 - l).unwrap_or(u32::MAX))));
        }
        let Val::Neu(Head::Match(m), sp) = &**v else { return None };
        let (name, args) = m.call.as_ref()?;
        let mut t = global(name);
        for a in args.iter().chain(sp) {
            match self.q(d, a) {
                Some(a) => t = app(t, a),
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
        if let Some(t) = self.folded(d, v) {
            return t;
        }
        Some(match &**v {
            Val::Type(level) => mk(Term::Type { level: *level, span: Span::NONE }),
            Val::Own => mk(Term::Own { span: Span::NONE }),
            Val::Str(bytes) => {
                // A literal costs fuel in proportion to its length, so that the printed
                // size of a normal form stays bounded by the limit.
                let extra = bytes.len() / 16;
                self.fuel.set(self.fuel.get().checked_sub(extra)?);
                mk(Term::Str { bytes: bytes.clone(), span: Span::NONE })
            }
            Val::Pi(mult, name, dom, c) => mk(Term::Pi {
                mult: *mult,
                name: name.clone(),
                dom: self.q(d, dom)?,
                cod: self.q(d + 1, &self.inst(c, vvar(d)))?,
                span: Span::NONE,
            }),
            Val::Lam(mult, name, dom, c) => mk(Term::Lam {
                mult: *mult,
                name: name.clone(),
                dom: self.q(d, dom)?,
                body: self.q(d + 1, &self.inst(c, vvar(d)))?,
                span: Span::NONE,
            }),
            Val::Int(value) => mk(Term::Int { value: *value, span: Span::NONE }),
            Val::Eq(a, x, y) => mk(Term::Eq { ty: self.q(d, a)?, lhs: self.q(d, x)?, rhs: self.q(d, y)?, span: Span::NONE }),
            Val::Refl(a, x) => mk(Term::Refl { ty: self.q(d, a)?, val: self.q(d, x)?, span: Span::NONE }),
            Val::Neu(h, sp) => {
                let mut t = self.quote_head(d, h)?;
                for a in sp {
                    t = app(t, self.q(d, a)?);
                }
                t
            }
            Val::Float(bits) => mk(Term::Float { bits: *bits, span: Span::NONE }),
        })
    }

    fn quote_head(&self, d: usize, h: &Head) -> Option<TermRef> {
        Some(match h {
            Head::Var(l) if *l < d => var(u32::try_from(d - 1 - l).unwrap_or(u32::MAX)),
            Head::Var(_) | Head::Hole | Head::Bad => mk(Term::Hole { span: Span::NONE }),
            Head::Global(n) => global(n),
            Head::Auto => mk(Term::Auto { span: Span::NONE }),
            Head::Elim(p) => mk(Term::EqElim {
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
                mk(Term::Match {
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
        let mut memo = self.memo.borrow_mut();
        memo.0.clear();
        memo.1.clear();
        r
    }

    /// Values share structure, so conversion must too: comparing two values built from
    /// the same shared parts would otherwise walk them as trees, which can take
    /// exponential time. Within one top-level call every value reachable here has a
    /// fixed meaning (the fresh variables of a sibling scope are distinct objects), so an
    /// identical pointer, or a pointer pair already proved equal, is equal.
    fn conv_in(&self, d: usize, a: &V, b: &V) -> bool {
        if Rc::ptr_eq(a, b) {
            return true;
        }
        let key = (Rc::as_ptr(a) as usize, Rc::as_ptr(b) as usize);
        if self.memo.borrow().0.contains(&key) {
            return true;
        }
        if !self.budget.enter() {
            return false;
        }
        let r = self.conv_step(d, a, b);
        self.budget.leave();
        if r {
            let mut memo = self.memo.borrow_mut();
            memo.0.insert(key);
            memo.1.push((a.clone(), b.clone()));
        }
        r
    }

    fn conv_step(&self, d: usize, a: &V, b: &V) -> bool {
        if is_hole(a) || is_hole(b) {
            return true;
        }
        if self.lamlike(a) || self.lamlike(b) {
            let x = vvar(d);
            return self.conv_in(d + 1, &self.apply(a, x.clone()), &self.apply(b, x));
        }
        match (&**a, &**b) {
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
                s1.len() == s2.len() && self.conv_head(d, h1, h2) && s1.iter().zip(s2).all(|(x, y)| self.conv_in(d, x, y))
            }
            _ => false,
        }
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
            (Head::Elim(p1), Head::Elim(p2)) => p1.iter().zip(p2.iter()).all(|(x, y)| self.conv_in(d, x, y)),
            (Head::Match(m1), Head::Match(m2)) => {
                self.conv_in(d, &m1.scrut, &m2.scrut)
                    && self.conv_in(d, &m1.scrut_ty, &m2.scrut_ty)
                    && self.conv_clo(d, &m1.motive, &m2.motive)
                    && m1.arms.len() == m2.arms.len()
                    && m1.arms.iter().all(|a1| {
                        m2.arms.iter().find(|a2| a2.ctor == a1.ctor).is_some_and(|a2| {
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

fn vbool(b: bool) -> V {
    vglobal(if b { BOOL_TRUE } else { BOOL_FALSE })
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

/// Computes a saturated `i64` builtin on literals. Division and remainder by zero stay
/// stuck: they are only reachable with a false proof of non-zeroness.
fn compute(op: Op, sp: &[V]) -> Option<V> {
    let int = |n: i64| Some(Rc::new(Val::Int(n)));
    if let (Op::Ctz, [a]) = (op, sp) {
        // 64 for 0.
        return if let Val::Int(a) = &**a { int(i64::from(a.trailing_zeros())) } else { None };
    }
    let (Val::Int(a), Val::Int(b)) = (&*sp[0], &*sp[1]) else { return None };
    let (a, b) = (*a, *b);
    match op {
        Op::Add => int(a.wrapping_add(b)),
        Op::Sub => int(a.wrapping_sub(b)),
        Op::Mul => int(a.wrapping_mul(b)),
        Op::Div if b != 0 => int(a.wrapping_div(b)),
        Op::Rem if b != 0 => int(a.wrapping_rem(b)),
        Op::Div | Op::Rem => None,
        Op::And => int(a & b),
        Op::Or => int(a | b),
        Op::Xor => int(a ^ b),
        // The count modulo 64: `as u32` keeps its low 32 bits, and `wrapping_sh*` the low
        // six of those.
        Op::Shl => int(a.wrapping_shl(b as u32)),
        Op::ShrU => int((a as u64).wrapping_shr(b as u32) as i64),
        Op::ShrS => int(a.wrapping_shr(b as u32)),
        Op::Eq => Some(vbool(a == b)),
        Op::Lt => Some(vbool(a < b)),
        Op::Le => Some(vbool(a <= b)),
        Op::Fits(op) => Some(vbool(
            match op {
                Arith::Add => a.checked_add(b),
                Arith::Sub => a.checked_sub(b),
                Arith::Mul => a.checked_mul(b),
            }
            .is_some(),
        )),
        // `unfold` does not come here with these.
        Op::Ctz | Op::Exact(_) | Op::OrStop(_) => None,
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
}
