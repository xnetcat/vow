//! The value of a whole number or of a truth value that is computed from nothing but known values, without
//! substitution: a term is evaluated in an environment, and an argument once, when it is needed first.
//!
//! [`Machine::whnf`] does the same by substitution, which copies the body of a function in each call. For a function
//! that reads a text of some thousand bytes, such as `query.verdict`, that is too slow. The rules are the same ones
//! (docs/LANGUAGE.md 5.2 and 6.5). Where one does not apply, the answer here is that nothing is known
//! ([`Stop::Stuck`]), and the machine goes on by itself.

use std::cell::{Cell, OnceCell, RefCell};
use std::collections::HashMap;
use std::rc::Rc;

use vow_core::builtins::{BOOL, BOOL_FALSE, BOOL_TRUE, I64};
use vow_core::{DataDecl, Diag, Name, Span, Term, TermRef};

use crate::codes::E_TOO_DEEP;
use crate::env::*;
use crate::machine::{in_range, Ctx, Machine, R};

/// The most parts of all values of constants that are kept, for a machine and for all, and the deepest nesting of one.
const MOST_PARTS: u32 = 400_000;
const DEEPEST: u32 = 4_000;

/// The arguments given to a partial call that are copied as part of a step when it gets more. Each one more is a step.
const FEW: usize = 8;

/// How many terms of one declaration may be tried here and come to a stop.
const MOST_STUCK: u32 = 16;

/// How many parts of a term with free variables are looked at for values of these.
const MOST_LOOKED_AT: u32 = 10_000;

/// Why there is no value.
pub(crate) enum Stop {
    /// A variable without a value, an axiom, a proc, a builtin: nothing that is computed here.
    Stuck,
    Out(Box<Diag>),
}

impl From<Diag> for Stop {
    fn from(d: Diag) -> Stop {
        Stop::Out(Box::new(d))
    }
}

type V<T> = Result<T, Stop>;

/// A value up to its outermost constructor.
#[derive(Clone)]
enum Val {
    Int(i64),
    Str(Rc<[u8]>),
    /// A constructor with its fields, without the parameters of the type.
    Ctor {
        data: Rc<DataDecl>,
        index: usize,
        fields: Rc<[Later]>,
    },
    /// A function, whose variable is the innermost one of the body.
    Lam(Scope, TermRef),
    /// A global that waits for more arguments.
    Part(Name, Rc<Vec<Later>>),
    Refl,
    /// A type or a proof, which nothing here looks at.
    Other,
}

/// A value that is computed when it is asked for first.
type Later = Rc<RefCell<State>>;

enum State {
    Wait(Scope, TermRef),
    Is(Val),
    /// It is being computed. Nothing that is well-typed asks for it then.
    Busy,
}

fn is(v: Val) -> Later {
    Rc::new(RefCell::new(State::Is(v)))
}

/// The variables of a term: those that were bound on the way, the innermost first, and then the first `outer` ones of the context.
#[derive(Clone, Default)]
struct Scope {
    bound: Around,
    outer: usize,
}

/// The variables that were bound at one place, and those around them.
struct Bound {
    here: Here,
    rest: Around,
    /// How many variables there are, and in how many places, here and around.
    count: usize,
    places: usize,
    /// Some place further out, so that a variable is found in about as many steps as the number of places has binary digits.
    far: Around,
}

type Around = Option<Rc<Bound>>;

fn count(at: &Around) -> usize {
    at.as_ref().map_or(0, |b| b.count)
}

/// The place that one inside of `rest` knows beside `rest` itself. The distances are those of a skew binary number: two of the same size in
/// a row become one.
fn far(rest: &Around) -> Around {
    let places = |at: &Around| at.as_ref().map_or(0, |b| b.places);
    let next = |at: &Around| at.as_ref().and_then(|b| b.far.clone());
    let (one, two) = (next(rest), rest.as_ref().and_then(|b| next(&b.far)));
    if rest.is_some() && places(rest) - places(&one) == places(&one) - places(&two) {
        two
    } else {
        rest.clone()
    }
}

/// The innermost variable comes last.
enum Here {
    One(Later),
    /// The arguments of a call.
    Args(Vec<Later>),
    /// The fields of a constructor.
    Fields(Rc<[Later]>),
}

impl Here {
    fn all(&self) -> &[Later] {
        match self {
            Here::One(v) => std::slice::from_ref(v),
            Here::Args(v) => v,
            Here::Fields(v) => v,
        }
    }
}

impl Scope {
    fn with(self, here: Here) -> Scope {
        let more = here.all().len();
        if more == 0 {
            return self;
        }
        let (count, places) = self.bound.as_ref().map_or((0, 0), |b| (b.count, b.places));
        let far = far(&self.bound);
        Scope { bound: Some(Rc::new(Bound { here, rest: self.bound, count: count + more, places: places + 1, far })), outer: self.outer }
    }
}

/// The value of a function without parameters, all of it computed, with the steps and the levels that this took where nothing was known.
#[derive(Clone)]
pub(crate) struct Constant {
    value: Later,
    fuel: u64,
    levels: u32,
    pub parts: u32,
}

/// The constants that a machine has asked for and paid, `None` for one that is computed each time, and how many parts the others have.
#[derive(Default)]
pub(crate) struct Paid {
    values: RefCell<HashMap<Name, Option<Later>, Fast>>,
    parts: Cell<u32>,
}

/// What an evaluation needs beside the machine.
struct Eval<'m, 'g> {
    m: &'m Machine<'g>,
    ctx: &'m Ctx,
    /// The values of the variables of the context, by their number from the outside.
    outer: RefCell<HashMap<usize, Later, Fast>>,
    /// `false` and `true`, once they were asked for.
    truth: [OnceCell<Val>; 2],
    /// The fields of a constructor that has none.
    none: Rc<[Later]>,
    /// Globals that were asked for, each at a place that its name has by its address, which no other name can get while it is held here.
    recent: RefCell<Vec<Option<(Name, &'g Global)>>>,
    /// How many were not found there since it has its size.
    missed: Cell<usize>,
    /// Whether an argument that is a number or a truth value is computed before the call. Put off, `f(f(f(x)))` is one argument in the other,
    /// and the innermost one is as deep as there are calls. Computed at once it may be one that nobody needs, so this is only for a
    /// term that is too deep the other way.
    eager: bool,
}

/// The places of `Eval::recent` at first and at most, both a power of two. Most evaluations ask for a few globals only.
const RECENT: (usize, usize) = (16, 1024);

/// The value of `t`, a call of a function or a `match` that gives a whole number or a truth value, if all variables in it have
/// known values. `None` if it is no such term or if something in it is not computed here.
pub(crate) fn value(m: &Machine, ctx: &Ctx, t: &TermRef) -> R<Option<TermRef>> {
    if m.stuck.get() >= MOST_STUCK || !gives_literal(m, t) || !known(m, ctx, t)? {
        return Ok(None);
    }
    let run = |eager| {
        let (outer, recent) = (RefCell::default(), RefCell::default());
        let e = Eval { m, ctx, outer, truth: Default::default(), none: Rc::new([]), recent, missed: Cell::new(0), eager };
        e.eval(Scope { bound: None, outer: ctx.len() }, t.clone())
    };
    let first = match run(false) {
        Err(Stop::Out(d)) if d.code == E_TOO_DEEP => run(true),
        r => r,
    };
    match first {
        Ok(Val::Int(value)) => Ok(Some(mk(Term::Int { value, span: Span::NONE }))),
        Ok(Val::Ctor { data, index, .. }) if &*data.name == BOOL => {
            Ok(data.ctors.get(index).map(|c| global(if &*c.name == "true" { BOOL_TRUE } else { BOOL_FALSE })))
        }
        Err(Stop::Out(d)) => Err(*d),
        Ok(_) | Err(Stop::Stuck) => {
            m.stuck.set(m.stuck.get() + 1);
            Ok(None)
        }
    }
}

/// Whether `t` is a complete call of a function with a body, or a `match`, whose result is an `i64` or a `Bool`.
fn gives_literal(m: &Machine, t: &TermRef) -> bool {
    let literal = |ty: &TermRef| matches!(&**ty, Term::Global { name, .. } if matches!(&**name, BOOL | I64));
    if let Term::Match { motive: Some(motive), .. } = &**t {
        return literal(&motive.body);
    }
    let (mut head, mut given) = (t, 0);
    while let Term::App { fun, .. } = &**head {
        (head, given) = (fun, given + 1);
    }
    let Term::Global { name, .. } = &**head else { return false };
    let Some(Global { ty, kind: Kind::Fn { arity, body: Some(_), .. }, .. }) = m.g.get(name) else { return false };
    let mut ty = ty;
    for _ in 0..*arity {
        let Term::Pi { cod, .. } = &**ty else { return false };
        ty = cod;
    }
    given == *arity && literal(ty)
}

/// Whether each free variable of `t` was defined by a `let`, in whose value the same holds.
fn known(m: &Machine, ctx: &Ctx, t: &TermRef) -> R<bool> {
    // The variables from the outside that are asked for.
    let mut asked = vec![false; ctx.len()];
    let mut terms = vec![(t.clone(), 0, ctx.len())];
    let mut left = MOST_LOOKED_AT;
    while let Some((t, bound, outer)) = terms.pop() {
        if m.fv(&t)? <= bound {
            continue;
        }
        left -= 1;
        if left == 0 {
            return Ok(false);
        }
        if let Term::Var { idx, .. } = &*t {
            let Some(level) = outer.checked_sub((*idx - bound) as usize + 1) else { return Ok(false) };
            if !std::mem::replace(&mut asked[level], true) {
                let Some(def) = &ctx.e[level].def else { return Ok(false) };
                terms.push((def.clone(), 0, level));
            }
            continue;
        }
        for_children_under(&t, &mut |c, n| terms.push((c.clone(), bound.saturating_add(u32::try_from(n).unwrap_or(u32::MAX)), outer)));
    }
    Ok(true)
}

impl<'g> Eval<'_, 'g> {
    fn global(&self, name: &Name) -> Option<&'g Global> {
        let number = Rc::as_ptr(name).cast::<u8>() as usize >> 4;
        let mut recent = self.recent.borrow_mut();
        // No place while it is empty.
        if let Some(Some((n, g))) = recent.get(number & recent.len().wrapping_sub(1)) {
            if Rc::ptr_eq(n, name) {
                return Some(g);
            }
        }
        let g = self.m.g.get(name)?;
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

    fn later(&self, scope: &Scope, t: &TermRef) -> V<Later> {
        Ok(match &**t {
            Term::Var { idx, .. } => self.variable(scope, *idx)?,
            Term::Int { value, .. } => is(Val::Int(*value)),
            Term::Str { bytes, .. } => is(Val::Str(bytes.clone())),
            Term::Global { .. } => Rc::new(RefCell::new(State::Wait(Scope::default(), t.clone()))),
            Term::App { fun, arg: second, .. } => match self.at_hand(scope, fun, second) {
                Some(v) => is(v),
                None if self.eager && self.gives_number(t) => match self.eval(scope.clone(), t.clone()) {
                    Ok(v) => is(v),
                    // Nothing says that it is needed.
                    Err(Stop::Stuck) => Rc::new(RefCell::new(State::Wait(scope.clone(), t.clone()))),
                    Err(out) => return Err(out),
                },
                None => Rc::new(RefCell::new(State::Wait(scope.clone(), t.clone()))),
            },
            _ => Rc::new(RefCell::new(State::Wait(scope.clone(), t.clone()))),
        })
    }

    /// Whether `t` is a complete call that gives a number or a truth value.
    fn gives_number(&self, t: &TermRef) -> bool {
        let (head, count) = head(t);
        let Term::Global { name, .. } = head else { return false };
        matches!(self.global(name).map(|g| &g.kind), Some(Kind::Prim(op)) if op.arity() == count) || gives_literal(self.m, t)
    }

    /// The value of `i + 1` and its like, `fun` applied to `second`, where the variables have been computed already: that is less work
    /// than to put it off.
    fn at_hand(&self, scope: &Scope, fun: &Term, second: &Term) -> Option<Val> {
        let Term::App { fun, arg: first, .. } = fun else { return None };
        let Term::Global { name, .. } = &**fun else { return None };
        let number = |t: &Term| match t {
            Term::Int { value, .. } => Some(*value),
            Term::Var { idx, .. } => match &*self.variable(scope, *idx).ok()?.borrow() {
                State::Is(Val::Int(n)) => Some(*n),
                _ => None,
            },
            _ => None,
        };
        let (a, b) = (number(first)?, number(second)?);
        match &self.global(name)?.kind {
            Kind::Prim(op) if op.arity() == 2 => self.compute(*op, a, b).ok(),
            _ => None,
        }
    }

    fn variable(&self, scope: &Scope, idx: u32) -> V<Later> {
        let (idx, bound) = (idx as usize, count(&scope.bound));
        // Its number from the outside.
        if let Some(number) = bound.checked_sub(idx + 1) {
            let mut at = &scope.bound;
            while let Some(b) = at {
                if let Some(i) = number.checked_sub(count(&b.rest)) {
                    return b.here.all().get(i).cloned().ok_or(Stop::Stuck);
                }
                at = if number < count(&b.far) { &b.far } else { &b.rest };
            }
            return Err(Stop::Stuck);
        }
        let level = scope.outer.checked_sub(idx - bound + 1).ok_or(Stop::Stuck)?;
        if let Some(v) = self.outer.borrow().get(&level) {
            return Ok(v.clone());
        }
        let def = self.ctx.e.get(level).and_then(|e| e.def.clone()).ok_or(Stop::Stuck)?;
        let v = Rc::new(RefCell::new(State::Wait(Scope { bound: None, outer: level }, def)));
        self.outer.borrow_mut().insert(level, v.clone());
        Ok(v)
    }

    fn force(&self, l: &Later) -> V<Val> {
        if let State::Is(v) = &*l.borrow() {
            return Ok(v.clone());
        }
        let State::Wait(scope, t) = l.replace(State::Busy) else { return Err(Stop::Stuck) };
        let v = self.eval(scope, t)?;
        l.replace(State::Is(v.clone()));
        Ok(v)
    }

    /// The value of the call `t` of the builtin `name` with `count` arguments. It needs the numbers and strings among them in any case, so
    /// nothing is put off. `None` if it is no such call.
    fn builtin(&self, scope: &Scope, name: &Name, count: usize, t: &Term) -> V<Option<Val>> {
        let Term::App { fun, arg: last, .. } = t else { return Ok(None) };
        Ok(Some(match (&self.global(name).ok_or(Stop::Stuck)?.kind, &**fun) {
            (Kind::Prim(op), Term::App { arg: first, .. }) if op.arity() == 2 && count == 2 => {
                let (a, b) = (self.number(scope, first)?, self.number(scope, last)?);
                self.compute(*op, a, b)?
            }
            (Kind::Length, _) if count == 1 => length(&self.literal(scope, last)?)?,
            (Kind::ByteAt, Term::App { fun, .. }) if count == 4 => {
                let Term::App { fun, arg: i, .. } = &**fun else { return Ok(None) };
                let Term::App { arg: s, .. } = &**fun else { return Ok(None) };
                byte_at(&self.literal(scope, s)?, self.number(scope, i)?)?
            }
            _ => return Ok(None),
        }))
    }

    fn at_once(&self, scope: &Scope, t: &TermRef) -> V<Val> {
        match &**t {
            Term::Int { value, .. } => Ok(Val::Int(*value)),
            Term::Var { idx, .. } => self.force(&self.variable(scope, *idx)?),
            _ => self.eval(scope.clone(), t.clone()),
        }
    }

    fn number(&self, scope: &Scope, t: &TermRef) -> V<i64> {
        match self.at_once(scope, t)? {
            Val::Int(n) => Ok(n),
            _ => Err(Stop::Stuck),
        }
    }

    fn literal(&self, scope: &Scope, t: &TermRef) -> V<Rc<[u8]>> {
        match self.at_once(scope, t)? {
            Val::Str(s) => Ok(s),
            _ => Err(Stop::Stuck),
        }
    }

    fn int(&self, l: &Later) -> V<i64> {
        match self.force(l)? {
            Val::Int(n) => Ok(n),
            _ => Err(Stop::Stuck),
        }
    }

    fn text(&self, l: &Later) -> V<Rc<[u8]>> {
        match self.force(l)? {
            Val::Str(s) => Ok(s),
            _ => Err(Stop::Stuck),
        }
    }

    fn boolean(&self, b: bool) -> V<Val> {
        if let Some(v) = self.truth[usize::from(b)].get() {
            return Ok(v.clone());
        }
        let Some(Kind::Ctor { data, index }) = self.m.g.get(if b { BOOL_TRUE } else { BOOL_FALSE }).map(|g| &g.kind) else {
            return Err(Stop::Stuck);
        };
        let v = Val::Ctor { data: data.clone(), index: *index, fields: Rc::new([]) };
        Ok(self.truth[usize::from(b)].get_or_init(|| v).clone())
    }

    /// The value of `t`. `args` are the arguments that `t` is applied to, the last one first.
    fn eval(&self, mut scope: Scope, mut t: TermRef) -> V<Val> {
        let _deeper = self.m.enter()?;
        let mut args: Vec<Later> = Vec::new();
        loop {
            self.m.tick(1)?;
            let next = match &*t {
                Term::App { fun, arg, .. } => {
                    if args.is_empty() {
                        let (head, count) = head(&t);
                        if let Term::Global { name, .. } = head {
                            if let Some(v) = self.builtin(&scope, name, count, &t)? {
                                return Ok(v);
                            }
                        }
                        args.reserve_exact(count);
                    }
                    args.push(self.later(&scope, arg)?);
                    fun.clone()
                }
                Term::Lam { body, .. } => match args.pop() {
                    Some(a) => {
                        scope = scope.with(Here::One(a));
                        body.clone()
                    }
                    None => return Ok(Val::Lam(scope, body.clone())),
                },
                Term::Let { val, body, .. } => {
                    if self.m.acts(val)? {
                        return Err(Stop::Stuck);
                    }
                    let v = self.later(&scope, val)?;
                    scope = scope.with(Here::One(v));
                    body.clone()
                }
                Term::Match { scrut, eq_name, arms, .. } => {
                    let v = match &**scrut {
                        Term::Var { idx, .. } => self.force(&self.variable(&scope, *idx)?)?,
                        _ => self.eval(scope.clone(), scrut.clone())?,
                    };
                    let Val::Ctor { data, index, fields } = v else { return Err(Stop::Stuck) };
                    let ctor = data.ctors.get(index).ok_or(Stop::Stuck)?;
                    let arm = self.m.arm(arms, index, &ctor.name)?.ok_or(Stop::Stuck)?;
                    if arm.binders.len() != fields.len() {
                        return Err(Stop::Stuck);
                    }
                    scope = scope.with(Here::Fields(fields));
                    if eq_name.is_some() {
                        scope = scope.with(Here::One(is(Val::Refl)));
                    }
                    arm.body.clone()
                }
                Term::EqElim { proof, base, .. } => match self.eval(scope.clone(), proof.clone())? {
                    Val::Refl => base.clone(),
                    _ => return Err(Stop::Stuck),
                },
                Term::Var { idx, .. } => {
                    let v = self.force(&self.variable(&scope, *idx)?)?;
                    match self.apply(v, &mut args)? {
                        Applied::Done(v) => return Ok(v),
                        Applied::Body(s, body) => {
                            scope = s;
                            body
                        }
                    }
                }
                Term::Global { name, .. } => match self.call(name, &[], &mut args)? {
                    Applied::Done(v) => return Ok(v),
                    Applied::Body(s, body) => {
                        scope = s;
                        body
                    }
                },
                Term::Int { value, .. } if args.is_empty() => return Ok(Val::Int(*value)),
                Term::Str { bytes, .. } if args.is_empty() => return Ok(Val::Str(bytes.clone())),
                Term::Refl { .. } if args.is_empty() => return Ok(Val::Refl),
                Term::Type { .. } | Term::Own { .. } | Term::Pi { .. } | Term::Eq { .. } | Term::Auto { .. } if args.is_empty() => {
                    return Ok(Val::Other)
                }
                _ => return Err(Stop::Stuck),
            };
            t = next;
        }
    }

    /// `v` applied to `args`, the last one first: a value, or the body that comes next, with what is left of the arguments.
    fn apply(&self, v: Val, args: &mut Vec<Later>) -> V<Applied> {
        match v {
            Val::Lam(scope, body) => Ok(match args.pop() {
                Some(a) => Applied::Body(scope.with(Here::One(a)), body),
                None => Applied::Done(Val::Lam(scope, body)),
            }),
            Val::Part(name, given) => self.call(&name, &given, args),
            v if args.is_empty() => Ok(Applied::Done(v)),
            _ => Err(Stop::Stuck),
        }
    }

    fn compute(&self, op: Prim, a: i64, b: i64) -> V<Val> {
        let int = |n: i64| Ok(Val::Int(n));
        match op {
            Prim::Add => int(a.wrapping_add(b)),
            Prim::Sub => int(a.wrapping_sub(b)),
            Prim::Mul => int(a.wrapping_mul(b)),
            Prim::Div | Prim::Rem if b == 0 => Err(Stop::Stuck),
            Prim::Div => int(a.wrapping_div(b)),
            Prim::Rem => int(a.wrapping_rem(b)),
            Prim::And => int(a & b),
            Prim::Or => int(a | b),
            Prim::Xor => int(a ^ b),
            // The low six bits of the count say how far to shift.
            Prim::ShiftLeft => int(a << (b & 63)),
            Prim::ShiftRight => int(((a as u64) >> (b & 63)) as i64),
            Prim::ShiftRightSigned => int(a >> (b & 63)),
            Prim::Eq => self.boolean(a == b),
            Prim::Lt => self.boolean(a < b),
            Prim::Le => self.boolean(a <= b),
            Prim::SumFits => self.boolean(in_range(i128::from(a) + i128::from(b))),
            Prim::DifferenceFits => self.boolean(in_range(i128::from(a) - i128::from(b))),
            Prim::ProductFits => self.boolean(in_range(i128::from(a) * i128::from(b))),
            // `of` is one of the operations above and never such a name itself.
            Prim::Same { of, .. } => match self.m.g.get(of).map(|g| &g.kind) {
                Some(Kind::Prim(op)) if !matches!(op, Prim::Same { .. }) => self.compute(*op, a, b),
                _ => Err(Stop::Stuck),
            },
            Prim::TrailingZeros => Err(Stop::Stuck),
        }
    }

    fn call(&self, name: &Name, given: &[Later], args: &mut Vec<Later>) -> V<Applied> {
        let kind = &self.global(name).ok_or(Stop::Stuck)?.kind;
        let arity = match kind {
            Kind::Fn { arity, body: Some(_), .. } => *arity,
            Kind::Ctor { data, index } => data.params.len() + data.ctors.get(*index).ok_or(Stop::Stuck)?.fields.len(),
            Kind::Length => 1,
            Kind::ByteAt => 4,
            Kind::Prim(op) => op.arity(),
            Kind::Data { .. } | Kind::DataPending | Kind::BuiltinType => {
                args.clear();
                return Ok(Applied::Done(Val::Other));
            }
            _ => return Err(Stop::Stuck),
        };
        self.m.tick(given.len().saturating_sub(FEW) as u64)?;
        let missing = arity.saturating_sub(given.len());
        if args.len() < missing {
            let mut all = given.to_vec();
            all.extend(args.drain(..).rev());
            return Ok(Applied::Done(Val::Part(name.clone(), Rc::new(all))));
        }
        let from = args.len() - missing;
        let mine: Vec<Later> = if given.is_empty() && from == 0 {
            args.reverse();
            std::mem::take(args)
        } else {
            given.iter().cloned().chain(args.drain(from..).rev()).collect()
        };
        let v = match kind {
            Kind::Fn { body: Some(body), rec_arg, .. } => {
                if let Some(p) = rec_arg {
                    // A recursive function unfolds for a constructor only.
                    let Val::Ctor { .. } = self.force(mine.get(*p).ok_or(Stop::Stuck)?)? else { return Err(Stop::Stuck) };
                }
                if arity == 0 {
                    if let Some(v) = self.constant(name, body)? {
                        return self.apply(v, args);
                    }
                }
                return Ok(Applied::Body(Scope::default().with(Here::Args(mine)), body.clone()));
            }
            Kind::Ctor { data, index } => {
                let fields = &mine[data.params.len()..];
                let fields = if fields.is_empty() { self.none.clone() } else { fields.iter().cloned().collect() };
                Ok(Val::Ctor { data: data.clone(), index: *index, fields })
            }
            Kind::Length => length(&self.text(&mine[0])?),
            Kind::ByteAt => byte_at(&self.text(&mine[0])?, self.int(&mine[1])?),
            Kind::Prim(Prim::TrailingZeros) => Ok(Val::Int(match self.int(&mine[0])? {
                0 => 64,
                n => i64::from(n.trailing_zeros()),
            })),
            Kind::Prim(op) => self.compute(*op, self.int(&mine[0])?, self.int(&mine[1])?),
            _ => Err(Stop::Stuck),
        }?;
        if args.is_empty() {
            Ok(Applied::Done(v))
        } else {
            Err(Stop::Stuck)
        }
    }

    /// The value of the function `name` without parameters, whose body is `body`; `None` if it has to be computed where it stands. Each
    /// machine pays for it once, and always the same: the fuel and the levels that it takes a machine that knows nothing yet. Another
    /// declaration may have computed the value before, but nobody can tell from what is paid.
    fn constant(&self, name: &Name, body: &TermRef) -> V<Option<Val>> {
        let m = self.m;
        let paid = m.paid.values.borrow().get(name).cloned();
        if let Some(paid) = paid {
            return paid.map(|v| self.force(&v)).transpose();
        }
        // What is known there took the fuel that it takes when arguments are put off.
        let known = m.g.constants.get(name).filter(|_| !self.eager);
        let c = match known {
            // Where it does not fit it is computed again, to come to its stop at the same place.
            Some(c) if c.fuel <= m.fuel() && m.reach(c.levels).is_ok() => c,
            _ => self.apart(name, body)?,
        };
        m.tick(c.fuel)?;
        m.reach(c.levels)?;
        let parts = m.paid.parts.get() + c.parts;
        let keep = c.parts > 0 && parts <= MOST_PARTS;
        if keep {
            m.paid.parts.set(parts);
        }
        m.paid.values.borrow_mut().insert(name.clone(), keep.then(|| c.value.clone()));
        if keep {
            self.force(&c.value).map(Some)
        } else {
            Ok(None)
        }
    }

    /// Computes it on a machine of its own, with what is left of the fuel and the levels here. It has 0 parts when it is not to be kept.
    fn apart(&self, name: &Name, body: &TermRef) -> V<Constant> {
        let fuel = self.m.fuel();
        let own = Machine::new(self.m.g, fuel, self.m.span.get());
        let from = self.m.depth.get();
        own.depth.set(from);
        own.deepest.set(from);
        let e = Eval {
            m: &own,
            ctx: &Ctx::default(),
            outer: RefCell::default(),
            truth: Default::default(),
            none: Rc::new([]),
            recent: RefCell::default(),
            missed: Cell::new(0),
            eager: self.eager,
        };
        let parts = Cell::new(0);
        let (value, keep) = match e.eval(Scope::default(), body.clone()) {
            Ok(v) => {
                let v = is(v);
                let whole = e.finish(&v, 0, &parts);
                (v, whole)
            }
            Err(Stop::Stuck) => (is(Val::Other), false),
            Err(out) => return Err(out),
        };
        own.tick(u64::from(parts.get()))?;
        let parts = if keep { parts.get() } else { 0 };
        let c = Constant { value, fuel: fuel - own.fuel(), levels: own.deepest.get() - from, parts };
        if keep && !self.eager {
            self.m.g.constants.keep(name, &c, MOST_PARTS);
        }
        Ok(c)
    }

    /// Computes every part of `l`. Whether that is a value of data alone, of at most `MOST_PARTS` parts.
    fn finish(&self, l: &Later, deep: u32, parts: &Cell<u32>) -> bool {
        parts.set(parts.get() + 1);
        if deep > DEEPEST || parts.get() > MOST_PARTS {
            return false;
        }
        match self.force(l) {
            Ok(Val::Int(_) | Val::Str(_)) => true,
            Ok(Val::Ctor { fields, .. }) => fields.iter().all(|f| self.finish(f, deep + 1, parts)),
            _ => false,
        }
    }
}

fn length(s: &[u8]) -> V<Val> {
    i64::try_from(s.len()).map(Val::Int).map_err(|_| Stop::Stuck)
}

fn byte_at(s: &[u8], i: i64) -> V<Val> {
    let byte = usize::try_from(i).ok().and_then(|i| s.get(i)).ok_or(Stop::Stuck)?;
    Ok(Val::Int(i64::from(*byte)))
}

/// What the call `t` calls, and with how many arguments.
fn head(mut t: &Term) -> (&Term, usize) {
    let mut n = 0;
    while let Term::App { fun, .. } = t {
        (t, n) = (&**fun, n + 1);
    }
    (t, n)
}

enum Applied {
    Done(Val),
    Body(Scope, TermRef),
}

#[cfg(test)]
mod tests {
    use super::*;
    use vow_core::Span;

    /// Values that are kept have one limit for all of them, and are of the globals where they were computed.
    #[test]
    fn kept_values_are_few_and_of_one_place() {
        let one = || Global {
            ty: Rc::new(Term::Int { value: 1, span: Span::NONE }),
            kind: Kind::BuiltinFn { arity: 1 },
            lends: None,
            assumes: Vec::new(),
            limits: Vec::new(),
        };
        let mut g = Globals::default();
        g.insert("pure".into(), one());
        let c = |parts| Constant { value: is(Val::Int(1)), fuel: 7, levels: 2, parts };
        let there = |g: &Globals| ["a", "b", "c"].map(|n| g.constants.get(&n.into()).is_some());
        for (name, parts) in [("a", 60), ("b", 50), ("c", 40)] {
            g.constants.keep(&name.into(), &c(parts), 100);
        }
        assert_eq!(there(&g), [true, false, true]);
        assert_eq!(there(&g.clone()), [false; 3]);
        g.insert("new".into(), one());
        assert_eq!(there(&g), [true, false, true]);
        g.insert("pure".into(), one());
        assert_eq!(there(&g), [false; 3]);
        g.constants.keep(&"b".into(), &c(100), 100);
        g.remove("new");
        assert_eq!(there(&g), [false; 3]);
    }

    /// A variable is found as by counting from the inside, however many are bound at one place, and in few steps.
    #[test]
    fn each_variable_is_found() {
        let g = Globals::default();
        let (m, ctx) = (Machine::new(&g, 1_000, Span::NONE), Ctx::default());
        let (outer, recent) = (RefCell::default(), RefCell::default());
        let e = Eval { m: &m, ctx: &ctx, outer, truth: Default::default(), none: Rc::new([]), recent, missed: Cell::new(0), eager: false };
        let (mut scope, mut all, mut next) = (Scope::default(), Vec::new(), 1_u32);
        for place in 0..700 {
            next = next.wrapping_mul(1_103_515_245).wrapping_add(12_345);
            let more: Vec<Later> = (0..(next >> 16) % 4).map(|i| is(Val::Int(i64::from(4 * place + i)))).collect();
            all.extend(more.iter().cloned());
            scope = scope.with(match (next >> 20) % 2 {
                _ if more.len() == 1 => Here::One(more[0].clone()),
                0 => Here::Args(more),
                _ => Here::Fields(more.into()),
            });
            if place % 23 == 0 || place > 690 {
                for (idx, v) in all.iter().rev().enumerate() {
                    assert!(e.variable(&scope, idx as u32).is_ok_and(|w| Rc::ptr_eq(v, &w)), "{idx} of {}", all.len());
                }
                assert!(matches!(e.variable(&scope, all.len() as u32), Err(Stop::Stuck)));
            }
        }
        // The way to the outermost one.
        let (mut at, mut steps) = (&scope.bound, 0);
        while let Some(b) = at {
            (at, steps) = (if b.far.is_some() { &b.far } else { &b.rest }, steps + 1);
        }
        assert!(steps < 24, "{steps}");
    }
}
