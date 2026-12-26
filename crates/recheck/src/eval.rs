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
use crate::machine::{Ctx, Machine, R};
use crate::FUEL;

/// The most parts and the deepest nesting of the value of a constant that is kept.
const MOST_PARTS: u32 = 400_000;
const DEEPEST: u32 = 4_000;

/// How many terms of one declaration may be tried here and come to a stop.
const MOST_STUCK: u32 = 16;

/// How many parts of a term with free variables are looked at for values of these.
const MOST_LOOKED_AT: u32 = 10_000;

/// Why there is no value.
pub(crate) enum Stop {
    /// A variable without a value, an axiom, a proc, a builtin: nothing that is computed here.
    Stuck,
    Out(Diag),
}

impl From<Diag> for Stop {
    fn from(d: Diag) -> Stop {
        Stop::Out(d)
    }
}

type V<T> = Result<T, Stop>;

/// A value up to its outermost constructor.
#[derive(Clone)]
enum Val {
    Int(i64),
    Str(Rc<[u8]>),
    /// A constructor with its fields, without the parameters of the type.
    Ctor { data: Rc<DataDecl>, index: usize, fields: Rc<[Later]> },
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
    bound: Option<Rc<Bound>>,
    outer: usize,
}

/// The variables that were bound at one place: `last` is the innermost one, if it stands alone, and `before` are the others, the innermost
/// last.
struct Bound {
    last: Option<Later>,
    before: Vec<Later>,
    rest: Option<Rc<Bound>>,
}

impl Scope {
    fn with(self, value: Later) -> Scope {
        Scope { bound: Some(Rc::new(Bound { last: Some(value), before: Vec::new(), rest: self.bound })), outer: self.outer }
    }

    fn with_all(self, before: Vec<Later>) -> Scope {
        if before.is_empty() {
            return self;
        }
        Scope { bound: Some(Rc::new(Bound { last: None, before, rest: self.bound })), outer: self.outer }
    }
}

/// The value of a function without parameters, once somebody asked for it: `None` when it is not kept. It depends on nothing, so it is the
/// same for every declaration.
#[derive(Clone, Default)]
pub(crate) struct Kept(Rc<OnceCell<Option<Later>>>);

impl std::fmt::Debug for Kept {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        f.write_str(if self.0.get().is_some() { "Kept(..)" } else { "Kept" })
    }
}

/// What an evaluation needs beside the machine.
struct Eval<'m, 'g> {
    m: &'m Machine<'g>,
    ctx: &'m Ctx,
    /// The values of the variables of the context, by their number from the outside.
    outer: RefCell<HashMap<usize, Later, Fast>>,
    /// `false` and `true`, once they were asked for.
    truth: [OnceCell<Val>; 2],
}

/// The value of `t`, a call of a function or a `match` that gives a whole number or a truth value, if all variables in it have
/// known values. `None` if it is no such term or if something in it is not computed here.
pub(crate) fn value(m: &Machine, ctx: &Ctx, t: &TermRef) -> R<Option<TermRef>> {
    if m.stuck.get() >= MOST_STUCK || !gives_literal(m, t) || !known(m, ctx, t)? {
        return Ok(None);
    }
    let e = Eval { m, ctx, outer: RefCell::default(), truth: Default::default() };
    match e.eval(Scope { bound: None, outer: ctx.len() }, t.clone()) {
        Ok(Val::Int(value)) => Ok(Some(mk(Term::Int { value, span: Span::NONE }))),
        Ok(Val::Ctor { data, index, .. }) if &*data.name == BOOL => {
            Ok(data.ctors.get(index).map(|c| global(if &*c.name == "true" { BOOL_TRUE } else { BOOL_FALSE })))
        }
        Err(Stop::Out(d)) => Err(d),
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
    let Some(Global { ty, kind: Kind::Fn { arity, body: Some(_), .. } }) = m.g.get(name) else { return false };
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

/// The value that is kept for the function without parameters `name`.
fn constant(m: &Machine, body: &TermRef, kept: &Kept) -> Option<Later> {
    if let Some(known) = kept.0.get() {
        return known.clone();
    }
    // It has steps of its own, so that it is the same whoever asks first. The stack is that of the one who asks.
    let mut own = Machine::new(m.g, FUEL, m.span.get());
    own.depth = m.depth.clone();
    let e = Eval { m: &own, ctx: &Ctx::default(), outer: RefCell::default(), truth: Default::default() };
    let v = match e.eval(Scope::default(), body.clone()) {
        Ok(v) => Some(is(v)).filter(|v| e.finish(v, 0, &Cell::new(0))),
        Err(Stop::Out(d)) if d.code == E_TOO_DEEP => return None,
        Err(_) => None,
    };
    kept.0.get_or_init(|| v).clone()
}

impl Eval<'_, '_> {
    fn later(&self, scope: &Scope, t: &TermRef) -> V<Later> {
        Ok(match &**t {
            Term::Var { idx, .. } => self.variable(scope, *idx)?,
            Term::Int { value, .. } => is(Val::Int(*value)),
            Term::Str { bytes, .. } => is(Val::Str(bytes.clone())),
            Term::Global { .. } => Rc::new(RefCell::new(State::Wait(Scope::default(), t.clone()))),
            _ => Rc::new(RefCell::new(State::Wait(scope.clone(), t.clone()))),
        })
    }

    fn variable(&self, scope: &Scope, idx: u32) -> V<Later> {
        let mut at = &scope.bound;
        let mut left = idx as usize;
        while let Some(b) = at {
            if let Some(v) = &b.last {
                if left == 0 {
                    return Ok(v.clone());
                }
                left -= 1;
            }
            match b.before.len().checked_sub(left + 1) {
                Some(i) => return b.before.get(i).cloned().ok_or(Stop::Stuck),
                None => left -= b.before.len(),
            }
            at = &b.rest;
        }
        let level = scope.outer.checked_sub(left + 1).ok_or(Stop::Stuck)?;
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
                    args.push(self.later(&scope, arg)?);
                    fun.clone()
                }
                Term::Lam { body, .. } => match args.pop() {
                    Some(a) => {
                        scope = scope.with(a);
                        body.clone()
                    }
                    None => return Ok(Val::Lam(scope, body.clone())),
                },
                Term::Let { val, body, .. } => {
                    if self.m.acts(val)? {
                        return Err(Stop::Stuck);
                    }
                    let v = self.later(&scope, val)?;
                    scope = scope.with(v);
                    body.clone()
                }
                Term::Match { scrut, eq_name, arms, .. } => {
                    let v = match &**scrut {
                        Term::Var { idx, .. } => self.force(&self.variable(&scope, *idx)?)?,
                        _ => self.eval(scope.clone(), scrut.clone())?,
                    };
                    let Val::Ctor { data, index, fields } = v else { return Err(Stop::Stuck) };
                    let ctor = data.ctors.get(index).ok_or(Stop::Stuck)?;
                    let arm = arms.iter().find(|a| a.ctor == ctor.name).ok_or(Stop::Stuck)?;
                    if arm.binders.len() != fields.len() {
                        return Err(Stop::Stuck);
                    }
                    scope = scope.with_all(fields.to_vec());
                    if eq_name.is_some() {
                        scope = scope.with(is(Val::Refl));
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
                Some(a) => Applied::Body(scope.with(a), body),
                None => Applied::Done(Val::Lam(scope, body)),
            }),
            Val::Part(name, given) => self.call(&name, &given, args),
            v if args.is_empty() => Ok(Applied::Done(v)),
            _ => Err(Stop::Stuck),
        }
    }

    fn call(&self, name: &Name, given: &[Later], args: &mut Vec<Later>) -> V<Applied> {
        let kind = &self.m.g.get(name).ok_or(Stop::Stuck)?.kind;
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
        let int = |n: i64| Ok(Val::Int(n));
        let v = match kind {
            Kind::Fn { body: Some(body), rec_arg, kept, .. } => {
                if let Some(p) = rec_arg {
                    // A recursive function unfolds for a constructor only.
                    let Val::Ctor { .. } = self.force(mine.get(*p).ok_or(Stop::Stuck)?)? else { return Err(Stop::Stuck) };
                }
                if arity == 0 {
                    if let Some(v) = constant(self.m, body, kept) {
                        return self.force(&v).and_then(|v| self.apply(v, args));
                    }
                }
                return Ok(Applied::Body(Scope::default().with_all(mine), body.clone()));
            }
            Kind::Ctor { data, index } => {
                Ok(Val::Ctor { data: data.clone(), index: *index, fields: mine[data.params.len()..].iter().cloned().collect() })
            }
            Kind::Length => int(i64::try_from(self.text(&mine[0])?.len()).map_err(|_| Stop::Stuck)?),
            Kind::ByteAt => {
                let i = usize::try_from(self.int(&mine[1])?).map_err(|_| Stop::Stuck)?;
                int(i64::from(*self.text(&mine[0])?.get(i).ok_or(Stop::Stuck)?))
            }
            Kind::Prim(Prim::TrailingZeros) => int(match self.int(&mine[0])? {
                0 => 64,
                n => i64::from(n.trailing_zeros()),
            }),
            Kind::Prim(op) => {
                let (a, b) = (self.int(&mine[0])?, self.int(&mine[1])?);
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
                    Prim::TrailingZeros => Err(Stop::Stuck),
                }
            }
            _ => Err(Stop::Stuck),
        }?;
        if args.is_empty() {
            Ok(Applied::Done(v))
        } else {
            Err(Stop::Stuck)
        }
    }

    /// Computes every part of `l`. Whether that is a value of data alone, and not too large to keep.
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

enum Applied {
    Done(Val),
    Body(Scope, TermRef),
}
