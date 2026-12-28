//! A recursive call under a constructor becomes a loop.
//!
//! In `cons(x, f(rest))` the call is not the last thing that `f` does: its result still goes
//! into a block, whose address goes into the value. So a list of a million elements took a
//! million stack frames. Here `f` gets a second version, `f.to`, with one more parameter: the
//! address of where to store the result. The block for the tail is made *before* the call, and
//! the call fills it:
//!
//! ```text
//! f(l)       = match l { nil => nil, cons(x, rest) =>
//!                { let b = alloc; f.to(rest, b); cons(x, b) } }
//! f.to(l, d) = match l { nil => *d = nil, cons(x, rest) =>
//!                { let b = alloc; *d = cons(x, b); f.to(rest, b) } }
//! ```
//!
//! In `f.to` the call is a self tail call, so it is a loop on every backend (`vow-ir`). It is
//! a pass over the IR and not a rule of `lower`, so that it sees all functions in one form;
//! the interpreter and the backends run its result, and `tests/holes.rs` compares it with the
//! program without it.
//!
//! # What is taken
//!
//! The body's *tails* are looked at: the body, and from a tail the body of a `Let` or a `Par`
//! and the branches of an `If` or a `Match`. A tail that builds a value has a *hole* when one
//! of its fields, through any number of constructors and blocks around it, is a value with
//! the call in a tail of its own. If several fields have the call, the last one is the hole and the
//! others are ordinary calls of `f`: a tree takes stack for its depth to the left only.
//!
//! What stands before the hole is evaluated before it, as ever. What stands after it would run
//! after the call, and now runs before it. So it must be [`movable`]: it neither does anything
//! nor depends on what the call does. That excludes loads and divisions, too: that an index is in
//! bounds or a divisor is not 0 may be known only *because* the call has returned. A sum that ends the
//! program if it does not fit may move: it then does so before the call and not after it (LANGUAGE.md 9.1).
//!
//! `let r = f(rest); cons(x, r)`, the form of every proc, is made `cons(x, f(rest))` first
//! ([`Pass::sink`]), under the same condition for all that stands between.
//!
//! # Why nobody sees the hole
//!
//! Between `*d = cons(x, b)` and the return of `f.to(rest, b)`, the block `b` has no value.
//!
//! - *The program* has no name for `b` or for anything that leads to it. What leads to it is
//!   the value that the outermost `f` returns, and it returns after `f.to` has. The arguments
//!   of the calls in between are those of the source program, which was written before there was
//!   a result, and `f.to` itself only stores through `d`.
//! - *Other threads* get values of the program (what they are spawned with, what comes through a
//!   channel, what is borrowed for a `par let`), and this is none.
//! - *The allocator* looks at the header of a block and never at the contents of one in use.
//! - *When memory runs out*, or something else ends the program, nothing of it runs any more;
//!   `Abort` does not walk the heap. A call that never returns leaves the hole where nobody asks.
//! - *The host* (an `extern proc` that is called meanwhile) gets numbers and strings.
//!
//! What can be seen is the order in which blocks are made: a block is allocated before the
//! call instead of after it. That changes addresses, which no program sees, and nothing in the
//! number of blocks alive at the end. The most memory in use is what it was, less the stack.

use std::cmp::Ordering;

use vow_backend::limits::{MAX_FRAME_SLOTS, MAX_NESTING, MAX_PARAM_SLOTS};
use vow_ir::{Expr, Func, FuncId, Import, LocalId, MatchArm, ParCall, PrimOp, Program, Ty, TypeId};

use crate::rt::{add, int, loc, store, FnTable};
use crate::types::Types;

/// The most nodes of a body that is made twice. What is larger stays as it is, and so do
/// functions near another limit of the backends: a program must not stop compiling for this.
const MAX_NODES: usize = 100_000;

/// A function that got a second version, and what it was before.
pub(crate) struct Filled {
    id: FuncId,
    to: FuncId,
    before: Func,
}

impl Filled {
    /// The second version and the first.
    pub(crate) fn versions(&self) -> (FuncId, FuncId) {
        (self.to, self.id)
    }
}

/// Takes the second versions back: of the functions of which one version is in `over`, or of all.
/// A computed field becomes a local, so a function with many large values can grow out of what
/// the backends have room for.
pub(crate) fn undo(program: &mut Program, filled: &mut Vec<Filled>, over: Option<&[FuncId]>) {
    filled.retain(|f| {
        let keep = over.is_some_and(|over| !over.contains(&f.id) && !over.contains(&f.to));
        if !keep {
            program.funcs[f.id.0 as usize] = f.before.clone();
            // Only the two versions called it.
            program.funcs[f.to.0 as usize] = crate::placeholder();
        }
        keep
    });
}

/// Gives every function of the table that has a hole its second version.
pub(crate) fn fill(fns: &mut FnTable, types: &Types, imports: &[Import]) -> Vec<Filled> {
    let mut filled = Vec::new();
    for i in 0..fns.funcs.len() {
        let id = FuncId(i as u32);
        let Some(f) = &fns.funcs[i] else { continue };
        if !matches!(f.ret, Ty::Data(_)) || !calls(&f.body, id) || !fits(f, types) {
            continue;
        }
        let f = f.clone();
        let before = f.clone();
        let mut p = Pass { fns, types, imports, id, to: id, locals: f.locals };
        let body = p.sunk(f.body);
        if !p.has_hole(&body) {
            continue;
        }
        p.to = p.fns.reserve();
        // One after the other with the same list of locals; `compact` drops those of the other.
        let dest = p.fresh(Ty::I64);
        let to = p.place(body.clone(), f.ret, loc(dest));
        let body = p.value(body);
        let (target, locals) = (p.to, p.locals);
        let to = Func { name: format!("{}.to", f.name), params: f.params + 1, locals: locals.clone(), ret: Ty::Unit, body: to };
        fns.define(target, with_last_param(to, dest));
        fns.define(id, compact(Func { name: f.name, params: f.params, locals, ret: f.ret, body }));
        filled.push(Filled { id, to: target, before });
    }
    filled
}

/// Whether there is room for one more parameter and the few locals and levels that this adds.
fn fits(f: &Func, types: &Types) -> bool {
    let slots = |tys: &[Ty]| tys.iter().map(|t| types.value_slots(*t)).sum::<u64>();
    let mut nodes = 0;
    slots(&f.locals[..f.params as usize]) < MAX_PARAM_SLOTS && slots(&f.locals) < MAX_FRAME_SLOTS / 4 && measure(&f.body, 1, &mut nodes)
}

/// Counts nodes, and says whether they are few and not nested too deep.
fn measure(e: &Expr, depth: usize, nodes: &mut usize) -> bool {
    let mut e = e;
    loop {
        *nodes += 1;
        if *nodes > MAX_NODES || depth > MAX_NESTING / 2 {
            return false;
        }
        let Expr::Let { val, body, .. } = e else { break };
        if !measure(val, depth + 1, nodes) {
            return false;
        }
        e = body;
    }
    let mut ok = true;
    each(e, &mut |c| ok = ok && measure(c, depth + 1, nodes));
    ok
}

struct Pass<'a> {
    fns: &'a mut FnTable,
    types: &'a Types,
    imports: &'a [Import],
    /// The function, and its version with an address.
    id: FuncId,
    to: FuncId,
    locals: Vec<Ty>,
}

impl Pass<'_> {
    fn fresh(&mut self, ty: Ty) -> LocalId {
        self.locals.push(ty);
        LocalId(self.locals.len() as u32 - 1)
    }

    /// `first`, of type `Unit`, and then `then`.
    fn seq(&mut self, first: Expr, then: Expr) -> Expr {
        let_(self.fresh(Ty::Unit), first, then)
    }

    /// What `e` puts into a new block, when it is a call that does that.
    fn boxed<'e>(&self, e: &'e Expr) -> Option<(TypeId, &'e Expr)> {
        let Expr::Call { func, args } = e else { return None };
        Some((self.fns.boxes(*func)?, args.first()?))
    }

    // ----- `let r = f(..); .. r ..` -----

    /// `e`, a tail or a value in a block, with the calls of `f` that a `let` names moved to
    /// where the name is used, if nothing is in the way.
    fn sunk(&mut self, e: Expr) -> Expr {
        match e {
            Expr::Let { local, val, body } => {
                let (lets, val) = peel(*val);
                let val = match val {
                    Expr::Call { func, args } if func == self.id => {
                        // The arguments stay in front: the call may be written more than once,
                        // in several branches.
                        let mut before = lets;
                        let args = args.into_iter().map(|a| self.named(a, &mut before)).collect();
                        let made = Expr::Call { func, args };
                        // First the calls behind this one: `let a = f(..); let b = f(..); node(a, b)`.
                        let body = self.sunk(*body);
                        let r = self.sink(local, &made, &body).unwrap_or_else(|| let_(local, made, body));
                        return lets_around(before, r);
                    }
                    val => lets_around(lets, val),
                };
                let_(local, val, self.sunk(*body))
            }
            Expr::Ctor { ty, ctor, args } => {
                let args = args.into_iter().map(|a| self.sunk_field(a)).collect();
                Expr::Ctor { ty, ctor, args }
            }
            e => tails(e, &mut |t| self.sunk(t)),
        }
    }

    fn sunk_field(&mut self, a: Expr) -> Expr {
        match a {
            Expr::Call { func, mut args } if self.fns.boxes(func).is_some() => {
                args = args.into_iter().map(|a| self.sunk(a)).collect();
                Expr::Call { func, args }
            }
            Expr::Ctor { .. } => self.sunk(a),
            a => a,
        }
    }

    /// `e` with `made`, a call whose arguments are locals and constants, for the local `r`, when
    /// every path uses `r` once and nothing else that happens on it has to wait for the call.
    fn sink(&self, r: LocalId, made: &Expr, e: &Expr) -> Option<Expr> {
        match e {
            Expr::Local(l) if *l == r => Some(made.clone()),
            Expr::Let { local, val, body } if self.stays(r, val) => Some(let_(*local, (**val).clone(), self.sink(r, made, body)?)),
            Expr::If { cond, then, els, result } if self.stays(r, cond) => Some(Expr::If {
                cond: cond.clone(),
                then: Box::new(self.sink(r, made, then)?),
                els: Box::new(self.sink(r, made, els)?),
                result: *result,
            }),
            Expr::Match { scrut, ty, arms, result } if self.stays(r, scrut) => {
                let arm = |a: &MatchArm| Some(MatchArm { binders: a.binders.clone(), body: self.sink(r, made, &a.body)? });
                Some(Expr::Match { scrut: scrut.clone(), ty: *ty, arms: arms.iter().map(arm).collect::<Option<_>>()?, result: *result })
            }
            Expr::Ctor { ty, ctor, args } => Some(Expr::Ctor { ty: *ty, ctor: *ctor, args: self.sink_one(r, made, args)? }),
            Expr::Call { func, args } if self.fns.boxes(*func).is_some() => {
                Some(Expr::Call { func: *func, args: self.sink_one(r, made, args)? })
            }
            _ => None,
        }
    }

    /// The same for expressions that are evaluated one after the other, of which one uses `r`. What
    /// comes after that one comes after the call as before.
    fn sink_one(&self, r: LocalId, made: &Expr, args: &[Expr]) -> Option<Vec<Expr>> {
        let at = args.iter().position(|a| uses(a, r))?;
        let one = |(i, a): (usize, &Expr)| match i.cmp(&at) {
            Ordering::Less => self.movable(a).then(|| a.clone()),
            Ordering::Equal => self.sink(r, made, a),
            Ordering::Greater => (!uses(a, r)).then(|| a.clone()),
        };
        args.iter().enumerate().map(one).collect()
    }

    /// Whether `e` may run before the call that gives `r`.
    fn stays(&self, r: LocalId, e: &Expr) -> bool {
        self.movable(e) && !uses(e, r)
    }

    /// Whether it makes no difference when `e` is evaluated: it does nothing, needs nothing that
    /// something else does, and is fine for all values of its variables. A new block for such a
    /// value is, too.
    fn movable(&self, e: &Expr) -> bool {
        match e {
            Expr::Local(_) | Expr::Int(_) | Expr::Bool(_) | Expr::Unit | Expr::F64(_) => true,
            Expr::Let { val, body, .. } => self.movable(val) && self.movable(body),
            Expr::Prim { op, args } => pure(*op, args) && args.iter().all(|a| self.movable(a)),
            Expr::Ctor { args, .. } => args.iter().all(|a| self.movable(a)),
            Expr::If { cond, then, els, .. } => self.movable(cond) && self.movable(then) && self.movable(els),
            Expr::Match { scrut, arms, .. } => self.movable(scrut) && arms.iter().all(|a| self.movable(&a.body)),
            Expr::Call { .. } => self.boxed(e).is_some_and(|(_, v)| self.movable(v)),
            Expr::CallImport { .. } | Expr::Par { .. } | Expr::Spawn { .. } => false,
        }
    }

    // ----- Holes -----

    /// Whether the call of `f` is a tail of `e`, or in the hole of one.
    fn ends(&self, e: &Expr) -> bool {
        match e {
            Expr::Call { func, .. } => *func == self.id,
            Expr::Ctor { args, .. } => self.hole(args, true).is_some(),
            e => any_tail(e, &mut |t| self.ends(t)),
        }
    }

    /// Whether there is a hole under a constructor that is built in a tail of `e`, and not only
    /// the call itself, which needs nothing.
    fn has_hole(&self, e: &Expr) -> bool {
        match e {
            Expr::Ctor { args, .. } => self.hole(args, false).is_some(),
            e => any_tail(e, &mut |t| self.has_hole(t)),
        }
    }

    /// The field that is the hole, of a value whose fields are `args`: the last one with the
    /// call, if what comes after it can come before. `placed`: the value is built in memory,
    /// so that any field has an address, and not only what is in a block of its own.
    fn hole(&self, args: &[Expr], placed: bool) -> Option<usize> {
        let ends = |a: &Expr| match (self.boxed(a), a) {
            (Some((_, inner)), _) => self.ends(inner),
            (None, Expr::Ctor { args, .. }) => self.hole(args, placed).is_some(),
            (None, a) => placed && self.ends(a),
        };
        let at = args.iter().rposition(ends)?;
        args[at + 1..].iter().all(|a| self.movable(a)).then_some(at)
    }

    /// `a`, or a new local for it if it is more than a local or a constant.
    fn named(&mut self, a: Expr, lets: &mut Vec<(LocalId, Expr)>) -> Expr {
        if matches!(a, Expr::Local(_) | Expr::Int(_) | Expr::Bool(_) | Expr::Unit | Expr::F64(_)) {
            return a;
        }
        let a = match self.unbox(a) {
            // Another call of `f` whose result goes into a block: `f.to` puts it there at once.
            Ok((held, inner)) if self.to != self.id && self.ends(&inner) => return self.filled(held, inner, lets),
            Ok((held, inner)) => Expr::Call { func: self.fns.box_fn(self.types, held), args: vec![inner] },
            Err(a) => a,
        };
        let ty = self.type_of(&a);
        let l = self.fresh(ty);
        lets.push((l, a));
        loc(l)
    }

    /// A new block, which gets the value of `inner`, all of it in `lets`.
    fn filled(&mut self, held: TypeId, inner: Expr, lets: &mut Vec<(LocalId, Expr)>) -> Expr {
        let b = self.fresh(Ty::I64);
        lets.push((b, self.fns.empty_box(self.types, held)));
        let fill = self.place(inner, Ty::Data(held), loc(b));
        lets.push((self.fresh(Ty::Unit), fill));
        loc(b)
    }

    fn type_of(&self, e: &Expr) -> Ty {
        match e {
            Expr::Local(l) => self.locals[l.0 as usize],
            Expr::Int(_) => Ty::I64,
            Expr::Bool(_) => Ty::Bool,
            Expr::Unit | Expr::Spawn { .. } => Ty::Unit,
            Expr::F64(_) => Ty::F64,
            Expr::Let { body, .. } | Expr::Par { body, .. } => self.type_of(body),
            Expr::Ctor { ty, .. } => Ty::Data(*ty),
            Expr::If { result, .. } | Expr::Match { result, .. } => *result,
            // Every function is there by now.
            Expr::Call { func, .. } => self.fns.funcs[func.0 as usize].as_ref().map_or(Ty::Unit, |f| f.ret),
            Expr::CallImport { import, .. } => self.imports[import.0 as usize].ret,
            Expr::Prim { op, .. } => vow_backend::prim_result(*op),
        }
    }

    /// `e` in a tail of `f`: the same value, with its holes filled by `f.to`.
    fn value(&mut self, e: Expr) -> Expr {
        match e {
            Expr::Ctor { ty, ctor, args } if self.hole(&args, false).is_some() => {
                let mut lets = Vec::new();
                let whole = self.with_hole(ty, ctor, args, &mut lets);
                lets_around(lets, whole)
            }
            Expr::Ctor { .. } => e,
            e => tails(e, &mut |t| self.value(t)),
        }
    }

    /// The value built from `args`, all of which are evaluated in `lets`, its hole filled.
    fn with_hole(&mut self, ty: TypeId, ctor: u32, args: Vec<Expr>, lets: &mut Vec<(LocalId, Expr)>) -> Expr {
        let Some(at) = self.hole(&args, false) else { return Expr::Ctor { ty, ctor, args } };
        let mut hole = Expr::Unit;
        let mut args: Vec<Expr> = args
            .into_iter()
            .enumerate()
            .map(|(i, a)| if i == at { std::mem::replace(&mut hole, a) } else { self.named(a, lets) })
            .collect();
        args[at] = match self.unbox(hole) {
            Ok((held, inner)) => self.filled(held, inner, lets),
            Err(Expr::Ctor { ty, ctor, args }) => self.with_hole(ty, ctor, args, lets),
            Err(other) => other,
        };
        Expr::Ctor { ty, ctor, args }
    }

    /// The value that `e` puts into a new block, or `e`.
    fn unbox(&self, e: Expr) -> Result<(TypeId, Expr), Expr> {
        match e {
            Expr::Call { func, mut args } if args.len() == 1 => match self.fns.boxes(func) {
                Some(t) => Ok((t, args.remove(0))),
                None => Err(Expr::Call { func, args }),
            },
            e => Err(e),
        }
    }

    /// Stores the value of `e`, which has the type `ty`, at `dest`, a local. The call of `f` in a
    /// tail of `e`, or in its hole, is the last thing that happens.
    fn place(&mut self, e: Expr, ty: Ty, dest: Expr) -> Expr {
        match e {
            Expr::Call { func, mut args } if func == self.id => {
                args.push(dest);
                Expr::Call { func: self.to, args }
            }
            Expr::Ctor { ty, ctor, args } => {
                let Some(at) = self.hole(&args, true) else {
                    let v = self.fresh(Ty::Data(ty));
                    let st = self.fns.store_val(self.types, Ty::Data(ty), dest, loc(v));
                    return let_(v, Expr::Ctor { ty, ctor, args }, st);
                };
                let places = &self.types.layout(ty).fields[ctor as usize];
                let mut lets = Vec::new();
                let mut stores: Vec<Expr> = self.fns.store_tag(self.types, ty, ctor, dest.clone()).into_iter().collect();
                let mut last = Expr::Unit;
                for (i, a) in args.into_iter().enumerate() {
                    if i == at {
                        last = a;
                        continue;
                    }
                    let fty = self.types[ty.0 as usize].ctors[ctor as usize].fields[i];
                    let a = self.named(a, &mut lets);
                    stores.push(self.fns.store_field(self.types, fty, dest.clone(), places[i], a));
                }
                // A pointer to a block, or a value with one in it: neither is stored in another way than on its own.
                let at_hole = add(dest, int(places[at].at));
                let last = match self.unbox(last) {
                    Ok((held, inner)) => {
                        let b = self.fresh(Ty::I64);
                        lets.push((b, self.fns.empty_box(self.types, held)));
                        stores.push(store(at_hole, loc(b)));
                        self.place(inner, Ty::Data(held), loc(b))
                    }
                    Err(value) => {
                        let d = self.fresh(Ty::I64);
                        lets.push((d, at_hole));
                        let fty = self.types[ty.0 as usize].ctors[ctor as usize].fields[at];
                        self.place(value, fty, loc(d))
                    }
                };
                let rest = stores.into_iter().rev().fold(last, |acc, s| self.seq(s, acc));
                lets_around(lets, rest)
            }
            Expr::Let { local, val, body } => let_(local, *val, self.place(*body, ty, dest)),
            Expr::Par { calls, body } => Expr::Par { calls, body: Box::new(self.place(*body, ty, dest)) },
            Expr::If { cond, then, els, .. } => {
                let then = Box::new(self.place(*then, ty, dest.clone()));
                Expr::If { cond, then, els: Box::new(self.place(*els, ty, dest)), result: Ty::Unit }
            }
            Expr::Match { scrut, ty: of, arms, .. } => {
                let arm = |a: MatchArm| MatchArm { binders: a.binders, body: self.place(a.body, ty, dest.clone()) };
                Expr::Match { scrut, ty: of, arms: arms.into_iter().map(arm).collect(), result: Ty::Unit }
            }
            e => {
                let mut lets = Vec::new();
                let v = self.named(e, &mut lets);
                let st = self.fns.store_val(self.types, ty, dest, v);
                lets_around(lets, st)
            }
        }
    }
}

/// Operations that only compute, for all operands, or end the program.
fn pure(op: PrimOp, args: &[Expr]) -> bool {
    use PrimOp::*;
    match op {
        Div | Rem => matches!(args.get(1), Some(Expr::Int(d)) if *d != 0),
        Add | Sub | Mul | AddOrStop | SubOrStop | MulOrStop | MulHigh | And | Or | Xor | Shl | ShrU | ShrS | Eq | Lt | Le => true,
        FAdd | FSub | FMul | FDiv | FMin | FMax | FSqrt | FAbs | FNeg | FFloor | FCeil | FTrunc | FNearest | FRound32 => true,
        FEq | FLt | FLe | FFromI64 | FToI64 | FFromBits | FToBits => true,
        _ => false,
    }
}

fn let_(local: LocalId, val: Expr, body: Expr) -> Expr {
    Expr::Let { local, val: Box::new(val), body: Box::new(body) }
}

fn lets_around(lets: Vec<(LocalId, Expr)>, body: Expr) -> Expr {
    lets.into_iter().rev().fold(body, |acc, (l, v)| let_(l, v, acc))
}

/// The `let`s in front of a value, and the value.
fn peel(mut e: Expr) -> (Vec<(LocalId, Expr)>, Expr) {
    let mut lets = Vec::new();
    while let Expr::Let { local, val, body } = e {
        lets.push((local, *val));
        e = *body;
    }
    (lets, e)
}

/// `e` with `f` applied to the tails next to it, if it has some.
pub(crate) fn tails(e: Expr, f: &mut dyn FnMut(Expr) -> Expr) -> Expr {
    match e {
        Expr::Let { local, val, body } => let_(local, *val, f(*body)),
        Expr::Par { calls, body } => Expr::Par { calls, body: Box::new(f(*body)) },
        Expr::If { cond, then, els, result } => {
            let then = Box::new(f(*then));
            Expr::If { cond, then, els: Box::new(f(*els)), result }
        }
        Expr::Match { scrut, ty, arms, result } => {
            let arms = arms.into_iter().map(|a| MatchArm { binders: a.binders, body: f(a.body) }).collect();
            Expr::Match { scrut, ty, arms, result }
        }
        e => e,
    }
}

fn any_tail(e: &Expr, f: &mut dyn FnMut(&Expr) -> bool) -> bool {
    match e {
        Expr::Let { body, .. } | Expr::Par { body, .. } => f(body),
        Expr::If { then, els, .. } => f(then) || f(els),
        Expr::Match { arms, .. } => arms.iter().any(|a| f(&a.body)),
        _ => false,
    }
}

/// Calls `f` for each expression directly in `e`.
fn each<'e>(e: &'e Expr, f: &mut dyn FnMut(&'e Expr)) {
    match e {
        Expr::Local(_) | Expr::Int(_) | Expr::Bool(_) | Expr::Unit | Expr::F64(_) => {}
        Expr::Let { val, body, .. } => {
            f(val);
            f(body);
        }
        Expr::Call { args, .. }
        | Expr::CallImport { args, .. }
        | Expr::Prim { args, .. }
        | Expr::Ctor { args, .. }
        | Expr::Spawn { args, .. } => args.iter().for_each(f),
        Expr::If { cond, then, els, .. } => {
            f(cond);
            f(then);
            f(els);
        }
        Expr::Match { scrut, arms, .. } => {
            f(scrut);
            arms.iter().for_each(|a| f(&a.body));
        }
        Expr::Par { calls, body } => {
            calls.iter().flat_map(|c| &c.args).for_each(&mut *f);
            f(body);
        }
    }
}

/// Whether `e` has a call of `f` that is not in another thread.
fn calls(e: &Expr, f: FuncId) -> bool {
    if matches!(e, Expr::Call { func, .. } if *func == f) {
        return true;
    }
    let mut found = false;
    each(e, &mut |c| found = found || calls(c, f));
    found
}

fn uses(e: &Expr, l: LocalId) -> bool {
    if matches!(e, Expr::Local(x) if *x == l) {
        return true;
    }
    let mut found = false;
    each(e, &mut |c| found = found || uses(c, l));
    found
}

/// Renames every local of `e`.
pub(crate) fn rename(e: &mut Expr, to: &mut dyn FnMut(LocalId) -> LocalId) {
    match e {
        Expr::Local(l) => *l = to(*l),
        Expr::Int(_) | Expr::Bool(_) | Expr::Unit | Expr::F64(_) => {}
        Expr::Let { local, val, body } => {
            *local = to(*local);
            rename(val, to);
            rename(body, to);
        }
        Expr::Call { args, .. }
        | Expr::CallImport { args, .. }
        | Expr::Prim { args, .. }
        | Expr::Ctor { args, .. }
        | Expr::Spawn { args, .. } => args.iter_mut().for_each(|a| rename(a, to)),
        Expr::If { cond, then, els, .. } => {
            rename(cond, to);
            rename(then, to);
            rename(els, to);
        }
        Expr::Match { scrut, arms, .. } => {
            rename(scrut, to);
            for a in arms {
                a.binders.iter_mut().for_each(|b| *b = to(*b));
                rename(&mut a.body, to);
            }
        }
        Expr::Par { calls, body } => {
            for ParCall { local, args, .. } in calls {
                *local = to(*local);
                args.iter_mut().for_each(|a| rename(a, to));
            }
            rename(body, to);
        }
    }
}

/// `f`, whose last parameter is the local `dest`, with the locals in the order that the IR wants.
fn with_last_param(mut f: Func, dest: LocalId) -> Func {
    let before = f.params - 1;
    rename(&mut f.body, &mut |l| match l {
        l if l == dest => LocalId(before),
        l if l.0 >= before && l.0 < dest.0 => LocalId(l.0 + 1),
        l => l,
    });
    let ty = f.locals.remove(dest.0 as usize);
    f.locals.insert(before as usize, ty);
    compact(f)
}

/// `f` without the locals that nothing in it mentions.
fn compact(mut f: Func) -> Func {
    let mut new: Vec<Option<LocalId>> = vec![None; f.locals.len()];
    let mut locals = f.locals[..f.params as usize].to_vec();
    for (i, n) in new.iter_mut().enumerate().take(locals.len()) {
        *n = Some(LocalId(i as u32));
    }
    let old = &f.locals;
    rename(&mut f.body, &mut |l| {
        *new[l.0 as usize].get_or_insert_with(|| {
            locals.push(old[l.0 as usize]);
            LocalId(locals.len() as u32 - 1)
        })
    });
    f.locals = locals;
    f
}
