//! `Par` made ordinary: calls one after the other, which is a correct implementation of it
//! (see "Threads" in `vow-ir`).
//!
//! [`in_order`] does it for a whole program, for a WebAssembly module without threads. [`worth_it`] says
//! for which statements a program with threads should: where at most one call does enough work
//! that another thread could take, running them at the same time only costs.

use vow_ir::{Expr, Func, LocalId, MatchArm, ParCall, PrimOp, Program};

/// Whether the program has a `Par` anywhere.
fn has_par(e: &Expr) -> bool {
    let mut todo = vec![e];
    while let Some(e) = todo.pop() {
        if matches!(e, Expr::Par { .. }) {
            return true;
        }
        children(e, &mut todo);
    }
    false
}

/// The parts of `e`, in the order in which they are evaluated.
pub(crate) fn children<'e>(e: &'e Expr, out: &mut Vec<&'e Expr>) {
    match e {
        Expr::Local(_) | Expr::Int(_) | Expr::Bool(_) | Expr::Unit | Expr::F64(_) => {}
        Expr::Let { val, body, .. } => out.extend([&**val, &**body]),
        Expr::Call { args, .. }
        | Expr::CallImport { args, .. }
        | Expr::Prim { args, .. }
        | Expr::Ctor { args, .. }
        | Expr::Spawn { args, .. } => out.extend(args),
        Expr::If { cond, then, els, .. } => out.extend([&**cond, &**then, &**els]),
        Expr::Match { scrut, arms, .. } => {
            out.push(scrut);
            out.extend(arms.iter().map(|a| &a.body));
        }
        Expr::Par { calls, body } => {
            out.extend(calls.iter().flat_map(|c| &c.args));
            out.push(body);
        }
    }
}

/// `program` with every `Par` that `keep` does not want replaced; `None` when there is none.
fn rewrite(program: &Program, keep: &dyn Fn(&[ParCall]) -> bool) -> Option<Program> {
    if !program.funcs.iter().any(|f| has_par(&f.body)) {
        return None;
    }
    let mut p = program.clone();
    for f in &mut p.funcs {
        let body = std::mem::replace(&mut f.body, Expr::Unit);
        let mut r = Rewrite { params: &program.funcs, func: f, keep };
        let body = r.expr(body);
        f.body = body;
    }
    Some(p)
}

/// `program` without a `Par`, or `None` when it has none.
pub(crate) fn in_order(program: &Program) -> Option<Program> {
    rewrite(program, &|_| false)
}

/// `program` with only the `Par`s that are worth it, or `None` when it has none.
pub(crate) fn worth_it(program: &Program) -> Option<Program> {
    let small: Vec<bool> = program.funcs.iter().map(is_small).collect();
    rewrite(program, &|calls| calls.iter().filter(|c| !small[c.func.0 as usize]).count() > 1)
}

/// The most nodes of a function that is small.
const SMALL: usize = 48;

/// Whether a call of `f` certainly takes few steps: it has no loop and no call, waits for
/// nothing, and is short. Handing such a call to another thread takes longer than making it.
fn is_small(f: &Func) -> bool {
    let mut todo = vec![&f.body];
    let mut n = 0;
    while let Some(e) = todo.pop() {
        n += 1;
        let long = match e {
            Expr::Call { .. } | Expr::CallImport { .. } | Expr::Par { .. } | Expr::Spawn { .. } => true,
            Expr::Prim { op, .. } => matches!(op, PrimOp::Fill64 | PrimOp::Sys(_) | PrimOp::Lock | PrimOp::Wait),
            _ => false,
        };
        if long || n > SMALL {
            return false;
        }
        children(e, &mut todo);
    }
    true
}

struct Rewrite<'a> {
    params: &'a [Func],
    func: &'a mut Func,
    keep: &'a dyn Fn(&[ParCall]) -> bool,
}

impl Rewrite<'_> {
    fn all(&mut self, es: Vec<Expr>) -> Vec<Expr> {
        es.into_iter().map(|e| self.expr(e)).collect()
    }

    fn boxed(&mut self, e: Expr) -> Box<Expr> {
        Box::new(self.expr(e))
    }

    fn expr(&mut self, e: Expr) -> Expr {
        // A chain of `Let` and `Par` is walked in a loop: its length must not use up the stack.
        let mut bound: Vec<Bound> = Vec::new();
        let mut cur = e;
        let last = loop {
            match cur {
                Expr::Let { local, val, body } => {
                    let val = self.expr(*val);
                    bound.push(Bound::Let(local, val));
                    cur = *body;
                }
                Expr::Par { calls, body } => {
                    let keep = (self.keep)(&calls);
                    let mut calls: Vec<ParCall> =
                        calls.into_iter().map(|c| ParCall { args: self.all(c.args), ..c }).collect();
                    if keep {
                        bound.push(Bound::Par(calls));
                    } else {
                        // The arguments first: a call may free or change what a later one reads.
                        for c in &mut calls {
                            for (i, a) in c.args.iter_mut().enumerate() {
                                if matches!(a, Expr::Local(_) | Expr::Int(_) | Expr::Bool(_) | Expr::Unit | Expr::F64(_)) {
                                    continue;
                                }
                                let ty = self.params[c.func.0 as usize].locals[i];
                                let local = LocalId(self.func.locals.len() as u32);
                                self.func.locals.push(ty);
                                bound.push(Bound::Let(local, std::mem::replace(a, Expr::Local(local))));
                            }
                        }
                        bound.extend(calls.into_iter().map(|c| Bound::Let(c.local, Expr::Call { func: c.func, args: c.args })));
                    }
                    cur = *body;
                }
                e => break self.other(e),
            }
        };
        bound.into_iter().rev().fold(last, |body, b| match b {
            Bound::Let(local, val) => Expr::Let { local, val: Box::new(val), body: Box::new(body) },
            Bound::Par(calls) => Expr::Par { calls, body: Box::new(body) },
        })
    }

    fn other(&mut self, e: Expr) -> Expr {
        match e {
            Expr::Let { .. } | Expr::Par { .. } => self.expr(e),
            Expr::Local(_) | Expr::Int(_) | Expr::Bool(_) | Expr::Unit | Expr::F64(_) => e,
            Expr::Call { func, args } => Expr::Call { func, args: self.all(args) },
            Expr::Spawn { func, args } => Expr::Spawn { func, args: self.all(args) },
            Expr::CallImport { import, args } => Expr::CallImport { import, args: self.all(args) },
            Expr::Prim { op, args } => Expr::Prim { op, args: self.all(args) },
            Expr::Ctor { ty, ctor, args } => Expr::Ctor { ty, ctor, args: self.all(args) },
            Expr::If { cond, then, els, result } => {
                Expr::If { cond: self.boxed(*cond), then: self.boxed(*then), els: self.boxed(*els), result }
            }
            Expr::Match { scrut, ty, arms, result } => Expr::Match {
                scrut: self.boxed(*scrut),
                ty,
                arms: arms.into_iter().map(|a| MatchArm { body: self.expr(a.body), ..a }).collect(),
                result,
            },
        }
    }
}

enum Bound {
    Let(LocalId, Expr),
    Par(Vec<ParCall>),
}
