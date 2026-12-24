//! `par let` and `spawn`: the marks on `let`s ([`vow_core::Run`]) that have a meaning at run
//! time.
//!
//! The arguments of every branch are bound to locals, in order, before the first branch
//! starts. What the source language promises about branches (no branch uses the result of
//! another, none frees what another borrows) then holds for the calls of one
//! [`Expr::Par`].

use super::*;
use crate::rt::{call, Fb};

impl Lowerer<'_> {
    /// Lowers a `let` with a mark, together with those that belong to it.
    pub(crate) fn lower_run(&mut self, cx: &mut Cx, t: &TermRef, want: Rt, lent: bool) -> LResult<Expr> {
        let depth = cx.entries.len();
        let r = self.lower_group(cx, t, want, lent);
        cx.entries.truncate(depth);
        r
    }

    fn lower_group(&mut self, cx: &mut Cx, t: &TermRef, want: Rt, lent: bool) -> LResult<Expr> {
        // In order: the arguments of all branches, then branches that are no calls here (their
        // value turned out to need none), then the calls.
        let mut before: Vec<(LocalId, Expr)> = Vec::new();
        let mut plain: Vec<(LocalId, Expr)> = Vec::new();
        let mut calls: Vec<ParCall> = Vec::new();
        let mut spawned = None;
        let mut cur = t;
        let body = loop {
            let Term::Let { body, run, val, span, .. } = &**cur else {
                return Err(internal(cur.span(), "a `par let` that ends before its last branch"));
            };
            let span = cx.span_or(*span);
            cx.bind_args = true;
            let bound = self.lower_binding(cx, cur);
            cx.bind_args = false;
            if let Some((local, mut value)) = bound? {
                while let Expr::Let { local, val, body } = value {
                    before.push((local, *val));
                    value = *body;
                }
                match (value, run) {
                    (Expr::Call { func, args }, Run::Spawn) => {
                        self.needs_threads("`spawn`", cx.span_or(val.span()));
                        self.has_threads = true;
                        let func = if self.fns.threaded { self.spawned(func)? } else { func };
                        spawned = Some((local, Expr::Spawn { func, args }));
                    }
                    (Expr::Call { func, args }, _) => calls.push(ParCall { local, func, args }),
                    (_, Run::Spawn) => return Err(internal(span, "a spawned value that is not a call")),
                    (v, _) => plain.push((local, v)),
                }
            }
            cur = body;
            if *run != Run::WithNext {
                break body;
            }
        };
        let mut result = self.lower_as(cx, body, want, lent)?;
        plain.extend(spawned);
        if calls.len() < 2 {
            plain.extend(calls.drain(..).map(|c| (c.local, Expr::Call { func: c.func, args: c.args })));
        } else {
            self.has_threads = true;
            result = Expr::Par { calls, body: Box::new(result) };
        }
        before.extend(plain);
        Ok(before.into_iter().rev().fold(result, |acc, (local, v)| Expr::Let { local, val: Box::new(v), body: Box::new(acc) }))
    }

    /// The function that a new thread runs: `func`, and then it gives back what it holds of
    /// the heap.
    fn spawned(&mut self, func: FuncId) -> LResult<FuncId> {
        let leave = self.fns.leave();
        let sig = self.sigs.get(&func).ok_or_else(|| internal(Span::NONE, "function without a signature"))?;
        let params = sig.locals.clone();
        Ok(self.fns.memo(&format!("rt.spawned.{}", func.0), |_, _| {
            let mut fb = Fb::new(&params);
            let args = (0..params.len() as u32).map(|i| fb.p(i)).collect();
            let body = fb.seq(call(func, args), call(leave, vec![]));
            fb.finish("rt.spawned", Ty::Unit, body)
        }))
    }

    /// The function that runs `main` and then makes the counters of live blocks exact.
    pub(crate) fn settled(&mut self, main: FuncId) -> FuncId {
        let settle = self.fns.settle();
        self.fns.memo("rt.main", |_, _| {
            let mut fb = Fb::new(&[]);
            let body = fb.let_(Ty::I64, call(main, vec![]), |fb, r| fb.seq(call(settle, vec![]), r));
            fb.finish("main", Ty::I64, body)
        })
    }

    /// Reports `what`, used at `span`, when the target has one thread: once, because the
    /// other places say nothing new.
    pub(crate) fn needs_threads(&mut self, what: &str, span: Span) {
        let message = format!("{what} needs threads, which a program for this target does not have");
        if self.one_thread && !self.diags.iter().any(|d| d.message == message) {
            self.push_diag(
                err(E_NO_THREADS, span, message)
                    .note("build for linux-x86_64, or do not reach this from `main` or an `export` function"),
            );
        }
    }
}
