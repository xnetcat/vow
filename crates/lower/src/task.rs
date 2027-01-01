//! The builtins of `std/task.vow` (docs/THREADS.md, section 7).

use vow_core::{Decl, ExternDecl, FnDecl, FnKind, Mult, Span, TermRef};
use vow_ir::{Expr, Ty, TypeId};

use crate::rt::{call, if_, int, lt, sub, FnTable};
use crate::{internal, ir, ArgPos, Cx, LResult, Lowerer, Rt};

const STOP: &str = "task.Stop";

impl Lowerer<'_> {
    /// Whether `name` is the builtin type of tokens. A program that does not import the module may
    /// declare that name itself.
    pub(crate) fn is_stop(&self, name: &str) -> bool {
        name == STOP && matches!(self.env.decl(name), Some(Decl::TypeConst(_)))
    }

    pub(crate) fn lower_task(&mut self, cx: &mut Cx, e: &ExternDecl, args: &[&TermRef], want: Rt, span: Span) -> LResult<Expr> {
        let name = &*e.name;
        let unknown = || internal(span, format!("the builtin `{name}` has no implementation for this signature"));
        // Of the parameters that exist at run time; `None` for a value that is sent.
        let runtime: &[Option<Ty>] = match name {
            "task.make" => &[Some(Ty::I64)],
            "task.sprout" => &[Some(Ty::I64), Some(Ty::I64)],
            "task.share" | "task.stop" | "task.drop" | "task.ticket" | "task.flag" | "task.until" => &[Some(Ty::I64)],
            "task.pause_once" => &[Some(Ty::I64), Some(Ty::I64)],
            "task.recv_once" => &[Some(Ty::I64), Some(Ty::I64), Some(Ty::I64)],
            "task.send_once" => &[Some(Ty::I64), Some(Ty::I64), None, Some(Ty::I64)],
            "task.ready_once" => &[Some(Ty::I64), Some(Ty::I64), Some(Ty::Bool), Some(Ty::I64)],
            "task.threads" => return self.lower_threads(cx, e, args, span),
            _ => return Err(unknown()),
        };
        // Those of channels have the type of the values first.
        let sends = matches!(name, "task.recv_once" | "task.send_once");
        let ghosts = usize::from(sends);
        let expected = e.params.iter().enumerate().all(|(i, p)| (p.mult == Mult::Ghost) == (i < ghosts));
        if args.len() != ghosts + runtime.len() || e.params.len() != args.len() || !expected {
            return Err(unknown());
        }
        // The locks need what channels need.
        self.concurrency.channel = true;
        if let ("task.pause_once" | "task.recv_once" | "task.send_once" | "task.ready_once", Some(f)) = (name, self.lowering) {
            self.waits.push((f, cx.span_or(span), name.to_string()));
        }
        let value = match sends {
            true => {
                let nf = self.normalize_in(&cx.entries, args[0], span)?;
                self.elem_rt(&nf, span)?
            }
            false => None,
        };
        let passed: Vec<(&TermRef, ArgPos)> =
            args[ghosts..].iter().zip(runtime).map(|(a, rt)| (*a, ArgPos::Passed(rt.or(value)))).collect();
        let data = match want {
            Some(Ty::Data(ty)) => Some(ty),
            _ => None,
        };
        self.with_args(cx, &passed, true, |l, cx, v| {
            // The type of the result, with these constructors.
            let result = |l: &Lowerer, with: &[&[Ty]]| -> LResult<TypeId> {
                let ty = data.ok_or_else(unknown)?;
                let ctors = &l.types[ty.0 as usize].ctors;
                if ctors.len() != with.len() || ctors.iter().zip(with).any(|(c, w)| c.fields != *w) {
                    return Err(unknown());
                }
                for i in 0..with.len() {
                    l.check_built(ty, i, span)?;
                }
                Ok(ty)
            };
            let some: Vec<Ty> = value.into_iter().collect();
            let (elem, erased) = (ir(value), value.is_none());
            let f = match name {
                "task.make" => l.fns.task_make(),
                "task.sprout" => l.fns.task_sprout(),
                "task.share" => l.fns.task_share(),
                "task.stop" => l.fns.task_stop(),
                "task.drop" => l.fns.task_drop(),
                "task.ticket" => l.fns.task_ticket(),
                "task.flag" => return Ok(l.announced(cx, name, span, &v, FnTable::task_flag(&v[0]))),
                "task.until" => return Ok(FnTable::task_until(&v[0])),
                "task.pause_once" => {
                    let pause = call(l.fns.task_pause(), vec![v[0].clone(), v[1].clone()]);
                    return Ok(l.announced(cx, name, span, &v, pause));
                }
                "task.recv_once" => {
                    let ty = result(l, &[&[], &[], &some])?;
                    l.fns.task_recv(&l.types, elem, erased, ty)
                }
                "task.send_once" => {
                    let ty = result(l, &[&[], &some, &some])?;
                    l.fns.task_send(&l.types, elem, erased, ty)
                }
                _ => {
                    // `io.Value`: `ok` with whether it is ready, or `error`.
                    let ty = result(l, &[&[Ty::I64], &[Ty::I64]])?;
                    let ready = l.fns.task_ready();
                    return Ok(cx.bind(call(ready, v), |_, r| {
                        let with = |ctor, x| Expr::Ctor { ty, ctor, args: vec![x] };
                        if_(lt(r.clone(), int(0)), with(1, sub(int(0), r.clone())), with(0, r), Ty::Data(ty))
                    }));
                }
            };
            // Without a value to send its place is one of a `Unit`.
            let call = call(f, v.clone());
            Ok(l.announced(cx, name, span, &v, call))
        })
    }

    /// `task.threads(n, run)`. What `run` borrows is there until all calls have returned, so it is not kept
    /// (`kept.rs`) by the threads that this starts.
    fn lower_threads(&mut self, cx: &mut Cx, e: &ExternDecl, args: &[&TermRef], span: Span) -> LResult<Expr> {
        let bad = || internal(span, "the builtin `task.threads` has no implementation for this signature");
        if args.len() != 2 || e.params.len() != 2 || e.params.iter().any(|p| p.mult != Mult::Many) {
            return Err(bad());
        }
        // The function, as for one of the program with these parameters.
        let like = FnDecl {
            assumes: Vec::new(),
            limits: Vec::new(),
            kind: FnKind::Proc,
            name: e.name.clone(),
            params: e.params.clone(),
            ret: e.ret.clone(),
            body: e.ret.clone(),
            export: false,
            compile: false,
            constant: false,
            member: None,
            decreases: None,
            ends: vow_core::Ends::Unsaid,
            span: e.span,
            lends: None,
        };
        let mut open = Vec::new();
        let params = loop {
            if let Some(p) = self.func_params(&like, cx, args, &mut open, span)? {
                break p;
            }
        };
        let run = params.funcs[1].clone().ok_or_else(bad)?;
        let captured: Vec<Ty> = run.captured.iter().map(|l| cx.locals[l.0 as usize]).collect();
        let (func, ret) = self.template_instance(&run, &[])?;
        if ret != Some(Ty::Unit) {
            return Err(bad());
        }
        self.concurrency.spawn = true;
        self.concurrency.channel = true;
        if let Some(f) = self.lowering {
            self.waits.push((f, cx.span_or(span), e.name.to_string()));
        }
        let threads = self.fns.task_threads(&self.types, func, &captured);
        let passed = [(args[1], ArgPos::Func(run)), (args[0], ArgPos::Passed(Some(Ty::I64)))];
        let name = e.name.to_string();
        self.with_args(cx, &passed, false, |l, cx, v| {
            let call = call(threads, v);
            Ok(l.announced(cx, &name, span, &[], call))
        })
    }
}
