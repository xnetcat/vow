//! The builtins of `std/chan.vow` (docs/THREADS.md, section 3).

use vow_core::{Decl, ExternDecl, Mult, Span, TermRef};
use vow_ir::{Expr, Ty, TypeId};

use crate::{internal, ir, rt, ArgPos, Cx, LResult, Lowerer, Rt};

const SENDER: &str = "chan.Sender";
const RECEIVER: &str = "chan.Receiver";

impl Lowerer<'_> {
    /// Whether `name` is the builtin type of one kind of ends. A program that does not import
    /// the module may declare that name itself.
    pub(crate) fn is_chan(&self, name: &str) -> bool {
        matches!(name, SENDER | RECEIVER) && matches!(self.env.decl(name), Some(Decl::TypeConst(_)))
    }

    pub(crate) fn lower_chan(&mut self, cx: &mut Cx, e: &ExternDecl, args: &[&TermRef], want: Rt, span: Span) -> LResult<Expr> {
        let name = &*e.name;
        let unknown = || internal(span, format!("the builtin `{name}` has no implementation for this signature"));
        // The number of parameters, and of those that exist at run time.
        let (arity, runtime) = match name {
            "chan.new" => (3, 1),
            "chan.send" => (3, 2),
            "chan.clone_sender" | "chan.clone_receiver" | "chan.recv" | "chan.close" | "chan.stop" => (2, 1),
            _ => return Err(unknown()),
        };
        let passed: Vec<&TermRef> =
            args.iter().zip(&e.params).filter(|(_, p)| p.mult != Mult::Ghost).map(|(a, _)| *a).collect();
        if args.len() != arity || e.params.len() != arity || passed.len() != runtime {
            return Err(unknown());
        }
        self.concurrency.channel = true;
        if let ("chan.send" | "chan.recv", Some(f)) = (name, self.lowering) {
            self.waits.push((f, cx.span_or(span), name.to_string()));
        }
        let nf = self.normalize_in(&cx.entries, args[0], span)?;
        let elem_rt = self.elem_rt(&nf, span)?;
        let elem = ir(elem_rt);
        let args: Vec<(&TermRef, ArgPos)> = passed
            .into_iter()
            .enumerate()
            .map(|(i, a)| (a, ArgPos::Passed(if i == 1 { elem_rt } else { Some(Ty::I64) })))
            .collect();
        let data = match want {
            Some(Ty::Data(ty)) => Some(ty),
            _ => None,
        };
        let simple = self.sites.is_some();
        self.with_args(cx, &args, simple, |l, cx, v| {
            let result = |l: &Lowerer, with: Vec<Ty>| -> LResult<TypeId> {
                let ty = data.ok_or_else(unknown)?;
                let ctors = &l.types[ty.0 as usize].ctors;
                match ctors.as_slice() {
                    [none, some] if none.fields.is_empty() && some.fields == with => {
                        l.check_built(ty, 0, span)?;
                        l.check_built(ty, 1, span)?;
                        Ok(ty)
                    }
                    _ => Err(unknown()),
                }
            };
            let value: Vec<Ty> = elem_rt.into_iter().collect();
            let erased = elem_rt.is_none();
            let f = match name {
                "chan.new" => {
                    // One block, and an end of each kind.
                    let ty = data.ok_or_else(unknown)?;
                    if l.types[ty.0 as usize].ctors.len() != 1 || l.types[ty.0 as usize].ctors[0].fields != [Ty::I64; 2] {
                        return Err(unknown());
                    }
                    l.check_built(ty, 0, span)?;
                    let c = cx.fresh(Ty::I64);
                    let new = rt::call(l.fns.chan_new(&l.types, elem), v);
                    let new = l.announced(cx, name, span, &[], new);
                    let ends = Expr::Ctor { ty, ctor: 0, args: vec![Expr::Local(c), Expr::Local(c)] };
                    return Ok(Expr::Let { local: c, val: Box::new(new), body: Box::new(ends) });
                }
                "chan.send" => {
                    let ty = result(l, value)?;
                    l.fns.chan_send(&l.types, elem, erased, ty)
                }
                "chan.recv" => {
                    let ty = result(l, value)?;
                    l.fns.chan_recv(&l.types, elem, erased, ty)
                }
                "chan.stop" => {
                    let ty = result(l, value.into_iter().chain([Ty::I64]).collect())?;
                    l.fns.chan_stop(&l.types, elem, erased, ty)
                }
                "chan.clone_sender" => l.fns.chan_clone(true),
                "chan.clone_receiver" => l.fns.chan_clone(false),
                _ => l.fns.chan_close(),
            };
            let call = rt::call(f, v.clone());
            Ok(l.announced(cx, name, span, &v, call))
        })
    }
}
