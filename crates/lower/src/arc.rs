//! The builtins of `std/arc.vow` (docs/THREADS.md, section 4).

use vow_core::builtins::{ARC, ARC_AT, ARC_CLONE, ARC_NEW, ARC_RELEASE};
use vow_core::{Decl, ExternDecl, Mult, Span, TermRef};
use vow_ir::{Expr, Ty};

use crate::{internal, ir, rt, ArgPos, Cx, LResult, Lowerer, Rt};

impl Lowerer<'_> {
    /// Whether `name` is the builtin type of handles. A program that does not import the module may declare that name itself.
    pub(crate) fn is_arc(&self, name: &str) -> bool {
        name == ARC && matches!(self.env.decl(name), Some(Decl::TypeConst(_)))
    }

    pub(crate) fn lower_arc(&mut self, cx: &mut Cx, e: &ExternDecl, args: &[&TermRef], want: Rt, span: Span) -> LResult<Expr> {
        let name = &*e.name;
        let unknown = || internal(span, format!("the builtin `{name}` has no implementation for this signature"));
        let ([of, x], [t, p]) = (args, e.params.as_slice()) else { return Err(unknown()) };
        if t.mult != Mult::Ghost || p.mult == Mult::Ghost {
            return Err(unknown());
        }
        let nf = self.normalize_in(&cx.entries, of, span)?;
        let elem_rt = self.elem_rt(&nf, span)?;
        let elem = ir(elem_rt);
        let pos = ArgPos::Passed(if name == ARC_NEW { elem_rt } else { Some(Ty::I64) });
        let simple = name == ARC_AT || self.sites.is_some();
        self.with_args(cx, &[(*x, pos)], simple, |l, cx, v| {
            let f = match name {
                ARC_NEW => l.fns.arc_new(&l.types, elem),
                ARC_CLONE => l.fns.arc_clone(),
                ARC_AT => return Ok(l.fns.arc_load(&l.types, elem, v[0].clone())),
                ARC_RELEASE => {
                    let Some(Ty::Data(ty)) = want else { return Err(unknown()) };
                    let with: Vec<Ty> = elem_rt.into_iter().collect();
                    match l.types[ty.0 as usize].ctors.as_slice() {
                        [none, some] if none.fields.is_empty() && some.fields == with => {}
                        _ => return Err(unknown()),
                    }
                    l.check_built(ty, 0, span)?;
                    l.check_built(ty, 1, span)?;
                    l.fns.arc_release(&l.types, elem, elem_rt.is_none(), ty)
                }
                _ => return Err(unknown()),
            };
            let call = rt::call(f, v.clone());
            Ok(l.announced(cx, name, span, &v, call))
        })
    }
}
