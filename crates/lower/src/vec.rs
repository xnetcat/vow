//! The builtins of `std/vec.vow` (docs/LIBRARY.md, section 1).

use vow_core::builtins::*;
use vow_core::{Decl, ExternDecl, Mult, Span, Term, TermRef};
use vow_ir::{Expr, PrimOp, Ty};

use crate::term::spine;
use crate::{internal, ir, rt, ArgPos, Cx, LResult, Lowerer, Rt};

impl Lowerer<'_> {
    /// Whether `name` is the builtin type `vec.Vec`. A program that does not import the
    /// module may declare that name itself.
    pub(crate) fn is_vec(&self, name: &str) -> bool {
        name == VEC && matches!(self.env.decl(name), Some(Decl::TypeConst(_)))
    }

    /// Whether `ty` is a vector, or a vector of vectors and so on, of the data type `data`.
    pub(crate) fn is_vec_of(&self, ty: &TermRef, data: &str) -> bool {
        let (head, args) = spine(ty);
        let (Term::Global { name, .. }, [elem]) = (&**head, args.as_slice()) else { return false };
        self.is_vec(name)
            && (matches!(&**spine(elem).0, Term::Global { name, .. } if &**name == data) || self.is_vec_of(elem, data))
    }

    pub(crate) fn lower_vec(&mut self, cx: &mut Cx, e: &ExternDecl, args: &[&TermRef], want: Rt, span: Span) -> LResult<Expr> {
        let name = &*e.name;
        let unknown = || internal(span, format!("the builtin `{name}` has no implementation for this signature"));
        // The parameters that exist at run time, in the order of `std/vec.vow`.
        const V: char = 'v';
        const INT: char = 'i';
        const ELEM: char = 'x';
        let (arity, shape): (usize, &[char]) = match name {
            VEC_NEW => (1, &[]),
            VEC_WITH_CAPACITY => (2, &[INT]),
            VEC_LEN | VEC_DROP => (2, &[V]),
            VEC_AT => (5, &[V, INT]),
            VEC_PUSH => (3, &[V, ELEM]),
            VEC_POP | VEC_FREE => (3, &[V]),
            VEC_SWAP | VEC_SET => (6, &[V, INT, ELEM]),
            VEC_EXCHANGE => (8, &[V, INT, INT]),
            _ => return Err(unknown()),
        };
        let runtime: Vec<&TermRef> =
            args.iter().zip(&e.params).filter(|(_, p)| p.mult != Mult::Ghost).map(|(a, _)| *a).collect();
        if args.len() != arity || e.params.len() != arity || runtime.len() != shape.len() {
            return Err(unknown());
        }
        // Whether the type of the elements matters to the operation.
        let elem_rt = if matches!(name, VEC_NEW | VEC_LEN | VEC_FREE | VEC_DROP) {
            None
        } else {
            let nf = self.normalize_in(&cx.entries, args[0], span)?;
            self.elem_rt(&nf, span)?
        };
        let elem = ir(elem_rt);
        let args: Vec<(&TermRef, ArgPos)> = runtime
            .into_iter()
            .zip(shape)
            .map(|(a, k)| (a, ArgPos::Passed(if *k == ELEM { elem_rt } else { Some(Ty::I64) })))
            .collect();
        let taken = |rest: Expr, value: Expr| -> LResult<Expr> {
            let Some(Ty::Data(ty)) = want else { return Err(internal(span, "`vec.Taken` is not a data type")) };
            let mut args = vec![rest];
            if elem_rt.is_some() {
                args.push(value);
            }
            Ok(Expr::Ctor { ty, ctor: 0, args })
        };
        // `taken` makes a value; what the others give was in the vector.
        if let (VEC_POP | VEC_SWAP, Some(Ty::Data(ty))) = (name, want) {
            self.check_built(ty, 0, span)?;
        }
        // Those that build their result here use a value more than once.
        let reuse = matches!(name, VEC_AT | VEC_POP | VEC_SWAP | VEC_SET);
        self.with_args(cx, &args, reuse, |l, cx, v| {
            let at = |i: usize| v[i].clone();
            Ok(match name {
                VEC_NEW => rt::int(rt::EMPTY_STR),
                VEC_LEN => rt::prim(PrimOp::Load64, v),
                VEC_AT => l.fns.vec_load(&l.types, elem, at(0), at(1)),
                VEC_SET => {
                    let st = l.fns.vec_store(&l.types, elem, at(0), at(1), at(2));
                    cx.seq(st, at(0))
                }
                VEC_SWAP => {
                    let old = cx.fresh(elem);
                    let load = l.fns.vec_load(&l.types, elem, at(0), at(1));
                    let st = l.fns.vec_store(&l.types, elem, at(0), at(1), at(2));
                    let body = taken(at(0), Expr::Local(old))?;
                    let body = cx.seq(st, body);
                    Expr::Let { local: old, val: Box::new(load), body: Box::new(body) }
                }
                VEC_POP => {
                    let (last, old) = (cx.fresh(Ty::I64), cx.fresh(elem));
                    let load = l.fns.vec_load(&l.types, elem, at(0), Expr::Local(last));
                    let body = taken(at(0), Expr::Local(old))?;
                    let body = cx.seq(rt::store(at(0), Expr::Local(last)), body);
                    let body = Expr::Let { local: old, val: Box::new(load), body: Box::new(body) };
                    Expr::Let { local: last, val: Box::new(rt::sub(rt::load(at(0)), rt::int(1))), body: Box::new(body) }
                }
                VEC_WITH_CAPACITY => rt::call(l.fns.vec_with_capacity(&l.types, elem), v),
                VEC_PUSH => rt::call(l.fns.vec_push(&l.types, elem), v),
                VEC_EXCHANGE => rt::call(l.fns.vec_exchange(&l.types, elem), v),
                VEC_FREE | VEC_DROP => rt::call(l.fns.str_drop(), v),
                _ => return Err(internal(span, format!("the builtin `{name}` has no implementation in this compiler"))),
            })
        })
    }
}
