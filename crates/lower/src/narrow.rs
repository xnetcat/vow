//! Arrays of narrow numbers, `I32s(n)`, `I16s(n)` and `F32s(n)` of `std/builtins.vow`
//! (docs/VECTORS.md): a pointer to a block `[n][elements...]`, like an `Array`, with elements of
//! 4 or 2 bytes.

use vow_core::builtins::*;
use vow_core::{ExternDecl, Mult, Span, TermRef};
use vow_ir::{Expr, PrimOp, Ty};

use crate::{internal, rt, ArgPos, Cx, LResult, Lowerer};

/// What the elements are.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Narrow {
    I32,
    I16,
    F32,
}

impl Narrow {
    /// That of the builtin type `name`.
    pub(crate) fn of(name: &str) -> Option<Narrow> {
        match name {
            I32S => Some(Narrow::I32),
            I16S => Some(Narrow::I16),
            F32S => Some(Narrow::F32),
            _ => None,
        }
    }

    pub(crate) fn name(self) -> &'static str {
        match self {
            Narrow::I32 => I32S,
            Narrow::I16 => I16S,
            Narrow::F32 => F32S,
        }
    }

    pub(crate) fn bytes(self) -> i64 {
        if self == Narrow::I16 {
            2
        } else {
            4
        }
    }

    /// The type of an element outside the array.
    pub(crate) fn ty(self) -> Ty {
        if self == Narrow::F32 {
            Ty::F64
        } else {
            Ty::I64
        }
    }

    pub(crate) fn load(self) -> PrimOp {
        match self {
            Narrow::I32 => PrimOp::Load32,
            Narrow::I16 => PrimOp::Load16,
            Narrow::F32 => PrimOp::FLoad32,
        }
    }

    pub(crate) fn store(self) -> PrimOp {
        match self {
            Narrow::I32 => PrimOp::Store32,
            Narrow::I16 => PrimOp::Store16,
            Narrow::F32 => PrimOp::FStore32,
        }
    }
}

/// The kind of elements and the operation of a builtin such as `I32s.get`.
pub(crate) fn operation(name: &str) -> Option<(Narrow, &str)> {
    let (ty, op) = name.split_once('.')?;
    Some((Narrow::of(ty)?, op))
}

impl Lowerer<'_> {
    pub(crate) fn lower_narrow(&mut self, cx: &mut Cx, e: &ExternDecl, args: &[&TermRef], span: Span) -> LResult<Expr> {
        let unknown = || internal(span, format!("the builtin `{}` has no implementation for this signature", e.name));
        let Some((kind, op)) = operation(&e.name) else { return Err(unknown()) };
        let (elem, int) = (Some(kind.ty()), Some(Ty::I64));
        // Integers come with two proofs that they fit.
        let proofs = if kind == Narrow::F32 { 0 } else { 2 };
        // The parameters that exist at run time, in the order of `std/builtins.vow`.
        let (arity, shape) = match op {
            "new" => (3 + proofs, vec![int, elem]),
            "get" => (5, vec![int, int]),
            "set" => (6 + proofs, vec![int, int, elem]),
            "len" | "drop" => (2, vec![int]),
            _ => return Err(unknown()),
        };
        let runtime = args.iter().zip(&e.params).filter(|(_, p)| p.mult != Mult::Ghost);
        let borrowed = |m: Mult| m == Mult::Ref;
        let args: Vec<(&TermRef, ArgPos)> = runtime
            .zip(&shape)
            .map(|((a, p), rt)| (*a, if borrowed(p.mult) { ArgPos::Borrowed(*rt) } else { ArgPos::Passed(*rt) }))
            .collect();
        if e.params.len() != arity || args.len() != shape.len() || e.params.iter().filter(|p| p.mult != Mult::Ghost).count() != shape.len()
        {
            return Err(unknown());
        }
        let at = |a: Expr, i: Expr| rt::add(rt::add(a, rt::int(8)), rt::mul(i, rt::int(kind.bytes())));
        // An address uses the array and the index once each, but `set` also gives the array back.
        self.with_args(cx, &args, matches!(op, "get" | "set"), |l, cx, v| {
            Ok(match op {
                "new" => rt::call(l.fns.narrow_new(kind), v),
                "len" => l.fns.c_len(v[0].clone(), 8),
                "drop" => rt::call(l.fns.free(), vec![l.fns.c_owned(v[0].clone(), false)]),
                "get" => rt::prim(kind.load(), vec![at(v[0].clone(), v[1].clone())]),
                _ => {
                    let store = rt::prim(kind.store(), vec![at(v[0].clone(), v[1].clone()), v[2].clone()]);
                    cx.seq(store, v[0].clone())
                }
            })
        })
    }
}
