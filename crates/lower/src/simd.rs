//! The vectors of `std/simd.vow` and `std/simd32.vow` (docs/VECTORS.md). A type is `simd.` or `simd32.` and the lanes,
//! such as `simd.u8x16`, and a builtin is a type and an operation. Both are found by rule, and what is not an operation of
//! the IR on these lanes is none here either: a test compares every declaration of the two files with [`Simd::signature`].

use vow_core::{Decl, ExternDecl, Mult, Span, TermRef};
use vow_ir::{Expr, Lanes, PrimOp, Simd, SimdOp, Ty};

use crate::{internal, rt, ArgPos, Cx, LResult, Lowerer};

/// The lanes and the size of the vector type `name`.
fn vector(name: &str) -> Option<(Lanes, bool)> {
    let (wide, lanes) = match name.split_once('.')? {
        ("simd", lanes) => (false, lanes),
        ("simd32", lanes) => (true, lanes),
        _ => return None,
    };
    let of = |l: Lanes| {
        let kind = match l {
            Lanes::U8 => "u8",
            Lanes::I16 => "i16",
            Lanes::I32 => "i32",
            Lanes::I64 => "i64",
            Lanes::F32 => "f32",
            Lanes::F64 => "f64",
        };
        lanes.strip_prefix(kind)?.strip_prefix('x')?.parse().ok().filter(|n: &u32| *n == l.count() << u32::from(wide))
    };
    Lanes::ALL.into_iter().find(|l| of(*l).is_some()).map(|l| (l, wide))
}

fn ty(wide: bool) -> Ty {
    if wide {
        Ty::V256
    } else {
        Ty::V128
    }
}

/// What a builtin does.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum What {
    Op(SimdOp),
    /// `Load` and `Store` of elements that start at this offset from the pointer to their owner.
    At(SimdOp, i64),
    /// The vector itself, as another type.
    Same,
    /// The two numbers in it.
    Make,
}

/// The lanes and the size of the vectors of the builtin `name`, and what it does.
fn operation(name: &str) -> Option<(Lanes, bool, What)> {
    let (ty, op) = name.rsplit_once('.')?;
    let (lanes, wide) = vector(ty)?;
    let op = match op {
        // The elements of an array and the bytes of a `Bytes` and of a `Str` start at the same place.
        "load" => What::At(SimdOp::Load, if lanes == Lanes::U8 { rt::STR_BYTES } else { 8 }),
        "load_str" if lanes == Lanes::U8 => What::At(SimdOp::Load, rt::STR_BYTES),
        "store" => What::At(SimdOp::Store, if lanes == Lanes::U8 { rt::STR_BYTES } else { 8 }),
        "bytes" | "of_bytes" if !matches!(lanes, Lanes::U8 | Lanes::F32 | Lanes::F64) => What::Same,
        "make" if lanes == Lanes::I64 && !wide => What::Make,
        "splat" => What::Op(SimdOp::Splat),
        "lane" => What::Op(SimdOp::Get),
        "with_lane" => What::Op(SimdOp::Set),
        "add" => What::Op(SimdOp::Add),
        "sub" => What::Op(SimdOp::Sub),
        "add_sat" => What::Op(SimdOp::AddSat),
        "sub_sat" => What::Op(SimdOp::SubSat),
        "mul" => What::Op(SimdOp::Mul),
        "div" => What::Op(SimdOp::Div),
        "min" => What::Op(SimdOp::Min),
        "max" => What::Op(SimdOp::Max),
        "eq" => What::Op(SimdOp::Eq),
        "lt" => What::Op(SimdOp::Lt),
        "le" => What::Op(SimdOp::Le),
        "and" => What::Op(SimdOp::And),
        "or" => What::Op(SimdOp::Or),
        "xor" => What::Op(SimdOp::Xor),
        "not" => What::Op(SimdOp::Not),
        "shl" => What::Op(SimdOp::Shl),
        "shr_u" => What::Op(SimdOp::ShrU),
        "shr_s" => What::Op(SimdOp::ShrS),
        "neg" => What::Op(SimdOp::Neg),
        "abs" => What::Op(SimdOp::Abs),
        "sqrt" => What::Op(SimdOp::Sqrt),
        "select" => What::Op(SimdOp::Select),
        "bits" => What::Op(SimdOp::Bits),
        "shuffle" => What::Op(SimdOp::Shuffle),
        "narrow" => What::Op(SimdOp::Narrow),
        "widen_lo" => What::Op(SimdOp::WidenLow),
        "widen_hi" => What::Op(SimdOp::WidenHigh),
        "of_ints" => What::Op(SimdOp::OfInt),
        "lo" => What::Op(SimdOp::Low),
        "hi" => What::Op(SimdOp::High),
        "join" => What::Op(SimdOp::Join),
        _ => return None,
    };
    if let What::Op(op) | What::At(op, _) = op {
        if !(Simd { op, lanes, wide }).exists() {
            return None;
        }
    }
    Some((lanes, wide, op))
}

pub(crate) fn is_operation(name: &str) -> bool {
    operation(name).is_some()
}

/// The representations of the arguments that exist at run time, and of the result.
fn signature(lanes: Lanes, wide: bool, what: What) -> (Vec<Ty>, Ty) {
    let v = ty(wide);
    match what {
        What::Op(op) => {
            let (params, ret) = (Simd { op, lanes, wide }).signature();
            (params.to_vec(), ret)
        }
        // The owner and the index, and `store` gives the owner back.
        What::At(SimdOp::Load, _) => (vec![Ty::I64, Ty::I64], v),
        What::At(..) => (vec![Ty::I64, Ty::I64, v], Ty::I64),
        What::Same => (vec![v], v),
        What::Make => (vec![Ty::I64, Ty::I64], v),
    }
}

impl Lowerer<'_> {
    /// The representation of the builtin type `name`, if it is a vector.
    pub(crate) fn vector_type(&self, name: &str) -> Option<Ty> {
        let (_, wide) = vector(name)?;
        matches!(self.env.decl(name), Some(Decl::TypeConst(_))).then(|| ty(wide))
    }

    pub(crate) fn lower_simd(&mut self, cx: &mut Cx, e: &ExternDecl, args: &[&TermRef], span: Span) -> LResult<Expr> {
        let unknown = || internal(span, format!("the builtin `{}` has no implementation for this signature", e.name));
        let (lanes, wide, what) = operation(&e.name).ok_or_else(unknown)?;
        let (params, _) = signature(lanes, wide, what);
        let runtime: Vec<_> = args.iter().zip(&e.params).filter(|(_, p)| p.mult != Mult::Ghost).collect();
        if runtime.len() != params.len() || args.len() != e.params.len() {
            return Err(unknown());
        }
        let args: Vec<(&TermRef, ArgPos)> = runtime
            .into_iter()
            .zip(params)
            .map(|((a, p), ty)| (*a, if p.mult == Mult::Ref { ArgPos::Borrowed(Some(ty)) } else { ArgPos::Passed(Some(ty)) }))
            .collect();
        let op = |op: SimdOp, args: Vec<Expr>| rt::prim(PrimOp::Simd(Simd { op, lanes, wide }), args);
        let at =
            |v: &[Expr], from: i64| rt::add(rt::add(v[0].clone(), rt::int(from)), rt::mul(v[1].clone(), rt::int(lanes.bytes().into())));
        self.with_args(cx, &args, matches!(what, What::At(..)), |_, cx, v| {
            Ok(match what {
                What::Op(o) => op(o, v),
                What::At(SimdOp::Load, from) => op(SimdOp::Load, vec![at(&v, from)]),
                What::At(_, from) => {
                    let store = op(SimdOp::Store, vec![at(&v, from), v[2].clone()]);
                    cx.seq(store, v[0].clone())
                }
                What::Same => v.into_iter().next().ok_or_else(unknown)?,
                What::Make => {
                    let mut v = v.into_iter();
                    let (Some(a), Some(b)) = (v.next(), v.next()) else { return Err(unknown()) };
                    let both = op(SimdOp::Splat, vec![a]);
                    op(SimdOp::Set, vec![both, rt::int(1), b])
                }
            })
        })
    }
}

#[cfg(test)]
mod tests;
