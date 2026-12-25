//! The values of `const` declarations (docs/LANGUAGE.md 3.7). They are known here, so one that a
//! function would have to make is a part of the memory that the program starts with instead: a
//! table is a block like that of a `vec.Vec`, a text one like that of a `Str`. Nothing owns them,
//! and the ownership rules only let them be lent, so nothing writes to them or frees them.

use vow_core::builtins::{STR, VEC};
use vow_core::{canonical_f64, Decl, FnDecl, Sort, Span, Term, TermRef};
use vow_ir::{Expr, PrimOp, Ty, TypeId};

use crate::codes::E_CONSTANT;
use crate::term::spine;
use crate::types::Types;
use crate::{err, internal, ir, rt, Cx, LResult, Lowerer, Rt};

/// The functions of `std/vec.vow` that a list is made of.
const NONE: &str = "vec.table_none";
const ONE: &str = "vec.table_one";
const JOIN: &str = "vec.table_join";

impl Lowerer<'_> {
    /// The value of the constant `f`, which has the runtime representation `want`; `None` when it is
    /// one that is computed where it is used, because it may be copied.
    pub(crate) fn lower_constant(&mut self, cx: &mut Cx, f: &FnDecl, want: Rt) -> LResult<Option<Expr>> {
        if let Some(known) = self.constants.get(&f.name) {
            return Ok(Some(known.clone()));
        }
        let mut elements = Vec::new();
        let value = if self.is_vec(VEC) && self.elements(&f.body, &mut elements) {
            let Some(Ty::Data(ty)) = want else { return Err(internal(f.span, "`vec.Table` is not a refinement")) };
            let block = self.table(cx, &elements, f.span)?;
            Expr::Ctor { ty, ctor: 0, args: vec![block] }
        } else {
            match self.known(cx, &f.body, want, f.span)? {
                Some(v) => v,
                None if f.decreases.is_none() && !self.owned(&f.ret) => return Ok(None),
                None => return Err(unknown(f.span)),
            }
        };
        self.constants.insert(f.name.clone(), value.clone());
        Ok(Some(value))
    }

    /// Whether values of the type `ty` are linear.
    fn owned(&self, ty: &TermRef) -> bool {
        let Term::Global { name, .. } = &**spine(ty).0 else { return true };
        match self.env.decl(name) {
            Some(Decl::Data(d)) => d.sort == Sort::Own,
            Some(_) => true,
            None => &**name == STR,
        }
    }

    /// Whether `t` is a list, whose element type and elements then are in `out`.
    fn elements(&self, t: &TermRef, out: &mut Vec<(TermRef, TermRef)>) -> bool {
        let mut open = vec![t.clone()];
        while let Some(t) = open.pop() {
            let (head, args) = spine(&t);
            let Term::Global { name, .. } = &**head else { return false };
            match (&**name, args.as_slice()) {
                (NONE, [_]) => {}
                (ONE, [ty, x]) => out.push(((*ty).clone(), (*x).clone())),
                (JOIN, [_, _, _, v, w, ..]) => open.extend([(*w).clone(), (*v).clone()]),
                _ => return false,
            }
        }
        true
    }

    /// The address of a table.
    fn table(&mut self, cx: &mut Cx, elements: &[(TermRef, TermRef)], span: Span) -> LResult<Expr> {
        let Some((ty, _)) = elements.first() else { return Ok(rt::int(rt::EMPTY_STR)) };
        let nf = self.normalize_in(&[], ty, span)?;
        let of = self.elem_rt(&nf, span)?;
        let len = elements.len() as i64;
        let mut bytes = [len.to_le_bytes(), len.to_le_bytes()].concat();
        for (_, x) in elements {
            let at = if x.span() == Span::NONE { span } else { x.span() };
            let v = self.known(cx, x, of, at)?.ok_or_else(|| unknown(at))?;
            let start = bytes.len();
            put(&self.types, ir(of), &v, &mut bytes).ok_or_else(|| unknown(at))?;
            bytes.resize(start + usize::try_from(rt::vec_stride(&self.types, ir(of))).unwrap_or(0), 0);
        }
        Ok(rt::int(self.fns.static_block(&bytes)))
    }

    /// The value of the closed term `t`, if it can be computed.
    fn known(&mut self, cx: &mut Cx, t: &TermRef, want: Rt, span: Span) -> LResult<Option<Expr>> {
        let nf = self.normalize_in(&[], t, span)?;
        let outer = std::mem::replace(&mut self.constant, true);
        let v = self.lower(cx, &nf.term, want);
        self.constant = outer;
        Ok(computed(v?))
    }

    /// The address of a static block with the value `v` of the type `ty`.
    pub(crate) fn static_box(&mut self, ty: TypeId, v: Expr, span: Span) -> LResult<Expr> {
        let mut bytes = Vec::new();
        computed(v).and_then(|v| put(&self.types, Ty::Data(ty), &v, &mut bytes)).ok_or_else(|| unknown(span))?;
        Ok(rt::int(self.fns.static_block(&bytes)))
    }
}

fn unknown(at: Span) -> vow_core::Diag {
    err(E_CONSTANT, at, "expected a value that is known when the program is compiled, found one that a function computes")
        .note("hint: write the value itself, or make it with a `fn` where it is used")
}

/// `v` with its operations on `f64` carried out, if a value remains.
fn computed(v: Expr) -> Option<Expr> {
    Some(match v {
        Expr::Int(_) | Expr::Bool(_) | Expr::Unit | Expr::F64(_) => v,
        Expr::Ctor { ty, ctor, args } => Expr::Ctor { ty, ctor, args: args.into_iter().map(computed).collect::<Option<_>>()? },
        Expr::Prim { op, args } => {
            let args = args.into_iter().map(|a| match computed(a)? {
                Expr::F64(b) => Some(f64::from_bits(b)),
                _ => None,
            });
            let r = match (op, args.collect::<Option<Vec<f64>>>()?.as_slice()) {
                (PrimOp::FAdd, [a, b]) => a + b,
                (PrimOp::FSub, [a, b]) => a - b,
                (PrimOp::FMul, [a, b]) => a * b,
                (PrimOp::FDiv, [a, b]) => a / b,
                (PrimOp::FNeg, [a]) => -a,
                _ => return None,
            };
            Expr::F64(canonical_f64(r.to_bits()))
        }
        _ => return None,
    })
}

/// Adds the value `v` of the type `ty` as it lies in memory (`FnTable::store_val`).
fn put(types: &Types, ty: Ty, v: &Expr, out: &mut Vec<u8>) -> Option<()> {
    let start = out.len();
    let word = match (ty, v) {
        (Ty::I64, Expr::Int(n)) => *n,
        (Ty::Bool, Expr::Bool(b)) => i64::from(*b),
        (Ty::F64, Expr::F64(bits)) => *bits as i64,
        (Ty::Unit, Expr::Unit) => return Some(()),
        (Ty::Data(t), Expr::Ctor { ctor, args, .. }) => {
            let def = &types[t.0 as usize];
            if crate::types::tagged(def) {
                out.extend(i64::from(*ctor).to_le_bytes());
            }
            for (f, a) in def.ctors.get(*ctor as usize)?.fields.iter().zip(args) {
                put(types, *f, a, out)?;
            }
            // The other constructors may need more room.
            out.resize(start + usize::try_from(8 * types.memory_slots(ty)).ok()?, 0);
            return Some(());
        }
        _ => return None,
    };
    out.extend(word.to_le_bytes());
    Some(())
}
