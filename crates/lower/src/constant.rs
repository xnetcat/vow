//! The values of `const` declarations (docs/LANGUAGE.md 3.7). They are known here, so one that a
//! function would have to make is a part of the memory that the program starts with instead: a
//! table is a block like that of a `vec.Vec`, a text one like that of a `Str`. Nothing owns them,
//! and the ownership rules only let them be lent, so nothing writes to them or frees them.

use vow_core::builtins::{
    BOOL_FALSE, BOOL_TRUE, F32S_ROUND, F64_ADD, F64_DIV, F64_EQ, F64_LE, F64_LT, F64_MUL, F64_SUB, REFINED, STR, STR_EQ, VEC,
};
use vow_core::{canonical_f64, Decl, FnDecl, Sort, Span, Term, TermRef};
use vow_ir::{Expr, Ty, TypeId};
use vow_kernel::codes::E_CONSTANT;

use crate::term::{app, map_terms, mk, spine};
use crate::types::{Cell, Types};
use crate::{err, ir, rt, Cx, LResult, Lowerer, Rt};

/// The functions of `std/vec.vow` that a list is made of.
const NONE: &str = "vec.table_none";
const SOME: [&str; 6] = ["vec.table_one", "vec.table_2", "vec.table_3", "vec.table_4", "vec.table_8", "vec.table_64"];
const JOIN: &str = "vec.table_join";
const ARRAY: &str = "vec.table_array";

/// How the names begin that lists have while the value around them is computed. No program can write one.
pub(crate) const LIST: &str = "[";

impl Lowerer<'_> {
    /// The value of the constant `f`, which has the runtime representation `want`; `None` when it is
    /// one that is computed where it is used, because it may be copied.
    pub(crate) fn lower_constant(&mut self, cx: &mut Cx, f: &FnDecl, want: Rt) -> LResult<Option<Expr>> {
        if let Some(known) = self.constants.get(&f.name) {
            return Ok(Some(known.clone()));
        }
        let value = match self.known(cx, &f.body, want, f.span)? {
            Some(v) => v,
            None if f.decreases.is_none() && !self.owned(&f.ret) => return Ok(None),
            None => return Err(unknown(f.span)),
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
                (f, [ty, some @ ..]) if SOME.contains(&f) => out.extend(some.iter().map(|x| ((*ty).clone(), (*x).clone()))),
                (JOIN, [_, _, _, v, w, ..]) => open.extend([(*w).clone(), (*v).clone()]),
                _ => return false,
            }
        }
        true
    }

    /// The address of the block of the list `t`, if it is one.
    fn list(&mut self, cx: &mut Cx, t: &TermRef, span: Span) -> LResult<Option<Expr>> {
        if !self.is_vec(VEC) {
            return Ok(None);
        }
        // Where a `vec.Vec` is expected, the vector is taken out of the `vec.Table`.
        let mut t = t.clone();
        while let Term::Match { scrut, arms, .. } = &*t {
            let within = matches!(arms.as_slice(), [a] if *a.ctor == *REFINED && matches!(&*a.body, Term::Var { idx: 1, .. }));
            if !within {
                return Ok(None);
            }
            t = scrut.clone();
        }
        let (head, args) = spine(&t);
        let (is_array, t) = match (&**head, args.as_slice()) {
            (Term::Global { name, .. }, [_, _, v, ..]) if **name == *ARRAY => (true, (*v).clone()),
            (Term::Global { .. }, _) => (false, t.clone()),
            _ => return Ok(None),
        };
        let mut elements = Vec::new();
        if !self.elements(&t, &mut elements) {
            return Ok(None);
        }
        let Some((ty, _)) = elements.first() else { return Ok(Some(rt::int(rt::EMPTY_STR))) };
        let nf = self.normalize_in(&[], ty, span)?;
        let of = self.elem_rt(&nf, span)?;
        let len = (elements.len() as i64).to_le_bytes();
        let (mut bytes, stride) = match is_array {
            true => (len.to_vec(), self.types.bytes(ir(of))),
            false => ([len, len].concat(), rt::vec_stride(&self.types, ir(of))),
        };
        for (_, x) in &elements {
            let at = if x.span() == Span::NONE { span } else { x.span() };
            let v = self.known(cx, x, of, at)?.ok_or_else(|| unknown(at))?;
            let next = bytes.len() + usize::try_from(stride).unwrap_or(0);
            bytes.extend(bytes_of(&self.types, ir(of), &v).ok_or_else(|| unknown(at))?);
            bytes.resize(next, 0);
        }
        Ok(Some(rt::int(self.fns.static_block(&bytes))))
    }

    /// `t` with a name in the place of each list in it: [`Lowerer::listed`] knows them. As a term a list would be computed like a call.
    fn with_lists(&mut self, cx: &mut Cx, t: &TermRef, span: Span) -> LResult<TermRef> {
        let mut failed = None;
        let t = map_terms(t, 0, &mut |t, _| {
            if failed.is_some() || !matches!(&**t, Term::App { .. } | Term::Match { .. }) {
                return None;
            }
            match self.list(cx, t, span) {
                Ok(at) => {
                    self.lists.push(at?);
                    Some(mk(Term::Global { name: format!("{LIST}{}", self.lists.len() - 1).into(), span: t.span() }))
                }
                Err(e) => {
                    failed = Some(e);
                    None
                }
            }
        });
        failed.map_or(Ok(t), Err)
    }

    /// The value of a name that `with_lists` gave a list, with the representation `want`.
    pub(crate) fn listed(&self, name: &str, want: Rt) -> Option<Expr> {
        let block = self.lists.get(name.strip_prefix(LIST)?.parse::<usize>().ok()?)?.clone();
        Some(match want {
            Some(Ty::Data(ty)) => Expr::Ctor { ty, ctor: 0, args: vec![block] },
            _ => block,
        })
    }

    /// The value of the closed term `t`, if it can be computed.
    fn known(&mut self, cx: &mut Cx, t: &TermRef, want: Rt, span: Span) -> LResult<Option<Expr>> {
        let t = self.with_lists(cx, t, span)?;
        let mut t = self.normalize_in(&[], &t, span)?.term;
        loop {
            // Each time there are fewer operations left.
            let mut done = false;
            t = calculated(&t, &mut done);
            if !done {
                break;
            }
            t = self.normalize_in(&[], &t, span)?.term;
        }
        let outer = std::mem::replace(&mut self.constant, true);
        let v = self.lower(cx, &t, want);
        self.constant = outer;
        Ok(Some(v?).filter(is_value))
    }

    /// The address of a static block with the value `v` of the type `ty`.
    pub(crate) fn static_box(&mut self, ty: TypeId, v: Expr, span: Span) -> LResult<Expr> {
        let bytes = Some(v).filter(is_value).and_then(|v| bytes_of(&self.types, Ty::Data(ty), &v)).ok_or_else(|| unknown(span))?;
        Ok(rt::int(self.fns.static_block(&bytes)))
    }
}

fn unknown(at: Span) -> vow_core::Diag {
    err(E_CONSTANT, at, "expected a value that is known when the program is compiled, found one that a function computes")
        .note("hint: write the value itself, or make it with a `fn` where it is used")
}

/// Whether `v` is made of literals and constructors.
fn is_value(v: &Expr) -> bool {
    match v {
        Expr::Int(_) | Expr::Bool(_) | Expr::Unit | Expr::F64(_) => true,
        Expr::Ctor { args, .. } => args.iter().all(is_value),
        _ => false,
    }
}

/// `t` with the operations carried out that the kernel leaves as they are, those on floats and texts, where their arguments are
/// literals. `done` says whether there was one.
fn calculated(t: &TermRef, done: &mut bool) -> TermRef {
    map_terms(t, 0, &mut |t, _| {
        let Term::App { span, .. } = &**t else { return None };
        let (head, args) = spine(t);
        if let (Term::Global { name, .. }, [a]) = (&**head, args.as_slice()) {
            // A literal of the type `f32` is one of these.
            let a = calculated(a, done);
            return match &*a {
                Term::Float { bits, .. } if **name == *F32S_ROUND => {
                    *done = true;
                    let rounded = f64::from(f64::from_bits(*bits) as f32);
                    Some(mk(Term::Float { bits: canonical_f64(rounded.to_bits()), span: *span }))
                }
                _ => Some(app((*head).clone(), a)),
            };
        }
        let (Term::Global { name, .. }, [a, b]) = (&**head, args.as_slice()) else { return None };
        if ![F64_ADD, F64_SUB, F64_MUL, F64_DIV, F64_EQ, F64_LT, F64_LE, STR_EQ].contains(&&**name) {
            return None;
        }
        let (a, b) = (calculated(a, done), calculated(b, done));
        let truth = |b: bool| Term::Global { name: if b { BOOL_TRUE } else { BOOL_FALSE }.into(), span: *span };
        let new = match (&*a, &*b) {
            (Term::Float { bits: x, .. }, Term::Float { bits: y, .. }) => {
                let (x, y) = (f64::from_bits(*x), f64::from_bits(*y));
                let number = |r: f64| Term::Float { bits: canonical_f64(r.to_bits()), span: *span };
                match &**name {
                    F64_ADD => number(x + y),
                    F64_SUB => number(x - y),
                    F64_MUL => number(x * y),
                    F64_DIV => number(x / y),
                    F64_EQ => truth(x == y),
                    F64_LT => truth(x < y),
                    _ => truth(x <= y),
                }
            }
            (Term::Str { bytes: x, .. }, Term::Str { bytes: y, .. }) => truth(x == y),
            _ => return Some(app(app((*head).clone(), a), b)),
        };
        *done = true;
        Some(mk(new))
    })
}

/// The bytes of the value `v` of the type `ty` as it lies in memory (`FnTable::store_val`).
fn bytes_of(types: &Types, ty: Ty, v: &Expr) -> Option<Vec<u8>> {
    let mut out = vec![0; usize::try_from(types.bytes(ty)).ok()?];
    put(types, ty, types.cell(ty), v, &mut out)?;
    Some(out)
}

/// Writes them from the start of `out` on, which is 0 there. `cell`: how the only part of `v` is stored.
fn put(types: &Types, ty: Ty, cell: Option<Cell>, v: &Expr, out: &mut [u8]) -> Option<()> {
    let mut number = |cell: Cell, n: i64| {
        let (lo, hi) = cell.range();
        let bytes = usize::try_from(cell.bytes()).ok().filter(|_| (lo..=hi).contains(&n))?;
        out.get_mut(..bytes)?.copy_from_slice(&n.to_le_bytes()[..bytes]);
        Some(())
    };
    match (ty, v) {
        (Ty::I64, Expr::Int(n)) => number(cell?, *n),
        (Ty::Bool, Expr::Bool(b)) => number(cell?, i64::from(*b)),
        (Ty::F64, Expr::F64(bits)) if cell == Some(Cell::F32) => {
            // The proof in the value says that nothing is lost.
            let (x, single) = (f64::from_bits(*bits), f64::from_bits(*bits) as f32);
            if f64::from(single) != x && !x.is_nan() {
                return None;
            }
            out.get_mut(..4)?.copy_from_slice(&single.to_le_bytes());
            Some(())
        }
        (Ty::F64, Expr::F64(bits)) => number(Cell::Word, *bits as i64),
        (Ty::Unit, Expr::Unit) => Some(()),
        (Ty::Data(t), Expr::Ctor { ctor, args, .. }) => {
            let layout = types.layout(t);
            // A value with one part is stored as it is asked for.
            let of = |own: Cell| cell.unwrap_or(own);
            if let Some(tag) = layout.tag {
                number(of(tag), i64::from(*ctor))?;
            }
            let k = *ctor as usize;
            for ((f, a), place) in types[t.0 as usize].ctors.get(k)?.fields.iter().zip(args).zip(&layout.fields[k]) {
                put(types, *f, place.cell.map(of), a, out.get_mut(usize::try_from(place.at).ok()?..)?)?;
            }
            Some(())
        }
        _ => None,
    }
}
