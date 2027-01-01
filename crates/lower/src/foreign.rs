//! Calls of functions of C (docs/FFI.md): an `extern "C" proc` becomes an import that takes and
//! gives numbers (`vow_ir::foreign`), with code around it that takes values apart and builds them.
//!
//! - A text gets a zero behind it, in its own block when there is room and otherwise in a copy, and
//!   a program that gives C a text with a zero inside ends: C would see only a part of it.
//! - A text that C gives is copied. A pointer that has to be there and is null ends the program.
//! - A function for C is an instance of its template, called by one more function that has numbers for
//!   parameters. It has nothing from outside, as C could keep it for longer than that lives.

use vow_core::builtins::{ARRAY, BOOL, BYTES, F32S, F64, I16S, I32S, I64, STR};
use vow_core::foreign::{CArg, CFunction, CType, Foreign};
use vow_core::{ExternDecl, FnDecl, FnKind, Mult, Span, Term, TermRef};
use vow_ir::foreign::{self as abi, CNumber, CValue, Pass};
use vow_ir::{CtorDef, Expr, FuncId, Import, ImportId, LocalId, MatchArm, PrimOp, SysOp, Ty, TypeDef, TypeId};

use crate::codes::*;
use crate::rt::{add, call, eq, if_, int, load, load8, lt, prim, store8, Fb, FnTable, STR_BYTES};
use crate::types::Declared;
use crate::{err, internal, ir, ArgPos, Cx, LResult, Lowerer, Rt};

/// The exit status when C, or a host that calls an `export`, breaks what was declared. (134 says that there is no more memory.)
const MISUSE_STATUS: i64 = 133;

/// The library whose functions the code here calls itself.
pub(crate) const LIBC: &str = "c";

/// How C sees the scalar `t`.
pub(crate) fn number(t: &CType) -> CNumber {
    match t {
        CType::Int { bytes, signed } | CType::Long { bytes, signed } => {
            CNumber { bytes: *bytes, signed: *signed, float: false, truth: false }
        }
        CType::Bool => CNumber::TRUTH,
        CType::Float => CNumber::FLOAT,
        CType::Double => CNumber::DOUBLE,
        _ => CNumber::WORD,
    }
}

pub(crate) fn value(t: &CType) -> CValue {
    let mut parts = Vec::new();
    t.scalars(0, &mut parts);
    let (size, align) = t.size_align();
    CValue { size, align, numbers: parts.iter().map(|(at, t)| (*at, number(t))).collect(), structure: matches!(t, CType::Struct(_)) }
}

/// The type of the program for the scalar `t`.
fn scalar(t: &CType) -> Ty {
    match t {
        CType::Bool => Ty::Bool,
        CType::Float | CType::Double => Ty::F64,
        _ => Ty::I64,
    }
}

pub(crate) fn numbers(t: &CType) -> Vec<Ty> {
    let mut parts = Vec::new();
    t.scalars(0, &mut parts);
    parts.iter().map(|(_, t)| scalar(t)).collect()
}

/// Matches that have to stand around an expression, outermost first: the value, its type, and the
/// variables for the fields of its one constructor.
pub(crate) type Opened = Vec<(Expr, TypeId, Vec<LocalId>)>;

fn inside(opened: Opened, body: Expr, result: Ty) -> Expr {
    opened.into_iter().rev().fold(body, |body, (scrut, ty, binders)| Expr::Match {
        scrut: Box::new(scrut),
        ty,
        arms: vec![MatchArm { binders, body }],
        result,
    })
}

impl Lowerer<'_> {
    /// The import of a function of C, one for each way it is called.
    pub(crate) fn c_import(&mut self, library: &str, symbol: &str, c: abi::Foreign, params: Vec<Ty>, ret: Ty) -> ImportId {
        let import = Import { module: library.into(), name: symbol.into(), params, ret, c: Some(Box::new(c)) };
        let k = self.imports.iter().position(|i| *i == import).unwrap_or_else(|| {
            self.imports.push(import);
            self.imports.len() - 1
        });
        ImportId(u32::try_from(k).unwrap_or(u32::MAX))
    }

    /// `strlen` of an address of the program (`own`) or of a pointer of C.
    fn strlen(&mut self, own: bool) -> ImportId {
        let arg = if own { Pass::Address } else { Pass::Value(CValue::number(CNumber::WORD)) };
        let c = abi::Foreign { args: vec![arg], ret: Some(CValue::number(CNumber::WORD)) };
        self.c_import(LIBC, "strlen", c, vec![Ty::I64], Ty::I64)
    }

    pub(crate) fn memcpy(&mut self) -> ImportId {
        let word = || Pass::Value(CValue::number(CNumber::WORD));
        let c = abi::Foreign { args: vec![Pass::Address, word(), word()], ret: None };
        self.c_import(LIBC, "memcpy", c, vec![Ty::I64; 3], Ty::Unit)
    }

    /// The numbers that `v`, of the type `ty` and the C type `t`, consists of. What is opened on the
    /// way goes to `opened`.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn take_apart(
        &mut self,
        cx: &mut Cx,
        t: &CType,
        ty: Ty,
        v: Expr,
        opened: &mut Opened,
        out: &mut Vec<Expr>,
        span: Span,
    ) -> LResult<()> {
        let CType::Struct(s) = t else {
            if let Some((tid, k, inside)) = self.with_condition(ty) {
                let fields = self.types[tid.0 as usize].ctors[0].fields.clone();
                let binders: Vec<LocalId> = fields.into_iter().map(|t| cx.fresh(t)).collect();
                opened.push((v, tid, binders.clone()));
                return self.take_apart(cx, t, inside, Expr::Local(binders[k]), opened, out, span);
            }
            if ty != scalar(t) {
                return Err(internal(span, "a number of C has another representation"));
            }
            out.push(match t {
                // The checkers know nothing of it: to them a `long` is any `i64`.
                CType::Long { .. } => self.fits(cx, t, v, "a number does not fit into a `long` of C, which has 32 bits on Windows\n"),
                _ => v,
            });
            return Ok(());
        };
        let fields = self.struct_fields(s.fields.len(), ty, span)?;
        let Ty::Data(tid) = ty else { return Err(internal(span, "a struct of C is no data type")) };
        let binders: Vec<LocalId> = self.types[tid.0 as usize].ctors[0].fields.clone().into_iter().map(|t| cx.fresh(t)).collect();
        opened.push((v, tid, binders.clone()));
        for ((_, t), (k, ty)) in s.fields.iter().zip(fields) {
            self.take_apart(cx, t, ty, Expr::Local(binders[k]), opened, out, span)?;
        }
        Ok(())
    }

    /// `n`, or the end of the program with `message` if the number of C with the type `t` cannot be `n`.
    fn fits(&mut self, cx: &mut Cx, t: &CType, n: Expr, message: &str) -> Expr {
        let Some((lo, hi)) = t.range() else { return n };
        let wrong = self.fns.c_failure(message, Ty::I64);
        cx.bind(n, |_, n| {
            let below = if_(lt(int(hi), n.clone()), call(wrong, Vec::new()), n.clone(), Ty::I64);
            if_(lt(n, int(lo)), call(wrong, Vec::new()), below, Ty::I64)
        })
    }

    /// If `ty` is a number with a condition: which field the number is, and its type.
    fn with_condition(&self, ty: Ty) -> Option<(TypeId, usize, Ty)> {
        let Ty::Data(tid) = ty else { return None };
        let [ctor] = &self.types[tid.0 as usize].ctors[..] else { return None };
        let mut real = ctor.fields.iter().enumerate().filter(|(_, t)| **t != Ty::Unit);
        match (real.next(), real.next()) {
            (Some((k, t)), None) => Some((tid, k, *t)),
            _ => None,
        }
    }

    /// The fields that exist at run time of the type of a struct with `n` of them: each with its place
    /// among the fields of the constructor in the program.
    fn struct_fields(&self, n: usize, ty: Ty, span: Span) -> LResult<Vec<(usize, Ty)>> {
        let fields = match ty {
            Ty::Data(t) if self.types[t.0 as usize].ctors.len() == 1 => &self.types[t.0 as usize].ctors[0].fields,
            _ => return Err(internal(span, "a struct of C is no data type")),
        };
        let real: Vec<(usize, Ty)> = fields.iter().copied().enumerate().filter(|(_, t)| *t != Ty::Unit).collect();
        if real.len() != n {
            return Err(internal(span, "a struct of C has other fields"));
        }
        Ok(real)
    }

    /// The value of the type `ty` from the next `numbers`.
    pub(crate) fn put_together(
        &mut self,
        cx: &mut Cx,
        t: &CType,
        ty: Ty,
        numbers: &mut impl Iterator<Item = Expr>,
        span: Span,
    ) -> LResult<Expr> {
        let CType::Struct(s) = t else {
            if let Some((tid, k, inside)) = self.with_condition(ty) {
                self.check_built(tid, 0, span)?;
                let mut args = vec![Expr::Unit; self.types[tid.0 as usize].ctors[0].fields.len()];
                args[k] = self.put_together(cx, t, inside, numbers, span)?;
                return Ok(Expr::Ctor { ty: tid, ctor: 0, args });
            }
            if ty != scalar(t) {
                return Err(internal(span, "a number of C has another representation"));
            }
            return numbers.next().ok_or_else(|| internal(span, "a number of C is missing"));
        };
        let fields = self.struct_fields(s.fields.len(), ty, span)?;
        let Ty::Data(tid) = ty else { return Err(internal(span, "a struct of C is no data type")) };
        self.check_built(tid, 0, span)?;
        // The proof that the numbers fit has no value.
        let mut args = vec![Expr::Unit; self.types[tid.0 as usize].ctors[0].fields.len()];
        for ((_, t), (k, ty)) in s.fields.iter().zip(fields) {
            let v = self.put_together(cx, t, ty, numbers, span)?;
            // The other numbers are extended from fewer bytes, so they fit.
            args[k] = if *t == CType::Size {
                let wrong = self.fns.c_failure("C gave a struct with a size of 2^63 or more\n", Ty::I64);
                cx.bind(v, |_, n| if_(lt(n.clone(), int(0)), call(wrong, Vec::new()), n, Ty::I64))
            } else {
                v
            };
        }
        Ok(Expr::Ctor { ty: tid, ctor: 0, args })
    }

    /// The value of the type `ty` of the program that C gives as `t`.
    fn receive(&mut self, cx: &mut Cx, t: &CType, ty: Rt, numbers: &mut impl Iterator<Item = Expr>, span: Span) -> LResult<Expr> {
        let ty = ir(ty);
        let (maybe, text) = match t {
            CType::Handle { maybe, .. } => (*maybe, false),
            CType::Text { maybe } => (*maybe, true),
            _ => return self.put_together(cx, t, ty, numbers, span),
        };
        let p = numbers.next().ok_or_else(|| internal(span, "a pointer of C is missing"))?;
        let copy = if text { Some(self.c_copy()) } else { None };
        let there = |p: Expr| copy.map_or(p.clone(), |f| call(f, vec![p]));
        if !maybe {
            if ty != Ty::I64 {
                return Err(internal(span, "a pointer of C has another representation"));
            }
            let null = self.fns.c_failure("C gave a null pointer where the declaration says that there is a value\n", Ty::I64);
            return Ok(cx.bind(p, |_, p| if_(eq(p.clone(), int(0)), call(null, Vec::new()), there(p), Ty::I64)));
        }
        let Ty::Data(tid) = ty else { return Err(internal(span, "an `option.Owned` is no data type")) };
        let names: Vec<String> = self.insts[tid.0 as usize].ctor_names.iter().map(|n| n.to_string()).collect();
        if names != ["none", "some"] || self.types[tid.0 as usize].ctors[1].fields != [Ty::I64] {
            return Err(internal(span, "an `option.Owned` has other constructors"));
        }
        self.check_built(tid, 0, span)?;
        self.check_built(tid, 1, span)?;
        let made = |ctor, args| Expr::Ctor { ty: tid, ctor, args };
        Ok(cx.bind(p, |_, p| if_(eq(p.clone(), int(0)), made(0, Vec::new()), made(1, vec![there(p)]), ty)))
    }

    /// The pointer that C gets for `v`, whose type is `ty`.
    fn pointer(&mut self, cx: &mut Cx, maybe: bool, ty: Ty, v: Expr, span: Span) -> LResult<Expr> {
        match ty {
            Ty::I64 if !maybe => Ok(v),
            Ty::Data(tid) if maybe && self.types[tid.0 as usize].ctors.len() == 2 => {
                let p = cx.fresh(Ty::I64);
                let arms = vec![MatchArm { binders: vec![], body: int(0) }, MatchArm { binders: vec![p], body: Expr::Local(p) }];
                Ok(Expr::Match { scrut: Box::new(v), ty: tid, arms, result: Ty::I64 })
            }
            _ => Err(internal(span, "a pointer of C has another representation")),
        }
    }

    /// A call of an `extern "C" proc`.
    pub(crate) fn lower_foreign(
        &mut self,
        cx: &mut Cx,
        e: &ExternDecl,
        f: &Foreign,
        args: &[&TermRef],
        want: Rt,
        span: Span,
    ) -> LResult<Expr> {
        let f = &f.with_long(self.c_long);
        let mut open = Vec::new();
        // The parameters, as for a function of the program that has them: this knows their types.
        let like = FnDecl {
            assumes: Vec::new(),
            limits: Vec::new(),
            kind: FnKind::Proc,
            name: e.name.clone(),
            params: e.params.clone(),
            ret: e.ret.clone(),
            lends: None,
            body: e.ret.clone(),
            export: false,
            compile: false,
            decreases: None,
            ends: vow_core::Ends::Unsaid,
            constant: false,
            member: None,
            span: e.span,
        };
        let params = loop {
            if let Some(p) = self.func_params(&like, cx, args, &mut open, span)? {
                break p;
            }
        };
        let mut positions = Vec::new();
        // The representation of each argument, and where the contents start if it is a buffer.
        let mut types: Vec<(Ty, i64)> = Vec::new();
        let mut functions = Vec::new();
        for (i, p) in e.params.iter().enumerate() {
            if p.mult == Mult::Ghost {
                positions.push(ArgPos::Ghost);
            } else if let Some(v) = &params.funcs[i] {
                functions.push(v.clone());
                positions.push(ArgPos::Func(v.clone()));
            } else {
                let what = format!("parameter `{}` of `{}`", p.name, e.name);
                let entries = &params.entries[..params.before + i];
                let rt = self.rt_of(entries, &p.ty, span, &what)?;
                types.push((ir(rt), self.contents_at(entries, &p.ty, span)?));
                // A value of an erased type is passed on, too: C gets a word for it.
                positions.push(if p.mult == Mult::Ref { ArgPos::Borrowed(rt) } else { ArgPos::Passed(rt) });
            }
        }
        // The functions that C gets, with the numbers it gives them.
        let mut entries = Vec::new();
        let called = f.args.iter().filter_map(|a| if let CArg::Function(c) = a { Some(c) } else { None });
        for (c, v) in called.zip(&functions) {
            if !v.captured.is_empty() {
                let d = err(E_FOREIGN_FUNCTION, span, format!("the proc that `{}` gives to C uses a variable from outside", e.name));
                return Err(d
                    .note("C calls it by its address alone; pass what it needs as a `c.data(T)`, which C gives back to it")
                    .note("a constant can stand in the proc itself"));
            }
            entries.push(self.entry(c, v, span)?);
        }
        let c = abi::Foreign {
            args: {
                let mut entries = entries.into_iter();
                let mut out = Vec::new();
                for a in &f.args {
                    out.push(match a {
                        CArg::Value(t) | CArg::Borrowed(t) => Pass::Value(value(t)),
                        CArg::Text | CArg::Lent | CArg::Buffer => Pass::Address,
                        CArg::In(t) => Pass::In(value(t)),
                        CArg::Out(t) => Pass::Out(value(t)),
                        CArg::InOut(t @ (CType::Handle { .. } | CType::Data)) => Pass::Value(value(t)),
                        CArg::InOut(t) => Pass::InOut(value(t)),
                        CArg::Is(n) => Pass::Is(*n),
                        CArg::Function(_) => {
                            Pass::Function(Box::new(entries.next().ok_or_else(|| internal(span, "a function for C is missing"))?))
                        }
                        CArg::Rest => Pass::Rest,
                    });
                }
                out
            },
            ret: f.ret.as_ref().map(value),
        };
        let result = ir(want);
        let list: Vec<(&TermRef, ArgPos)> = args.iter().copied().zip(positions).collect();
        self.with_args(cx, &list, true, |l, cx, vals| l.foreign_call(cx, f, c, vals, &types, result, span))
    }

    #[allow(clippy::too_many_arguments)]
    fn foreign_call(
        &mut self,
        cx: &mut Cx,
        f: &Foreign,
        c: abi::Foreign,
        vals: Vec<Expr>,
        types: &[(Ty, i64)],
        want: Ty,
        span: Span,
    ) -> LResult<Expr> {
        let mut vals = vals.into_iter().zip(types);
        let mut next = || vals.next().map(|(v, (t, at))| (v, *t, *at)).ok_or_else(|| internal(span, "an argument for C is missing"));
        let mut opened: Opened = Vec::new();
        let mut given: Vec<Expr> = Vec::new();
        // Each text with its copy, which is freed when C is done with it.
        let mut after: Vec<(Expr, Expr)> = Vec::new();
        // The texts, which are made ready first: each with the variable for its copy.
        let mut texts: Vec<(LocalId, Expr)> = Vec::new();
        // The buffers and pointers that come back as they are.
        let mut kept: Vec<Expr> = Vec::new();
        for a in &f.args {
            match a {
                CArg::Value(CType::Handle { maybe, .. }) | CArg::Borrowed(CType::Handle { maybe, .. }) => {
                    let (v, ty, _) = next()?;
                    let p = self.pointer(cx, *maybe, ty, v, span)?;
                    given.push(p);
                }
                CArg::Value(CType::Data) | CArg::Borrowed(CType::Data) => {
                    let (v, ty, _) = next()?;
                    given.push(self.word(ty, v, span)?);
                }
                CArg::Value(t) | CArg::Borrowed(t) | CArg::In(t) => {
                    let (v, ty, _) = next()?;
                    self.take_apart(cx, t, ty, v, &mut opened, &mut given, span)?;
                }
                CArg::InOut(CType::Handle { .. } | CType::Data) => {
                    let (v, ..) = next()?;
                    kept.push(v.clone());
                    given.push(v);
                }
                CArg::InOut(t) => {
                    let (v, ty, _) = next()?;
                    self.take_apart(cx, t, ty, v, &mut opened, &mut given, span)?;
                }
                CArg::Text => {
                    let (v, ..) = next()?;
                    let copy = cx.fresh(Ty::I64);
                    texts.push((copy, v.clone()));
                    given.push(add(Expr::Local(copy), int(STR_BYTES)));
                    after.push((v, Expr::Local(copy)));
                }
                CArg::Lent | CArg::Buffer => {
                    let (v, ty, at) = next()?;
                    if ty != Ty::I64 || at == 0 {
                        return Err(internal(span, "a buffer for C has another representation"));
                    }
                    given.push(add(v.clone(), int(at)));
                    if *a == CArg::Buffer {
                        kept.push(v);
                    }
                }
                CArg::Out(_) | CArg::Is(_) | CArg::Function(_) | CArg::Rest => {}
            }
        }
        // What the import gives.
        let mut gives: Vec<Ty> = f.ret.iter().flat_map(numbers).collect();
        for a in &f.args {
            if let CArg::Out(t) | CArg::InOut(t) = a {
                if !matches!((a, t), (CArg::InOut(_), CType::Handle { .. } | CType::Data)) {
                    gives.extend(numbers(t));
                }
            }
        }
        let takes: Vec<Ty> = c.takes().zip(&given).map(|(n, _)| if n.float { Ty::F64 } else { Ty::I64 }).collect();
        if takes.len() != given.len() || c.gives().count() != gives.len() {
            return Err(internal(span, "a call of C with another number of arguments"));
        }
        let record = match gives.len() {
            0 => Ty::Unit,
            1 => gives[0],
            _ => Ty::Data(self.numbers_type(&gives, span)?),
        };
        // A truth value is a number for the import, like the others.
        let mut params = Vec::new();
        let mut args = Vec::new();
        for (v, ty) in given.into_iter().zip(takes) {
            args.push(v);
            params.push(ty);
        }
        let bools = self.bool_params(f);
        for (p, b) in params.iter_mut().zip(bools) {
            if b {
                *p = Ty::Bool;
            }
        }
        let import = self.c_import(&f.library, &f.symbol, c, params, record);
        let made = Expr::CallImport { import, args };
        // The results, by name.
        let locals: Vec<LocalId> = gives.iter().map(|t| cx.fresh(*t)).collect();
        let mut got = locals.iter().map(|l| Expr::Local(*l));
        let mut kept = kept.into_iter();
        let mut types_of = self.result_types(f, want, span)?.into_iter();
        let mut fields = Vec::new();
        if let Some(t) = &f.ret {
            let ty = types_of.next().ok_or_else(|| internal(span, "a result of C is missing"))?;
            fields.push(match t {
                CType::Data => {
                    let v = got.next().ok_or_else(|| internal(span, "a result of C is missing"))?;
                    self.word(ir(ty), v, span)?
                }
                t => self.receive(cx, t, ty, &mut got, span)?,
            });
        }
        for a in &f.args {
            match a {
                CArg::InOut(CType::Handle { .. } | CType::Data) | CArg::Buffer => {
                    types_of.next();
                    fields.push(kept.next().ok_or_else(|| internal(span, "a buffer is missing"))?);
                }
                CArg::Out(t) | CArg::InOut(t) => {
                    let ty = types_of.next().ok_or_else(|| internal(span, "a result of C is missing"))?;
                    fields.push(self.receive(cx, t, ty, &mut got, span)?);
                }
                _ => {}
            }
        }
        let last = match (fields.len(), want) {
            (0, Ty::Unit) => Expr::Unit,
            (1, _) => fields.remove(0),
            (_, Ty::Data(ty)) => {
                self.check_built(ty, 0, span)?;
                // The fields may ask for memory: one after the other.
                let bound: Vec<(LocalId, Expr)> =
                    fields.into_iter().zip(self.types[ty.0 as usize].ctors[0].fields.clone()).map(|(v, t)| (cx.fresh(t), v)).collect();
                let args = bound.iter().map(|(l, _)| Expr::Local(*l)).collect();
                bound.into_iter().rev().fold(Expr::Ctor { ty, ctor: 0, args }, |body, (local, v)| Expr::Let {
                    local,
                    val: Box::new(v),
                    body: Box::new(body),
                })
            }
            _ => return Err(internal(span, "the results of C have another representation")),
        };
        // A result may be a part of a text that was given, so the copies are freed last.
        let last = if after.is_empty() {
            last
        } else {
            let done = self.fns.c_text_done();
            let all = cx.fresh(want);
            let body = after.into_iter().rev().fold(Expr::Local(all), |then, (text, copy)| {
                let freed = call(done, vec![text, copy]);
                cx.seq(freed, then)
            });
            Expr::Let { local: all, val: Box::new(last), body: Box::new(body) }
        };
        let whole = match (record, &locals[..]) {
            (Ty::Unit, _) => cx.seq(made, last),
            (Ty::Data(ty), _) => {
                Expr::Match { scrut: Box::new(made), ty, arms: vec![MatchArm { binders: locals, body: last }], result: want }
            }
            (_, [l]) => Expr::Let { local: *l, val: Box::new(made), body: Box::new(last) },
            _ => return Err(internal(span, "the results of C have another representation")),
        };
        let whole = inside(opened, whole, want);
        if texts.is_empty() {
            return Ok(whole);
        }
        let ready = self.c_text();
        Ok(texts.into_iter().rev().fold(whole, |body, (copy, v)| Expr::Let {
            local: copy,
            val: Box::new(call(ready, vec![v])),
            body: Box::new(body),
        }))
    }

    /// Which of the numbers that a call takes are truth values.
    fn bool_params(&self, f: &Foreign) -> Vec<bool> {
        let mut out = Vec::new();
        for a in &f.args {
            match a {
                CArg::Value(t) | CArg::Borrowed(t) | CArg::In(t) | CArg::InOut(t) => {
                    out.extend(numbers(t).into_iter().map(|t| t == Ty::Bool))
                }
                CArg::Text | CArg::Lent | CArg::Buffer => out.push(false),
                CArg::Out(_) | CArg::Is(_) | CArg::Function(_) | CArg::Rest => {}
            }
        }
        out
    }

    /// The types of the results: that of the call when there is one, and otherwise the fields of the
    /// record.
    fn result_types(&self, f: &Foreign, want: Ty, span: Span) -> LResult<Vec<Rt>> {
        let back = f.args.iter().filter(|a| matches!(a, CArg::Out(_) | CArg::InOut(_) | CArg::Buffer)).count();
        match (back + usize::from(f.ret.is_some()), want) {
            (0, Ty::Unit) => Ok(Vec::new()),
            (1, _) => Ok(vec![Some(want)]),
            (n, Ty::Data(t)) => {
                let types = &self.types[t.0 as usize].ctors[0].fields;
                if types.len() != n {
                    return Err(internal(span, "the results of C have other types"));
                }
                Ok(types.iter().map(|t| Some(*t)).collect())
            }
            _ => Err(internal(span, "the results of C have another representation")),
        }
    }

    /// Where in the block of a buffer of the type `ty` its contents start; 0: it is none that C can
    /// read.
    fn contents_at(&mut self, entries: &[crate::Entry], ty: &TermRef, span: Span) -> LResult<i64> {
        let nf = self.normalize_in(entries, ty, span)?;
        let (head, args) = crate::term::spine(&nf.term);
        let name = |t: &TermRef| if let Term::Global { name, .. } = &**t { name.to_string() } else { String::new() };
        Ok(match (name(head).as_str(), &args[..]) {
            (STR, []) | (BYTES, [_]) => STR_BYTES,
            (I32S | I16S | F32S, [_]) => 8,
            (ARRAY, [t, _]) if [I64, F64, BOOL].contains(&name(t).as_str()) => 8,
            _ => 0,
        })
    }

    /// `v`, of the type `ty`, in one word for C to keep.
    fn word(&self, ty: Ty, v: Expr, span: Span) -> LResult<Expr> {
        match ty {
            Ty::I64 => Ok(v),
            _ => Err(err(E_FOREIGN_FUNCTION, span, "a value that C keeps has to be one word").note(
                "a number, a string, an array, a vector or a type of an `extern \"C\" type` is one; put anything else into a vector",
            )),
        }
    }

    /// A type for `tys`: what an import gives.
    pub(crate) fn numbers_type(&mut self, tys: &[Ty], span: Span) -> LResult<TypeId> {
        let key = ("<results of C>".to_string(), vec![tys.iter().map(|t| Some(*t)).collect::<Vec<Rt>>()]);
        if let Some(t) = self.type_by_layout.get(&key) {
            return Ok(*t);
        }
        let def = TypeDef { name: key.0.clone(), ctors: vec![CtorDef { name: "got".into(), fields: tys.to_vec() }] };
        let Some(id) = self.types.add(def, &Declared::default()) else {
            let most = vow_backend::limits::MAX_VALUE_SLOTS;
            return Err(err(E_LIMIT, span, format!("the results of this function of C take more than {most} numbers")));
        };
        self.insts.push(std::rc::Rc::new(crate::DataInst {
            fields: key.1.clone(),
            boxed: vec![vec![false; tys.len()]],
            ctor_names: vec!["got".into()],
            data: key.0.as_str().into(),
        }));
        self.type_by_layout.insert(key, id);
        Ok(id)
    }

    /// The function that C calls for `v`: one that has numbers for parameters.
    fn entry(&mut self, c: &CFunction, v: &crate::FuncVal, span: Span) -> LResult<abi::Entry> {
        let (func, ret) = self.template_instance(v, &[])?;
        let mut types = v.ty.params.iter().map(|(_, rep)| match rep {
            crate::funcs::ParamRep::Value(t) => Ok(*t),
            _ => Err(internal(span, "a parameter that C cannot give")),
        });
        let mut takes = Vec::new();
        for a in &c.args {
            match a {
                CArg::Value(t) | CArg::Borrowed(t) | CArg::In(t) => takes.extend(numbers(t)),
                _ => takes.push(Ty::I64),
            }
        }
        let mut cx = Cx::new(Vec::new(), takes.clone(), span, String::new());
        let mut given = (0..takes.len()).map(|i| Expr::Local(LocalId(i as u32)));
        let mut args = Vec::new();
        let mut texts = Vec::new();
        for a in &c.args {
            let ty = types.next().ok_or_else(|| internal(span, "a proc for C has fewer parameters"))??;
            args.push(match a {
                CArg::Value(CType::Data) | CArg::Borrowed(CType::Data) => {
                    let v = given.next().ok_or_else(|| internal(span, "a number of C is missing"))?;
                    self.word(ty, v, span)?
                }
                CArg::Value(t) | CArg::Borrowed(t) | CArg::In(t) => self.receive(&mut cx, t, Some(ty), &mut given, span)?,
                // The proc borrows it.
                _ => {
                    let v = self.receive(&mut cx, &CType::Text { maybe: false }, Some(ty), &mut given, span)?;
                    let l = cx.fresh(Ty::I64);
                    texts.push((l, v));
                    Expr::Local(l)
                }
            });
        }
        let ty = ir(ret);
        let made = call(func, args);
        let result = match &c.ret {
            None if ty == Ty::Unit => made,
            Some(CType::Data) if ty == Ty::I64 => made,
            // What does not fit would be another number for C.
            Some(t) if ty == scalar(t) => {
                self.fits(&mut cx, t, made, "a proc that C called gave a number that does not fit the type in C\n")
            }
            _ => return Err(internal(span, "the result of a proc for C has another representation")),
        };
        let drop = self.fns.str_drop();
        let result = if texts.is_empty() {
            result
        } else {
            let freed: Vec<Expr> = texts.iter().map(|(l, _)| call(drop, vec![Expr::Local(*l)])).collect();
            let kept = cx.fresh(ty);
            let after = freed.into_iter().rev().fold(Expr::Local(kept), |then, f| cx.seq(f, then));
            let body = Expr::Let { local: kept, val: Box::new(result), body: Box::new(after) };
            texts.into_iter().rev().fold(body, |body, (local, v)| Expr::Let { local, val: Box::new(v), body: Box::new(body) })
        };
        let id = self.fns.reserve();
        let name = format!("C calls {}", self.template_name(v));
        let params = u32::try_from(takes.len()).unwrap_or(u32::MAX);
        self.fns.define(id, vow_ir::Func { name, params, locals: cx.locals, ret: ty, body: result });
        let args = c.args.iter().map(|a| match a {
            CArg::Value(t) | CArg::Borrowed(t) => Pass::Value(value(t)),
            CArg::In(t) => Pass::In(value(t)),
            _ => Pass::Address,
        });
        Ok(abi::Entry { func: id, args: args.collect(), ret: c.ret.as_ref().map(value) })
    }

    /// `rt.c_text(s) -> Str`: `s`, or a copy of it when its block has no room, with a zero after the last byte. The program
    /// ends if there is one before.
    fn c_text(&mut self) -> FuncId {
        let strlen = self.strlen(true);
        self.fns.c_text(strlen)
    }

    /// `rt.c_copy(p) -> Str`: a copy of the text that the pointer `p` of C leads to.
    fn c_copy(&mut self) -> FuncId {
        let (strlen, memcpy) = (self.strlen(false), self.memcpy());
        self.fns.c_copy(strlen, memcpy)
    }
}

impl FnTable {
    /// A function that writes `message` to standard error, if there is one, and ends the program with [`MISUSE_STATUS`].
    pub(crate) fn c_failure(&mut self, message: &str, ty: Ty) -> FuncId {
        let key = format!("rt.c_failure.{ty:?}.{message}");
        self.memo(&key, |t, own| {
            if t.silent {
                let mut fb = Fb::new(&[]);
                let end = fb.seq(prim(PrimOp::Abort, vec![int(MISUSE_STATUS)]), call(own, Vec::new()));
                return fb.finish("rt.c_failure", ty, end);
            }
            let text = t.static_str(message.as_bytes());
            let mut fb = Fb::new(&[]);
            let write = prim(PrimOp::Sys(SysOp::Write), vec![int(2), add(text, int(STR_BYTES)), int(message.len() as i64)]);
            let end = fb.seq(prim(PrimOp::Abort, vec![int(MISUSE_STATUS)]), call(own, Vec::new()));
            let body = fb.let_(Ty::I64, write, |_, _| end);
            fb.finish("rt.c_failure", ty, body)
        })
    }

    fn c_text(&mut self, strlen: ImportId) -> FuncId {
        self.memo("rt.c_text", |t, _| {
            let (with_cap, copy) = (t.str_with_cap(), t.copy());
            let wrong = t.c_failure("a text for C has a zero byte inside, where C would take it to end\n", Ty::I64);
            let mut fb = Fb::new(&[Ty::I64]);
            let s = fb.p(0);
            let body = fb.let_(Ty::I64, load(s.clone()), |fb, len| {
                let data = |s: &Expr| add(s.clone(), int(STR_BYTES));
                let new = fb.let_(Ty::I64, call(with_cap, vec![add(len.clone(), int(1))]), |fb, new| {
                    let words = prim(PrimOp::And, vec![add(len.clone(), int(7)), int(-8)]);
                    let copied = call(copy, vec![data(&new), data(&s), add(data(&s), words)]);
                    fb.seq(copied, new)
                });
                let room = lt(len.clone(), load(add(s.clone(), int(8))));
                fb.let_(Ty::I64, if_(room, s.clone(), new, Ty::I64), |fb, ready| {
                    // Not where there is one: a text that the program was compiled with has one, and may lie in memory
                    // that nobody can write to.
                    let end = add(data(&ready), len.clone());
                    let zero = if_(eq(load8(end.clone()), int(0)), Expr::Unit, store8(end, int(0)), Ty::Unit);
                    let found = Expr::CallImport { import: strlen, args: vec![data(&ready)] };
                    let whole = if_(eq(found, len.clone()), ready, call(wrong, Vec::new()), Ty::I64);
                    fb.seq(zero, whole)
                })
            });
            fb.finish("rt.c_text", Ty::I64, body)
        })
    }

    /// `rt.c_text_done(s, ready)`: frees what `rt.c_text(s)` gave, if it is a copy.
    fn c_text_done(&mut self) -> FuncId {
        self.memo("rt.c_text_done", |t, _| {
            let drop = t.str_drop();
            let fb = Fb::new(&[Ty::I64, Ty::I64]);
            let (s, ready) = (fb.p(0), fb.p(1));
            let body = if_(eq(s, ready.clone()), Expr::Unit, call(drop, vec![ready]), Ty::Unit);
            fb.finish("rt.c_text_done", Ty::Unit, body)
        })
    }

    fn c_copy(&mut self, strlen: ImportId, memcpy: ImportId) -> FuncId {
        self.memo("rt.c_copy", |t, _| {
            let new = t.host_str_new();
            let mut fb = Fb::new(&[Ty::I64]);
            let p = fb.p(0);
            let body = fb.let_(Ty::I64, Expr::CallImport { import: strlen, args: vec![p.clone()] }, |fb, len| {
                fb.let_(Ty::I64, call(new, vec![len.clone()]), |fb, s| {
                    let copied = Expr::CallImport { import: memcpy, args: vec![add(s.clone(), int(STR_BYTES)), p, len] };
                    fb.seq(copied, s)
                })
            });
            fb.finish("rt.c_copy", Ty::I64, body)
        })
    }
}
