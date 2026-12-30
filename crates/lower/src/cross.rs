//! The code between C and the functions of a library whose signatures (`side.rs`) have more than numbers and texts.
//!
//! - **A struct** is its numbers, which are put together here. A value whose type has a condition is tested.
//! - **An array** stays where C has it. The address that the function works with is so far before the first element as in a
//!   block of the program, but nothing of C is there: [`FnTable::c_len`] finds the length in a list of the arrays that are lent at
//!   the moment, and no function frees such an array. If C gives a part of the memory of the library itself, the function gets a copy.
//! - **A value that C only holds** is in a block `[mark][lent][value]`. The mark is made of the address of the block and the type, and
//!   is 0 from the moment on that a function takes the value.
//! - **A function of C** is a [`Template`] with two captures, its pointer and the `void *`, and code that no lambda has.

use super::*;
use crate::foreign::{numbers, value, Opened, LIBC};
use crate::rt::{add, call, eq, if_, int, le, load, load8, lt, prim, store, store8, sub, Fb, EMPTY_STR, STR_BYTES};
use crate::side::{CInterface, CSig, CWhat, How};
use vow_core::foreign::CType;
use vow_ir::foreign::{self as abi, CNumber, CValue, Entry as CEntry, Pass, POINTER};

/// Where the value is in the block of a handle.
const VALUE: i64 = 16;
/// What the marks of handles are made of. No address and no length is as large.
const MARK: i64 = 0x005E_ED0F_C0DE_0000;

/// What C can ask of a value that is a row of numbers or structs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Part {
    /// The pointer to the first one.
    Data,
    /// How many there are.
    Size,
    /// Takes the value and frees it.
    Free,
}

impl Part {
    /// The end of the name that the function has in C.
    pub fn name(self) -> &'static str {
        match self {
            Part::Data => "data",
            Part::Size => "size",
            Part::Free => "free",
        }
    }
}

/// A function that is made step by step.
struct Steps {
    cx: Cx,
    done: Vec<Step>,
}

enum Step {
    Let(LocalId, Expr),
    /// A value of a type with one constructor is taken apart.
    Open(Expr, TypeId, Vec<LocalId>),
}

impl Steps {
    fn new(params: Vec<Ty>, span: Span) -> Steps {
        Steps { cx: Cx::new(Vec::new(), params, span, String::new()), done: Vec::new() }
    }

    fn bind(&mut self, ty: Ty, e: Expr) -> Expr {
        let l = self.cx.fresh(ty);
        self.done.push(Step::Let(l, e));
        Expr::Local(l)
    }

    fn run(&mut self, e: Expr) {
        self.bind(Ty::Unit, e);
    }

    /// Ends the program with `fail` unless `test` holds.
    fn need(&mut self, test: Expr, fail: FuncId) {
        self.run(if_(test, Expr::Unit, call(fail, Vec::new()), Ty::Unit));
    }

    fn open(&mut self, all: Opened) {
        self.done.extend(all.into_iter().map(|(v, ty, binders)| Step::Open(v, ty, binders)));
    }

    fn finish(self, name: String, params: usize, ret: Ty, last: Expr) -> Func {
        let body = self.done.into_iter().rev().fold(last, |body, step| match step {
            Step::Let(local, val) => Expr::Let { local, val: Box::new(val), body: Box::new(body) },
            Step::Open(scrut, ty, binders) => {
                Expr::Match { scrut: Box::new(scrut), ty, arms: vec![MatchArm { binders, body }], result: ret }
            }
        });
        Func { name, params: params as u32, locals: self.cx.locals, ret, body }
    }
}

fn word() -> Pass {
    Pass::Value(CValue::number(CNumber::WORD))
}

fn both(a: Expr, b: Expr) -> Expr {
    if_(a, b, Expr::Bool(false), Ty::Bool)
}

fn not_null(p: Expr) -> Expr {
    if_(eq(p, int(0)), Expr::Bool(false), Expr::Bool(true), Ty::Bool)
}

fn load_number(n: CNumber, at: Expr) -> Expr {
    let op = match (n.bytes, n.signed) {
        _ if n.truth => return if_(eq(load8(at), int(0)), Expr::Bool(false), Expr::Bool(true), Ty::Bool),
        (4, _) if n.float => PrimOp::FLoad32,
        _ if n.float => PrimOp::FLoad,
        (1, true) => PrimOp::Load8S,
        (1, false) => PrimOp::Load8,
        (2, true) => PrimOp::Load16,
        (2, false) => PrimOp::Load16U,
        (4, true) => PrimOp::Load32,
        (4, false) => PrimOp::Load32U,
        _ => PrimOp::Load64,
    };
    prim(op, vec![at])
}

fn store_number(n: CNumber, at: Expr, v: Expr) -> Expr {
    let op = match n.bytes {
        _ if n.truth => return store8(at, if_(v, int(1), int(0), Ty::I64)),
        4 if n.float => PrimOp::FStore32,
        _ if n.float => PrimOp::FStore,
        1 => PrimOp::Store8,
        2 => PrimOp::Store16,
        4 => PrimOp::Store32,
        _ => PrimOp::Store64,
    };
    prim(op, vec![at, v])
}

/// What becomes of a parameter after the call.
enum After {
    Text(Expr),
    Array(Expr),
    Lent(Expr),
}

impl Lowerer<'_> {
    /// Before anything is lowered: whether the memory of C can be where an array is.
    pub(crate) fn prepare_c(&mut self, interface: &CInterface) {
        let arrays = |s: &CSig| s.params.iter().any(|p| matches!(p.what, CWhat::Array { .. }));
        if interface.exports.iter().any(arrays) {
            self.fns.lent_by_c = Some(self.fns.static_block(&[0; 8]));
        }
    }

    /// The function of C for the export `decl`. `tests`: it tests the conditions and the types.
    pub(crate) fn cross_entry(&mut self, decl: &FnDecl, sig: &CSig, tests: bool) -> LResult<CEntry> {
        let span = decl.span;
        let fail = |l: &mut Self, what: String| l.fns.c_failure(&format!("{}: {what}\n", sig.name), Ty::Unit);
        let types = self.param_types(decl)?;
        let given: Vec<usize> = (0..decl.params.len()).filter(|i| decl.params[*i].mult != Mult::Ghost).collect();
        // The functions of C come first: the function is compiled for them.
        let mut caller = Cx::new(Vec::new(), Vec::new(), span, String::new());
        for (i, p) in given.iter().zip(&sig.params) {
            if let CWhat::Call { .. } = p.what {
                let v = self.callee(&types[*i], p, &sig.name, span)?;
                let name = &decl.params[*i].name;
                caller.entries.push(Entry::new(name, &types[*i].term, Def::Abstract, Slot::Func(v)));
            }
        }
        let mut next = caller.entries.len() as u32;
        let mut terms = vec![global(UNIT); decl.params.len()];
        for (i, _) in given.iter().zip(&sig.params).filter(|(_, p)| matches!(p.what, CWhat::Call { .. })) {
            next -= 1;
            terms[*i] = var(next);
        }
        let (target, _) = self.func_instance(decl, &caller, &terms.iter().collect::<Vec<_>>(), span)?;
        let inner = self.sigs.get(&target).cloned().ok_or_else(|| internal(span, "an export without a signature"))?;

        // The parameters in C, and the first number of each.
        let (mut passes, mut raw): (Vec<Pass>, Vec<Ty>) = (Vec::new(), Vec::new());
        let mut at = Vec::new();
        for p in &sig.params {
            at.push(raw.len() as u32);
            match &p.what {
                CWhat::Value(t) => {
                    passes.push(Pass::Value(value(t)));
                    raw.extend(numbers(t));
                }
                CWhat::Text => {
                    passes.extend([Pass::Address, word()]);
                    raw.extend([Ty::I64; 2]);
                }
                CWhat::Handle(_) => {
                    passes.push(word());
                    raw.push(Ty::I64);
                }
                CWhat::Pointer(_) | CWhat::Array { .. } => {
                    passes.push(Pass::Memory);
                    raw.push(Ty::I64);
                }
                CWhat::Call { .. } => {
                    passes.extend([word(), word()]);
                    raw.extend([Ty::I64; 2]);
                }
            }
        }
        let mut out = Vec::new();
        for part in &sig.result {
            out.push(raw.len() as u32);
            if part.how == How::Out {
                passes.push(Pass::Memory);
                raw.push(Ty::I64);
            }
            if part.what == CWhat::Text {
                passes.push(Pass::Address);
                raw.push(Ty::I64);
            }
        }
        let params = raw.len();
        let p = |k: u32| Expr::Local(LocalId(k));
        let mut s = Steps::new(raw, span);
        // What the function gets, and of it what a test may look at.
        let (mut args, mut known): (Vec<Expr>, Vec<Expr>) = (Vec::new(), Vec::new());
        // The value in C of each parameter, or where it is.
        let mut places = Vec::new();
        let mut after = Vec::new();
        let mut tested = sig.conditions.iter();
        let mut k = 0;
        for (i, param) in decl.params.iter().enumerate() {
            if param.mult == Mult::Ghost {
                let Some(c) = tested.next() else { return Err(internal(span, "a condition is missing")) };
                if let (true, true, Some(test)) = (tests, c.tested, self.condition(decl, i)) {
                    let test = self.condition_function(&test)?;
                    let wrong = fail(self, format!("the caller has to make sure of `{}`", c.text));
                    s.need(call(test, known.clone()), wrong);
                }
                continue;
            }
            let (c, first) = (&sig.params[k], at[k]);
            k += 1;
            let ty = ir(inner.params[i]);
            let wrong = |l: &mut Self| fail(l, format!("what C gave for `{}` is no `{}`", c.name, c.ty));
            let null = |l: &mut Self| fail(l, format!("C gave a null pointer for `{}`", c.name));
            match &c.what {
                CWhat::Value(t) => {
                    let mut given = (first..).map(p);
                    let v = self.put_together(&mut s.cx, t, ty, &mut given, span)?;
                    let v = s.bind(ty, v);
                    if let (true, Some(valid)) = (tests, self.valid(&types[i].term, true, span)?) {
                        let wrong = wrong(self);
                        s.need(call(valid, vec![v.clone()]), wrong);
                    }
                    places.push(v.clone());
                    args.push(v);
                }
                CWhat::Text => {
                    let v = s.bind(Ty::I64, call(self.c_bytes(), vec![p(first), p(first + 1)]));
                    if c.lent {
                        after.push(After::Text(v.clone()));
                    }
                    places.push(v.clone());
                    args.push(v);
                }
                CWhat::Handle(n) => {
                    let h = p(first);
                    let wrong = fail(self, format!("`{}` is no `{}`, or one that a function took or is working with", c.name, c.ty));
                    s.need(call(self.fns.c_is_handle(), vec![h.clone(), mark(*n)]), wrong);
                    let count = add(h.clone(), int(8));
                    if c.lent {
                        s.run(store(count.clone(), add(load(count), int(1))));
                        after.push(After::Lent(h.clone()));
                    } else {
                        let busy = fail(self, format!("`{}` is lent to a function that has not returned yet", c.name));
                        s.need(eq(load(count), int(0)), busy);
                        s.run(store(h.clone(), int(0)));
                    }
                    let v = self.fns.load_val(&self.types, ty, add(h.clone(), int(VALUE)));
                    let v = s.bind(ty, v);
                    if !c.lent && !c.back {
                        s.run(call(self.fns.free(), vec![h.clone()]));
                    }
                    places.push(h);
                    args.push(v);
                }
                CWhat::Pointer(t) => {
                    let null = null(self);
                    s.need(not_null(p(first)), null);
                    let (to, inside) = self.pointed(ty, span)?;
                    let mut given = value(t)
                        .numbers
                        .into_iter()
                        .map(|(at, n)| load_number(n, add(p(first), int(at.into()))))
                        .collect::<Vec<_>>()
                        .into_iter();
                    let v = self.put_together(&mut s.cx, t, inside, &mut given, span)?;
                    let v = s.bind(inside, v);
                    let of = spine(&types[i].term).1[0].clone();
                    if let (true, Some(valid)) = (tests, self.valid(&of, false, span)?) {
                        let wrong = wrong(self);
                        s.need(call(valid, vec![v.clone()]), wrong);
                    }
                    self.check_built(to, 0, span)?;
                    let v = s.bind(ty, Expr::Ctor { ty: to, ctor: 0, args: vec![v] });
                    places.push(p(first));
                    args.push(v);
                }
                CWhat::Array { ty: t, .. } => {
                    let e = self.c_elements(&types[i]).map_err(|why| internal(span, why))?;
                    let Some(length) = self.length(decl, i, &types[i], &e.len) else { return Err(internal(span, "a length without code")) };
                    let length = self.condition_function(&length)?;
                    let n = s.bind(Ty::I64, call(length, known.clone()));
                    let stride = i64::from(t.size_align().0);
                    let null = null(self);
                    s.need(if_(eq(n.clone(), int(0)), Expr::Bool(true), not_null(p(first)), Ty::Bool), null);
                    let long = fail(self, format!("no array has the length of `{}`", c.name));
                    s.need(both(le(int(0), n.clone()), le(n.clone(), int(rt::MAX_REQUEST / stride))), long);
                    let copy = self.c_to_c();
                    let block = call(self.fns.c_array(copy, e.at, stride, !c.lent), vec![p(first), n.clone()]);
                    let block = s.bind(Ty::I64, block);
                    let shared = fail(
                        self,
                        format!("`{}` shares memory with another array or with the library, and one of the two is changed", c.name),
                    );
                    s.need(not_null(block.clone()), shared);
                    if let (true, Some(elem)) = (tests, &e.elem) {
                        if let Some(valid) = self.valid(elem, false, span)? {
                            let ty = ir(self.elem_rt(&Nf { term: elem.clone(), scope: Vec::new() }, span)?);
                            let all = self.fns.c_each(&self.types, valid, ty);
                            let wrong = wrong(self);
                            s.need(call(all, vec![add(block.clone(), int(e.at)), n]), wrong);
                        }
                    }
                    after.push(After::Array(block.clone()));
                    places.push(block.clone());
                    args.push(block);
                }
                CWhat::Call { .. } => {
                    let null = null(self);
                    s.need(not_null(p(first)), null);
                    args.extend([p(first), p(first + 1)]);
                    places.push(p(first));
                    continue;
                }
            }
            known.extend(args.last().cloned());
        }
        for (part, at) in sig.result.iter().zip(&out).filter(|(part, _)| part.how == How::Out) {
            let null = fail(self, format!("C gave a null pointer for `{}`", part.name));
            s.need(not_null(p(*at)), null);
        }

        let ret = ir(inner.ret);
        let (mut made, mut ret) = (s.bind(ret, call(target, args)), ret);
        if sig.wrapped {
            let (parts, inside) = self.pointed(ret, span)?;
            let v = s.cx.fresh(inside);
            s.open(vec![(made, parts, vec![v])]);
            (made, ret) = (Expr::Local(v), inside);
        }
        let values: Vec<(Expr, Ty)> = if sig.record {
            let Ty::Data(tid) = ret else { return Err(internal(span, "a result in several parts has another representation")) };
            if self.insts[tid.0 as usize].boxed.iter().flatten().any(|b| *b) {
                return Err(internal(span, "a result in several parts is recursive"));
            }
            let fields = self.types[tid.0 as usize].ctors[0].fields.clone();
            let binders: Vec<LocalId> = fields.iter().map(|t| s.cx.fresh(*t)).collect();
            s.open(vec![(made, tid, binders.clone())]);
            binders.into_iter().map(Expr::Local).zip(fields).collect()
        } else {
            sig.result.iter().map(|_| (made.clone(), ret)).collect()
        };
        if values.len() != sig.result.len() {
            return Err(internal(span, "a result has other parts"));
        }
        // The numbers that C gets back.
        let (mut returned, mut gives) = (Vec::new(), None);
        for ((part, at), (v, ty)) in sig.result.iter().zip(&out).zip(values) {
            // Where the part goes, unless it is returned.
            let place = match part.how {
                How::Back(k) => places[k].clone(),
                How::Out | How::Returned => p(*at),
            };
            match &part.what {
                CWhat::Array { .. } => {
                    let other = fail(self, format!("the function gave another array back than the one that C lent for `{}`", part.name));
                    s.need(eq(v, place), other);
                }
                CWhat::Pointer(t) => {
                    let (to, inside) = self.pointed(ty, span)?;
                    let v2 = s.cx.fresh(inside);
                    s.open(vec![(v, to, vec![v2])]);
                    self.write(&mut s, t, inside, Expr::Local(v2), &place, span)?;
                }
                CWhat::Value(t) if part.how == How::Out => self.write(&mut s, t, ty, v, &place, span)?,
                CWhat::Value(t) => {
                    let mut opened = Opened::new();
                    self.take_apart(&mut s.cx, t, ty, v, &mut opened, &mut returned, span)?;
                    s.open(opened);
                    gives = Some((value(t), numbers(t)));
                }
                CWhat::Handle(n) => {
                    let block = match part.how {
                        How::Back(_) => place.clone(),
                        _ => {
                            let bytes = rt::block_of(VALUE + self.types.bytes(ty));
                            s.bind(Ty::I64, self.fns.alloc_known(bytes))
                        }
                    };
                    s.run(self.fns.store_val(&self.types, ty, add(block.clone(), int(VALUE)), v));
                    s.run(store(add(block.clone(), int(8)), int(0)));
                    s.run(store(block.clone(), prim(PrimOp::Xor, vec![block.clone(), mark(*n)])));
                    match part.how {
                        How::Back(_) => {}
                        How::Out => s.run(store(place, block)),
                        How::Returned => {
                            returned.push(block);
                            gives = Some((CValue::number(CNumber::WORD), vec![Ty::I64]));
                        }
                    }
                }
                CWhat::Text => {
                    let size = p(at + u32::from(part.how == How::Out));
                    let text = s.bind(Ty::I64, call(self.c_give(), vec![v, size]));
                    if part.how == How::Out {
                        s.run(store(place, text));
                    } else {
                        returned.push(text);
                        gives = Some((CValue::number(CNumber::WORD), vec![Ty::I64]));
                    }
                }
                CWhat::Call { .. } => return Err(internal(span, "a function as a result")),
            }
        }
        for a in after {
            let step = match a {
                After::Text(v) => call(self.fns.str_drop(), vec![v]),
                After::Array(v) => call(self.fns.c_array_done(), vec![v]),
                After::Lent(h) => {
                    let count = add(h, int(8));
                    store(count.clone(), sub(load(count), int(1)))
                }
            };
            s.run(step);
        }
        let (c, types) = gives.map_or((None, Vec::new()), |(c, t)| (Some(c), t));
        let (ret, last) = match (&types[..], returned.len()) {
            ([], 0) => (Ty::Unit, Expr::Unit),
            ([t], 1) => (*t, returned.remove(0)),
            (all, n) if all.len() == n => {
                let ty = self.numbers_type(all, span)?;
                (Ty::Data(ty), Expr::Ctor { ty, ctor: 0, args: returned })
            }
            _ => return Err(internal(span, "a struct of C has other numbers")),
        };
        let id = self.fns.reserve();
        self.fns.define(id, s.finish(format!("C calls {}", sig.name), params, ret, last));
        Ok(CEntry { func: id, args: passes, ret: c })
    }

    /// The normal form of the type of each parameter, in scope of those before it that it depends on.
    fn param_types(&mut self, decl: &FnDecl) -> LResult<Vec<Nf>> {
        let mut entries = Vec::new();
        let mut out = Vec::new();
        for p in &decl.params {
            out.push(self.normalize_in(&entries, &p.ty, decl.span)?);
            entries.push(Entry::new(&p.name, &p.ty, Def::Abstract, Slot::Erased).bound(p.mult));
        }
        Ok(out)
    }

    /// The instance of `ptr.To` or `ptr.Parts` that `ty` is, and the type of what is inside.
    fn pointed(&self, ty: Ty, span: Span) -> LResult<(TypeId, Ty)> {
        match ty {
            Ty::Data(t) if self.types[t.0 as usize].ctors.len() == 1 && self.types[t.0 as usize].ctors[0].fields.len() == 1 => {
                Ok((t, self.types[t.0 as usize].ctors[0].fields[0]))
            }
            _ => Err(internal(span, "a type of `std/ptr.vow` has another representation")),
        }
    }

    /// Writes the value `v` of the type `ty` to the place of C at `to`.
    fn write(&mut self, s: &mut Steps, t: &CType, ty: Ty, v: Expr, to: &Expr, span: Span) -> LResult<()> {
        let (mut opened, mut all) = (Opened::new(), Vec::new());
        self.take_apart(&mut s.cx, t, ty, v, &mut opened, &mut all, span)?;
        s.open(opened);
        for ((at, n), v) in value(t).numbers.into_iter().zip(all) {
            s.run(store_number(n, add(to.clone(), int(at.into())), v));
        }
        Ok(())
    }

    /// `memcpy` from one address of the program, or of C as the program sees it, to another; gives the pointer that C has for the first.
    fn c_to_c(&mut self) -> ImportId {
        let c = abi::Foreign { args: vec![Pass::Address, Pass::Address, word()], ret: Some(CValue::number(CNumber::WORD)) };
        self.c_import(LIBC, "memcpy", c, vec![Ty::I64; 3], Ty::I64)
    }

    /// A function that says whether what C gave as a value of the closed type `t` is one; `None`: every value is.
    fn valid(&mut self, t: &TermRef, whole: bool, span: Span) -> LResult<Option<FuncId>> {
        if self.takes_all(t, whole) {
            return Ok(None);
        }
        let name = format!("valid {}{}", key(t), if whole { "" } else { "." });
        if let Some(id) = self.func_by_key.get(&name) {
            return Ok(Some(*id));
        }
        let Some(side::Shape::Data(decl)) = self.shape(t) else { return Err(internal(span, "a type of C that is no type of Vow")) };
        let ty = ir(self.elem_rt(&Nf { term: t.clone(), scope: Vec::new() }, span)?);
        let Ty::Data(tid) = ty else { return Err(internal(span, "a type with a condition is no data type")) };
        let mut s = Steps::new(vec![ty], span);
        let fields = self.types[tid.0 as usize].ctors[0].fields.clone();
        let binders: Vec<LocalId> = fields.into_iter().map(|t| s.cx.fresh(t)).collect();
        // A proof is no field at run time.
        let mut values = binders.clone().into_iter().map(Expr::Local);
        let mut tests = Vec::new();
        let mut known = Vec::new();
        for (i, p) in decl.params.iter().enumerate() {
            if p.mult == Mult::Ghost {
                let test = self.condition(&decl, i).ok_or_else(|| internal(span, "a condition without a test"))?;
                tests.push(call(self.condition_function(&test)?, known.clone()));
                continue;
            }
            let v = values.next().ok_or_else(|| internal(span, "a type has other fields"))?;
            // What is in a number with a condition comes from the same number of C.
            let whole = whole && self.has_condition(t);
            let of = self.field_type(&decl, i).ok_or_else(|| internal(span, "a field depends on another one"))?;
            if let Some(f) = self.valid(&of, whole, span)? {
                tests.push(call(f, vec![v.clone()]));
            }
            known.push(v);
        }
        s.open(vec![(Expr::Local(LocalId(0)), tid, binders)]);
        let last = tests.into_iter().rev().fold(Expr::Bool(true), |rest, test| both(test, rest));
        let id = self.fns.reserve();
        self.fns.define(id, s.finish(format!("C gives {}", pretty(t, &[])), 1, Ty::Bool, last));
        self.func_by_key.insert(name, id);
        Ok(Some(id))
    }

    /// The value for a parameter that is a function of C.
    fn callee(&mut self, nf: &Nf, p: &side::CParam, export: &str, span: Span) -> LResult<Rc<FuncVal>> {
        let CWhat::Call { args, ret } = &p.what else { return Err(internal(span, "no function of C")) };
        let what = format!("parameter `{}` of `{export}`", p.name);
        let ty = self.func_ty(nf, span, &what)?.ok_or_else(|| internal(span, "a function of C is no function"))?;
        let captured = vec![Ty::I64; 2];
        let mut locals = captured.clone();
        for (_, rep) in &ty.params {
            let funcs::ParamRep::Value(t) = rep else { return Err(internal(span, "a function of C gets something else than a value")) };
            locals.push(*t);
        }
        let of_params = locals[2..].to_vec();
        let params = locals.len();
        let mut s = Steps::new(locals, span);
        let v = |i: usize| Expr::Local(LocalId(i as u32));
        let (mut passes, mut takes, mut given) = (vec![Pass::Target, word()], captured.clone(), vec![v(0), v(1)]);
        for (i, ((_, what), ty)) in args.iter().zip(of_params).enumerate() {
            let v = v(i + 2);
            match what {
                CWhat::Value(t) => {
                    passes.push(Pass::Value(value(t)));
                    takes.extend(numbers(t));
                    let mut opened = Opened::new();
                    self.take_apart(&mut s.cx, t, ty, v, &mut opened, &mut given, span)?;
                    s.open(opened);
                }
                _ => {
                    passes.extend([Pass::Address, word()]);
                    takes.extend([Ty::I64; 2]);
                    given.extend([add(v.clone(), int(STR_BYTES)), load(v)]);
                }
            }
        }
        let gives = ret.as_ref().map_or(Vec::new(), numbers);
        let record = match gives[..] {
            [] => Ty::Unit,
            [t] => t,
            _ => Ty::Data(self.numbers_type(&gives, span)?),
        };
        let import = self.c_import(LIBC, POINTER, abi::Foreign { args: passes, ret: ret.as_ref().map(value) }, takes, record);
        let got = s.bind(record, Expr::CallImport { import, args: given });
        let result = ty.result();
        let last = match (ret, result) {
            (None, _) if ir(result) == Ty::Unit => Expr::Unit,
            (Some(t), Some(result)) => {
                let parts = if let Ty::Data(tid) = record {
                    let binders: Vec<LocalId> = gives.iter().map(|t| s.cx.fresh(*t)).collect();
                    s.open(vec![(got, tid, binders.clone())]);
                    binders.into_iter().map(Expr::Local).collect()
                } else {
                    vec![got]
                };
                let v = self.put_together(&mut s.cx, t, result, &mut parts.into_iter(), span)?;
                let v = s.bind(result, v);
                let of = returned(&nf.term);
                if let Some(valid) = self.valid(&of, true, span)? {
                    let text = format!("{export}: what the function of C for `{}` gave is no `{}`\n", p.name, pretty(&of, &[]));
                    let wrong = self.fns.c_failure(&text, Ty::Unit);
                    s.need(call(valid, vec![v.clone()]), wrong);
                }
                v
            }
            _ => return Err(internal(span, "the result of a function of C has another representation")),
        };
        let id = self.fns.reserve();
        self.fns.define(id, s.finish(format!("{export} calls {}", p.name), params, ir(result), last));
        let template = self.templates.len();
        self.templates.push(Rc::new(Template {
            entries: Vec::new(),
            captured,
            params: Vec::new(),
            body: global(UNIT),
            ret: result,
            span,
            name: format!("{export}.{}", p.name),
            borrows: None,
        }));
        self.sources.written_in.push(Default::default());
        self.func_by_key.insert(format!("&{template}"), id);
        Ok(Rc::new(FuncVal { template, captured: vec![LocalId(0), LocalId(1)], ty }))
    }

    /// The function `part` for the values of the type with the number `n`.
    pub(crate) fn part_entry(&mut self, n: usize, part: Part, name: &str) -> LResult<CEntry> {
        let term = self.handle_terms[n].clone();
        let e = self.c_elements(&Nf { term, scope: Vec::new() }).map_err(|why| internal(Span::NONE, why))?;
        let h = Expr::Local(LocalId(0));
        let mut s = Steps::new(vec![Ty::I64], Span::NONE);
        let wrong = self.fns.c_failure(
            &format!("{name}: C gave no `{}`, or one that a function took or is working with\n", self.interface.types[n]),
            Ty::Unit,
        );
        s.need(call(self.fns.c_is_handle(), vec![h.clone(), mark(n)]), wrong);
        let v = load(add(h.clone(), int(VALUE)));
        let (ret, last) = match part {
            Part::Size => (Ty::I64, load(v)),
            Part::Data => {
                let first = s.bind(Ty::I64, add(v, int(e.at)));
                (Ty::I64, Expr::CallImport { import: self.c_to_c(), args: vec![first.clone(), first, int(0)] })
            }
            Part::Free => {
                let busy = self.fns.c_failure(&format!("{name}: a function has not returned yet to which the value is lent\n"), Ty::Unit);
                s.need(eq(load(add(h.clone(), int(8))), int(0)), busy);
                s.run(store(h.clone(), int(0)));
                let v = s.bind(Ty::I64, v);
                let drop = if e.at == STR_BYTES { self.fns.str_drop() } else { self.fns.free() };
                s.run(call(drop, vec![v]));
                s.run(call(self.fns.free(), vec![h]));
                (Ty::Unit, Expr::Unit)
            }
        };
        let id = self.fns.reserve();
        self.fns.define(id, s.finish(name.to_string(), 1, ret, last));
        Ok(CEntry { func: id, args: vec![word()], ret: (ret == Ty::I64).then(|| CValue::number(CNumber::WORD)) })
    }
}

/// The type of what a proc of the type `t` gives.
fn returned(t: &TermRef) -> TermRef {
    match &**t {
        Term::Pi { cod, .. } => returned(cod),
        Term::App { arg, .. } => arg.clone(),
        _ => t.clone(),
    }
}

/// What the mark of a value of the type with the number `n` is made of.
fn mark(n: usize) -> Expr {
    int(MARK + n as i64)
}

/// `a` is in the memory of the program.
fn inside(a: &Expr) -> Expr {
    both(lt(int(0), a.clone()), lt(a.clone(), prim(PrimOp::MemSize, Vec::new())))
}

/// The list of the arrays that C has lent: blocks `[next][block][length][start][end][whether it is changed]`.
const NODE: i64 = 48;

impl FnTable {
    /// `rt.c_is_handle(h, mark) -> Bool`: whether `h` is the block of a value that is there.
    fn c_is_handle(&mut self) -> FuncId {
        self.memo("rt.c_is_handle", |_, _| {
            let fb = Fb::new(&[Ty::I64, Ty::I64]);
            let (h, mark) = (fb.p(0), fb.p(1));
            let marked = eq(load(h.clone()), prim(PrimOp::Xor, vec![h.clone(), mark]));
            let whole = eq(rt::and(h.clone(), 7), int(0));
            let end = add(h.clone(), int(VALUE));
            let body = both(both(inside(&h), both(whole, inside(&end))), marked);
            fb.finish("rt.c_is_handle", Ty::Bool, body)
        })
    }

    /// `rt.c_array(p, n) -> I64`: the array of the `n` elements at `p` as the address of a block, whose first element is at `at`, or 0:
    /// it shares memory with another, and one of the two is changed. `n` is not negative, and `p` not null unless `n` is 0.
    fn c_array(&mut self, copy: ImportId, at: i64, stride: i64, changed: bool) -> FuncId {
        let name = format!("rt.c_array.{at}.{stride}.{changed}");
        let head = self.lent_by_c.unwrap_or(0);
        self.memo(&name.clone(), |t, _| {
            let (new, clash) = (t.host_str_new(), t.c_clash());
            let node = t.alloc_known(rt::block_of(NODE));
            let mut fb = Fb::new(&[Ty::I64, Ty::I64]);
            let (p, n) = (fb.p(0), fb.p(1));
            let body = fb.let_(Ty::I64, rt::mul(n.clone(), int(stride)), |fb, bytes| {
                fb.let_(Ty::I64, add(p.clone(), bytes.clone()), |fb, end| {
                    fb.let_(Ty::I64, sub(p.clone(), int(at)), |fb, block| {
                        let copied = if changed {
                            int(0)
                        } else {
                            fb.let_(Ty::I64, call(new, vec![bytes.clone()]), |fb, b| {
                                // In front of the elements of a `Bytes` there is a word with the room behind them, too.
                                let steps = vec![
                                    store(b.clone(), n.clone()),
                                    fb.let_(
                                        Ty::I64,
                                        Expr::CallImport { import: copy, args: vec![add(b.clone(), int(at)), p.clone(), bytes.clone()] },
                                        |_, _| Expr::Unit,
                                    ),
                                ];
                                fb.seqs(steps, b)
                            })
                        };
                        let listed = fb.let_(Ty::I64, node, |fb, node| {
                            let set = |k: i64, v: Expr| store(add(node.clone(), int(8 * k)), v);
                            let steps = vec![
                                set(0, load(int(head))),
                                set(1, block.clone()),
                                set(2, n.clone()),
                                set(3, p.clone()),
                                set(4, end.clone()),
                                set(5, int(changed.into())),
                                store(int(head), node.clone()),
                            ];
                            fb.seqs(steps, block.clone())
                        });
                        let ours = both(lt(p.clone(), prim(PrimOp::MemSize, Vec::new())), lt(int(0), end.clone()));
                        let clashes = call(clash, vec![load(int(head)), p.clone(), end, n.clone(), int(changed.into()), int(0)]);
                        let found = fb.let_(Ty::I64, if_(ours, int(2), clashes, Ty::I64), |_, k| {
                            let shared = if_(eq(k.clone(), int(1)), int(0), copied, Ty::I64);
                            if_(eq(k, int(0)), listed, shared, Ty::I64)
                        });
                        if_(eq(n, int(0)), int(EMPTY_STR), found, Ty::I64)
                    })
                })
            });
            fb.finish(&name, Ty::I64, body)
        })
    }

    /// `rt.c_clash(node, start, end, n, changed, 0) -> I64`: 1 if an array from `node` on shares memory with this one and one of the two
    /// is changed, otherwise 2 if one starts at the same place with another length, and otherwise 0. The addresses of the blocks say
    /// nothing: the elements of a `Bytes` are further behind that than others, so two arrays beside each other can have the same.
    fn c_clash(&mut self) -> FuncId {
        self.memo("rt.c_clash", |_, me| {
            let fb = Fb::new(&[Ty::I64; 6]);
            let [node, start, end, n, changed, so_far] = [0, 1, 2, 3, 4, 5].map(|i| fb.p(i));
            let of = |k: i64| load(add(node.clone(), int(8 * k)));
            let touches = both(lt(start.clone(), of(4)), lt(of(3), end.clone()));
            let written = lt(int(0), add(changed.clone(), of(5)));
            let longer = both(eq(of(3), start.clone()), if_(eq(of(2), n.clone()), Expr::Bool(false), Expr::Bool(true), Ty::Bool));
            // The call is the last thing that it does, so that the stack has a bound.
            let next = call(me, vec![of(0), start, end, n, changed, if_(longer, int(2), so_far.clone(), Ty::I64)]);
            let some = if_(both(touches, written), int(1), next, Ty::I64);
            let body = if_(eq(node.clone(), int(0)), so_far, some, Ty::I64);
            fb.finish("rt.c_clash", Ty::I64, body)
        })
    }

    /// `rt.c_array_done(block)`: the array is lent no longer.
    fn c_array_done(&mut self) -> FuncId {
        let head = self.lent_by_c.unwrap_or(0);
        self.memo("rt.c_array_done", |t, _| {
            let free = t.free();
            // `at`: the word that leads to the next one.
            let forget = t.memo("rt.c_forget", |_, me| {
                let mut fb = Fb::new(&[Ty::I64, Ty::I64]);
                let (at, block) = (fb.p(0), fb.p(1));
                let body = fb.let_(Ty::I64, load(at.clone()), |fb, node| {
                    let found = fb.seq(store(at, load(node.clone())), call(free, vec![node.clone()]));
                    let is_it = eq(load(add(node.clone(), int(8))), block.clone());
                    let some = if_(is_it, found, call(me, vec![node.clone(), block]), Ty::Unit);
                    if_(eq(node, int(0)), Expr::Unit, some, Ty::Unit)
                });
                fb.finish("rt.c_forget", Ty::Unit, body)
            });
            let fb = Fb::new(&[Ty::I64]);
            let block = fb.p(0);
            let ours = if_(inside(&block), call(free, vec![block.clone()]), call(forget, vec![int(head), block.clone()]), Ty::Unit);
            let body = if_(eq(block, int(EMPTY_STR)), Expr::Unit, ours, Ty::Unit);
            fb.finish("rt.c_array_done", Ty::Unit, body)
        })
    }

    /// `rt.c_each.T(at, n) -> Bool`: whether each of the `n` values of the type `ty` from `at` on is `valid`.
    fn c_each(&mut self, types: &Types, valid: FuncId, ty: Ty) -> FuncId {
        let name = format!("rt.c_each.{}", valid.0);
        self.memo(&name.clone(), |t, me| {
            let fb = Fb::new(&[Ty::I64, Ty::I64]);
            let (at, n) = (fb.p(0), fb.p(1));
            let here = call(valid, vec![t.load_val(types, ty, at.clone())]);
            let next = call(me, vec![add(at, int(types.bytes(ty))), sub(n.clone(), int(1))]);
            let body = if_(lt(int(0), n), both(here, next), Expr::Bool(true), Ty::Bool);
            fb.finish(&name, Ty::Bool, body)
        })
    }

    /// The length in front of the array `a`, which may be one of C. `at`: where its elements are in a block, by which the list knows it.
    pub(crate) fn c_len(&mut self, a: Expr, at: i64) -> Expr {
        let Some(head) = self.lent_by_c else { return prim(PrimOp::LoadLen, vec![a]) };
        let name = format!("rt.c_len.{at}");
        let f = self.memo(&name, |t, _| {
            let lost = t.never(Ty::I64);
            let find = t.memo("rt.c_find", |_, me| {
                let fb = Fb::new(&[Ty::I64, Ty::I64]);
                let (node, start) = (fb.p(0), fb.p(1));
                let found = eq(load(add(node.clone(), int(24))), start.clone());
                let some = if_(found, load(add(node.clone(), int(16))), call(me, vec![load(node.clone()), start]), Ty::I64);
                let body = if_(eq(node, int(0)), call(lost, Vec::new()), some, Ty::I64);
                fb.finish("rt.c_find", Ty::I64, body)
            });
            let fb = Fb::new(&[Ty::I64]);
            let a = fb.p(0);
            let body = if_(inside(&a), load(a.clone()), call(find, vec![load(int(head)), add(a, int(at))]), Ty::I64);
            fb.finish(&name, Ty::I64, body)
        });
        call(f, vec![a])
    }

    /// `a`, an array that is about to be freed or to be a text, unless it is one of C: then the program ends. `empty`: the block of
    /// one without elements may be the empty string.
    pub(crate) fn c_owned(&mut self, a: Expr, empty: bool) -> Expr {
        if self.lent_by_c.is_none() {
            return a;
        }
        let f = self.memo(&format!("rt.c_owned.{empty}"), |t, _| {
            let wrong = t.c_failure("an array that C lent cannot be freed, and a function has to give it back\n", Ty::I64);
            let fb = Fb::new(&[Ty::I64]);
            let a = fb.p(0);
            let real =
                if empty { Expr::Bool(true) } else { if_(eq(a.clone(), int(EMPTY_STR)), Expr::Bool(false), Expr::Bool(true), Ty::Bool) };
            let body = if_(both(inside(&a), real), a, call(wrong, Vec::new()), Ty::I64);
            fb.finish("rt.c_owned", Ty::I64, body)
        });
        call(f, vec![a])
    }
}
