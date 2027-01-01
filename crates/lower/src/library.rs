//! A program as a library for C (docs/FFI.md): each `export` becomes a function of C.
//!
//! What the functions take and give is in `side.rs`. Where that is no more than the numbers and texts of `host.rs`, the entry
//! functions of that are used here, too, and `cross.rs` has the others. Around each is one more function, with the numbers and pointers of C:
//!
//! - **`Str`**: a pointer and a number of bytes, which are copied to a new string.
//! - **A result `Str`**: a copy with a zero behind it, in memory of `malloc`, so that C frees it like any other. One more
//!   parameter at the end is a pointer to the place for the number of bytes, or null.
//!
//! The program has a `main` that only names these functions, for `vow_backend::Library`.

use super::*;
use crate::rt::{add, call, eq, if_, int, load, prim, Fb, OOM_STATUS, STR_BYTES};
use crate::side::{CInterface, CSig, CWhat};
use vow_ir::foreign::{self as abi, CNumber, CValue, Entry as CEntry, Pass, LIBRARY};

/// The library of `malloc` and the functions that copy.
const LIBC: &str = "c";

/// A function of the library.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LibraryFunction {
    /// An export, and whether it tests what C has to make sure of.
    Export { sig: Box<CSig>, tests: bool },
    /// What there is for the values of a type that C can look into: the number of the type in [`CInterface::types`].
    Part { ty: usize, part: Part },
}

/// The functions that [`lower_library`] makes of these exports, in the same order: each one, behind them those
/// that leave out the tests, and then those of the types.
pub fn library_functions(interface: &CInterface) -> Vec<LibraryFunction> {
    let all = |tests: bool| move |s: &CSig| LibraryFunction::Export { sig: Box::new(s.clone()), tests };
    let tested = |s: &&CSig| s.conditions.iter().any(|c| c.tested) || s.params.iter().any(|p| p.tested);
    let without = interface.exports.iter().filter(tested).map(all(false));
    // Only what C gets from a function: what it never has it need not free.
    let given = |n: usize| interface.exports.iter().flat_map(|s| &s.result).any(|p| p.what == CWhat::Handle(n));
    let seen = (0..interface.types.len()).filter(|n| interface.types[*n].1.is_some() && given(*n));
    let parts = seen.flat_map(|ty| [Part::Data, Part::Size, Part::Free].map(|part| LibraryFunction::Part { ty, part }));
    interface.exports.iter().map(all(true)).chain(without).chain(parts).collect()
}

fn number(n: CNumber) -> Pass {
    Pass::Value(CValue::number(n))
}

/// `e`, if `t` says that `e` is `true`: what `where e` is.
pub(crate) fn truth_of(t: &TermRef) -> Option<&TermRef> {
    match &**t {
        Term::Eq { lhs, rhs, .. } if matches!(&**rhs, Term::Global { name, .. } if **name == *BOOL_TRUE) => Some(lhs),
        _ => None,
    }
}

impl Lowerer<'_> {
    /// The `main` of a library.
    pub(crate) fn library_main(&mut self) -> LResult<FuncId> {
        let interface = self.c_interface();
        self.prepare_c(&interface);
        let mut functions = Vec::new();
        for f in library_functions(&interface) {
            let entry = match &f {
                LibraryFunction::Part { ty, part } => {
                    self.part_entry(*ty, *part, &format!("{} of {}", part.name(), interface.types[*ty].0))?
                }
                LibraryFunction::Export { sig, tests } => {
                    let export = self.env.decl(&sig.name);
                    let Some(Decl::Fn(decl)) = export else { return Err(internal(Span::NONE, "an export that is no function")) };
                    let decl = decl.clone();
                    match &sig.plain {
                        Some(plain) => self.library_entry(&decl, plain, *tests)?,
                        None => self.cross_entry(&decl, sig, *tests)?,
                    }
                }
            };
            functions.push(Pass::Function(Box::new(entry)));
        }
        let c = abi::Foreign { args: functions, ret: None };
        let import = ImportId(u32::try_from(self.imports.len()).unwrap_or(u32::MAX));
        self.imports.push(Import { module: LIBC.into(), name: LIBRARY.into(), params: vec![], ret: Ty::Unit, c: Some(Box::new(c)) });
        let mut fb = Fb::new(&[]);
        let body = fb.seq(Expr::CallImport { import, args: vec![] }, int(0));
        let id = self.fns.reserve();
        self.fns.define(id, fb.finish("main", Ty::I64, body));
        Ok(id)
    }

    fn library_entry(&mut self, decl: &FnDecl, sig: &ExportSig, tests: bool) -> LResult<CEntry> {
        let target = self.export_entry(decl, sig, tests)?;
        let (mut args, mut types) = (Vec::new(), Vec::new());
        for (ty, _) in &sig.params {
            let (pass, ty) = match ty {
                HostType::F64 => (number(CNumber::DOUBLE), Ty::F64),
                HostType::Bool => (number(CNumber::TRUTH), Ty::Bool),
                HostType::Str => {
                    args.push(Pass::Address);
                    types.push(Ty::I64);
                    (number(CNumber::WORD), Ty::I64)
                }
                _ => (number(CNumber::WORD), Ty::I64),
            };
            args.push(pass);
            types.push(ty);
        }
        let (ret, given) = match sig.ret {
            HostType::Unit => (Ty::Unit, None),
            HostType::F64 => (Ty::F64, Some(CNumber::DOUBLE)),
            HostType::Bool => (Ty::Bool, Some(CNumber::TRUTH)),
            _ => (Ty::I64, Some(CNumber::WORD)),
        };
        if sig.ret == HostType::Str {
            args.push(Pass::Address);
            types.push(Ty::I64);
        }
        let mut fb = Fb::new(&types);
        let mut next = 0;
        let mut param = || {
            next += 1;
            fb.p(next - 1)
        };
        // What the function takes; a text and a handle need a step before.
        let mut before: Vec<Expr> = Vec::new();
        for (ty, _) in &sig.params {
            let p = param();
            before.push(match ty {
                HostType::Str => {
                    let n = param();
                    call(self.c_bytes(), vec![p, n])
                }
                _ => p,
            });
        }
        let last = (sig.ret == HostType::Str).then(&mut param);
        let locals: Vec<(LocalId, Expr)> = before.into_iter().zip(self.export_types(sig)).map(|(v, t)| (fb.fresh(t), v)).collect();
        let made = call(target, locals.iter().map(|(l, _)| Expr::Local(*l)).collect());
        let made = match last {
            Some(size) => call(self.c_give(), vec![made, size]),
            None => made,
        };
        let body = locals.into_iter().rev().fold(made, |body, (local, v)| Expr::Let { local, val: Box::new(v), body: Box::new(body) });
        let id = self.fns.reserve();
        self.fns.define(id, fb.finish(&format!("C calls {}", sig.name), ret, body));
        Ok(CEntry { func: id, args, ret: given.map(CValue::number) })
    }

    /// The types of the numbers that an entry function of `host.rs` takes.
    fn export_types(&self, sig: &ExportSig) -> Vec<Ty> {
        let one = |t: &HostType| match t {
            HostType::F64 => Ty::F64,
            HostType::Bool => Ty::Bool,
            _ => Ty::I64,
        };
        sig.params.iter().map(|(t, _)| one(t)).collect()
    }

    /// `rt.c_bytes(p, n) -> Str`: a copy of the `n` bytes at the pointer `p` of C.
    pub(crate) fn c_bytes(&mut self) -> FuncId {
        let memcpy = self.memcpy();
        self.fns.memo("rt.c_bytes", |t, _| {
            let new = t.host_str_new();
            let null = t.c_failure("C gave a null pointer to a text that is not empty\n", Ty::I64);
            let mut fb = Fb::new(&[Ty::I64, Ty::I64]);
            let (p, n) = (fb.p(0), fb.p(1));
            let copied = fb.let_(Ty::I64, call(new, vec![n.clone()]), |fb, s| {
                let bytes = Expr::CallImport { import: memcpy, args: vec![add(s.clone(), int(STR_BYTES)), p.clone(), n.clone()] };
                fb.seq(if_(eq(n.clone(), int(0)), Expr::Unit, bytes, Ty::Unit), s)
            });
            let missing =
                if_(eq(p, int(0)), if_(eq(n, int(0)), Expr::Bool(false), Expr::Bool(true), Ty::Bool), Expr::Bool(false), Ty::Bool);
            let body = if_(missing, call(null, Vec::new()), copied, Ty::I64);
            fb.finish("rt.c_bytes", Ty::I64, body)
        })
    }

    /// `rt.c_give(s, size) -> i64`: the pointer to a copy of `s` for C, whose number of bytes goes to the pointer `size`
    /// if that is not null. Frees `s`.
    pub(crate) fn c_give(&mut self) -> FuncId {
        let word = || number(CNumber::WORD);
        let value = || Some(CValue::number(CNumber::WORD));
        let malloc = self.c_import(LIBC, "malloc", abi::Foreign { args: vec![word()], ret: value() }, vec![Ty::I64], Ty::I64);
        let out = abi::Foreign { args: vec![word(), Pass::Address, word()], ret: None };
        let memcpy = self.c_import(LIBC, "memcpy", out, vec![Ty::I64; 3], Ty::Unit);
        let set = abi::Foreign { args: vec![word(), word(), word()], ret: None };
        let memset = self.c_import(LIBC, "memset", set, vec![Ty::I64; 3], Ty::Unit);
        self.fns.memo("rt.c_give", |t, _| {
            let drop = t.str_drop();
            let mut fb = Fb::new(&[Ty::I64, Ty::I64]);
            let (s, size) = (fb.p(0), fb.p(1));
            let c = |import, args| Expr::CallImport { import, args };
            let body = fb.let_(Ty::I64, load(s.clone()), |fb, n| {
                fb.let_(Ty::I64, c(malloc, vec![add(n.clone(), int(1))]), |fb, p| {
                    let end = prim(PrimOp::Abort, vec![int(OOM_STATUS)]);
                    let steps = vec![
                        if_(eq(p.clone(), int(0)), end, Expr::Unit, Ty::Unit),
                        c(memcpy, vec![p.clone(), add(s.clone(), int(STR_BYTES)), n.clone()]),
                        c(memset, vec![add(p.clone(), n), int(0), int(1)]),
                        // The number of bytes is the first word of the block.
                        if_(eq(size.clone(), int(0)), Expr::Unit, c(memcpy, vec![size, s.clone(), int(8)]), Ty::Unit),
                        call(drop, vec![s]),
                    ];
                    fb.seqs(steps, p)
                })
            });
            fb.finish("rt.c_give", Ty::I64, body)
        })
    }

    /// The function that tests condition `i` of the parameters of `f`, if a program can: the condition is that something
    /// of type `Bool` is `true`, and it uses nothing that only proofs have.
    pub(crate) fn condition(&self, f: &FnDecl, i: usize) -> Option<FnDecl> {
        let test = self.test_function(f, i, truth_of(&f.params[i].ty)?.clone());
        self.has_code(&test).then_some(test)
    }

    /// A function that gives `body`, which is in scope of the parameters of `f` before the one with the number `i`.
    pub(crate) fn test_function(&self, f: &FnDecl, i: usize, body: TermRef) -> FnDecl {
        // A function that C gave is no value that could be tested.
        let kind = |p: &vow_core::Param| match &*p.ty {
            Term::Pi { .. } if p.mult != Mult::Ghost => vow_core::Param { mult: Mult::Ghost, ty: global(UNIT), ..p.clone() },
            _ => vow_core::Param { mult: if p.mult == Mult::Ghost { Mult::Ghost } else { Mult::Ref }, ..p.clone() },
        };
        FnDecl {
            kind: FnKind::Total,
            name: format!("{} where {i}", f.name).as_str().into(),
            params: f.params[..i].iter().map(kind).collect(),
            ret: global(BOOL),
            lends: None,
            body,
            export: false,
            compile: false,
            decreases: None,
            ends: vow_core::Ends::Unsaid,
            assumes: Vec::new(),
            limits: Vec::new(),
            constant: false,
            member: None,
            span: f.span,
        }
    }

    /// Whether `test` uses nothing that only proofs have, which is known once its code was made.
    pub(crate) fn has_code(&self, test: &FnDecl) -> bool {
        let mut trial = Lowerer::new(self.env);
        trial.built = self.built.clone();
        let mut fine = trial.condition_function(test).is_ok();
        while let (true, Some(id)) = (fine, trial.queue.pop_front()) {
            fine = trial.lower_func(id).is_ok();
        }
        fine && trial.diags.is_empty()
    }

    pub(crate) fn condition_function(&mut self, test: &FnDecl) -> LResult<FuncId> {
        let cx = Cx::new(Vec::new(), Vec::new(), test.span, String::new());
        self.func_instance(test, &cx, &[], test.span).map(|(id, _)| id)
    }
}
