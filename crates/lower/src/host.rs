//! What crosses between the host and an `export` function besides numbers (LANGUAGE.md
//! 9.4): strings, and one linear value as a *handle*.
//!
//! For an export that takes or returns one of these, the host does not call the function
//! itself but an entry function built here, whose parameters and result are the scalars that
//! WebAssembly has:
//!
//! - **`Str`**: the address of a string block that the host got from the export
//!   [`STR_NEW`] and wrote `len` bytes to, from offset [`rt::STR_BYTES`]. The block belongs to
//!   the function. For `ref Str` the entry function frees it after the call.
//! - **A result `Str`**: the address of a string block. The host copies the bytes and gives
//!   the block back with [`STR_DROP`].
//! - **A linear value** of any other type: a value in registers is moved to a block of its own
//!   and the handle is its address; a value that is a pointer already (`Array`, `Bytes`,
//!   `vec.Vec`, `io.Handle`) is its own handle. A function that takes ownership reads the block and
//!   frees it, one that takes `ref` only reads it.
//!
//! A handle is a number to WebAssembly, so nothing here can check that the host gives back one
//! that it was given, and gives it back once: `web/vow.js` keeps handles in objects that it
//! marks as used, and compares their types, which it reads from the description of the exports
//! ([`Interface`]) that the driver adds to the module. A host that makes numbers up is outside
//! the guarantee, as it could write to the module's memory as well.
//!
//! The type of a handle must be closed: `export fn f(n: i64, a: Array(i64, n))` would let the
//! host name a length that is not that of the array.

use super::*;
use crate::term::map_terms;

/// The exports by which the host makes and frees a string. No program may export a name that
/// starts with [`RESERVED`].
pub const STR_NEW: &str = "vow.str_new";
pub const STR_DROP: &str = "vow.str_drop";
pub(crate) const RESERVED: &str = "vow";

/// The type of a value that crosses to the host.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum HostType {
    I64,
    F64,
    Bool,
    Unit,
    Str,
    /// A linear value of the type with this number in [`Interface::types`].
    Handle(usize),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExportSig {
    pub name: String,
    /// Each parameter's type, and whether the function only borrows it (`ref`).
    pub params: Vec<(HostType, bool)>,
    pub ret: HostType,
    /// The name of each parameter.
    pub names: Vec<String>,
    /// What has to be true of the arguments (`where`).
    pub conditions: Vec<Condition>,
}

/// A condition that the caller of a function has to meet. The host proves nothing, so a function tests the condition before anything else
/// and ends the program if it is false.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Condition {
    /// As a program writes it.
    pub text: String,
    /// `false`: there is no way to test it while a program runs. The host promises it.
    pub tested: bool,
}

/// What the host has to know about the exports of a program to call them.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Interface {
    /// Sorted by name, without `main`.
    pub exports: Vec<ExportSig>,
    /// The types of the handles, as a program writes them. Two numbers are two different types,
    /// even when the text is the same.
    pub types: Vec<String>,
}

impl Interface {
    fn uses(&self, t: &HostType) -> bool {
        self.exports.iter().any(|e| e.ret == *t || e.params.iter().any(|(p, _)| p == t))
    }

    /// Whether an export takes or returns something other than a number, a `Bool` or nothing.
    pub fn has_strings_or_handles(&self) -> bool {
        self.uses(&HostType::Str) || !self.types.is_empty()
    }
}

/// The exports of a checked program, in the form that [`lower`] gives them. Exports with an
/// error are left out: `check_interface` reports them.
pub fn interface(env: &Env) -> Interface {
    on_big_stack(|| {
        let mut l = Lowerer::new(env);
        for f in l.export_decls() {
            if let Ok(sig) = l.export_sig(&f) {
                l.interface.exports.push(sig);
            }
        }
        l.interface
    })
}

/// The types of handles seen so far, by their normal forms.
pub(crate) type HandleTypes = HashMap<String, usize>;

/// The names that no export has, whatever it is built for: so a program has the same errors everywhere.
pub(crate) fn named(f: &FnDecl) -> LResult<()> {
    if &*f.name == "memory" {
        return Err(err(E_EXPORT_SIG, f.span, "`export memory`: the name `memory` is taken by the module's exported memory"));
    }
    if f.name.split('.').next() == Some(RESERVED) {
        return Err(err(E_EXPORT_NAME, f.span, format!("`export {}`: names that start with `{RESERVED}.` are the runtime's", f.name)));
    }
    Ok(())
}

impl Lowerer<'_> {
    /// The type of a parameter or result of an export that is not a number, from its normal
    /// form, or `None` when the host interface does not allow it.
    pub(crate) fn host_type(&mut self, nf: &Nf) -> Option<HostType> {
        let (head, args) = spine(&nf.term);
        let Term::Global { name, .. } = &**head else { return None };
        let linear = match (&**name, args.len()) {
            (I64, 0) => return Some(HostType::I64),
            (F64, 0) => return Some(HostType::F64),
            (BOOL, 0) => return Some(HostType::Bool),
            (STR, 0) => return Some(HostType::Str),
            (IO_HANDLE, 0) | (BYTES | I32S | I16S | F32S, 1) | (ARRAY, 2) => true,
            (VEC, 1) if self.is_vec(name) => true,
            (_, 2) if self.is_stored(name) => true,
            _ => matches!(self.env.decl(name), Some(Decl::Data(d)) if d.name == *name && d.sort == Sort::Own),
        };
        if !linear {
            return None;
        }
        let next = self.interface.types.len();
        let id = *self.handle_types.entry(key(&nf.term)).or_insert(next);
        if id == next {
            self.interface.types.push(nf.show());
            self.handle_terms.push(nf.term.clone());
        }
        Some(HostType::Handle(id))
    }

    /// Checks the name and the signature of one `export` function.
    pub(crate) fn export_sig(&mut self, f: &FnDecl) -> LResult<ExportSig> {
        let bad = |span: Span, what: String| {
            err(E_EXPORT_SIG, span, format!("`export {}`: {what}", f.name)).note(
                "an export's parameters may be `i64`, `f64`, `Bool`, `Str`, `ref Str` and one value of a linear type (`T` or `ref T`), and its result `i64`, `f64`, `Bool`, `Unit`, `Str` or a value of a linear type (LANGUAGE.md 9.4)",
            )
            .note("instead of a type with a condition, `type T = i64 where ..`, take the number, with the condition in a `where`, which is tested")
        };
        named(f)?;
        if self.wasi && &*f.name == crate::wasi::START {
            return Err(err(E_EXPORT_NAME, f.span, "`export _start`: for WASI this name is that of the function that runs `main`"));
        }
        let mut entries = Vec::new();
        let (mut params, mut names, mut conditions) = (Vec::new(), Vec::new(), Vec::new());
        let mut handle: Option<&Name> = None;
        for (i, p) in f.params.iter().enumerate() {
            let pspan = param_span(f, p);
            let nf = self.normalize_in(&entries, &p.ty, pspan)?;
            if p.mult == Mult::Ghost {
                // Proofs have nothing that could be passed; numbers and types would have.
                if !self.is_proposition(&nf) {
                    return Err(bad(pspan, format!("parameter `{}` is ghost; the host cannot pass ghost arguments", p.name)));
                }
                conditions.push(self.export_condition(f, i)?);
                entries.push(Entry::new(&p.name, &p.ty, Def::Abstract, Slot::Erased).bound(p.mult));
                continue;
            }
            names.push(p.name.to_string());
            let Some(ty) = self.host_type(&nf) else {
                return Err(bad(pspan, format!("parameter `{}` has type `{}`", p.name, nf.show())));
            };
            if let HostType::Handle(_) = ty {
                self.closed_handle(f, &nf, pspan, &format!("parameter `{}`", p.name))?;
                if let Some(first) = handle.replace(&p.name) {
                    return Err(err(
                        E_EXPORT_HANDLES,
                        pspan,
                        format!("`export {}`: `{first}` and `{}` are both linear values; the host passes one", f.name, p.name),
                    )
                    .note("put them in one linear data type"));
                }
            }
            params.push((ty, p.mult == Mult::Ref));
            entries.push(Entry::new(&p.name, &p.ty, Def::Abstract, Slot::Erased));
        }
        let nf = self.normalize_in(&entries, &f.ret, f.ret.span().to(f.span))?;
        let ret = if matches!(&*nf.term, Term::Global { name, .. } if &**name == UNIT) {
            HostType::Unit
        } else {
            self.host_type(&nf).ok_or_else(|| bad(f.span, format!("the result has type `{}`", nf.show())))?
        };
        if let HostType::Handle(_) = ret {
            self.closed_handle(f, &nf, f.span, "the result")?;
        }
        Ok(ExportSig { name: f.name.to_string(), params, ret, names, conditions })
    }

    /// The condition that is parameter `i` of the export `f`.
    pub(crate) fn export_condition(&mut self, f: &FnDecl, i: usize) -> LResult<Condition> {
        let p = &f.params[i];
        let tested = self.condition(f, i).is_some();
        let stated = self.with_values(library::truth_of(&p.ty).unwrap_or(&p.ty))?;
        let text = pretty(&stated, &f.params[..i].iter().map(|p| p.name.clone()).collect::<Vec<_>>());
        Ok(Condition { text, tested })
    }

    /// `t` with the values of the constants in it instead of their names, which the host does not know.
    fn with_values(&mut self, t: &TermRef) -> LResult<TermRef> {
        let mut failed = None;
        let out = map_terms(t, 0, &mut |t, _| {
            let Term::Global { name, span } = &**t else { return None };
            let Some(Decl::Fn(d)) = self.env.decl(name) else { return None };
            let simple = matches!(&*d.ret, Term::Global { name, .. } if [I64, BOOL, F64, STR].contains(&&**name));
            if !d.constant || !simple {
                return None;
            }
            self.normalize_in(&[], t, *span).map(|nf| nf.term.clone()).map_err(|e| failed = Some(e)).ok()
        });
        failed.map_or(Ok(out), Err)
    }

    pub(crate) fn closed_handle(&self, f: &FnDecl, nf: &Nf, span: Span, what: &str) -> LResult<()> {
        if is_closed(&nf.term) {
            return Ok(());
        }
        Err(err(
            E_EXPORT_OPEN_TYPE,
            span,
            format!("`export {}`: the type of {what} depends on another parameter, which the host could give any value", f.name),
        )
        .note(format!("type: {}", nf.show()))
        .note("put the value and the linear value that depends on it in one linear data type"))
    }

    /// Checks and instantiates every `export` function and records it, with the exports of the
    /// runtime that strings need.
    pub(crate) fn exports(&mut self) {
        for f in self.export_decls() {
            let made = self.export_sig(&f).and_then(|sig| {
                if let Some(c) = sig.conditions.iter().find(|c| !c.tested) {
                    return Err(err(
                        E_EXPORT_PROMISE,
                        f.span,
                        format!("`export {}`: nothing can test `{}` while the program runs", f.name, c.text),
                    )
                    .note("The host proves nothing, so a condition of an `export` is tested when it is called")
                    .note("only a library for C (`vow build --emit`) may have such an `export`: there it is a promise of the caller"));
                }
                let entry = self.export_entry(&f, &sig, true)?;
                Ok((sig, entry))
            });
            match made {
                Ok((sig, func)) => {
                    self.exports.push(Export { name: sig.name.clone(), func });
                    self.interface.exports.push(sig);
                }
                Err(d) => self.push_diag(d),
            }
        }
        let takes = self.interface.exports.iter().any(|e| e.params.iter().any(|(t, _)| *t == HostType::Str));
        let gives = self.interface.exports.iter().any(|e| e.ret == HostType::Str);
        if takes {
            let func = self.fns.host_str_new();
            self.exports.push(Export { name: STR_NEW.into(), func });
        }
        if gives {
            let func = self.fns.str_drop();
            self.exports.push(Export { name: STR_DROP.into(), func });
        }
    }

    /// The function the host calls for the export `f`, with or without the tests of its conditions.
    pub(crate) fn export_entry(&mut self, f: &FnDecl, sig: &ExportSig, tests: bool) -> LResult<FuncId> {
        let cx = Cx::new(Vec::new(), Vec::new(), f.span, String::new());
        let (target, _) = self.func_instance(f, &cx, &[], f.span)?;
        let mut tested = Vec::new();
        for i in (0..f.params.len()).filter(|i| tests && f.params[*i].mult == Mult::Ghost) {
            if let Some(test) = self.condition(f, i) {
                let before = test.params.iter().filter(|p| p.mult != Mult::Ghost).count();
                tested.push((self.condition_function(&test)?, before));
            }
        }
        self.host_entry(sig, target, &tested, f.span)
    }

    fn is_proposition(&self, nf: &Nf) -> bool {
        ends_in_eq(&nf.term)
    }

    /// The function the host calls for the export `sig` of the function `target`. `tests`: functions that say whether the
    /// arguments are allowed, each with how many of them it takes.
    fn host_entry(&mut self, sig: &ExportSig, target: FuncId, tests: &[(FuncId, usize)], span: Span) -> LResult<FuncId> {
        let plain = |t: &HostType| !matches!(t, HostType::Handle(_));
        if tests.is_empty() && plain(&sig.ret) && sig.params.iter().all(|(t, borrowed)| plain(t) && !(*borrowed && *t == HostType::Str)) {
            return Ok(target);
        }
        let inner = self.sigs.get(&target).cloned().ok_or_else(|| internal(span, "an export without a signature"))?;
        if inner.locals.len() != sig.params.len() {
            return Err(internal(span, "an export with an erased parameter"));
        }
        // To the host every value that is a `Data` is the address of a block.
        let outer: Vec<Ty> = inner.locals.iter().map(|t| if let Ty::Data(_) = t { Ty::I64 } else { *t }).collect();
        let mut fb = rt::Fb::new(&outer);
        let mut args = Vec::new();
        let mut lets = Vec::new();
        let mut after = Vec::new();
        for (i, ((ty, borrowed), held)) in sig.params.iter().zip(&inner.locals).enumerate() {
            let given = fb.p(i as u32);
            match held {
                Ty::Data(tid) => {
                    let read = if *borrowed { self.fns.peek_fn(&self.types, *tid) } else { self.fns.unbox_fn(&self.types, *tid) };
                    let l = fb.fresh(*held);
                    lets.push((l, rt::call(read, vec![given])));
                    args.push(rt::loc(l));
                }
                _ => {
                    if *borrowed && *ty == HostType::Str {
                        after.push(rt::call(self.fns.str_drop(), vec![given.clone()]));
                    }
                    args.push(given);
                }
            }
        }
        let ret = ir(inner.ret);
        let result = fb.fresh(ret);
        let (out, out_ty) = match ret {
            Ty::Data(tid) => (rt::call(self.fns.box_fn(&self.types, tid), vec![rt::loc(result)]), Ty::I64),
            _ => (rt::loc(result), ret),
        };
        let then = fb.seqs(after, out);
        let mut made = rt::call(target, args.clone());
        for (k, (test, takes)) in tests.iter().enumerate().rev() {
            let refused = self.refused(sig, k, ret);
            made = rt::if_(rt::call(*test, args[..*takes].to_vec()), made, rt::call(refused, Vec::new()), ret);
        }
        let call = Expr::Let { local: result, val: Box::new(made), body: Box::new(then) };
        let body = lets.into_iter().rev().fold(call, |acc, (local, v)| Expr::Let { local, val: Box::new(v), body: Box::new(acc) });
        let id = self.fns.reserve();
        self.fns.define(id, fb.finish(&format!("export {}", sig.name), out_ty, body));
        Ok(id)
    }

    /// Ends the program because of the condition `k` among those that are tested.
    fn refused(&mut self, sig: &ExportSig, k: usize, ret: Ty) -> FuncId {
        let text = sig.conditions.iter().filter(|c| c.tested).nth(k).map_or("", |c| &c.text);
        self.fns.c_failure(&format!("{}: the caller has to make sure of `{text}`\n", sig.name), ret)
    }
}
