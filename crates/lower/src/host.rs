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
    /// The names of these parameters.
    pub names: Vec<String>,
    pub ret: HostType,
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

impl Lowerer<'_> {
    /// The type of a parameter or result of an export that is not a number, from its normal
    /// form, or `None` when the host interface does not allow it.
    fn host_type(&mut self, nf: &Nf) -> Option<HostType> {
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
        }
        Some(HostType::Handle(id))
    }

    /// Checks the name and the signature of one `export` function.
    pub(crate) fn export_sig(&mut self, f: &FnDecl) -> LResult<ExportSig> {
        let bad = |span: Span, what: String| {
            err(E_EXPORT_SIG, span, format!("`export {}`: {what}", f.name)).note(
                "an export's parameters may be `i64`, `f64`, `Bool`, `Str`, `ref Str` and one value of a linear type (`T` or `ref T`), and its result `i64`, `f64`, `Bool`, `Unit`, `Str` or a value of a linear type (LANGUAGE.md 9.4)",
            )
        };
        if &*f.name == "memory" {
            return Err(bad(f.span, "the name `memory` is taken by the module's exported memory".into()));
        }
        if self.wasi && &*f.name == crate::wasi::START {
            return Err(err(E_EXPORT_NAME, f.span, "`export _start`: for WASI this name is that of the function that runs `main`"));
        }
        if f.name.split('.').next() == Some(RESERVED) {
            return Err(err(E_EXPORT_NAME, f.span, format!("`export {}`: names that start with `{RESERVED}.` are the runtime's", f.name)));
        }
        let mut entries = Vec::new();
        let mut params = Vec::new();
        let mut handle: Option<&Name> = None;
        for p in &f.params {
            let pspan = param_span(f, p);
            let nf = self.normalize_in(&entries, &p.ty, pspan)?;
            if p.mult == Mult::Ghost {
                return Err(bad(pspan, format!("parameter `{}` is ghost; the host cannot pass ghost arguments", p.name)));
            }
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
        let names = f.params.iter().map(|p| p.name.to_string()).collect();
        Ok(ExportSig { name: f.name.to_string(), params, names, ret })
    }

    fn closed_handle(&self, f: &FnDecl, nf: &Nf, span: Span, what: &str) -> LResult<()> {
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
            let cx = Cx::new(Vec::new(), Vec::new(), f.span, String::new());
            let made = self.export_sig(&f).and_then(|sig| {
                let (id, _) = self.func_instance(&f, &cx, &[], f.span)?;
                let entry = self.host_entry(&sig, id, f.span)?;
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

    /// The function the host calls for the export `sig` of the function `target`.
    fn host_entry(&mut self, sig: &ExportSig, target: FuncId, span: Span) -> LResult<FuncId> {
        let plain = |t: &HostType| !matches!(t, HostType::Handle(_));
        if plain(&sig.ret) && sig.params.iter().all(|(t, borrowed)| plain(t) && !(*borrowed && *t == HostType::Str)) {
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
        let call = Expr::Let { local: result, val: Box::new(rt::call(target, args)), body: Box::new(then) };
        let body = lets.into_iter().rev().fold(call, |acc, (local, v)| Expr::Let { local, val: Box::new(v), body: Box::new(acc) });
        let id = self.fns.reserve();
        self.fns.define(id, fb.finish(&format!("export {}", sig.name), out_ty, body));
        Ok(id)
    }
}
