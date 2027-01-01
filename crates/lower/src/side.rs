//! What an `export` of a library takes from C and gives to it (docs/FFI.md, "Calling Vow from C").
//!
//! This is more than the host interface of `host.rs`: structs, pointers to one, arrays that stay where C has them,
//! results in several parts, any number of values that C only holds, and functions of C. The types are those of the
//! language, as an `export` that C calls is a function like any other. `library.rs` makes the code.

use super::*;
use std::fmt::Write;
use vow_core::foreign::{CArg, CStruct, CType, Foreign, MAX_NESTING};

/// The type of `std/ptr.vow` for a value behind a pointer.
const POINTER: &str = "ptr.To";
/// The type of `std/ptr.vow` for a result that C gets in parts.
const PARTS: &str = "ptr.Parts";

/// How C has a value.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CWhat {
    /// A number, a truth value or a struct, as itself.
    Value(CType),
    /// A pointer and a number of bytes; a result is a block of `malloc`.
    Text,
    /// A pointer to a value of the type with this number in [`CInterface::types`], which only the library looks into.
    Handle(usize),
    /// A pointer to one value.
    Pointer(CType),
    /// A pointer to the elements of an array. `len`: how many there are, in terms of the parameters.
    Array { ty: CType, len: String },
    /// A function and a `void *` for it: what it takes ([`CWhat::Value`] and [`CWhat::Text`]) and gives.
    Call { args: Vec<(String, CWhat)>, ret: Option<CType> },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CParam {
    pub name: String,
    /// The type, as a program writes it.
    pub ty: String,
    pub what: CWhat,
    /// The function only borrows it (`ref`).
    pub lent: bool,
    /// It is one of the results, so what C has is changed.
    pub back: bool,
    /// Not everything that C can give is a value of the type, so what it gives is tested.
    pub tested: bool,
}

/// A part of the result.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CPart {
    pub name: String,
    pub ty: String,
    pub what: CWhat,
    pub how: How,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum How {
    /// The parameter with this number in [`CSig::params`], as it is now.
    Back(usize),
    /// What the function of C returns.
    Returned,
    /// It goes where one more pointer leads.
    Out,
}

/// The signature of a function in C.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CSig {
    pub name: String,
    pub params: Vec<CParam>,
    pub conditions: Vec<Condition>,
    /// Nothing for `void`.
    pub result: Vec<CPart>,
    /// The parts are the fields of a value; otherwise there is one at most, which is the result itself.
    pub(crate) record: bool,
    /// The value is in a `ptr.Parts`.
    pub(crate) wrapped: bool,
    /// Numbers and texts only: `host.rs` has a function for it already.
    pub(crate) plain: Option<ExportSig>,
}

/// What C has to know about the exports of a program to call them.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct CInterface {
    /// Sorted by name, without `main`.
    pub exports: Vec<CSig>,
    /// The types of [`CWhat::Handle`], as a program writes them, and for those that are a row of numbers or structs what C sees when it
    /// looks at one.
    pub types: Vec<(String, Option<CType>)>,
}

/// The exports of a checked program for a library. One with an error is left out: `check_interface` reports it.
pub fn c_interface<'a>(p: impl Into<Given<'a>>) -> CInterface {
    let Given { env, c_long, .. } = p.into();
    on_big_stack(|| {
        let mut l = Lowerer::new(env);
        l.c_long = c_long;
        l.c_signatures();
        l.c_interface()
    })
}

/// A type of the program that C can have, with what it is made of.
pub(crate) enum Shape {
    /// `i64`, `f64` or `Bool`.
    Plain,
    /// The one constructor of a data type, as a function that has its fields for parameters.
    Data(Box<FnDecl>),
}

/// What an array is in memory: the C type of its elements, the type that they have in the program unless that is a number, where the
/// first one is, and the length.
pub(crate) struct Elements {
    pub ty: CType,
    pub elem: Option<TermRef>,
    pub at: i64,
    pub len: TermRef,
}

fn int(bytes: u8, signed: bool) -> CType {
    CType::Int { bytes, signed }
}

/// How C has a number in this cell.
fn in_cell(cell: Cell) -> CType {
    match cell {
        Cell::U8 => int(1, false),
        Cell::U16 => int(2, false),
        Cell::U32 => int(4, false),
        Cell::I8 => int(1, true),
        Cell::I16 => int(2, true),
        Cell::I32 => int(4, true),
        Cell::Word => int(8, true),
        Cell::F32 => CType::Float,
    }
}

/// Whether there is a `size_t` in `t`, whose upper half is no number of the program.
fn has_size(t: &CType) -> bool {
    match t {
        CType::Size => true,
        CType::Struct(s) => s.fields.iter().any(|(_, t)| has_size(t)),
        _ => false,
    }
}

/// Every struct of C in a declaration.
fn structs(f: &Foreign, out: &mut Vec<Rc<CStruct>>) {
    fn of(t: &CType, out: &mut Vec<Rc<CStruct>>) {
        if let CType::Struct(s) = t {
            out.push(s.clone());
            s.fields.iter().for_each(|(_, t)| of(t, out));
        }
    }
    fn args(all: &[CArg], out: &mut Vec<Rc<CStruct>>) {
        for a in all {
            match a {
                CArg::Value(t) | CArg::In(t) | CArg::Out(t) | CArg::Borrowed(t) | CArg::InOut(t) => of(t, out),
                CArg::Function(c) => {
                    args(&c.args, out);
                    c.ret.iter().for_each(|t| of(t, out));
                }
                CArg::Text | CArg::Lent | CArg::Buffer | CArg::Is(_) | CArg::Rest => {}
            }
        }
    }
    args(&f.args, out);
    f.ret.iter().for_each(|t| of(t, out));
}

impl Lowerer<'_> {
    pub(crate) fn c_interface(&mut self) -> CInterface {
        let types = self.interface.types.clone();
        let terms = self.handle_terms.clone();
        let seen = |l: &mut Self, t: &TermRef| l.c_elements(&Nf { term: t.clone(), scope: Vec::new() }).ok().map(|e| e.ty);
        CInterface {
            types: types.into_iter().zip(&terms).map(|(name, t)| (name, seen(self, t))).collect(),
            exports: std::mem::take(&mut self.c_exports),
        }
    }

    pub(crate) fn c_signatures(&mut self) {
        for f in self.export_decls() {
            match self.c_sig(&f) {
                Ok(sig) => self.c_exports.push(sig),
                Err(d) => self.push_diag(d),
            }
        }
    }

    /// The export `f` as a function of C.
    pub(crate) fn c_sig(&mut self, f: &FnDecl) -> LResult<CSig> {
        let bad = |span: Span, what: String| {
            err(E_EXPORT_SIG, span, format!("`export {}`: {what}", f.name)).note(
                "docs/FFI.md, \"What a function looks like\", has the types that an `export` for C can have: numbers, `Bool`, `Str`, structs, `ptr.To(T)`, arrays with a length that is a parameter, values of linear types and procs",
            )
        };
        host::named(f)?;
        let mut entries = Vec::new();
        let (mut params, mut conditions, mut keys) = (Vec::new(), Vec::new(), Vec::new());
        for (i, p) in f.params.iter().enumerate() {
            let pspan = param_span(f, p);
            let nf = self.normalize_in(&entries, &p.ty, pspan)?;
            entries.push(Entry::new(&p.name, &p.ty, Def::Abstract, Slot::Erased).bound(p.mult));
            if p.mult == Mult::Ghost {
                if !ends_in_eq(&nf.term) {
                    return Err(bad(pspan, format!("parameter `{}` is ghost; C cannot pass ghost arguments", p.name)));
                }
                conditions.push(self.export_condition(f, i)?);
                continue;
            }
            let what = self.c_what(&nf, true).map_err(|why| bad(pspan, format!("parameter `{}` has type `{}`{why}", p.name, nf.show())))?;
            if let CWhat::Handle(_) = what {
                self.closed_handle(f, &nf, pspan, &format!("parameter `{}`", p.name))?;
            }
            if let CWhat::Array { .. } = what {
                let len = self.c_elements(&nf).map_err(|why| bad(pspan, why))?.len;
                if self.length(f, i, &nf, &len).is_none() {
                    let text = format!(
                        "nothing can compute the length of `{}`, `{}`, while the program runs",
                        p.name,
                        pretty(&len, &names(&nf.scope))
                    );
                    return Err(bad(pspan, text));
                }
            }
            let tested = self.is_tested(&nf, &what)?;
            keys.push(key(&nf.term));
            params.push(CParam { name: p.name.to_string(), ty: nf.show(), what, lent: p.mult == Mult::Ref, back: false, tested });
        }
        let ret = self.normalize_in(&entries, &f.ret, f.ret.span().to(f.span))?;
        let wrapped = parts_of(&ret);
        let (record, result) =
            self.c_result(f, wrapped.as_ref().unwrap_or(&ret), wrapped.is_some(), &mut params, &keys).map_err(|why| bad(f.span, why))?;
        if let Some(p) = params.iter().find(|p| matches!(p.what, CWhat::Array { .. }) && !p.lent && !p.back) {
            let text = format!("`{}` is memory of C, which the function cannot keep or free, and it is no part of the result", p.name);
            return Err(bad(f.span, text).note("lend it with `ref`, or give it back"));
        }
        if let [CPart { what: CWhat::Handle(_), how: How::Returned, .. }] = &result[..] {
            if !record {
                self.closed_handle(f, &ret, f.span, "the result")?;
            }
        }
        let mut sig = CSig { name: f.name.to_string(), params, conditions, result, record, wrapped: wrapped.is_some(), plain: None };
        sig.plain = plain(&sig);
        Ok(sig)
    }

    /// How C has a value of the type `nf`, or what is in the way of it. `whole`: it stands for itself, not in something else.
    fn c_what(&mut self, nf: &Nf, whole: bool) -> Result<CWhat, String> {
        let (head, args) = spine(&nf.term);
        if let Term::Pi { .. } = &**head {
            return self.c_call(nf);
        }
        let Term::Global { name, .. } = &**head else { return Err(String::new()) };
        if **name == *STR {
            return Ok(CWhat::Text);
        }
        if **name == *POINTER && args.len() == 1 {
            return Ok(CWhat::Pointer(self.c_type(args[0], false, 0).map_err(|why| format!(": {why}"))?));
        }
        if **name == *PARTS {
            return Err(", which is only for the result of a function".into());
        }
        let array = matches!((&**name, args.len()), (BYTES | I32S | I16S | F32S, 1) | (ARRAY, 2));
        if array && args.last().is_some_and(|n| !is_closed(n)) {
            let e = self.c_elements(nf).map_err(|why| format!(": {why}"))?;
            return Ok(CWhat::Array { ty: e.ty, len: pretty(&e.len, &names(&nf.scope)) });
        }
        if let Some(HostType::Handle(n)) = self.host_type(nf) {
            return Ok(CWhat::Handle(n));
        }
        if !is_closed(&nf.term) {
            return Err(": it depends on another parameter, which C could give any value".into());
        }
        let t = self.c_type(&nf.term, whole, 0).map_err(|why| if why.is_empty() { why } else { format!(": {why}") })?;
        Ok(CWhat::Value(t))
    }

    /// A function value of the type `nf` as a pointer to a function of C.
    fn c_call(&mut self, nf: &Nf) -> Result<CWhat, String> {
        if !is_closed(&nf.term) {
            return Err(": a function of C cannot have a type that depends on a parameter".into());
        }
        let (mut args, mut t) = (Vec::new(), nf.term.clone());
        while let Term::Pi { mult, name, dom, cod, .. } = &*t {
            if *mult == Mult::Ghost {
                return Err(": C proves nothing, so a function of C has no `ghost` parameter and no `where`".into());
            }
            if !is_closed(dom) {
                return Err(format!(": the type of `{name}` depends on another parameter"));
            }
            let what = self.c_what(&Nf { term: dom.clone(), scope: Vec::new() }, true)?;
            match what {
                CWhat::Value(_) => {}
                CWhat::Text if *mult == Mult::Ref => {}
                _ => {
                    return Err(format!(
                        ": a function of C can get numbers, `Bool`, structs and a `ref Str`, and `{name}` is something else"
                    ))
                }
            }
            args.push((name.to_string(), what));
            let next = cod.clone();
            t = next;
        }
        let ret = match &*t {
            Term::App { fun, arg, .. } if matches!(&**fun, Term::Global { name, .. } if &**name == PROC) => arg.clone(),
            _ => return Err(": a function of C can do anything, so it is a `proc(..)` and no function without effects".into()),
        };
        if !is_closed(&ret) {
            return Err(": the type of what it gives depends on a parameter".into());
        }
        let ret = match &*ret {
            Term::Global { name, .. } if **name == *UNIT => None,
            _ => match self.c_what(&Nf { term: ret, scope: Vec::new() }, true)? {
                CWhat::Value(t) => Some(t),
                _ => return Err(": a function of C can give a number, a `Bool`, a struct or nothing".into()),
            },
        };
        Ok(CWhat::Call { args, ret })
    }

    /// The type of C for the closed type `t`. `whole`: an integer that is a parameter on its own has 8 bytes, whatever its
    /// type says, so that C does not cut off what the test would refuse.
    pub(crate) fn c_type(&mut self, t: &TermRef, whole: bool, depth: usize) -> Result<CType, String> {
        let shown = || pretty(t, &[]);
        if depth == MAX_NESTING as usize {
            return Err(format!("more than {MAX_NESTING} types are in each other"));
        }
        let decl = match self.shape(t) {
            Some(Shape::Data(d)) => d,
            Some(Shape::Plain) => {
                return Ok(match &**t {
                    Term::Global { name, .. } if **name == *F64 => CType::Double,
                    Term::Global { name, .. } if **name == *BOOL => CType::Bool,
                    _ => int(8, true),
                })
            }
            None => {
                return Err(format!(
                    "C has no `{}`, only numbers, `Bool` and types with one constructor whose values may be copied",
                    shown()
                ))
            }
        };
        let (head, _) = spine(t);
        let Term::Global { name, .. } = &**head else { return Err(String::new()) };
        if let Some(s) = self.known_struct(name) {
            return Ok(CType::Struct(s));
        }
        for (i, p) in decl.params.iter().enumerate() {
            if p.mult == Mult::Ghost && !self.is_rounded(t) && self.condition(&decl, i).is_none() {
                let text =
                    pretty(library::truth_of(&p.ty).unwrap_or(&p.ty), &decl.params[..i].iter().map(|p| p.name.clone()).collect::<Vec<_>>());
                return Err(format!("nothing can test `{text}` for a `{}` from C", shown()));
            }
        }
        if self.is_rounded(t) {
            return Ok(CType::Float);
        }
        if let Some(d) = self.declared(t).filter(small::is_refinement) {
            let inner = self.field_type(&decl, 0).ok_or_else(|| format!("C has no `{}`", shown()))?;
            return match self.c_type(&inner, whole, depth + 1)? {
                CType::Struct(_) => Err(format!("`{}` is a struct with a condition: put that into the type of the struct", shown())),
                CType::Int { .. } if !whole => Ok(in_cell(self.declared_cells(&d)[0][0])),
                number => Ok(number),
            };
        }
        let mut fields = Vec::new();
        for (i, p) in decl.params.iter().enumerate().filter(|(_, p)| p.mult != Mult::Ghost) {
            let ty =
                self.field_type(&decl, i).ok_or_else(|| format!("the type of `{}` in `{}` depends on another field", p.name, shown()))?;
            fields.push((Rc::from(&*p.name), self.c_type(&ty, false, depth + 1)?));
        }
        if fields.is_empty() {
            return Err(format!("`{}` has no fields, and C has no such struct", shown()));
        }
        Ok(CType::Struct(Rc::new(CStruct { name: shown().into(), fields })))
    }

    /// The normal form of the type of field `i`, if it depends on no other field.
    pub(crate) fn field_type(&mut self, decl: &FnDecl, i: usize) -> Option<TermRef> {
        let entries: Vec<Entry> = decl.params[..i].iter().map(|p| Entry::new(&p.name, &p.ty, Def::Abstract, Slot::Erased)).collect();
        let nf = self.normalize_in(&entries, &decl.params[i].ty, decl.span).ok()?;
        is_closed(&nf.term).then_some(nf.term)
    }

    /// What the closed type `t` is made of, if C can have such a value.
    pub(crate) fn shape(&self, t: &TermRef) -> Option<Shape> {
        let (head, args) = spine(t);
        let Term::Global { name, .. } = &**head else { return None };
        if args.is_empty() && [I64, F64, BOOL].contains(&&**name) {
            return Some(Shape::Plain);
        }
        let Some(Decl::Data(d)) = self.env.decl(name) else { return None };
        let [c] = d.ctors.as_slice() else { return None };
        if *d.name != **name || d.sort == Sort::Own || d.params.len() != args.len() {
            return None;
        }
        let args: Vec<TermRef> = args.into_iter().cloned().collect();
        let field = |(i, f): (usize, &vow_core::Param)| vow_core::Param { ty: subst_params(&f.ty, &args, i as u32), ..f.clone() };
        Some(Shape::Data(Box::new(FnDecl {
            assumes: Vec::new(),
            limits: Vec::new(),
            kind: FnKind::Total,
            // Two types can have the same text.
            name: format!("{} {}", pretty(t, &[]), key(t)).as_str().into(),
            params: c.fields.iter().enumerate().map(field).collect(),
            ret: global(BOOL),
            lends: None,
            body: global(BOOL_TRUE),
            export: false,
            compile: false,
            decreases: None,
            ends: vow_core::Ends::Unsaid,
            constant: false,
            member: None,
            span: d.span,
        })))
    }

    fn declared(&self, t: &TermRef) -> Option<DataDecl> {
        let Term::Global { name, .. } = &**spine(t).0 else { return None };
        match self.env.decl(name) {
            Some(Decl::Data(d)) if *d.name == **name => Some(d.clone()),
            _ => None,
        }
    }

    /// Whether `t` is a type `T where ..`.
    pub(crate) fn has_condition(&self, t: &TermRef) -> bool {
        self.declared(t).is_some_and(|d| small::is_refinement(&d))
    }

    /// Whether the only number of the type `t` is an `f64` of which its condition says that it is an `f32`: C gives no other one.
    fn is_rounded(&mut self, t: &TermRef) -> bool {
        let Some(d) = self.declared(t) else { return false };
        let numbers = d.ctors[0].fields.iter().filter(|f| f.mult != Mult::Ghost).count();
        numbers == 1 && d.ctors[0].fields.len() == 2 && self.declared_cells(&d)[0][0] == Cell::F32
    }

    /// The struct that `extern "C" type` declares under this name, as a function of C that the program declares has it.
    fn known_struct(&mut self, name: &str) -> Option<Rc<CStruct>> {
        if self.c_structs.is_none() {
            let mut all = Vec::new();
            for d in self.env.linked() {
                if let Decl::Extern(ExternDecl { link: Link::C(f), .. }) = d {
                    structs(&f.with_long(self.c_long), &mut all);
                }
            }
            self.c_structs = Some(all);
        }
        self.c_structs.as_ref()?.iter().find(|s| *s.name == *name).cloned()
    }

    /// Whether every value of the C type of `t` is one of `t`. `whole` as for [`Lowerer::c_type`].
    pub(crate) fn takes_all(&mut self, t: &TermRef, whole: bool) -> bool {
        let Some(Shape::Data(decl)) = self.shape(t) else { return true };
        let Term::Global { name, .. } = &**spine(t).0 else { return false };
        if let Some(s) = self.known_struct(name) {
            // Its numbers have the types of C, and only a `size_t` can be one that the program has not.
            return !has_size(&CType::Struct(s));
        }
        if self.is_rounded(t) {
            return true;
        }
        if let Some(d) = self.declared(t).filter(small::is_refinement) {
            return !whole && small::interval(&d) == Some(self.declared_cells(&d)[0][0].range());
        }
        let ghost = decl.params.iter().any(|p| p.mult == Mult::Ghost);
        !ghost && (0..decl.params.len()).all(|i| self.field_type(&decl, i).is_some_and(|t| self.takes_all(&t, false)))
    }

    fn is_tested(&mut self, nf: &Nf, what: &CWhat) -> LResult<bool> {
        Ok(match what {
            CWhat::Value(_) => !self.takes_all(&nf.term, true),
            CWhat::Pointer(_) => {
                let of = spine(&nf.term).1[0].clone();
                !self.takes_all(&of, false)
            }
            CWhat::Array { .. } => {
                let elem = self.c_elements(nf).map_err(|why| internal(Span::NONE, why))?.elem;
                elem.is_some_and(|t| !self.takes_all(&t, false))
            }
            CWhat::Text | CWhat::Handle(_) | CWhat::Call { .. } => false,
        })
    }

    /// The elements of an array or a vector, if C can read them where they are.
    pub(crate) fn c_elements(&mut self, nf: &Nf) -> Result<Elements, String> {
        let (head, args) = spine(&nf.term);
        let Term::Global { name, .. } = &**head else { return Err(String::new()) };
        let row = |ty, at| Ok(Elements { ty, elem: None, at, len: args[0].clone() });
        let vector = args.len() == 1 && self.is_vec(name);
        match (&**name, args.len()) {
            (BYTES, 1) => return row(int(1, false), rt::STR_BYTES),
            (I32S, 1) => return row(int(4, true), 8),
            (I16S, 1) => return row(int(2, true), 8),
            (F32S, 1) => return row(CType::Float, 8),
            (ARRAY, 2) => {}
            _ if vector => {}
            _ => return Err(String::new()),
        }
        let elem = args[0].clone();
        if !is_closed(&elem) {
            return Err("the type of the elements depends on another parameter".into());
        }
        let ty = self.c_type(&elem, false, 0)?;
        self.same_in_memory(&elem, &ty)?;
        let len = args.last().map_or(elem.clone(), |n| (*n).clone());
        Ok(Elements { ty, elem: Some(elem), at: if vector { rt::STR_BYTES } else { 8 }, len })
    }

    /// Whether the program has the elements `t` of an array in memory as C has a `c`.
    fn same_in_memory(&mut self, t: &TermRef, c: &CType) -> Result<(), String> {
        let nf = Nf { term: t.clone(), scope: Vec::new() };
        let ty = ir(self.elem_rt(&nf, Span::NONE).map_err(|d| d.message)?);
        let (mut ours, mut theirs) = (Vec::new(), Vec::new());
        self.cells(ty, None, 0, &mut ours);
        c.scalars(0, &mut theirs);
        let theirs: Vec<(i64, i64)> = theirs.iter().map(|(at, t)| (i64::from(*at), i64::from(t.size_align().0))).collect();
        if ours == theirs && self.types.bytes(ty) == i64::from(c.size_align().0) {
            return Ok(());
        }
        let name = pretty(t, &[]);
        let mut text = format!("the fields of a `{name}` are in other places than in C");
        let _ = write!(text, " (they are, unless smaller fields stand before larger ones or leave a gap)");
        Err(text)
    }

    /// Where the numbers of a value of `ty` are in memory, and how many bytes each has.
    fn cells(&self, ty: Ty, cell: Option<Cell>, at: i64, out: &mut Vec<(i64, i64)>) {
        match (ty, cell) {
            (Ty::Unit, _) => {}
            (Ty::Data(t), None) => {
                let places = &self.types.layout(t).fields[0];
                for (f, p) in self.types[t.0 as usize].ctors[0].fields.iter().zip(places) {
                    self.cells(*f, p.cell, at + p.at, out);
                }
            }
            (ty, None) => out.push((at, self.types.bytes(ty))),
            (_, Some(c)) => out.push((at, c.bytes())),
        }
    }

    /// The function that computes `len`, in the scope of `nf`, which is the type of parameter `i` of `f`.
    pub(crate) fn length(&mut self, f: &FnDecl, i: usize, nf: &Nf, len: &TermRef) -> Option<FnDecl> {
        // The scope of the normal form has only what the type depends on: each entry is a parameter, found by its place.
        let entries: Vec<Entry> = f.params[..i].iter().map(|p| Entry::new(&p.name, &p.ty, Def::Abstract, Slot::Erased)).collect();
        let context = Context::of(&entries, &f.params[i].ty);
        let n = context.levels.len();
        if n != nf.scope.len() {
            return None;
        }
        let body = map_free(len, 0, &mut |r, k| {
            let level = n.checked_sub(1 + r as usize).map_or(0, |x| context.levels[x]);
            var((i - 1 - level) as u32 + k)
        });
        let mut test = self.test_function(f, i, body);
        test.ret = global(I64);
        test.name = format!("{} length {i}", f.name).as_str().into();
        self.has_code(&test).then_some(test)
    }

    /// The parts of the result `nf` of `f`, and whether they are fields. Marks the parameters that come back. `keys`: their types.
    ///
    /// A result has parts if the program says so (`wrapped`), or if there is no other way: C has the memory of an array and of a
    /// `ptr.To`, so one that the function takes has to come back. That can be seen at the export, and no other export changes it.
    fn c_result(
        &mut self,
        f: &FnDecl,
        nf: &Nf,
        wrapped: bool,
        params: &mut [CParam],
        keys: &[String],
    ) -> Result<(bool, Vec<CPart>), String> {
        if matches!(&*nf.term, Term::Global { name, .. } if &**name == UNIT) {
            return Ok((false, Vec::new()));
        }
        let is_back = |p: &CParam| !p.lent && matches!(p.what, CWhat::Array { .. } | CWhat::Pointer(_));
        let fields = self.c_record(f, nf, wrapped, params);
        if wrapped && fields.is_none() {
            return Err(format!("`{}` has no parts: `ptr.Parts` takes a type with one constructor", nf.show()));
        }
        if let Some(fields) = fields {
            let mut parts = Vec::new();
            let mut returned = false;
            for (name, field) in fields {
                let what = self.c_what(&field, true).map_err(|why| format!("`{name}` in the result has type `{}`{why}", field.show()))?;
                let whose = params.iter().position(|p| !p.lent && p.name == *name && same(&p.what, &what) && p.ty == field.show());
                let how = match (whose, &what) {
                    (Some(k), CWhat::Array { .. } | CWhat::Pointer(_) | CWhat::Handle(_)) => {
                        params[k].back = true;
                        How::Back(k)
                    }
                    (_, CWhat::Pointer(_)) => How::Out,
                    (_, CWhat::Array { .. }) => {
                        return Err(format!("`{name}` in the result is an array with a length that is a parameter, and no parameter with this name and type comes back"))
                    }
                    (_, CWhat::Call { .. }) => return Err(format!("`{name}` in the result is a function")),
                    (_, CWhat::Handle(_)) if !is_closed(&field.term) => {
                        return Err(format!("the type of `{name}` in the result depends on a parameter, which C could give any value"))
                    }
                    _ if returned => How::Out,
                    _ => {
                        returned = true;
                        How::Returned
                    }
                };
                parts.push(CPart { name, ty: field.show(), what, how });
            }
            return Ok((true, parts));
        }
        let what = self.c_what(nf, true).map_err(|why| format!("the result has type `{}`{why}", nf.show()))?;
        let how = match what {
            CWhat::Array { .. } | CWhat::Pointer(_) => {
                let own: Vec<usize> = (0..params.len()).filter(|k| is_back(&params[*k])).collect();
                let one = own.iter().copied().filter(|k| keys[*k] == key(&nf.term) || same(&params[*k].what, &what)).collect::<Vec<_>>();
                let [k] = one[..] else {
                    return Err(format!(
                        "the result has type `{}`, and there is not exactly one parameter of this type that comes back",
                        nf.show()
                    ));
                };
                params[k].back = true;
                How::Back(k)
            }
            CWhat::Call { .. } => return Err("the result is a function".into()),
            _ => How::Returned,
        };
        Ok((false, vec![CPart { name: "result".into(), ty: nf.show(), what, how }]))
    }

    /// The fields of the result, each with its type, when it is a value with one constructor and is `wrapped` or has memory of C in it.
    fn c_record(&mut self, f: &FnDecl, nf: &Nf, wrapped: bool, params: &[CParam]) -> Option<Vec<(String, Nf)>> {
        let (head, args) = spine(&nf.term);
        let Term::Global { name, .. } = &**head else { return None };
        let Some(Decl::Data(d)) = self.env.decl(name) else { return None };
        let [c] = d.ctors.as_slice() else { return None };
        if *d.name != **name || d.params.len() != args.len() || **name == *POINTER {
            return None;
        }
        let c = c.clone();
        let args: Vec<TermRef> = args.into_iter().cloned().collect();
        let mut scope = nf.scope.clone();
        let mut fields = Vec::new();
        for (i, field) in c.fields.iter().enumerate() {
            let ty = subst_params(&field.ty, &args, i as u32);
            if field.mult != Mult::Ghost {
                fields.push((field.name.to_string(), self.normalize_in(&scope, &ty, f.span).ok()?));
            }
            scope.push(Entry::new(&field.name, &ty, Def::Abstract, Slot::Erased));
        }
        let back = |(name, nf): &(String, Nf)| {
            params
                .iter()
                .any(|p| !p.lent && p.name == *name && p.ty == nf.show() && matches!(p.what, CWhat::Array { .. } | CWhat::Pointer(_)))
        };
        (wrapped || fields.iter().any(back)).then_some(fields)
    }
}

/// What is in a `ptr.Parts`.
fn parts_of(nf: &Nf) -> Option<Nf> {
    let (head, args) = spine(&nf.term);
    match (&**head, &args[..]) {
        (Term::Global { name, .. }, [of]) if **name == *PARTS => Some(Nf { term: (*of).clone(), scope: nf.scope.clone() }),
        _ => None,
    }
}

/// Whether both are the same kind of memory.
fn same(a: &CWhat, b: &CWhat) -> bool {
    match (a, b) {
        (CWhat::Array { ty: a, .. }, CWhat::Array { ty: b, .. }) => a == b,
        _ => a == b,
    }
}

/// The signature for `host.rs`, if it has all of it: numbers and texts, and a result in one part.
fn plain(sig: &CSig) -> Option<ExportSig> {
    let one = |w: &CWhat| match w {
        CWhat::Value(CType::Int { bytes: 8, .. }) => Some(HostType::I64),
        CWhat::Value(CType::Double) => Some(HostType::F64),
        CWhat::Value(CType::Bool) => Some(HostType::Bool),
        CWhat::Text => Some(HostType::Str),
        _ => None,
    };
    let known = |ty: &str| [I64, F64, BOOL, STR].contains(&ty);
    if sig.record || sig.wrapped || !sig.params.iter().all(|p| known(&p.ty)) || !sig.result.iter().all(|p| known(&p.ty)) {
        return None;
    }
    let ret = match &sig.result[..] {
        [] => HostType::Unit,
        [p] => one(&p.what)?,
        _ => return None,
    };
    Some(ExportSig {
        name: sig.name.clone(),
        params: sig.params.iter().map(|p| one(&p.what).map(|t| (t, p.lent))).collect::<Option<_>>()?,
        ret,
        names: sig.params.iter().map(|p| p.name.clone()).collect(),
        conditions: sig.conditions.clone(),
    })
}
