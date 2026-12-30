//! `extern "C"` (docs/FFI.md): declarations of types and functions of C. Each is rewritten here,
//! on the surface tree, into ordinary declarations, and what C needs to know stands beside them in
//! a [`Foreign`]. So the kernel and the second checker see an `extern proc` like any other:
//!
//! - `extern "C" type T;` is an opaque type of the sort `Own`.
//! - `extern "C" type T { c(x: c.int) }` is a data type whose numbers are proved to fit.
//! - `extern "C" proc p(x: c.int) -> R` takes an `i64` with the conditions that it fits. A function
//!   with places for results gives a value of the type `p.Result`, declared here too.
//!
//! The words `c.int`, `c.string` and so on mean something only in these declarations.
//!
//! Nothing proves what C does, so no type here may say more about what C gives than the code around the call makes
//! sure of. Three rules see to that:
//!
//! - A name means the same in the declaration, in what is generated from it, and for what C is told. No parameter or
//!   field has the name of another one or of a type that C has (`Declare::fresh`), and what [`Declare::record`]
//!   moves into another scope is renamed.
//! - Every type of a result is one of a closed list. The numbers in it (the `n` of a `Bytes(n)`) are those that the
//!   caller gave, not those that C left behind.
//! - A value of any other type comes only from the caller: C can give back what the same call gave it (`c.data`).

use std::rc::Rc;

use vow_core::builtins::{ARRAY, BOOL, BYTES, F32S, F64, I16S, I32S, I64, PROC, SPECIAL_EQ, STR, UNIT};
use vow_core::foreign::{message, CArg, CFunction, CStruct, CType, Foreign, MAX_NESTING};
use vow_core::{Diag, FnKind, Link, Mult, Sort, Span};

use crate::ast::*;
use crate::{codes, Globals, Lookup, Vis};

/// What the parser gives for `extern "C" ..`.
#[derive(Clone, Debug)]
pub enum Declared {
    /// `type name;`
    Opaque,
    /// `type name { ctor(fields) }`.
    Struct(Ctor),
    Proc {
        /// Its parameters, then the conditions of its `where`.
        params: Vec<Param>,
        ret: Expr,
        library: (String, Span),
        symbol: (String, Span),
    },
}

/// What is known of a type that an `extern "C" type` declared.
#[derive(Clone, Debug)]
pub enum Known {
    Opaque,
    Struct(Rc<CStruct>),
}

/// The type of what a function gives that has more than one result, after its name.
pub const RESULT: &str = "Result";
/// Its constructor, and the field for what the function of C returns.
pub const GOT: &str = "got";
pub const RETURNED: &str = "result";

/// The library's type of a value that may be missing.
const OWNED: &str = "option.Owned";

/// The words for types that have no name in Vow, with what each is. `char` is none of them: it has a
/// sign on some machines and none on others.
const WORDS: &[(&str, CType)] = &[
    ("c.schar", CType::Int { bytes: 1, signed: true }),
    ("c.uchar", CType::Int { bytes: 1, signed: false }),
    ("c.short", CType::Int { bytes: 2, signed: true }),
    ("c.ushort", CType::Int { bytes: 2, signed: false }),
    ("c.int", CType::Int { bytes: 4, signed: true }),
    ("c.uint", CType::Int { bytes: 4, signed: false }),
    ("c.long", CType::Long { bytes: 8, signed: true }),
    ("c.ulong", CType::Long { bytes: 8, signed: false }),
    ("c.size", CType::Size),
    ("c.bool", CType::Bool),
    ("c.float", CType::Float),
    ("c.double", CType::Double),
    ("c.address", CType::Address),
    (I64, CType::Int { bytes: 8, signed: true }),
    (BOOL, CType::Bool),
    (F64, CType::Double),
];

/// Every word that has a meaning only in `extern "C"`, and what it says there.
pub const C_WORDS: &[(&str, &str)] = &[
    ("c.schar", "`signed char` in C, an `i64` that fits in Vow"),
    ("c.uchar", "`unsigned char` in C, an `i64` that fits in Vow"),
    ("c.short", "`short` in C, an `i64` that fits in Vow"),
    ("c.ushort", "`unsigned short` in C, an `i64` that fits in Vow"),
    ("c.int", "`int` in C, an `i64` that fits in Vow"),
    ("c.uint", "`unsigned int` in C, an `i64` that fits in Vow"),
    ("c.long", "`long` in C, an `i64` in Vow; it has 32 bits on Windows, where a number that does not fit ends the program"),
    ("c.ulong", "`unsigned long` in C, an `i64` in Vow: 2^63 and more are negative numbers. It has 32 bits on Windows, as `c.long`"),
    ("c.size", "`size_t` in C, an `i64` that is not negative in Vow"),
    ("c.bool", "`bool` in C, a `Bool` in Vow"),
    ("c.float", "`float` in C, an `f64` in Vow"),
    ("c.double", "`double` in C, an `f64` in Vow"),
    ("c.address", "`void *` in C, an `i64` in Vow"),
    ("c.string", "`const char *` in C, a `Str` in Vow"),
    ("c.in", "a pointer to a copy of the argument"),
    ("c.out", "a pointer to room for a value that comes back; the caller passes nothing"),
    ("c.inout", "a pointer to the argument, which C may change and which comes back"),
    ("c.data", "a value of Vow that C keeps as a `void *`"),
    ("c.is", "always this number; the caller passes nothing"),
    ("c.null", "always a null pointer; the caller passes nothing"),
    ("c.rest", "where the `...` of the function in C begins"),
];

const FORMS: &str = "a parameter is a number (`c.int`, `c.uint`, `c.long`, `c.size`, `c.double`, ..), `ref s: c.string`, a lent buffer such as \
                     `ref b: Bytes(n)`, a type declared with `extern \"C\" type`, `c.in(T)`, `c.out(T)`, `c.inout(T)`, `c.data(T)`, `c.address`, \
                     `c.null`, `c.is(N)`, `c.rest` or a proc, and no type with a condition, `type T = .. where ..` (docs/FFI.md)";

fn at(kind: ExprKind, span: Span) -> Expr {
    Expr { kind, span }
}

fn name(n: &str, span: Span) -> Expr {
    at(ExprKind::Name(n.into()), span)
}

/// A builtin, whatever else has its name.
fn builtin(n: &'static str, span: Span) -> Expr {
    at(ExprKind::Global(n), span)
}

/// The names of types that a declaration for C is understood by.
const TYPES: [&str; 11] = [I64, BOOL, F64, UNIT, STR, BYTES, ARRAY, I32S, I16S, F32S, SPECIAL_EQ];

const TWICE: &str = "conditions could mean either";

fn twice(name: &str) -> String {
    format!("expected a name of its own, found `{name}` twice")
}

/// Whether `a` and `b` are written alike. Only of names, numbers and calls.
fn same(a: &Expr, b: &Expr) -> bool {
    match (&a.kind, &b.kind) {
        (ExprKind::Name(a), ExprKind::Name(b)) => a == b,
        (ExprKind::Int(a), ExprKind::Int(b)) => a == b,
        (ExprKind::Global(a), ExprKind::Global(b)) => a == b,
        (ExprKind::Call { callee: f, groups: x }, ExprKind::Call { callee: g, groups: y }) => {
            let args = |(x, y): (&ArgGroup, &ArgGroup)| x.args.len() == y.args.len() && x.args.iter().zip(&y.args).all(|(a, b)| same(a, b));
            same(f, g) && x.len() == y.len() && x.iter().zip(y).all(args)
        }
        _ => false,
    }
}

/// `f(a)`, written in one argument list.
fn applied(e: &Expr) -> Option<(&str, &[Expr])> {
    let ExprKind::Call { callee, groups } = &e.kind else { return None };
    match (&callee.kind, &groups[..]) {
        (ExprKind::Name(n), [g]) => Some((n, &g.args)),
        _ => None,
    }
}

/// The type of Vow for the scalar `t`.
fn scalar(t: &CType) -> &'static str {
    match t {
        CType::Bool => BOOL,
        CType::Float | CType::Double => F64,
        _ => I64,
    }
}

/// `lo <= x` and `x <= hi` for the number `x`, where `t` does not hold every one.
fn bounds(x: &Ident, t: &CType) -> Vec<Expr> {
    let Some((lo, hi)) = t.range() else { return Vec::new() };
    let (s, int) = (x.span, |n| at(ExprKind::Int(n), x.span));
    let le = |a, b| at(ExprKind::Binary { ops: vec![(BinOp::Le, s)], operands: vec![a, b] }, s);
    let mut out = vec![le(int(lo), name(&x.name, s))];
    if hi != i64::MAX {
        out.push(le(name(&x.name, s), int(hi)));
    }
    out
}

fn condition_param(cond: Expr) -> Param {
    let span = cond.span;
    let none = Ident { name: "_".into(), span: Span::new(span.file, span.start, span.start) };
    Param { mult: Mult::Ghost, name: none, ty: at(ExprKind::Condition(Box::new(cond)), span), by: None, span }
}

/// A field of the result.
struct Got {
    name: String,
    ty: Expr,
    linear: bool,
    /// How many of the parameters the type knows: those in front of it.
    knows: usize,
}

/// A pointer that C gets, which it takes unless it is `lent`.
fn passed(t: CType, lent: bool) -> CArg {
    if lent {
        CArg::Borrowed(t)
    } else {
        CArg::Value(t)
    }
}

struct Declare<'a> {
    globals: &'a Globals,
    vis: Vis<'a>,
    diags: &'a mut Vec<Diag>,
    /// The types of the `c.data` that the caller passes, and whether each is given away and not lent.
    data: Vec<(Expr, bool)>,
}

/// The ordinary declarations that `extern "C"` stands for, and what is known of a type.
pub(crate) fn declare(
    id: &Ident,
    d: Declared,
    span: Span,
    globals: &Globals,
    vis: Vis,
    diags: &mut Vec<Diag>,
) -> (Vec<Decl>, Option<Known>) {
    let mut w = Declare { globals, vis, diags, data: Vec::new() };
    match d {
        Declared::Opaque => (vec![Decl::TypeConst { name: id.clone(), params: Vec::new(), sort: Sort::Own, span }], Some(Known::Opaque)),
        Declared::Struct(c) => match w.structure(id, c, span) {
            Some((d, s)) => (vec![d], Some(Known::Struct(s))),
            None => (Vec::new(), None),
        },
        Declared::Proc { params, ret, library, symbol } => (w.procedure(id, params, ret, library, symbol, span).unwrap_or_default(), None),
    }
}

impl Declare<'_> {
    fn refuse<T>(&mut self, span: Span, what: impl Into<String>, note: &str) -> Option<T> {
        self.diags.push(Diag::new(codes::FOREIGN_TYPE, span, what).note(note));
        None
    }

    /// Whether each of these names of parameters or fields means one thing, and hides no type.
    fn fresh<'n>(&mut self, names: impl IntoIterator<Item = &'n Ident>) -> bool {
        let before = self.diags.len();
        let mut seen: Vec<&str> = Vec::new();
        for id in names.into_iter().filter(|i| i.name != "_") {
            let n = &id.name[..];
            if seen.contains(&n) {
                self.refuse::<()>(id.span, twice(n), TWICE);
            } else if TYPES.contains(&n) || self.known(&name(n, id.span)).is_some() {
                let message = format!("expected a name that is not that of a type for C, found `{n}`");
                self.refuse::<()>(id.span, message, "the types of a declaration for C must mean the same everywhere in it");
            }
            seen.push(n);
        }
        self.diags.len() == before
    }

    /// Refuses `t`, the type of a `c.data` that C gives, unless C got a value of it in the same call. `lent`: the
    /// program does not get to keep it. `within`: names that mean something else here than for the caller.
    fn given_back(&mut self, t: &Expr, lent: bool, within: &[String]) -> bool {
        let known = self.data.iter().any(|(d, owned)| same(d, t) && (lent || *owned));
        let good = known && !names(t).iter().any(|n| within.contains(n));
        if !good {
            let what = if lent { "" } else { ", which is given to C and not lent" };
            let message = format!("expected the type of a `c.data` parameter of this function{what}, found another");
            self.diags.push(Diag::new(codes::FOREIGN_PROOF, t.span, message).note(
                "C can give back only what it got in the same call: a type can say anything about its values, and nothing tests one from C. \
                 Use a type of an `extern \"C\" type` or `c.address` for what C keeps",
            ));
        }
        good
    }

    /// Whether `option.Owned` is the one of the library, whose `none` proves nothing.
    fn owned(&self) -> bool {
        self.globals.library_kind(OWNED, self.vis).is_some()
    }

    /// Whether C can have the contents of the buffer `t`. `writes`: it may change them.
    fn elements(&mut self, t: &Expr, writes: bool) -> bool {
        let Some((ARRAY, [of, ..])) = applied(t) else { return true };
        let good = matches!(&of.kind, ExprKind::Name(n) if n == I64 || n == F64 || n == BOOL && !writes);
        if !good {
            let note =
                if writes { "C may write to an `Array(i64, n)` or `Array(f64, n)`" } else { "it is an `Array` of `i64`, `f64` or `Bool`" };
            self.refuse::<()>(of.span, "expected numbers as in C in the array, found another type", note);
        }
        good
    }

    /// A number, a truth value or an address.
    fn number(e: &Expr) -> Option<CType> {
        let ExprKind::Name(n) = &e.kind else { return None };
        WORDS.iter().find(|(w, _)| w == n).map(|(_, t)| t.clone())
    }

    fn known<'e>(&self, e: &'e Expr) -> Option<(&'e str, &Known)> {
        let ExprKind::Name(n) = &e.kind else { return None };
        let seen = matches!(self.globals.lookup(n, self.vis), Lookup::Found(_));
        self.globals.foreign.get(n).filter(|_| seen).map(|k| (n.strip_prefix("%.").unwrap_or(n), k))
    }

    /// A number or a struct, with the type of Vow for it.
    fn plain(&self, e: &Expr) -> Option<(CType, Expr)> {
        if let Some(t) = Self::number(e) {
            let ty = builtin(scalar(&t), e.span);
            return Some((t, ty));
        }
        match self.known(e)? {
            (_, Known::Struct(s)) => Some((CType::Struct(s.clone()), e.clone())),
            _ => None,
        }
    }

    /// `H` or `option.Owned(H)` for an opaque type `H`.
    fn handle(&self, e: &Expr) -> Option<CType> {
        let (inner, maybe) = match applied(e) {
            Some((OWNED, [inner])) if self.owned() => (inner, true),
            _ => (e, false),
        };
        match self.known(inner)? {
            (n, Known::Opaque) => Some(CType::Handle { name: Rc::from(n), maybe }),
            _ => None,
        }
    }

    /// The word `c.string`, or `option.Owned(c.string)`, with the type of Vow for it.
    fn text(&self, e: &Expr) -> Option<(bool, Expr)> {
        let is = |e: &Expr| matches!(&e.kind, ExprKind::Name(n) if n == "c.string");
        if is(e) {
            return Some((false, builtin(STR, e.span)));
        }
        match applied(e) {
            Some((OWNED, [inner])) if is(inner) && self.owned() => {
                let mut ty = e.clone();
                if let ExprKind::Call { groups, .. } = &mut ty.kind {
                    groups[0].args[0] = builtin(STR, inner.span);
                }
                Some((true, ty))
            }
            _ => None,
        }
    }

    fn is_buffer(e: &Expr) -> bool {
        match (&e.kind, applied(e)) {
            (ExprKind::Name(n), _) => n == STR,
            (_, Some((n, _))) => [BYTES, ARRAY, I32S, I16S, F32S].contains(&n),
            _ => false,
        }
    }

    /// Whether `e` is written as a condition or an equation: a proof.
    fn is_proof(e: &Expr) -> bool {
        matches!(e.kind, ExprKind::Binary { .. } | ExprKind::Logic { .. } | ExprKind::Not { .. })
            || applied(e).is_some_and(|(n, _)| n == SPECIAL_EQ)
    }

    fn structure(&mut self, id: &Ident, mut c: Ctor, span: Span) -> Option<(Decl, Rc<CStruct>)> {
        let before = self.diags.len();
        let mut fields = Vec::new();
        let mut conditions = Vec::new();
        self.fresh(c.fields.iter().map(|f| &f.name));
        for f in &mut c.fields {
            if f.mult == Mult::Ghost {
                let message = format!("expected fields that C fills in, found a proof: C can put anything into a `{}`", id.name);
                self.diags.push(Diag::new(codes::FOREIGN_PROOF, f.span, message).note("test it at run time where the value is used"));
                continue;
            }
            let Some((t, ty)) = self.plain(&f.ty) else {
                self.refuse::<()>(
                    f.ty.span,
                    format!("expected a type of a field in C for `{}`, found another", f.name.name),
                    "a field is a number (`c.int`, `c.double`, ..), `c.address` or a struct declared with `extern \"C\" type`",
                );
                continue;
            };
            conditions.extend(bounds(&f.name, &t));
            f.ty = ty;
            fields.push((Rc::from(f.name.name.as_str()), t));
        }
        if fields.is_empty() && self.diags.len() == before {
            self.refuse::<()>(
                c.span,
                format!("expected fields in `{}`, found none, and C has no such struct", id.name),
                "write `extern \"C\" type NAME;` for a type whose contents are unknown",
            );
        }
        let s = Rc::new(CStruct { name: Rc::from(id.name.as_str()), fields });
        if nesting(&s) > MAX_NESTING {
            self.refuse::<()>(
                span,
                format!("expected at most {MAX_NESTING} structs in each other, found more in `{}`", id.name),
                "take them apart",
            );
        }
        if self.diags.len() > before {
            return None;
        }
        // A constructor has one condition.
        if let Some(first) = conditions.first() {
            let s = first.span;
            let ops = vec![s; conditions.len() - 1];
            let all = if ops.is_empty() { conditions.remove(0) } else { at(ExprKind::Logic { and: true, ops, operands: conditions }, s) };
            c.fields.push(condition_param(all));
        }
        let d = Decl::Data {
            name: id.clone(),
            params: Vec::new(),
            sort: Sort::Type(0),
            ctors: vec![c],
            derives: Vec::new(),
            refines: false,
            attrs: Vec::new(),
            span,
        };
        Some((d, s))
    }

    /// The parameter `p`, which is not ghost: how C gets it. What it has as a parameter in Vow, the
    /// conditions on it and what comes back go to the lists.
    fn param(&mut self, p: &Param, params: &mut Vec<Param>, facts: &mut Vec<Param>, got: &mut Vec<Got>) -> Option<CArg> {
        let lent = p.mult == Mult::Ref;
        let knows = params.len();
        let mut keep = |ty: Expr| params.push(Param { ty, ..p.clone() });
        let by_value = |w: &mut Self, arg: CArg| {
            if lent {
                let message = format!("expected no `ref` at `{}`, found one: C gets a value of its own", p.name.name);
                return w.refuse(p.span, message, "leave out `ref`");
            }
            Some(arg)
        };
        if let Some((t, ty)) = self.plain(&p.ty) {
            facts.extend(bounds(&p.name, &t).into_iter().map(condition_param));
            keep(ty);
            return by_value(self, CArg::Value(t));
        }
        if let Some(t) = self.handle(&p.ty) {
            if let (CType::Handle { maybe: true, .. }, true) = (&t, lent) {
                return self.refuse(
                    p.span,
                    format!("expected a value that is there, found `{}`, which may be missing and is lent", p.name.name),
                    "lend the value inside, and declare the function again with `c.null` for the case without one",
                );
            }
            keep(p.ty.clone());
            return Some(passed(t, lent));
        }
        if let Some((maybe, ty)) = self.text(&p.ty) {
            if !lent || maybe {
                return self.refuse(
                    p.span,
                    format!("expected `ref` at `{}`, which is text that C only reads, found none", p.name.name),
                    "write `ref NAME: c.string`",
                );
            }
            keep(ty);
            return Some(CArg::Text);
        }
        if Self::is_buffer(&p.ty) {
            if !lent {
                let note = "write `ref NAME: ..` for a buffer that C reads and `NAME: c.inout(..)` for one that it writes to, which then comes back";
                return self.refuse(
                    p.span,
                    format!("expected `ref` or `c.inout` at the buffer `{}`, found neither, and C cannot free it", p.name.name),
                    note,
                );
            }
            if !self.elements(&p.ty, false) {
                return None;
            }
            keep(p.ty.clone());
            return Some(CArg::Lent);
        }
        if let ExprKind::Pi { .. } = &p.ty.kind {
            let mut ty = p.ty.clone();
            let f = self.function(&mut ty)?;
            keep(ty);
            return by_value(self, CArg::Function(Rc::new(f)));
        }
        if let ExprKind::Name(w) = &p.ty.kind {
            match w.as_str() {
                "c.null" => return by_value(self, CArg::Is(0)),
                "c.rest" => return by_value(self, CArg::Rest),
                _ => {}
            }
        }
        match applied(&p.ty) {
            Some(("c.is", [n])) => match n.kind {
                ExprKind::Int(n) => by_value(self, CArg::Is(n)),
                _ => {
                    let note = "write `c.is(5)`; for a `const`, write `NAME: c.int` and give it in the call";
                    self.refuse(n.span, "expected a literal number that C always gets, found something else", note)
                }
            },
            Some(("c.data", [t])) => {
                keep(t.clone());
                Some(passed(CType::Data, lent))
            }
            Some(("c.in", [t])) => match self.plain(t) {
                Some((c, ty)) => {
                    facts.extend(bounds(&p.name, &c).into_iter().map(condition_param));
                    keep(ty);
                    by_value(self, CArg::In(c))
                }
                None => self.refuse(
                    t.span,
                    "expected a type that C can get a pointer to, found another",
                    "`c.in` takes a number or a struct; a buffer is `ref NAME: ..`",
                ),
            },
            Some(("c.out", [t])) => {
                let (c, ty, linear) = if let Some((c, ty)) = self.plain(t) {
                    (c, ty, false)
                } else if let Some(c) = self.handle(t) {
                    (c, t.clone(), true)
                } else if let Some((maybe, ty)) = self.text(t) {
                    (CType::Text { maybe }, ty, true)
                } else {
                    let note = "`c.out` takes a number, a struct, `c.string`, or a type of an `extern \"C\" type`; a buffer that C fills is made by the caller: `c.inout(Bytes(n))`";
                    return self.refuse(t.span, "expected a type that C can fill in, found another", note);
                };
                got.push(Got { name: p.name.name.clone(), ty, linear, knows });
                by_value(self, CArg::Out(c))
            }
            Some(("c.inout", [t])) => {
                let (arg, ty, linear) = if let Some((c, ty)) = self.plain(t) {
                    facts.extend(bounds(&p.name, &c).into_iter().map(condition_param));
                    (CArg::InOut(c), ty, false)
                } else if Self::is_buffer(t) {
                    if !self.elements(t, true) {
                        return None;
                    }
                    (CArg::Buffer, t.clone(), true)
                } else if let Some(c @ CType::Handle { maybe: false, .. }) = self.handle(t) {
                    (CArg::InOut(c), t.clone(), true)
                } else {
                    return self.refuse(
                        t.span,
                        "expected a type that C can change, found another",
                        "`c.inout` takes a number, a struct, a buffer or a type of an `extern \"C\" type`",
                    );
                };
                got.push(Got { name: p.name.name.clone(), ty: ty.clone(), linear, knows });
                keep(ty);
                by_value(self, arg)
            }
            _ if Self::is_proof(&p.ty) => {
                self.diags.push(
                    Diag::new(codes::FOREIGN_PROOF, p.ty.span, format!("expected a value for C, found the proof `{}`", p.name.name))
                        .note("what the caller has to prove goes into the `where` of the declaration, or is a `ghost` parameter"),
                );
                None
            }
            _ => self.refuse(p.ty.span, format!("expected a type with a counterpart in C for `{}`, found another", p.name.name), FORMS),
        }
    }

    /// What C gives back, with the type of Vow for it; `None`: refused.
    fn result(&mut self, ret: &Expr) -> Option<Option<(CType, Expr, bool)>> {
        if matches!(&ret.kind, ExprKind::Name(n) if n == UNIT) || matches!(ret.kind, ExprKind::Global(UNIT)) {
            return Some(None);
        }
        if let Some((t, ty)) = self.plain(ret) {
            return Some(Some((t, ty, false)));
        }
        if let Some(t) = self.handle(ret) {
            return Some(Some((t, ret.clone(), true)));
        }
        if let Some((maybe, ty)) = self.text(ret) {
            return Some(Some((CType::Text { maybe }, ty, true)));
        }
        if let Some(("c.data", [t])) = applied(ret) {
            return Some(Some((CType::Data, t.clone(), true)));
        }
        if Self::is_proof(ret) {
            let d = Diag::new(codes::FOREIGN_PROOF, ret.span, "expected a value from C, found a proof, which it cannot give");
            self.diags.push(d.note("let it give a number and test that at run time: after `if 0 <= n {` it is known in the branch"));
            return None;
        }
        let note = "a result is a number (`c.int`, `c.double`, ..), `c.string`, a type declared with `extern \"C\" type`, one of these two in `option.Owned(..)` when it may be null, `c.data(T)`, `c.address` or nothing. C proves nothing: for a type with a condition, `type T = i64 where ..`, take the number and test it with `T.check(n)`";
        self.refuse(ret.span, "expected a result with a counterpart in C, found another", note)
    }

    /// A proc type, whose C side this is. The type is changed to the one of Vow.
    fn function(&mut self, ty: &mut Expr) -> Option<CFunction> {
        let (mut args, mut within) = (Vec::new(), Vec::new());
        let ret = self.called(ty, &mut args, &mut within)?;
        Some(CFunction { args, ret })
    }

    /// The parameters that are left in `t` go to `args`; the result is that of the proc.
    /// `within`: the names of the parameters before it.
    fn called(&mut self, t: &mut Expr, args: &mut Vec<CArg>, within: &mut Vec<String>) -> Option<Option<CType>> {
        if let ExprKind::Pi { binder, dom, cod } = &mut t.kind {
            let mult = binder.as_ref().map_or(Mult::Many, |(m, _)| *m);
            if !self.fresh(binder.as_ref().map(|(_, id)| id)) {
                return None;
            }
            if let Some((_, id)) = binder.as_ref().filter(|(_, id)| id.name != "_" && within.contains(&id.name)) {
                return self.refuse(id.span, twice(&id.name), TWICE);
            }
            let refused = "expected a parameter that C can give to the proc, found another";
            let note = "a parameter of a proc that C calls is a number, `ref s: c.string`, a type of an `extern \"C\" type`, `c.in(T)`, `c.data(T)` or `c.address`";
            if mult == Mult::Ghost {
                self.diags.push(Diag::new(
                    codes::FOREIGN_PROOF,
                    dom.span,
                    "expected a parameter that C can give to the proc, found a ghost one",
                ));
                return None;
            }
            let lent = mult == Mult::Ref;
            let (arg, vow) = if let (Some((c, vow)), false) = (self.plain(dom), lent) {
                (CArg::Value(c), vow)
            } else if let Some(c) = self.handle(dom).filter(|c| !lent || matches!(c, CType::Handle { maybe: false, .. })) {
                (passed(c, lent), (**dom).clone())
            } else if let (Some((false, vow)), true) = (self.text(dom), lent) {
                (CArg::Text, vow)
            } else {
                match applied(dom) {
                    Some(("c.data", [t])) => {
                        if !self.given_back(t, lent, within) {
                            return None;
                        }
                        (passed(CType::Data, lent), t.clone())
                    }
                    Some(("c.in", [t])) if !lent => match self.plain(t) {
                        Some((c, vow)) => (CArg::In(c), vow),
                        None => return self.refuse(t.span, refused, note),
                    },
                    _ => return self.refuse(dom.span, refused, note),
                }
            };
            **dom = vow;
            args.push(arg);
            within.extend(binder.as_ref().map(|(_, id)| id.name.clone()));
            return self.called(cod, args, within);
        }
        let refused = "expected a result that C can get from the proc, found another";
        let note = "the result of a proc that C calls is a number, `c.address`, `c.data(T)` or `Unit`";
        let ExprKind::Call { callee, groups } = &mut t.kind else {
            return self.refuse(t.span, "expected `proc(..) -> ..`, which is all that C can call, found something else", note);
        };
        let is_proc = matches!(callee.kind, ExprKind::Global(PROC)) || matches!(&callee.kind, ExprKind::Name(n) if n == PROC);
        let ([group], true) = (&mut groups[..], is_proc) else {
            return self.refuse(t.span, "expected `proc(..) -> ..`, which is all that C can call, found something else", note);
        };
        let Some(ret) = group.args.first_mut() else { return self.refuse(group.span, refused, note) };
        match self.result(ret)? {
            Some((CType::Struct(_) | CType::Text { .. } | CType::Handle { .. }, ..)) => self.refuse(ret.span, refused, note),
            Some((c, vow, _)) => {
                *ret = vow;
                Some(Some(c))
            }
            None => Some(None),
        }
    }

    fn procedure(
        &mut self,
        id: &Ident,
        declared: Vec<Param>,
        ret: Expr,
        (library, at_library): (String, Span),
        (symbol, at_symbol): (String, Span),
        span: Span,
    ) -> Option<Vec<Decl>> {
        let before = self.diags.len();
        let (mut params, mut facts, mut own, mut got, mut args) = (Vec::new(), Vec::new(), Vec::new(), Vec::new(), Vec::new());
        if !self.fresh(declared.iter().map(|p| &p.name)) {
            return None;
        }
        for p in &declared {
            if let Some(("c.data", [t])) = applied(&p.ty) {
                self.data.push((t.clone(), p.mult != Mult::Ref));
            }
        }
        let result = self.result(&ret).flatten();
        if let (Some((CType::Data, ..)), Some((_, [t]))) = (&result, applied(&ret)) {
            self.given_back(t, false, &[]);
        }
        for p in declared {
            if matches!(p.ty.kind, ExprKind::Condition(_)) {
                own.push(p);
            } else if p.mult == Mult::Ghost {
                params.push(p);
            } else {
                args.extend(self.param(&p, &mut params, &mut facts, &mut got));
            }
        }
        if args.iter().filter(|a| **a == CArg::Rest).count() > 1 || args.first() == Some(&CArg::Rest) {
            self.refuse::<()>(
                span,
                "expected `c.rest` once and after the first parameter, found it elsewhere",
                "the parameters after it are those of the `...` in C",
            );
        }
        if args.iter().skip_while(|a| **a != CArg::Rest).any(|a| *a == CArg::Value(CType::Float)) {
            self.refuse::<()>(
                span,
                "expected `c.double` after `c.rest`, found `c.float`",
                "C passes every `float` that stands for the `...` as a `double`",
            );
        }
        // Without a `.`: no such name is one in C, and the compiler has its own with it.
        let is_name = |s: &str| {
            !s.is_empty()
                && s.len() < 1024
                && !s.starts_with(|c: char| c.is_ascii_digit())
                && s.bytes().all(|b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'$'))
        };
        let m = message(&symbol);
        if !is_name(&symbol) && m.is_none() {
            let d = Diag::new(codes::FOREIGN_SYMBOL, at_symbol, format!("expected the name of a function of C, found `{symbol}`"));
            self.diags
                .push(d.note("a message of Objective-C is written `-[Class message:]`, or `+[Class message:]` when the class gets it"));
        }
        if library.is_empty()
            || library.len() > 200
            || !library.bytes().all(|b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'-' | b'.' | b'+'))
        {
            let d = Diag::new(codes::FOREIGN_SYMBOL, at_library, format!("expected the name of a library, found `{library}`"));
            self.diags.push(d.note("name it as a linker does (`\"sqlite3\"`), and say in `vow.pkg` which file it is: `link NAME macos \"PATH\" linux \"SONAME\"`"));
        }
        if let Some(m) = m {
            let object = matches!(
                args.first(),
                Some(
                    CArg::Value(CType::Handle { maybe: false, .. } | CType::Address)
                        | CArg::Borrowed(CType::Handle { .. })
                        | CArg::InOut(CType::Handle { .. })
                )
            );
            let given = args.len() - usize::from(!m.to_class && object);
            if !m.to_class && !object {
                self.refuse::<()>(
                    at_symbol,
                    "expected the object that gets the message as the first parameter, found something else",
                    "it is one of the types of an `extern \"C\" type`, or a `c.address`",
                );
            } else if given != m.selector.matches(':').count() && !args.contains(&CArg::Rest) && self.diags.len() == before {
                let message =
                    format!("expected {} arguments of the message `{}`, found {given}", m.selector.matches(':').count(), m.selector);
                self.refuse::<()>(at_symbol, message, "each `:` in it stands for one");
            }
        }
        if self.diags.len() > before {
            return None;
        }
        let foreign = Foreign { library: library.into(), symbol: symbol.into(), args, ret: result.as_ref().map(|r| r.0.clone()) };
        let knows = params.len();
        let mut fields: Vec<Got> = result.map(|(_, ty, linear)| Got { name: RETURNED.into(), ty, linear, knows }).into_iter().collect();
        fields.extend(got);
        let mut out = Vec::new();
        let ret = match fields.len() {
            0 => ret,
            1 => {
                let Got { mut ty, knows, .. } = fields.remove(0);
                let mut names = Moved { globals: self.globals, vis: self.vis, params: &params[..knows], outside: false, inner: Vec::new() };
                crate::walk::Pass::expr(&mut names, &mut ty);
                ty
            }
            _ => {
                let (d, ty) = self.record(id, &params, fields, span)?;
                out.push(d);
                ty
            }
        };
        params.extend(facts);
        params.extend(own);
        out.push(Decl::Extern { kind: FnKind::Proc, name: id.clone(), params, ret, lends: None, link: Link::C(Rc::new(foreign)), span });
        Some(out)
    }

    /// The type `id.Result` with one constructor for `fields`, over those of `params` that their
    /// types mention, and the type applied to these.
    ///
    /// The fields have the names of parameters, too, so in the types a parameter `n` gets the name `%n`, and a global is
    /// marked as one: what C leaves in `n` is not the `n` of a `Bytes(n)`. A type knows only the parameters in front of it:
    /// in `f(b: Bytes(n), n: c.size)` the `n` of `b` is a constant.
    fn record(&mut self, id: &Ident, params: &[Param], fields: Vec<Got>, span: Span) -> Option<(Decl, Expr)> {
        let mut used: Vec<bool> = vec![false; params.len()];
        let (globals, vis) = (self.globals, self.vis);
        let mark = |ty: &Expr, knows: usize, used: &mut Vec<bool>| {
            for n in names(ty) {
                if let Some(i) = parameter(&n, &params[..knows], globals, vis) {
                    used[i] = true;
                }
            }
        };
        fields.iter().for_each(|f| mark(&f.ty, f.knows, &mut used));
        for i in (0..params.len()).rev() {
            if used[i] {
                mark(&params[i].ty, i, &mut used);
            }
        }
        for (i, f) in fields.iter().enumerate() {
            let twice = fields[..i].iter().any(|g| g.name == f.name);
            if twice || f.name == "_" {
                return self.refuse(
                    span,
                    format!("expected a name of its own for each result of `{}`, found `{}` twice", id.name, f.name),
                    "give each parameter with `c.out` or `c.inout` a name of its own, which is not `result`",
                );
            }
        }
        let of: Vec<(usize, &Param)> = params.iter().enumerate().filter(|(i, _)| used[*i]).collect();
        let moved = |ty: &Expr, knows: usize| {
            let mut ty = ty.clone();
            crate::walk::Pass::expr(&mut Moved { globals, vis, params: &params[..knows], outside: true, inner: Vec::new() }, &mut ty);
            ty
        };
        let full = Ident { name: format!("{}.{RESULT}", id.name), span: id.span };
        let sort = if fields.iter().any(|f| f.linear) { Sort::Own } else { Sort::Type(0) };
        let place = id.span;
        let named = |n: &str| Ident { name: n.into(), span: place };
        let fields = fields
            .iter()
            .map(|f| Param { mult: Mult::Many, name: named(&f.name), span: f.ty.span, by: None, ty: moved(&f.ty, f.knows) })
            .collect();
        let ctors = vec![Ctor { name: named(GOT), fields, span: place }];
        let ty = match of.is_empty() {
            true => name(&full.name, place),
            false => {
                let args = of.iter().map(|(_, p)| name(&p.name.name, place)).collect();
                at(
                    ExprKind::Call {
                        callee: Box::new(name(&full.name, place)),
                        groups: vec![ArgGroup { args, names: Vec::new(), span: place }],
                    },
                    place,
                )
            }
        };
        let inner = |(i, p): &(usize, &Param)| {
            let name = Ident { name: format!("%{}", p.name.name), span: p.name.span };
            Param { mult: Mult::Many, name, ty: moved(&p.ty, *i), by: None, span: p.span }
        };
        let own = of.iter().map(inner).collect();
        Some((Decl::Data { name: full, params: own, sort, ctors, derives: Vec::new(), refines: false, attrs: Vec::new(), span }, ty))
    }
}

/// The one of `params` that the path `n` means, or that it starts with. The resolver has the same rule: a function or a type
/// whose name is `n` wins, a constant does not.
fn parameter(n: &str, params: &[Param], globals: &Globals, vis: Vis) -> Option<usize> {
    let first = n.split('.').next().unwrap_or(n);
    if first != n && globals.beats_variable(n, vis) {
        return None;
    }
    params.iter().rposition(|p| p.name.name == first)
}

/// Gives the names in the type of a result what they mean where its parameter stands: a parameter behind it can have the name
/// of a global.
struct Moved<'a> {
    globals: &'a Globals,
    vis: Vis<'a>,
    /// Those that the type knows.
    params: &'a [Param],
    /// In the record, whose parameters have other names.
    outside: bool,
    /// The variables that the type itself binds.
    inner: Vec<String>,
}

impl crate::walk::Pass for Moved<'_> {
    fn expr(&mut self, e: &mut Expr) {
        if let ExprKind::Name(n) = &mut e.kind {
            let first = n.split('.').next().unwrap_or(n);
            if !self.inner.iter().any(|i| i == first) && !n.starts_with('%') {
                if parameter(n, self.params, self.globals, self.vis).is_some() {
                    if self.outside {
                        *n = format!("%{n}");
                    }
                } else if self.globals.visible_kind(n, self.vis).is_some() || self.globals.is_of_constant(n, self.vis) {
                    *n = format!("%.{n}");
                }
            }
        }
        crate::walk::parts(self, e);
    }

    fn bind(&mut self, id: &mut Ident) {
        self.inner.push(id.name.clone());
    }

    fn mark(&self) -> usize {
        self.inner.len()
    }

    fn leave(&mut self, mark: usize) {
        self.inner.truncate(mark);
    }
}

fn nesting(s: &CStruct) -> u32 {
    let inner = s.fields.iter().map(|(_, t)| if let CType::Struct(s) = t { nesting(s) } else { 0 });
    1 + inner.max().unwrap_or(0)
}

/// Every name in the type `ty`, whether it means a variable or not.
fn names(ty: &Expr) -> Vec<String> {
    struct Names(Vec<String>);
    impl crate::walk::Pass for Names {
        fn expr(&mut self, e: &mut Expr) {
            if let ExprKind::Name(n) = &e.kind {
                self.0.push(n.clone());
            }
            crate::walk::parts(self, e);
        }
        fn bind(&mut self, _: &mut Ident) {}
        fn mark(&self) -> usize {
            0
        }
        fn leave(&mut self, _: usize) {}
    }
    let mut n = Names(Vec::new());
    crate::walk::Pass::expr(&mut n, &mut ty.clone());
    n.0
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The words that the declarations look for, read from this file, are those that are described.
    #[test]
    fn every_word_is_described() {
        let code = include_str!("foreign.rs").split("#[cfg(test)]").next().unwrap_or_default();
        let (before, after) = code.split_once("pub const C_WORDS").expect("the table");
        let rest = after.split_once("];").expect("its end").1;
        let mut used: Vec<&str> = [before, rest]
            .iter()
            .flat_map(|c| c.split('"').skip(1).step_by(2))
            .filter(|w| w.starts_with("c.") && !w.contains(' '))
            .collect();
        used.sort();
        used.dedup();
        let mut described: Vec<&str> = C_WORDS.iter().map(|w| w.0).collect();
        described.sort();
        assert_eq!(used, described);
    }
}
