//! `type T { .. } derive (free, clone, eq, cmp, hash, show, json, gen, schema)` (docs/LANGUAGE.md 5.8).
//!
//! A word stands for declarations that follow from the constructors of the type. They are written
//! here as text, which goes through the lexer, the parser, both checkers and lowering like the text
//! of a person: nothing in this module is trusted, and `vow expand` prints what it wrote. Every
//! token gets the position of the word, so that is where a diagnostic about the text points.
//!
//! What to do with a field is decided by the name at the head of its type: a type `N` has `N.eq` or
//! has it not. There is no search and no table of instances. The library keeps some of these
//! functions under other names ([`library`]). A type argument `A` becomes one more argument, the
//! function for `A`; so a derived function of a type with type parameters takes one function for
//! each of them, after its other parameters.
//!
//! A derived function is a `fn` when it can be one. It is a `proc` when a function it calls is, and
//! when the type contains itself inside another type: a `fn` would have to show that it ends. For a
//! type with type parameters there is a second one, `T.eq_with`, that takes procs.

use std::collections::{HashMap, HashSet};

use vow_core::builtins::{GlobalKind, BOOL, REFINED, REFINED_VALUE, SPECIAL_EQ};
use vow_core::{Diag, Mult, Sort, Span};

use crate::ast::{self, Attr, BinOp, Expr, ExprKind, Param, Place};
use crate::codes;
use crate::lexer::{self, Tok};
use crate::{Globals, Vis};

mod given;
mod making;
mod property;
mod wraps;
pub(crate) use given::{given, place, plain};
pub(crate) use property::property;
pub use property::CASE;

/// How the values of a parameter of a type are used.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum ParamSort {
    /// `T: Type`: a type whose values may be copied.
    Copied,
    /// `T: Own`.
    Owned,
    /// No type.
    Value,
}

/// What derived code has to know about a type: whether its values are linear, and its parameters.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct TypeInfo {
    pub linear: bool,
    pub params: Vec<ParamSort>,
    /// The parameters whose values `from_json` needs, because it tests a condition that mentions them.
    pub read_with: Vec<usize>,
    /// The constructors, where the declaration shows them.
    pub shape: Option<Shape>,
    /// The name of the type of which it is a refinement (5.11).
    pub refines: Option<String>,
}

/// What a comparison has to know about the constructors of a type.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Shape {
    /// Their names, and which fields are compared: not ghost ones and proofs, of which two are always the same.
    pub ctors: Vec<(String, Vec<bool>)>,
    /// How many refinements (5.11) are around the value of each field: one for a `Month`.
    pub layers: Vec<Vec<usize>>,
    /// Whether a field contains a value of the type itself.
    pub within: bool,
    /// Whether the word `eq` stands after the type.
    pub eq: bool,
}

fn shape(name: &str, ctors: &[ast::Ctor], derives: &[ast::Ident]) -> Shape {
    let compared = |f: &Param| f.mult != Mult::Ghost && !is_proof(&f.ty) && head(&f.ty).is_none_or(|(h, _)| h != "Unit");
    fn holds(ty: &Expr, name: &str) -> bool {
        head(ty).is_some_and(|(h, args)| h == name || args.iter().any(|a| holds(a, name)))
    }
    Shape {
        ctors: ctors.iter().map(|c| (c.name.name.clone(), c.fields.iter().map(compared).collect())).collect(),
        layers: Vec::new(),
        within: ctors.iter().flat_map(|c| &c.fields).any(|f| holds(&f.ty, name)),
        eq: derives.iter().any(|w| w.name == "eq"),
    }
}

fn param_sorts(params: &[Param]) -> Vec<ParamSort> {
    let sort = |p: &Param| match p.ty.kind {
        ExprKind::Own => ParamSort::Owned,
        ExprKind::Type(_) => ParamSort::Copied,
        _ => ParamSort::Value,
    };
    params.iter().map(sort).collect()
}

/// What is known about the type that `d` declares, if it declares one. A `fn` whose result is a
/// sort is a name for a type.
pub(crate) fn type_info(d: &ast::Decl) -> Option<(&str, TypeInfo)> {
    let (name, params, linear) = match d {
        ast::Decl::Data { name, params, sort, .. } | ast::Decl::TypeConst { name, params, sort, .. } => (name, params, *sort == Sort::Own),
        ast::Decl::Fn { name, params, ret, .. } => match ret.kind {
            ExprKind::Own => (name, params, true),
            ExprKind::Type(_) => (name, params, false),
            _ => return None,
        },
        _ => return None,
    };
    let shape = match d {
        ast::Decl::Data { ctors, derives, .. } => Some(shape(&name.name, ctors, derives)),
        _ => None,
    };
    // However it is written: the kernel takes each such type for one.
    let refines = match d {
        ast::Decl::Data { ctors, .. } => match ctors.as_slice() {
            [c] if c.name.name == REFINED => match c.fields.as_slice() {
                [value, cond] if value.name.name == REFINED_VALUE && value.mult != Mult::Ghost && cond.mult == Mult::Ghost => {
                    Some(head(&value.ty).map_or_else(String::new, |(of, _)| of.to_string()))
                }
                _ => None,
            },
            _ => None,
        },
        _ => None,
    };
    Some((&name.name, TypeInfo { linear, params: param_sorts(params), read_with: Vec::new(), shape, refines }))
}

/// [`Shape::layers`] of the type that `d` declares, where `refines` says of which type a type is a refinement.
pub(crate) fn layers(d: &ast::Decl, refines: &dyn Fn(&str) -> Option<String>) -> Vec<Vec<usize>> {
    let ast::Decl::Data { ctors, .. } = d else { return Vec::new() };
    let around = |f: &Param| std::iter::successors(head(&f.ty).and_then(|(of, _)| refines(of)), |of| refines(of)).count();
    ctors.iter().map(|c| c.fields.iter().map(around).collect()).collect()
}

/// [`TypeInfo::read_with`] of the type that `d` declares, where `known` gives that of a type declared before it.
pub(crate) fn read_with<'a>(d: &ast::Decl, known: &dyn Fn(&str) -> Option<&'a TypeInfo>) -> Vec<usize> {
    let ast::Decl::Data { name, params, ctors, refines, .. } = d else { return Vec::new() };
    let mut found: Vec<usize> = Vec::new();
    // A type that contains itself needs what it is found to need.
    loop {
        let before = found.clone();
        for ty in ctors.iter().flat_map(|c| &c.fields).map(|f| &f.ty) {
            let mut places: Vec<&Expr> = Vec::new();
            if is_proof(ty) {
                // An equation of numbers is left to `auto`, but for a refinement.
                let tested = matches!(ty.kind, ExprKind::Holds(_)) || head(ty).is_some_and(|(_, args)| condition(&args).is_some());
                places.extend((tested || *refines).then_some(ty));
            } else {
                let mut open = vec![ty];
                while let Some(ty) = open.pop() {
                    let Some((of, args)) = head(ty) else { continue };
                    let needs = if of == name.name { before.as_slice() } else { known(of).map_or(&[][..], |t| &t.read_with) };
                    places.extend(needs.iter().filter_map(|i| args.get(*i).copied()));
                    open.extend(args);
                }
            }
            for (i, p) in params.iter().enumerate() {
                let mentioned = places.iter().any(|e| crate::par::mention(e, &[p.name.name.as_str()], &|_| false).is_some());
                if mentioned && !found.contains(&i) {
                    found.push(i);
                }
            }
        }
        if found.len() == before.len() {
            return found;
        }
    }
}

/// The words, in the order in which their declarations are written: `json` and `gen` use `free`.
pub const WORDS: [&str; 9] = ["free", "clone", "eq", "cmp", "hash", "show", "json", "gen", "schema"];

/// The options that the built-in word `word` reads, each with the part that it stands behind.
pub(crate) fn options(word: &str) -> &'static [&'static str] {
    if word == "json" {
        &["ctor.rename", "field.rename", "field.omit_empty", "field.default"]
    } else {
        &[]
    }
}

/// What a refinement type has without a word, where the file sees `option.Option`.
pub(crate) const CHECK: &str = "check";

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Op {
    Free,
    Clone,
    Eq,
    Cmp,
    Hash,
    Show,
    ToJson,
    FromJson,
    Gen,
    Schema,
    /// `T.check(x)`, which a refinement type has without a word.
    Check,
}

impl Op {
    /// The last part of the name of the function.
    fn name(self) -> &'static str {
        match self {
            Op::Free => "free",
            Op::Clone => "clone",
            Op::Eq => "eq",
            Op::Cmp => "cmp",
            Op::Hash => "hash",
            Op::Show => "show",
            Op::ToJson => "to_json",
            Op::FromJson => "from_json",
            Op::Gen => "gen",
            Op::Schema => "schema",
            Op::Check => "check",
        }
    }

    /// Its arguments, as variables.
    fn operands(self) -> &'static [&'static str] {
        match self {
            Op::Eq | Op::Cmp => &["a", "b"],
            Op::FromJson => &["v"],
            Op::Gen => &["t"],
            Op::Schema => &[],
            _ => &["x"],
        }
    }

    /// The result for a value of the type `ty`.
    fn result(self, ty: &str) -> String {
        match self {
            Op::Free => "Unit".into(),
            Op::Clone => ty.into(),
            Op::Eq => "Bool".into(),
            Op::Cmp | Op::Hash => "i64".into(),
            Op::Show => "Str".into(),
            Op::ToJson | Op::Schema => "json.Value".into(),
            Op::FromJson => format!("json.As({ty})"),
            Op::Gen => format!("gen.Of({ty})"),
            Op::Check => format!("option.Option({ty})"),
        }
    }

    /// What a function for this gets instead of a value of the type: the operand is borrowed.
    fn source(self) -> Option<&'static str> {
        match self {
            Op::FromJson => Some("json.Value"),
            Op::Gen => Some("gen.Tape"),
            _ => None,
        }
    }

    /// What the function for this of a type parameter `A` is called, without the `_A`.
    fn prefix(self) -> &'static str {
        match self {
            Op::ToJson => "to",
            Op::FromJson => "from",
            _ => self.name(),
        }
    }

    /// The word that stands for it after `derive`.
    fn word(self) -> &'static str {
        if self.is_json() {
            "json"
        } else {
            self.name()
        }
    }

    /// Whether a value that may be copied needs no function for this.
    fn nothing_to_do(self) -> bool {
        matches!(self, Op::Free | Op::Clone)
    }

    fn is_json(self) -> bool {
        matches!(self, Op::ToJson | Op::FromJson)
    }
}

/// The function of the library for `op` on the type `head`, and the one that takes procs for the
/// elements, where they are not `head.op` and `head.op_with`.
fn library(head: &str, op: Op) -> Option<(String, String)> {
    let one = |n: &str| Some((n.to_string(), n.to_string()));
    let module = match head {
        "vec.Vec" => "vec",
        "list.List" => "list",
        "map.Map" => "map",
        "intmap.Map" => "intmap",
        "option.Option" => "option",
        "option.Owned" => "owned",
        "box.Box" if matches!(op, Op::Clone | Op::Eq | Op::Cmp | Op::Hash | Op::Show) => "box",
        "arc.Arc" if matches!(op, Op::Eq | Op::Cmp | Op::Hash | Op::Show) => "arc",
        "table.Table" if matches!(op, Op::Clone | Op::Show) => "table",
        _ => "",
    };
    match (head, op) {
        (_, Op::Free) => Some(vow_core::passing::free(head)),
        ("Str", Op::Clone) => one("Str.clone"),
        ("Str", Op::Eq) => one("Str.eq"),
        ("Str", Op::Cmp) => one("std.cmp_str"),
        ("Str", Op::Hash) => one("table.hash_str"),
        ("Str", Op::Show) => one("std.show_str"),
        ("Str", Op::ToJson) => one("json.of_str"),
        ("Str", Op::FromJson) => one("json.read_str"),
        ("Str", Op::Gen) => one("gen.str"),
        ("Str", Op::Schema) => one("json.schema_str"),
        ("arc.Arc", Op::Clone) => one("arc.clone"),
        ("chan.Sender", Op::Clone) => one("chan.clone_sender"),
        ("chan.Receiver", Op::Clone) => one("chan.clone_receiver"),
        ("tls.Identity", Op::Clone) => one("tls.clone_identity"),
        ("bigint.Int" | "decimal.Dec", Op::Clone | Op::Eq) | ("uuid.Uuid", Op::Eq) => one(&format!("{}.{}", module_of(head)?, op.name())),
        ("bigint.Int" | "decimal.Dec" | "semver.Version" | "uuid.Uuid" | "calendar.Moment", Op::Cmp) => {
            one(&format!("{}.compare", module_of(head)?))
        }
        _ if module.is_empty() => None,
        (_, Op::Gen) => one(&format!("gen.{module}")),
        (_, Op::ToJson) => one(&format!("json.of_{module}")),
        (_, Op::FromJson) => one(&format!("json.read_{module}")),
        (_, Op::Schema) => one(&format!("json.schema_{module}")),
        (_, Op::Hash) if !matches!(module, "box" | "arc") => Some((format!("hash.of_{module}"), format!("hash.of_{module}_with"))),
        ("option.Option" | "option.Owned", _) => None,
        _ => Some((format!("{module}.{}", op.name()), format!("{module}.{}_with", op.name()))),
    }
}

/// The module that a program imports for the name of the library `name`.
fn module_of(name: &str) -> Option<&str> {
    let module = name.split('.').next()?;
    const MODULES: [&str; 39] = [
        "arc", "box", "bigint", "calendar", "chan", "csv", "decimal", "deque", "float", "fs", "fun", "gen", "hash", "heap", "html", "http",
        "intmap", "intset", "io", "json", "list", "map", "net", "option", "ordmap", "regex", "semver", "set", "site", "table", "tls",
        "url", "uuid", "vec", "zone", "dates", "cron", "pack", "protobuf",
    ];
    MODULES.contains(&module).then_some(module)
}

/// The text for an operation on one value, or a function for it, and whether it has effects.
struct Piece {
    text: String,
    proc: bool,
}

struct Field<'a> {
    name: &'a str,
    ghost: bool,
    ty: &'a Expr,
    span: Span,
    /// Its name in JSON, as it stands in a literal.
    json: String,
    /// `@omit_empty`.
    omit: bool,
    /// The text of `e` in `@default(e)`.
    default: Option<String>,
}

struct Ctor<'a> {
    name: &'a str,
    span: Span,
    /// Its name in JSON, as it stands in a literal.
    json: String,
    fields: Vec<Field<'a>>,
}

impl Ctor<'_> {
    /// The position of the last field of the type `data` itself.
    fn last_self(&self, data: &str) -> Option<usize> {
        self.fields.iter().rposition(|f| !f.ghost && head(f.ty).is_some_and(|(h, _)| h == data))
    }

    /// Whether nothing of a value is there at run time but its constructor.
    fn is_bare(&self) -> bool {
        self.fields.iter().all(|f| f.ghost || is_proof(f.ty))
    }
}

/// The name at the head of a type and its arguments.
pub(crate) fn head(ty: &Expr) -> Option<(&str, Vec<&Expr>)> {
    match &ty.kind {
        ExprKind::Name(n) => Some((n, Vec::new())),
        ExprKind::Call { callee, groups } => match &callee.kind {
            ExprKind::Name(n) => Some((n, groups.iter().flat_map(|g| &g.args).collect())),
            _ => None,
        },
        _ => None,
    }
}

/// Whether `ty` is written as the type of a function or a proc, whose values are never linear.
fn is_function(ty: &Expr) -> bool {
    matches!(ty.kind, ExprKind::Pi { .. })
}

fn is_proof(ty: &Expr) -> bool {
    matches!(ty.kind, ExprKind::Holds(_)) || head(ty).is_some_and(|(h, _)| h == SPECIAL_EQ)
}

/// The names of the fields in the names of variables. The condition of a `where` that has none must
/// not have that of another field, `_` or whatever they are called.
fn field_names(fields: &[ast::Param]) -> Vec<String> {
    let of = |f: &ast::Param| (f.name.name != "_" || f.name.span.start != f.name.span.end).then(|| f.name.name.clone());
    let named: Vec<Option<String>> = fields.iter().map(of).collect();
    let mut free = "_where".to_string();
    while named.iter().flatten().any(|n| *n == free) {
        free.push('_');
    }
    named.into_iter().map(|n| n.unwrap_or_else(|| free.clone())).collect()
}

/// `cond` and `value` when the arguments of an `Eq` are those of `Eq(Bool, cond, value)`, with `value` written out.
fn condition<'e>(args: &[&'e Expr]) -> Option<(&'e Expr, bool)> {
    match args {
        [ty, cond, value] if head(ty).is_some_and(|(h, _)| h == "Bool") => match value.kind {
            ExprKind::Bool(b) => Some((cond, b)),
            _ => None,
        },
        _ => None,
    }
}

/// The field, the word of JSON Schema and its number that say the same as `e`, when `e` compares a field or its length with a
/// number.
fn bound(e: &Expr) -> Option<(&str, &'static str, i64)> {
    let ExprKind::Binary { ops, operands } = &e.kind else { return None };
    let ([(op, _)], [l, r]) = (&ops[..], &operands[..]) else { return None };
    let (what, n, less) = match (&l.kind, &r.kind, op) {
        (ExprKind::Int(n), _, BinOp::Le) => (r, *n, false),
        (ExprKind::Int(n), _, BinOp::Lt) => (r, n.checked_add(1)?, false),
        (ExprKind::Int(n), _, BinOp::Ge) => (r, *n, true),
        (ExprKind::Int(n), _, BinOp::Gt) => (r, n.checked_sub(1)?, true),
        (_, ExprKind::Int(n), BinOp::Le) => (l, *n, true),
        (_, ExprKind::Int(n), BinOp::Lt) => (l, n.checked_sub(1)?, true),
        (_, ExprKind::Int(n), BinOp::Ge) => (l, *n, false),
        (_, ExprKind::Int(n), BinOp::Gt) => (l, n.checked_add(1)?, false),
        _ => return None,
    };
    match head(what)? {
        (field, args) if args.is_empty() => Some((field, if less { "maximum" } else { "minimum" }, n)),
        // Of the bytes of a string: it has no more characters than that, but perhaps fewer.
        ("Str.len", args) if less || n == 1 => Some((head(args.last()?)?.0, if less { "maxLength" } else { "minLength" }, n)),
        ("vec.len", args) => Some((head(args.last()?)?.0, if less { "maxItems" } else { "minItems" }, n)),
        _ => None,
    }
}

/// `text` as a string literal.
fn quoted(text: &str) -> String {
    format!("\"{}\"", text.replace('\\', "\\\\").replace('"', "\\\"").replace('\t', " "))
}

/// Whether the name `name` occurs in `text`.
fn mentions(text: &str, name: &str) -> bool {
    let is_name = |t: &lexer::Token| matches!(&t.tok, Tok::Ident(n) if n == name);
    lexer::lex(0, text, &mut Vec::new()).iter().any(is_name)
}

/// The places in `tokens` where a name begins, that is, not behind a dot.
fn names_in(tokens: &[lexer::Token]) -> Vec<usize> {
    let begins = |k: usize| matches!(tokens[k].tok, Tok::Ident(_)) && (k == 0 || tokens[k - 1].tok != Tok::Dot);
    (0..tokens.len()).filter(|&k| begins(k)).collect()
}

/// The name in front of `tokens` with all its parts, `shop.Order`.
fn path_at(tokens: &[lexer::Token]) -> String {
    let mut path = String::new();
    for pair in tokens.chunks(2) {
        let Tok::Ident(n) = &pair[0].tok else { break };
        path += n;
        if pair.get(1).is_none_or(|t| t.tok != Tok::Dot) {
            break;
        }
        path.push('.');
    }
    path
}

/// Whether the type `name` occurs in the type `text`: `shop.Order` does not in `shop.Order.Line`.
fn has_type(text: &str, name: &str) -> bool {
    let tokens = lexer::lex(0, text, &mut Vec::new());
    names_in(&tokens).into_iter().any(|k| path_at(&tokens[k..]) == name)
}

/// The names that stand for the fields of a value.
type Names = HashMap<String, String>;

struct Gen<'a> {
    data: &'a str,
    linear: bool,
    /// It is a refinement: its text and its JSON are those of the value.
    refines: bool,
    params: Vec<(&'a str, String, ParamSort)>,
    /// The names that the type is written with, up to the first dot: its own, those of its
    /// parameters, and those in the types of its fields.
    taken: HashSet<String>,
    ctors: Vec<Ctor<'a>>,
    src: &'a str,
    globals: &'a Globals,
    vis: Vis<'a>,
    /// What [`field_paths`] gave.
    fields: &'a HashSet<String>,
    /// The function that is written, and where its word is.
    op: Op,
    word: Span,
    /// It is a proc and so are the functions it takes.
    procs: bool,
    /// It is the second one of its kind.
    with: bool,
    /// It has to be a proc after all.
    must_be_proc: bool,
    /// The loop inside the function, when it has one: its name, and what stands before and after
    /// the value in a call that starts it. The type inside itself is a call of this one, because a
    /// declaration cannot mention one that comes after it.
    start: Option<(&'static str, String, String)>,
    /// The test that this is written for, when it is not for a type (`property`).
    test: Option<&'a str>,
    diags: Vec<Diag>,
}

/// The options of a type, as `json` reads them.
struct Options<'a>(&'a [Attr]);

impl<'a> Options<'a> {
    /// `@json.name` behind `on`, or `@name`, which is for every word.
    fn find(&self, on: Place, name: &str) -> Option<&'a Attr> {
        let is = |a: &&Attr, own: bool| a.on == on && a.name.name.strip_prefix("json.").filter(|_| own).unwrap_or(&a.name.name) == name;
        self.0.iter().find(|a| is(a, true) && a.name.name != name).or_else(|| self.0.iter().find(|a| is(a, false)))
    }

    /// The name in JSON of what stands at `on` and is called `name`, as it stands between the quotes of a literal.
    fn name(&self, on: Place, name: &str) -> String {
        match self.find(on, "rename").and_then(|a| a.args.first()).map(|e| &e.kind) {
            Some(ExprKind::Str(bytes)) => bytes.iter().map(|b| escaped(*b)).collect(),
            _ => name.to_string(),
        }
    }

    /// Whether the arguments are those that `json` reads, and no two names are the same.
    fn check(&self, ctors: &'a [ast::Ctor]) -> Result<(), Vec<Diag>> {
        let refuse = |a: &Attr, what: String| Err(vec![Diag::new(codes::DERIVE_OPTION, a.span, what)]);
        let clash = |on: Vec<(Place, &str)>| {
            let names: Vec<_> = on.iter().map(|(p, n)| (self.find(*p, "rename"), self.name(*p, n))).collect();
            let twice = |(i, (a, n)): (usize, &(Option<&'a Attr>, String))| {
                a.filter(|_| names.iter().enumerate().any(|(j, (_, m))| i != j && m == n)).map(|a| (a, n.clone()))
            };
            names.iter().enumerate().find_map(twice)
        };
        let places = |i: usize, c: &'a ast::Ctor| (0..c.fields.len()).map(move |j| (Place::Field(i, j), c.fields[j].name.name.as_str()));
        let own = ctors.iter().enumerate().map(|(i, c)| (Place::Ctor(i), c.name.name.as_str()));
        for (on, _) in own.clone().chain(ctors.iter().enumerate().flat_map(|(i, c)| places(i, c))) {
            if let Some(a) = self.find(on, "rename").filter(|a| !matches!(&a.args[..], [Expr { kind: ExprKind::Str(_), .. }])) {
                return refuse(a, "the option `@rename` takes the name in JSON as a string: `@rename(\"name\")`".into());
            }
            if let Some(a) = self.find(on, "omit_empty").filter(|a| !a.args.is_empty()) {
                return refuse(a, "the option `@omit_empty` takes no argument".into());
            }
            if let Some(a) = self.find(on, "default").filter(|a| a.args.len() != 1) {
                return refuse(a, "the option `@default` takes one argument, the value when the member is missing".into());
            }
        }
        let fields = ctors.iter().enumerate().map(|(i, c)| places(i, c).collect());
        match std::iter::once(own.collect()).chain(fields).find_map(clash) {
            Some((a, n)) => refuse(a, format!("another one is called `{n}` in JSON, too")),
            None => Ok(()),
        }
    }
}

/// `b` as it stands between the quotes of a literal, also of one with `{..}` in it.
fn escaped(b: u8) -> String {
    match b {
        b' ' | b'!' | b'#'..=b'[' | b']'..=b'z' | b'|' | b'~' => char::from(b).to_string(),
        _ => format!("\\x{b:02x}"),
    }
}

/// `span`, which is at `on`, to the end of its options if it has some and they are `right` behind it: a comment may follow them.
fn behind(attrs: &[Attr], on: Place, right: bool, span: Span) -> Span {
    let end = attrs.iter().filter(|a| right && a.on == on).map(|a| a.span.end).fold(span.end, u32::max);
    Span { end, ..span }
}

/// The paths `x.f` in the fields of the type `d` that no global has as its name before `d` is declared. If `x` is a field, they read a
/// field of it, and still do so when `d` has a constructor `x.f` or a word of its `derive` has made a function with that name.
pub(crate) fn field_paths(d: &ast::Decl, src: &str, globals: &Globals, vis: Vis) -> HashSet<String> {
    let ast::Decl::Data { ctors, .. } = d else { return HashSet::new() };
    let mut paths = Vec::new();
    ctors.iter().flat_map(|c| &c.fields).for_each(|f| crate::made::names_in(src, f.ty.span, &mut paths));
    paths.into_iter().filter(|p| p.contains('.') && !globals.beats_variable(p, vis)).collect()
}

/// The declarations for `word`, one of [`WORDS`], of the type `d` with the source text `src`. `fields`: what [`field_paths`] gave.
pub(crate) fn expand(
    d: &ast::Decl,
    word: &ast::Ident,
    fields: &HashSet<String>,
    src: &str,
    globals: &Globals,
    vis: Vis,
) -> Result<String, Vec<Diag>> {
    let (word, span) = (word.name.as_str(), word.span);
    let ast::Decl::Data { name, params, sort, ctors, refines, attrs, .. } = d else { return Ok(String::new()) };
    // A schema is that of the text that `json` writes. `json` reads the options of both, and without it nobody does.
    let options = Options(if matches!(word, "json" | "schema") { attrs } else { &[] });
    if word == "json" {
        options.check(ctors)?;
    }
    let slice = |s: Span| src.get(s.start as usize..s.end as usize).unwrap_or("").to_string();
    let mut taken = HashSet::from([name.name.split('.').next().unwrap_or_default().to_string()]);
    taken.extend(params.iter().map(|p| p.name.name.clone()));
    let given = options.0.iter().flat_map(|a| &a.args);
    for ty in params.iter().map(|p| &p.ty).chain(ctors.iter().flat_map(|c| c.fields.iter().map(|f| &f.ty))).chain(given) {
        let mut after_dot = false;
        for t in lexer::lex(0, &slice(ty.span), &mut Vec::new()) {
            if let (Tok::Ident(n), false) = (&t.tok, after_dot) {
                taken.insert(n.to_string());
            }
            after_dot = t.tok == Tok::Dot;
        }
    }
    let named: Vec<Vec<String>> = ctors.iter().map(|c| field_names(&c.fields)).collect();
    let mut g = Gen {
        data: &name.name,
        linear: *sort == Sort::Own,
        refines: *refines,
        taken,
        params: params.iter().zip(param_sorts(params)).map(|(p, s)| (p.name.name.as_str(), slice(p.ty.span), s)).collect(),
        ctors: ctors
            .iter()
            .zip(&named)
            .enumerate()
            .map(|(i, (c, names))| Ctor {
                name: &c.name.name,
                span: behind(attrs, Place::Ctor(i), c.fields.is_empty(), c.name.span),
                json: options.name(Place::Ctor(i), &c.name.name),
                fields: c
                    .fields
                    .iter()
                    .zip(names)
                    .enumerate()
                    .map(|(j, (f, name))| Field {
                        name,
                        ghost: f.mult == Mult::Ghost,
                        ty: &f.ty,
                        span: behind(attrs, Place::Field(i, j), true, f.span),
                        json: options.name(Place::Field(i, j), name),
                        omit: options.find(Place::Field(i, j), "omit_empty").is_some(),
                        default: options.find(Place::Field(i, j), "default").and_then(|a| a.args.first()).map(|e| slice(e.span)),
                    })
                    .collect(),
            })
            .collect(),
        src,
        globals,
        vis,
        fields,
        op: Op::Free,
        word: span,
        procs: false,
        with: false,
        must_be_proc: false,
        start: None,
        test: None,
        diags: Vec::new(),
    };
    let ops: &[Op] = match word {
        "free" => &[Op::Free],
        "clone" => &[Op::Clone],
        "eq" => &[Op::Eq],
        "cmp" => &[Op::Cmp],
        "hash" => &[Op::Hash],
        "show" => &[Op::Show],
        "gen" => &[Op::Gen],
        "schema" => &[Op::Schema],
        CHECK => &[Op::Check],
        _ => &[Op::ToJson, Op::FromJson],
    };
    let mut out = String::new();
    for op in ops {
        out += &g.function(*op);
        if !g.diags.is_empty() {
            return Err(g.diags);
        }
    }
    Ok(out)
}

impl<'a> Gen<'a> {
    /// The function for `op`, and for a type with type parameters the one that takes procs.
    fn function(&mut self, op: Op) -> String {
        self.op = op;
        self.start = None;
        self.with = false;
        self.procs = op.is_json() || matches!(op, Op::Gen | Op::Schema);
        self.must_be_proc = false;
        let first = self.body();
        if self.must_be_proc && !self.procs {
            self.diags.clear();
            self.procs = true;
            return self.body();
        }
        let mut out = first;
        if op == Op::Eq && self.diags.is_empty() {
            out += &self.lemma().unwrap_or_default();
        }
        if !self.procs && !self.takes(op).is_empty() && self.diags.is_empty() {
            self.procs = true;
            self.with = true;
            out += &self.body();
        }
        out
    }

    /// What an error says cannot be done.
    fn cannot(&self) -> String {
        match self.test {
            Some(test) => format!("`{test}` cannot be tested"),
            None => format!("cannot derive `{}` for `{}`", self.op.name(), self.data),
        }
    }

    /// The field `f`, or the parameter of a test.
    fn field(&self, f: &Field) -> String {
        format!("{} `{}`", if self.test.is_some() { "parameter" } else { "field" }, f.name)
    }

    fn error(&mut self, code: &'static str, span: Span, message: String, note: String) {
        if self.diags.iter().all(|d| d.span != span) {
            self.diags.push(Diag::new(code, span, message).note(note));
        }
    }

    // ----- Names -----

    /// A variable that hides none of the names that the type is written with.
    fn var(&self, base: &str) -> String {
        let mut v = base.to_string();
        while self.taken.contains(&v) {
            v.push('_');
        }
        v
    }

    fn field_var(&self, operand: &str, field: &str) -> String {
        self.var(&format!("{operand}_{field}"))
    }

    fn names(&self, c: &Ctor, operand: &str) -> Names {
        c.fields.iter().map(|f| (f.name.to_string(), self.field_var(operand, f.name))).collect()
    }

    /// The text of the type `ty`, with the names of the fields before it replaced. A condition is
    /// written as the equation that it is.
    fn ty(&self, ty: &Expr, names: &Names) -> String {
        if let ExprKind::Holds(e) = &ty.kind {
            return format!("{SPECIAL_EQ}({BOOL}, {}, true)", self.ty(e, names));
        }
        wraps::written(self.src, ty, names, false, &|rest| self.is_global_path(rest))
    }

    /// Whether the name in front of `tokens` is the first part of a global such as `shop.Order`: then it does not mean the field `shop`.
    fn is_global_path(&self, tokens: &[lexer::Token]) -> bool {
        let path = path_at(tokens);
        path.contains('.') && !self.fields.contains(&path) && self.globals.beats_variable(&path, self.vis)
    }

    /// Whether the type `text` depends on the field `name`.
    fn depends(&self, text: &str, name: &str) -> bool {
        let tokens = lexer::lex(0, text, &mut Vec::new());
        names_in(&tokens).into_iter().any(|k| matches!(&tokens[k].tok, Tok::Ident(n) if n == name) && !self.is_global_path(&tokens[k..]))
    }

    /// The type itself, applied to its parameters.
    fn whole(&self) -> String {
        match self.params.is_empty() {
            true => self.data.to_string(),
            false => format!("{}({})", self.data, self.params.iter().map(|p| p.0).collect::<Vec<_>>().join(", ")),
        }
    }

    /// `ref ` in front of a parameter of a linear type that is only looked at.
    fn borrowed(&self, op: Op, linear: bool) -> &'static str {
        if linear && op != Op::Free {
            "ref "
        } else {
            ""
        }
    }

    /// The functions that one for `op` takes: name, and type with the `proc` in front.
    fn takes(&self, op: Op) -> Vec<(String, String)> {
        let mut out = Vec::new();
        for (p, _, sort) in &self.params {
            let proc = if self.procs { "proc" } else { "" };
            let mut one = |op: Op| {
                out.push((
                    self.var(&format!("{}_{p}", op.prefix())),
                    format!("{proc}{} -> {}", self.binders(op, p, *sort == ParamSort::Owned), op.result(p)),
                ));
            };
            match sort {
                ParamSort::Value => {}
                ParamSort::Copied if op.nothing_to_do() => {}
                _ if op == Op::Check => {}
                _ => one(op),
            }
            if (op.source().is_some() || op == Op::Check) && *sort == ParamSort::Owned {
                one(Op::Free);
            }
        }
        out
    }

    /// `ref a: T` and `ref b: T`.
    fn binder_list(&self, op: Op, ty: &str, linear: bool) -> Vec<String> {
        let of = op.source().unwrap_or(ty);
        let by = self.borrowed(op, linear || op.source().is_some());
        op.operands().iter().map(|x| format!("{by}{}: {of}", self.var(x))).collect()
    }

    /// `(ref a: T, ref b: T)`. The type of a function has a parameter, also where there is nothing to give.
    fn binders(&self, op: Op, ty: &str, linear: bool) -> String {
        if op == Op::Schema {
            return format!("({}: Unit)", self.var("u"));
        }
        format!("({})", self.binder_list(op, ty, linear).join(", "))
    }

    /// `fn T.name(ghost A: Own, FIRST, clone_A: ..) -> RET {\n`.
    fn header(&self, name: &str, first: &[String], ret: &str) -> String {
        // A generator tests what the type says of its parameters, so it needs their values.
        // Reading JSON tests the conditions of the fields, too.
        let read_with = self.globals.type_info(self.data, self.vis).map_or(&[][..], |t| &t.read_with);
        let there = |i: usize, sort: ParamSort| match self.op {
            Op::Gen | Op::Check => sort == ParamSort::Value,
            Op::FromJson => sort == ParamSort::Value && read_with.contains(&i),
            _ => false,
        };
        let ghosts =
            self.params.iter().enumerate().map(|(i, (p, ty, sort))| format!("{}{p}: {ty}", if there(i, *sort) { "" } else { "ghost " }));
        let functions = self.takes(self.op).into_iter().map(|(n, ty)| format!("{n}: {ty}"));
        let all: Vec<String> = ghosts.chain(first.iter().cloned()).chain(functions).collect();
        format!("{} {}.{name}{}({}) -> {ret} {{\n", if self.procs { "proc" } else { "fn" }, self.data, self.suffix(), all.join(", "))
    }

    fn suffix(&self) -> &'static str {
        if self.with {
            "_with"
        } else {
            ""
        }
    }

    /// A call of the function `name` of this type with `operands`.
    fn own_call(&self, name: &str, operands: &[&str]) -> String {
        let args = self.params.iter().map(|p| p.0.to_string()).chain(operands.iter().map(|o| o.to_string()));
        let args: Vec<String> = args.chain(self.takes(self.op).into_iter().map(|(n, _)| n)).collect();
        format!("{}.{name}{}({})", self.data, self.suffix(), args.join(", "))
    }

    /// `T.c(A, x, y)`, or `T.c`.
    fn build(&self, ty: &str, c: &str, fields: &[String]) -> String {
        let args: Vec<String> = self.params.iter().map(|p| p.0.to_string()).chain(fields.iter().cloned()).collect();
        match args.is_empty() {
            true => format!("{ty}.{c}"),
            false => format!("{ty}.{c}({})", args.join(", ")),
        }
    }

    /// The pattern for `c` with a variable for each field that `used` holds of.
    fn pattern(&self, c: &Ctor, operand: &str, used: impl Fn(usize, &Field) -> bool) -> String {
        if c.fields.is_empty() {
            return c.name.to_string();
        }
        let binder = |(i, f): (usize, &Field)| if used(i, f) { self.field_var(operand, f.name) } else { "_".into() };
        format!("{}({})", c.name, c.fields.iter().enumerate().map(binder).collect::<Vec<_>>().join(", "))
    }

    // ----- One value -----

    fn is_linear(&self, ty: &Expr) -> bool {
        let Some((h, _)) = head(ty) else { return false };
        match self.params.iter().find(|p| p.0 == h) {
            Some((_, _, sort)) => *sort == ParamSort::Owned,
            None if h == self.data => self.linear,
            None => self.globals.type_info(h, self.vis).is_some_and(|i| i.linear),
        }
    }

    /// Whether the file sees something of the module `m`, so that it has imported it.
    fn sees_module(&self, m: &str) -> bool {
        self.globals.visible_names(self.vis).any(|n| n.split_once('.').is_some_and(|(first, _)| first == m))
    }

    /// The function `name` of the library, for the field `f` or for the type itself. A program has
    /// to import its module.
    fn needed(&mut self, f: Option<&Field>, name: &str) -> Option<GlobalKind> {
        let kind = self.globals.library_kind(name, self.vis);
        if kind.is_none() {
            let who = f.map_or("it".to_string(), |f| self.field(f));
            let import = module_of(name).map_or(String::new(), |m| format!("add `import \"std/{m}.vow\";`"));
            let message = format!("{}: {who} needs `{name}`, which this file does not see", self.cannot());
            self.error(codes::DERIVE_FUNCTION, f.map_or(self.word, |f| f.span), message, import);
        }
        kind
    }

    /// `op` of a value of the type `ty` that `operands` name, for the field `f`. `None` after an error, and
    /// an empty text when there is nothing to do.
    fn apply(&mut self, op: Op, f: &Field, ty: &Expr, names: &Names, operands: &[String]) -> Option<Piece> {
        let pure = |text: String| Some(Piece { text, proc: false });
        let args = operands.join(", ");
        if is_proof(ty) {
            return pure(if op == Op::Clone { args } else { String::new() });
        }
        if op.nothing_to_do() && (is_function(ty) || !self.is_linear(ty) && head(ty).is_some()) {
            return pure(if op == Op::Clone { args } else { String::new() });
        }
        let Some((h, type_args)) = head(ty) else {
            self.error(
                codes::DERIVE_FIELD,
                f.span,
                format!("{}: the type of {} has no name", self.cannot(), self.field(f)),
                "a field with a type such as a function type has no derived functions; write the function by hand".into(),
            );
            return None;
        };
        if self.params.iter().any(|p| p.0 == h) {
            let args = if op == Op::Schema { "Unit.unit" } else { &args };
            return Some(Piece { text: format!("{}_{h}({args})", op.prefix()), proc: self.procs });
        }
        if let (Op::Gen, Some(make)) = (op, making::plain(h)) {
            self.needed(Some(f), make)?;
            return Some(Piece { text: format!("gen.Of.made({h}, {make}({args}))"), proc: true });
        }
        let (x, y) = (operands.first().cloned().unwrap_or_default(), operands.get(1).cloned().unwrap_or_default());
        // A program can have a function of its own for these, and then it is that one. `f32.eq` is the library's: see below.
        let is_own = matches!(h, "u64" | "i128" | "f32")
            && (h, op) != ("f32", Op::Eq)
            && self.globals.visible_kind(&format!("{h}.{}", op.name()), self.vis).is_some();
        let leaf = match (h, op) {
            _ if is_own => None,
            ("i64", Op::Eq) => Some(format!("{x} == {y}")),
            ("i64", Op::Cmp) => Some(format!("std.cmp_int({args})")),
            ("i64", Op::Hash) => Some(x),
            ("i64", Op::Show) => Some(format!("Str.from_i64({x})")),
            ("i64", Op::ToJson) => Some(format!("json.Value.int({x})")),
            ("i64", Op::FromJson) => Some(format!("json.read_int({x})")),
            ("i64", Op::Schema) => Some("json.schema_int()".into()),
            ("Bool", Op::Eq) => Some(format!("std.eq_bool({args})")),
            ("Bool", Op::Cmp) => Some(format!("std.cmp_bool({args})")),
            ("Bool", Op::Hash) => Some(format!("hash.of_bool({x})")),
            ("Bool", Op::Show) => Some(format!("std.show_bool({x})")),
            ("Bool", Op::ToJson) => Some(format!("json.Value.bool({x})")),
            ("Bool", Op::FromJson) => Some(format!("json.read_bool({x})")),
            ("Bool", Op::Schema) => Some("json.schema_bool()".into()),
            ("f64", Op::Eq) => Some(format!("std.eq_float({args})")),
            ("f64", Op::Cmp) => Some(format!("std.cmp_float({args})")),
            ("f64", Op::Hash) => Some(format!("hash.of_float({x})")),
            ("f64", Op::Show) => Some(format!("float.to_str({x})")),
            ("f64", Op::ToJson) => Some(format!("json.Value.num({x})")),
            ("f64", Op::FromJson) => Some(format!("json.read_num({x})")),
            ("f64", Op::Schema) => Some("json.schema_num()".into()),
            ("Unit", Op::Eq) => Some("true".into()),
            ("Unit", Op::Cmp | Op::Hash) => Some("0".into()),
            ("Unit", Op::Show) => Some("\"unit\"".into()),
            ("Unit", Op::ToJson) => Some("json.Value.null".into()),
            ("Unit", Op::FromJson) => Some(format!("json.read_unit({x})")),
            ("Unit", Op::Schema) => Some("json.schema_unit()".into()),
            // Data types of the library, whose modules know neither JSON nor hashes nor tests. An `i64` in JSON is a number, and one
            // of these a text: not every one is a `json.Value.int`.
            ("u64", Op::Hash) => Some(format!("{x}.bits")),
            ("i128", Op::Hash) => Some(format!("hash.add(hash.add(0, {x}.high), {x}.low)")),
            ("u64" | "i128", Op::ToJson) => Some(format!("json.Value.text({h}.show({x}))")),
            ("u64" | "i128", Op::FromJson) => Some(format!("json.read_digits({h}, {x}, {h}.parse)")),
            ("u64", Op::Schema) => Some("json.schema_digits(false)".into()),
            ("i128", Op::Schema) => Some("json.schema_digits(true)".into()),
            ("u64", Op::Gen) => Some(format!("gen.bits({x}, u64.of_bits)")),
            ("i128", Op::Gen) => Some(format!("gen.words({x}, i128.of_words)")),
            // `f32.eq` compares numbers, and here a NaN is equal to itself, as for an `f64`.
            ("f32", Op::Eq) => Some(format!("std.eq_float(f32.to_f64({x}), f32.to_f64({y}))")),
            ("f32", Op::Hash) => Some(format!("hash.of_float(f32.to_f64({x}))")),
            ("f32", Op::ToJson) => Some(format!("json.Value.num(f32.short({x}))")),
            ("f32", Op::FromJson) => Some(format!("json.read_num_as(f32, {x}, f32.of)")),
            ("f32", Op::Schema) => Some("json.schema_num()".into()),
            ("f32", Op::Gen) => Some(format!("gen.float_as(f32, {x}, f32.of)")),
            ("Unit", Op::Gen) => return Some(Piece { text: "gen.Of.made(Unit, Unit.unit)".into(), proc: true }),
            _ => None,
        };
        if let Some(text) = leaf {
            let callee = text.split_once('(').map(|(c, _)| c.to_string());
            let kind = match callee {
                Some(c) => self.needed(Some(f), &c)?,
                None => GlobalKind::Const,
            };
            let proc = matches!(kind, GlobalKind::Proc { .. });
            self.must_be_proc |= proc;
            return Some(Piece { text, proc });
        }
        if h == self.data && op == Op::Schema {
            self.error(
                codes::DERIVE_FIELD,
                f.span,
                format!("{}: {} contains the type itself", self.cannot(), self.field(f)),
                "the schema would have to name itself; write the function by hand".into(),
            );
            return None;
        }
        let itself = h == self.data && op == self.op;
        let (name, before, after) = self.start.clone().filter(|_| itself).unwrap_or((op.name(), String::new(), String::new()));
        let values = std::iter::once(before).chain(operands.iter().cloned()).chain([after]).filter(|v| !v.is_empty());
        let given: Vec<String> = type_args.iter().map(|a| self.ty(a, names)).chain(values).collect();
        // Elements that may be copied are not visited one by one.
        if h == "vec.Vec" && op == Op::Free && type_args.first().is_some_and(|a| !self.is_linear(a)) {
            return pure(format!("vec.drop({})", given.join(", ")));
        }
        // The functions for the type arguments, unless the function for this type wants none.
        let mut sorts = match h == self.data {
            true => self.params.iter().map(|p| p.2).collect(),
            false => self.globals.type_info(h, self.vis).map(|i| i.params.clone()).unwrap_or_default(),
        };
        if h != self.data {
            let name = library(h, op).map_or_else(|| format!("{h}.{}", op.name()), |n| n.0);
            if let Some(GlobalKind::Fn { params } | GlobalKind::Proc { params }) = self.globals.visible_kind(&name, self.vis) {
                if params as usize == given.len() {
                    sorts.clear();
                }
            }
        }
        let mut functions = Vec::new();
        let mut procs = false;
        for (arg, sort) in type_args.iter().zip(&sorts) {
            let mut one = |g: &mut Self, op: Op| {
                let p = g.func(op, f, arg, names)?;
                procs |= p.proc;
                functions.push(p.text);
                Some(())
            };
            match sort {
                ParamSort::Value => {}
                ParamSort::Copied if op.nothing_to_do() => {}
                _ => one(self, op)?,
            }
            if op.source().is_some() && *sort == ParamSort::Owned {
                one(self, Op::Free)?;
            }
        }
        let (callee, proc, takes) = if itself {
            (format!("{h}.{name}{}", self.suffix()), self.procs, true)
        } else {
            self.callee(op, f, h, procs, given.len(), functions.len())?
        };
        self.must_be_proc |= proc;
        let args: Vec<String> = given.into_iter().chain(functions.into_iter().filter(|_| takes)).collect();
        Some(Piece { text: format!("{callee}({})", args.join(", ")), proc })
    }

    /// The function for `op` of the type `h`: its name, whether it is a proc, and whether it takes the
    /// `functions` for the type arguments besides the `given` arguments.
    fn callee(&mut self, op: Op, f: &Field, h: &str, procs: bool, given: usize, functions: usize) -> Option<(String, bool, bool)> {
        let default = || (format!("{h}.{}", op.name()), format!("{h}.{}_with", op.name()));
        let (plain, with) = library(h, op).unwrap_or_else(default);
        let kind = |g: &Self, n: &str| g.globals.visible_kind(n, g.vis);
        let is_proc = |k: Option<GlobalKind>| matches!(k, Some(GlobalKind::Proc { .. }));
        let name = match procs && functions > 0 && (kind(self, &with).is_some() || !is_proc(kind(self, &plain))) {
            true => with,
            false => plain,
        };
        // `simd.f64x2.eq` compares each lane.
        let vector = matches!(h.split_once('.'), Some(("simd" | "simd32", _)));
        let known = kind(self, &name).filter(|_| !vector);
        let params = match known {
            Some(GlobalKind::Fn { params } | GlobalKind::Proc { params }) => params as usize,
            _ => {
                let (what, note) = match module_of(&name) {
                    _ if vector => (
                        "which vectors do not have: their functions work on each lane",
                        format!("write the function for `{}` by hand", self.data),
                    ),
                    Some(m) if !self.sees_module(m) => ("which this file does not see", format!("add `import \"std/{m}.vow\";`")),
                    Some(_) => ("which does not exist", format!("write the function for `{}` by hand", self.data)),
                    None if self.globals.kind(&name).is_some() => {
                        ("which this file does not see", format!("import the file that declares `{name}`"))
                    }
                    None if matches!(h, "Array" | "Bytes" | "I32s" | "I16s" | "F32s") => (
                        "which does not exist",
                        match self.test {
                            Some(_) => {
                                format!("`{h}` is built in; test with a type of your own around it, and write its functions by hand")
                            }
                            None => format!("`{h}` is built in; write the function for `{}` by hand", self.data),
                        },
                    ),
                    // The instance has a function of its own, which only operators call.
                    None if op == Op::Show && self.globals.instances.contains_key(&("std.Show".to_string(), h.to_string())) => (
                        "which does not exist",
                        format!("declare the function `{name}` and write `instance std.Show({h}) by derive`, which takes it, or write `{}.show` by hand", self.data),
                    ),
                    None => (
                        "which does not exist",
                        format!(
                            "write `{name}` before `{}`, or add `{}` to the `derive` of `{h}`",
                            self.test.unwrap_or(self.data),
                            op.word()
                        ),
                    ),
                };
                let message = format!("{}: {} needs `{name}`, {what}", self.cannot(), self.field(f));
                self.error(codes::DERIVE_FUNCTION, f.span, message, note);
                return None;
            }
        };
        if params != given && params != given + functions {
            self.error(
                codes::DERIVE_FUNCTION,
                f.span,
                format!("{}: {} needs `{name}` with {} parameters, found {params}", self.cannot(), self.field(f), given + functions),
                "the parameters are those of the type, the values, and one function for each type argument".into(),
            );
            return None;
        }
        Some((name, is_proc(known), params != given || functions == 0))
    }

    /// A function for `op` of values of the type `ty`.
    fn func(&mut self, op: Op, f: &Field, ty: &Expr, names: &Names) -> Option<Piece> {
        if head(ty).is_some_and(|(h, _)| h == self.data) {
            // A function that hands itself to another one: only a proc may.
            self.must_be_proc = true;
        }
        let operands: Vec<String> = op.operands().iter().map(|x| self.var(x)).collect();
        let p = self.apply(op, f, ty, names, &operands)?;
        let args = format!("({})", operands.join(", "));
        if op == Op::Schema {
            return Some(Piece { text: format!("proc{} => {}", self.binders(op, "", false), p.text), proc: true });
        }
        if p.text == "a == b" {
            return Some(Piece { text: "i64.eq".into(), proc: false });
        }
        if let Some(name) = p.text.strip_suffix(&args) {
            if name.chars().all(|c| c.is_alphanumeric() || matches!(c, '.' | '_')) {
                return Some(Piece { text: name.into(), proc: p.proc });
            }
        }
        let body = if p.text.is_empty() { "Unit.unit" } else { &p.text };
        let binders = self.binders(op, &self.ty(ty, names), self.is_linear(ty));
        Some(Piece { text: format!("{}{binders} => {body}", if p.proc { "proc" } else { "fn" }), proc: p.proc })
    }

    // ----- The functions -----

    fn body(&mut self) -> String {
        let ctors = std::mem::take(&mut self.ctors);
        let out = match self.op {
            Op::Free => self.free(&ctors),
            Op::Clone => self.clone(&ctors),
            Op::Eq => self.eq(&ctors),
            Op::Cmp => self.cmp(&ctors),
            Op::Hash => self.hash(&ctors),
            Op::Show => self.show(&ctors),
            Op::ToJson => self.write_json(&ctors),
            Op::FromJson => self.read_json(&ctors),
            Op::Gen => self.make(&ctors),
            Op::Schema => self.describe(&ctors),
            Op::Check => self.check(&ctors),
        };
        self.ctors = ctors;
        out
    }

    /// The parameters for the operands of the function itself.
    fn first(&self) -> Vec<String> {
        self.binder_list(self.op, &self.whole(), self.linear)
    }

    fn one(&mut self, op: Op, f: &Field, names: &Names, operands: &[&str]) -> Piece {
        let operands: Vec<String> = operands.iter().map(|o| self.field_var(o, f.name)).collect();
        self.apply(op, f, f.ty, names, &operands).unwrap_or(Piece { text: String::new(), proc: false })
    }

    fn free(&mut self, ctors: &[Ctor]) -> String {
        let x = self.var("x");
        let mut out = self.header("free", &self.first(), "Unit");
        if !self.linear {
            return out + "  Unit.unit\n}\n";
        }
        out += &format!("  match {x} {{\n");
        for c in ctors {
            let names = self.names(c, "x");
            let mut calls: Vec<(usize, String)> = Vec::new();
            for (i, f) in c.fields.iter().enumerate().filter(|(_, f)| !f.ghost) {
                let p = self.one(Op::Free, f, &names, &["x"]);
                if !p.text.is_empty() {
                    calls.push((i, p.text));
                }
            }
            let pattern = self.pattern(c, "x", |i, _| calls.iter().any(|(j, _)| i == *j));
            // The value inside comes last, so that this is a loop.
            if let Some(at) = c.last_self(self.data).and_then(|l| calls.iter().position(|(i, _)| *i == l)) {
                let last = calls.remove(at);
                calls.push(last);
            }
            out += &match calls.len() {
                0 => format!("    {pattern} => Unit.unit,\n"),
                1 => format!("    {pattern} => {},\n", calls[0].1),
                _ => format!("    {pattern} => {{ {} }},\n", calls.iter().map(|c| c.1.as_str()).collect::<Vec<_>>().join("; ")),
            };
        }
        out + "  }\n}\n"
    }

    fn clone(&mut self, ctors: &[Ctor]) -> String {
        let (x, whole) = (self.var("x"), self.whole());
        // `T.cons(clone(x), T.clone(rest))` is a loop (LANGUAGE.md 9.1) when what stands behind the
        // last value inside of the value is there before: then the others get names first.
        let mut out = self.header("clone", &self.first(), &whole) + &format!("  match {x} {{\n");
        for c in ctors {
            let names = self.names(c, "x");
            let last = c.last_self(self.data);
            let (mut fields, mut plain) = (Vec::new(), Vec::new());
            for f in &c.fields {
                let var = self.field_var("x", f.name);
                fields.push(if f.ghost { var.clone() } else { self.one(Op::Clone, f, &names, &["x"]).text });
                plain.push(fields[fields.len() - 1] == var);
            }
            let mut before = String::new();
            if last.is_some_and(|l| plain[l + 1..].contains(&false)) {
                for i in (0..fields.len()).filter(|i| Some(*i) != last && !plain[*i]) {
                    let copy = self.field_var("y", c.fields[i].name);
                    before += &format!("let {copy} = {}; ", std::mem::replace(&mut fields[i], copy.clone()));
                }
            }
            let made = self.build(self.data, c.name, &fields);
            let made = if before.is_empty() { made } else { format!("{{ {before}{made} }}") };
            out += &format!("    {} => {made},\n", self.pattern(c, "x", |_, _| true));
        }
        out + "  }\n}\n"
    }

    /// `match a { c(..) => match b { c(..) => SAME, _ => OTHER }, .. }`.
    fn both(&mut self, ctors: &[Ctor], other: &str, mut same: impl FnMut(&mut Self, &Ctor, &Names) -> String) -> String {
        let (a, b) = (self.var("a"), self.var("b"));
        let mut out = format!("  match {a} {{\n");
        for c in ctors {
            let names = self.names(c, "a");
            let body = same(self, c, &names);
            let used = |operand: &'static str| {
                let var = |f: &Field| self.field_var(operand, f.name);
                let used: Vec<bool> = c.fields.iter().map(|f| mentions(&body, &var(f))).collect();
                move |i: usize, _: &Field| used[i]
            };
            let rest = if ctors.len() > 1 { format!(", _ => {other}") } else { String::new() };
            out += &format!(
                "    {} => match {b} {{ {} => {body}{rest} }},\n",
                self.pattern(c, "a", used("a")),
                self.pattern(c, "b", used("b"))
            );
        }
        out + "  }\n}\n"
    }

    fn eq(&mut self, ctors: &[Ctor]) -> String {
        let out = self.header("eq", &self.first(), "Bool");
        // As the operator for a refinement compares: a law about it holds for this function too, wherever it stands.
        // The operator goes by the constructor, so a refinement that is written in full (`vow expand`) has the same one.
        let refines =
            |c: &Ctor| matches!(c.fields.as_slice(), [v, h] if c.name == REFINED && v.name == REFINED_VALUE && !v.ghost && h.ghost);
        if let Some(c) = ctors.first().filter(|c| ctors.len() == 1 && refines(c)) {
            let values = ["a", "b"].map(|x| format!("{}.{REFINED_VALUE}", self.var(x)));
            let names = self.names(c, "a");
            let same = self.apply(Op::Eq, &c.fields[0], c.fields[0].ty, &names, &values).map(|p| p.text).unwrap_or_default();
            return out + &format!("  {same}\n}}\n");
        }
        out + &self.both(ctors, "false", |g, c, names| {
            let last = c.last_self(g.data);
            let mut parts = Vec::new();
            for (i, f) in c.fields.iter().enumerate().filter(|(_, f)| !f.ghost) {
                let p = g.one(Op::Eq, f, names, &["a", "b"]).text;
                // The value inside is compared last, so that this is a loop.
                if !p.is_empty() && p != "true" {
                    parts.push((Some(i) == last, p));
                }
            }
            parts.sort_by_key(|p| p.0);
            match parts.is_empty() {
                true => "true".into(),
                false => parts.into_iter().map(|p| p.1).collect::<Vec<_>>().join(" && "),
            }
        })
    }

    fn cmp(&mut self, ctors: &[Ctor]) -> String {
        let mut out = String::new();
        let mut other = String::new();
        if ctors.len() > 1 {
            self.needed(None, "std.cmp_int");
            let tag = |g: &Self, x: &str| {
                let args: Vec<&str> = g.params.iter().map(|p| p.0).chain([x]).collect();
                format!("{}.which({})", g.data, args.join(", "))
            };
            other = format!("std.cmp_int({}, {})", tag(self, &self.var("a")), tag(self, &self.var("b")));
            if !self.with {
                let ghosts: String = self.params.iter().map(|(p, ty, _)| format!("ghost {p}: {ty}, ")).collect();
                let x = self.var("x");
                out += &format!(
                    "fn {}.which({ghosts}{}{x}: {}) -> i64 {{\n  match {x} {{\n",
                    self.data,
                    self.borrowed(Op::Cmp, self.linear),
                    self.whole()
                );
                for (i, c) in ctors.iter().enumerate() {
                    out += &format!("    {} => {i},\n", self.pattern(c, "x", |_, _| false));
                }
                out += "  }\n}\n";
            }
        }
        out += &self.header("cmp", &self.first(), "i64");
        out + &self.both(ctors, &other, |g, c, names| {
            let fields: Vec<&Field> = c.fields.iter().filter(|f| !f.ghost).collect();
            let parts: Vec<String> =
                fields.iter().map(|f| g.one(Op::Cmp, f, names, &["a", "b"]).text).filter(|p| !p.is_empty() && p != "0").collect();
            let r = g.var("r");
            parts
                .into_iter()
                .rev()
                .reduce(|rest, p| format!("{{ let {r} = {p}; if {r} == 0 {{ {rest} }} else {{ {r} }} }}"))
                .unwrap_or_else(|| "0".into())
        })
    }

    fn hash(&mut self, ctors: &[Ctor]) -> String {
        let (x, h) = (self.var("x"), self.var("h"));
        self.needed(None, "hash.add");
        let chain = ctors.iter().any(|c| c.last_self(self.data).is_some());
        self.start = chain.then(|| ("hash_onto", "0".to_string(), String::new()));
        let mut arms = String::new();
        for (n, c) in ctors.iter().enumerate() {
            let names = self.names(c, "x");
            let last = c.last_self(self.data);
            let mut steps = Vec::new();
            for (i, f) in c.fields.iter().enumerate().filter(|(i, f)| !f.ghost && Some(*i) != last) {
                let p = self.one(Op::Hash, f, &names, &["x"]).text;
                if !p.is_empty() && p != "0" {
                    steps.push((i, format!("let {h} = hash.add({h}, {p}); ")));
                }
            }
            let text: String = steps.iter().map(|s| s.1.as_str()).collect();
            let pattern = self.pattern(c, "x", |i, _| Some(i) == last || steps.iter().any(|s| s.0 == i));
            let start = if chain { format!("hash.add({h}, {n})") } else { n.to_string() };
            let end = match last {
                Some(l) => self.own_call("hash_onto", &[&h, &self.field_var("x", c.fields[l].name)]),
                None => h.clone(),
            };
            arms += &format!("    {pattern} => {{ let {h} = {start}; {text}{end} }},\n");
        }
        let first = self.first();
        if !chain {
            return self.header("hash", &first, "i64") + &format!("  match {x} {{\n{arms}  }}\n}}\n");
        }
        let onto: Vec<String> = [format!("{h}: i64")].into_iter().chain(first.iter().cloned()).collect();
        let out = self.header("hash_onto", &onto, "i64") + &format!("  match {x} {{\n{arms}  }}\n}}\n");
        out + &self.header("hash", &first, "i64") + &format!("  {}\n}}\n", self.own_call("hash_onto", &["0", &x]))
    }

    fn show(&mut self, ctors: &[Ctor]) -> String {
        let (x, out_var, open) = (self.var("x"), self.var("out"), self.var("open"));
        self.needed(None, "std.append");
        if let (true, [c]) = (self.refines, ctors) {
            let names = self.names(c, "x");
            let p = self.one(Op::Show, &c.fields[0], &names, &["x"]).text;
            let pattern = self.pattern(c, "x", |i, _| i == 0);
            return self.header("show", &self.first(), "Str") + &format!("  match {x} {{ {pattern} => std.append(\"\", {p}) }}\n}}\n");
        }
        // Only a last field can be the rest of a loop, which then writes the `)` of all.
        let tail = |g: &Self, c: &Ctor| c.last_self(g.data).filter(|l| c.fields[l + 1..].iter().all(|f| f.ghost || is_proof(f.ty)));
        let chain = ctors.iter().any(|c| tail(self, c).is_some());
        self.start = chain.then(|| ("show_onto", "\"\"".to_string(), "0".to_string()));
        let mut arms = String::new();
        for c in ctors {
            let names = self.names(c, "x");
            let last = tail(self, c);
            let mut text = String::new();
            let mut used = Vec::new();
            for (i, f) in c.fields.iter().enumerate().filter(|(_, f)| !f.ghost && !is_proof(f.ty)) {
                if !used.is_empty() {
                    text += &format!("let {out_var} = Str.concat({out_var}, \", \"); ");
                }
                used.push(i);
                if Some(i) != last {
                    let p = self.one(Op::Show, f, &names, &["x"]).text;
                    text += &format!("let {out_var} = std.append({out_var}, {p}); ");
                }
            }
            let pattern =
                self.pattern(c, "x", |i, f| used.contains(&i) && mentions(&text, &self.field_var("x", f.name)) || Some(i) == last);
            let name = if c.is_bare() { c.name.to_string() } else { format!("{}(", c.name) };
            arms += &match (chain, last) {
                (false, _) if c.is_bare() => format!("    {pattern} => \"{name}\",\n"),
                (false, _) => format!("    {pattern} => {{ let {out_var} = \"{name}\"; {text}Str.push({out_var}, ')') }},\n"),
                (true, Some(l)) => {
                    let rest = self.own_call("show_onto", &[&out_var, &self.field_var("x", c.fields[l].name), &format!("{open} +% 1")]);
                    format!("    {pattern} => {{ let {out_var} = Str.concat({out_var}, \"{name}\"); {text}{rest} }},\n")
                }
                (true, None) => {
                    let more = if c.is_bare() { "" } else { " +% 1" };
                    format!("    {pattern} => {{ let {out_var} = Str.concat({out_var}, \"{name}\"); {text}std.close({out_var}, {open}{more}) }},\n")
                }
            };
        }
        let first = self.first();
        if !chain {
            return self.header("show", &first, "Str") + &format!("  match {x} {{\n{arms}  }}\n}}\n");
        }
        let onto: Vec<String> =
            [format!("{out_var}: Str")].into_iter().chain(first.iter().cloned()).chain([format!("{open}: i64")]).collect();
        let out = self.header("show_onto", &onto, "Str") + &format!("  match {x} {{\n{arms}  }}\n}}\n");
        out + &self.header("show", &first, "Str") + &format!("  {}\n}}\n", self.own_call("show_onto", &["\"\"", &x, "0"]))
    }

    // ----- JSON -----

    fn write_json(&mut self, ctors: &[Ctor]) -> String {
        let (x, v) = (self.var("x"), self.var("v"));
        self.needed(None, "json.put");
        if let (true, [c]) = (self.refines, ctors) {
            let names = self.names(c, "x");
            let p = self.one(Op::ToJson, &c.fields[0], &names, &["x"]).text;
            let pattern = self.pattern(c, "x", |i, _| i == 0);
            return self.header("to_json", &self.first(), "json.Value") + &format!("  match {x} {{ {pattern} => {p} }}\n}}\n");
        }
        let mut arms = String::new();
        for c in ctors {
            let names = self.names(c, "x");
            let mut text = format!("let {v} = json.object(); ");
            for f in c.fields.iter().filter(|f| !f.ghost && !is_proof(f.ty)) {
                let p = self.one(Op::ToJson, f, &names, &["x"]).text;
                let put = if f.omit { "json.put_full" } else { "json.put" };
                text += &format!("let {v} = {put}({v}, \"{}\", {p}); ", f.json);
            }
            let pattern = self.pattern(c, "x", |_, f| mentions(&text, &self.field_var("x", f.name)));
            arms += &match (ctors.len(), c.is_bare()) {
                (1, _) => format!("    {pattern} => {{ {text}{v} }},\n"),
                (_, true) => format!("    {pattern} => json.Value.text(\"{}\"),\n", c.json),
                _ => format!("    {pattern} => {{ {text}json.put(json.object(), \"{}\", {v}) }},\n", c.json),
            };
        }
        self.header("to_json", &self.first(), "json.Value") + &format!("  match {x} {{\n{arms}  }}\n}}\n")
    }

    fn read_json(&mut self, ctors: &[Ctor]) -> String {
        let (v, whole) = (self.var("v"), self.whole());
        let result = Op::FromJson.result(&whole);
        let first = self.first();
        if let (true, [c]) = (self.refines, ctors) {
            let (names, why, value) = (Names::new(), self.var("why"), self.field_var("x", c.fields[0].name));
            let read = self
                .apply(Op::FromJson, &c.fields[0], c.fields[0].ty, &names, std::slice::from_ref(&v))
                .map(|p| p.text)
                .unwrap_or_default();
            let error = format!("json.As.error({whole}, {why})");
            let rest = self.tested_value(c, &format!("json.As.ok({whole}, "), |shown| {
                format!("json.As.error({whole}, \"this does not hold: {shown}\")")
            });
            let text = format!("  let ok({value}) = {read} else {{ error({why}) => {error} }};\n  {rest}");
            return self.header("from_json", &first, &result) + &format!("{text}\n}}\n");
        }
        if let [c] = ctors {
            let text = self.read(c, 0, &mut Vec::new(), &mut Names::new());
            return self.header("from_json", &first, &result) + &format!("{text}\n}}\n");
        }
        let mut text = format!("json.As.error({whole}, \"no constructor of `{}` is here\")", self.data);
        for c in ctors.iter().rev() {
            text = if c.fields.is_empty() {
                format!(
                    "if json.is_text({v}, \"{}\") {{ json.As.ok({whole}, {}) }}\n  else {{ {text} }}",
                    c.json,
                    self.build(self.data, c.name, &[])
                )
            } else {
                let read = self.read(c, 0, &mut Vec::new(), &mut Names::new());
                format!("if json.has({v}, \"{0}\") {{ json.field({whole}, {v}, \"{0}\", proc(ref {v}: json.Value) => {{\n{read}\n  }}) }}\n  else {{ {text} }}", c.json)
            };
        }
        self.header("from_json", &first, &result) + &format!("  {text}\n}}\n")
    }

    /// Reads the fields of `c` from the `i`-th on, from JSON or from a tape, and builds the value.
    /// `held` frees what was read before.
    fn read(&mut self, c: &Ctor, i: usize, held: &mut Vec<String>, names: &mut Names) -> String {
        let (v, whole, why) = (self.var("v"), self.whole(), self.var("why"));
        let making = self.op == Op::Gen;
        let failed = |held: &[String], why: &str| {
            let frees: String = held.iter().map(|h| format!("{h}; ")).collect();
            match making {
                true => format!("{{ {frees}gen.Of.refused({whole}) }}"),
                false => format!("{{ {frees}json.As.error({whole}, {why}) }}"),
            }
        };
        let Some(f) = c.fields.get(i) else {
            let fields: Vec<String> =
                c.fields.iter().map(|f| if f.ghost || is_proof(f.ty) { "auto".into() } else { self.field_var("x", f.name) }).collect();
            return format!("  {}({whole}, {})", if making { "gen.Of.made" } else { "json.As.ok" }, self.build(self.data, c.name, &fields));
        };
        if f.ghost || is_proof(f.ty) {
            if !is_proof(f.ty) {
                self.error(
                    codes::DERIVE_PROOF,
                    f.span,
                    format!("{}: the ghost field `{}` is no equation that `auto` could prove", self.cannot(), f.name),
                    match making {
                        true => format!("random choices bring no proofs; write `{}.gen` by hand", self.data),
                        false => "JSON text brings no proofs; write `to_json` and `from_json` by hand".into(),
                    },
                );
                return String::new();
            }
            // A condition is tested; `auto` then has it. Any other equation `auto` proves as it is.
            let Some((shown, value)) = self.tested(f.ty, &Names::new(), false) else { return self.read(c, i + 1, held, names) };
            let shown = shown.replace('\\', "\\\\").replace('"', "\\\"");
            let not = if value { "" } else { "not " };
            let no = failed(held, &format!("\"this does not hold: {not}{shown}\""));
            let test = self.tested(f.ty, names, true).map_or(String::new(), |t| t.0);
            let rest = self.read(c, i + 1, held, names);
            return match value {
                true => format!("  if {test} {{\n{rest}\n  }} else {no}"),
                false => format!("  if {test} {no} else {{\n{rest}\n  }}"),
            };
        }
        let var = self.field_var("x", f.name);
        let no = failed(held, &why);
        let text = if making {
            self.make_field(f, &var, names, &no)
        } else {
            let ty = self.ty(f.ty, names);
            let Some(read) = self.func(Op::FromJson, f, f.ty, names) else { return String::new() };
            let field = if f.omit { "json.field_or_empty" } else { "json.field" };
            let mut value = format!("{field}({ty}, {v}, \"{}\", {})", f.json, read.text);
            if let Some(e) = &f.default {
                value = format!("(if json.has({v}, \"{}\") {{ {value} }} else {{ json.As.ok({ty}, {e}) }})", f.json);
            }
            format!("  let ok({var}) = {value} else {{ error({why}) => {no} }};\n")
        };
        if self.is_linear(f.ty) {
            held.push(self.one(Op::Free, f, names, &["x"]).text);
        }
        names.insert(f.name.to_string(), var);
        text + &self.read(c, i + 1, held, names)
    }

    // ----- JSON Schema -----

    /// The text of the comment above what is at `span`, or behind it on its line.
    fn comment(&self, span: Span) -> Option<String> {
        let after = self.src.get(span.end as usize..)?.lines().next().unwrap_or_default();
        let behind = after.trim_start_matches([',', ')', ' ']).strip_prefix("//").map(|c| c.trim().to_string());
        let lines: Vec<String> = [self.comment_above(span), behind].into_iter().flatten().filter(|l| !l.is_empty()).collect();
        (!lines.is_empty()).then(|| lines.join(" "))
    }

    /// The comment in the lines above what is at `span`, when nothing stands before it on its own.
    fn comment_above(&self, span: Span) -> Option<String> {
        let mut above = self.src.get(..span.start as usize)?.rsplit('\n');
        if !above.next()?.trim().is_empty() {
            return None;
        }
        let mut lines: Vec<&str> = above.map_while(|l| l.trim().strip_prefix("//").map(str::trim)).collect();
        lines.reverse();
        let text = lines.join(" ").trim().to_string();
        (!text.is_empty()).then_some(text)
    }

    /// `schema` with a description, when there is one.
    fn described(schema: String, text: Option<String>) -> String {
        match text {
            Some(t) => format!("json.schema_about({schema}, {})", quoted(&t)),
            None => schema,
        }
    }

    /// The members of an object for the fields of `c`. What `where` says of a field becomes `minimum` and the like, or a part
    /// of the description.
    fn members(&mut self, c: &Ctor, text: Option<String>) -> String {
        let names = Names::new();
        let mut bounds: HashMap<String, String> = HashMap::new();
        let mut rest: Vec<String> = Vec::new();
        for f in c.fields.iter().filter(|f| f.ghost || is_proof(f.ty)) {
            let whole = match &f.ty.kind {
                ExprKind::Holds(e) => Some((&**e, true)),
                _ => head(f.ty).and_then(|(_, args)| condition(&args)),
            };
            let Some((e, value)) = whole else {
                rest.push(self.ty(f.ty, &names));
                continue;
            };
            if !value {
                rest.push(format!("!({})", self.ty(e, &names)));
                continue;
            }
            let parts = match &e.kind {
                ExprKind::Logic { and: true, operands, .. } => operands.iter().collect(),
                _ => vec![e],
            };
            for e in parts {
                match bound(e).filter(|(n, _, _)| c.fields.iter().any(|f| f.name == *n && !f.ghost)) {
                    Some((field, word, n)) => *bounds.entry(field.to_string()).or_default() += &format!(", \"{word}\", {n})"),
                    None => rest.push(self.ty(e, &names)),
                }
            }
        }
        let holds = (!rest.is_empty()).then(|| format!("It holds: {}.", rest.join(", ")));
        let text = [text, holds].into_iter().flatten().collect::<Vec<_>>().join(" ");
        let text = (!text.is_empty()).then_some(text);
        let mut out = "json.schema_fields()".to_string();
        for f in c.fields.iter().filter(|f| !f.ghost && !is_proof(f.ty)) {
            let mut schema = self.one(Op::Schema, f, &names, &[]).text;
            if let Some(b) = bounds.get(f.name) {
                schema = "json.schema_bound(".repeat(b.matches(')').count()) + &schema + b;
            }
            // The JSON of a refinement is that of its value.
            if self.refines {
                return Self::described(schema, text);
            }
            let schema = Self::described(schema, self.comment(f.span));
            let needed = !head(f.ty).is_some_and(|(h, _)| matches!(h, "option.Option" | "option.Owned"));
            let needed = needed && !f.omit && f.default.is_none();
            out = format!("json.schema_field({out}, \"{}\", {needed}, {schema})", f.json);
        }
        Self::described(format!("json.schema_object({out})"), text)
    }

    fn describe(&mut self, ctors: &[Ctor]) -> String {
        self.needed(None, "json.schema_fields");
        let start = self.header("schema", &self.first(), "json.Value");
        let first = ctors.first().and_then(|c| self.src.get(..c.span.start as usize)).unwrap_or_default();
        let place = first.rfind(&format!("type {}", self.data)).map(|at| Span { start: at as u32, end: first.len() as u32, ..self.word });
        let about = place.and_then(|at| self.comment_above(at));
        if let [c] = ctors {
            return start + &format!("  {}\n}}\n", self.members(c, about));
        }
        let one = |names: &[&str]| {
            let list = names.iter().fold("json.array()".to_string(), |l, n| format!("json.add({l}, json.Value.text(\"{n}\"))"));
            format!("json.put(json.schema_str(), \"enum\", {list})")
        };
        // Constructors that are only a name are together, unless something is said about them.
        let plain: Vec<&str> =
            ctors.iter().filter(|c| c.fields.is_empty() && self.comment(c.span).is_none()).map(|c| &c.json[..]).collect();
        let mut kinds = if plain.is_empty() { Vec::new() } else { vec![one(&plain)] };
        for c in ctors.iter().filter(|c| !plain.contains(&&c.json[..])) {
            let text = self.comment(c.span);
            kinds.push(match c.is_bare() {
                true => Self::described(one(&[&c.json[..]]), text),
                false => {
                    let inside = self.members(c, text);
                    format!("json.schema_object(json.schema_field(json.schema_fields(), \"{}\", true, {inside}))", c.json)
                }
            });
        }
        let body = match &kinds[..] {
            [k] => k.clone(),
            _ => {
                let list = kinds.iter().fold("json.array()".to_string(), |l, k| format!("json.add({l}, {k})"));
                format!("json.put(json.object(), \"anyOf\", {list})")
            }
        };
        start + &format!("  {}\n}}\n", Self::described(body, about))
    }

    // ----- Refinement types -----

    /// `Month.check(x)`: the value as one of the type when its condition is true.
    fn check(&mut self, ctors: &[Ctor]) -> String {
        let [c] = ctors else { return String::new() };
        let whole = self.whole();
        // An `Option` holds what may be copied.
        let option = if self.linear { "option.Owned" } else { "option.Option" };
        self.needed(None, &format!("{option}.some"));
        let value = self.field_var("x", c.fields[0].name);
        let first = format!("{value}: {}", self.ty(c.fields[0].ty, &Names::new()));
        let body = self.tested_value(c, &format!("{option}.some({whole}, "), |_| format!("{option}.none({whole})"));
        self.header(CHECK, &[first], &format!("{option}({whole})")) + &format!("  {body}\n}}\n")
    }

    /// `if condition { given T.of(x_self) ) } else { refused }`, where `refused` gets the text of the condition.
    fn tested_value(&mut self, c: &Ctor, given: &str, refused: impl Fn(&str) -> String) -> String {
        let (Some(f), Some(cond)) = (c.fields.first(), c.fields.get(1)) else { return String::new() };
        let var = self.field_var("x", f.name);
        let names = Names::from([(f.name.to_string(), var.clone())]);
        let Some((test, value)) = self.tested(cond.ty, &names, true) else {
            let message = format!("{}: its condition is no test that a program can make", self.cannot());
            self.error(codes::DERIVE_PROOF, cond.span, message, "a condition is a `Bool`".into());
            return String::new();
        };
        let shown = self.tested(cond.ty, &Names::new(), false).map_or(String::new(), |t| t.0).replace('\\', "\\\\").replace('"', "\\\"");
        let refused = refused(&format!("{}{shown}", if value { "" } else { "not " }));
        let free = if self.is_linear(f.ty) { self.one(Op::Free, f, &names, &["x"]).text + "; " } else { String::new() };
        let made = format!("{{ {given}{}) }}", self.build(self.data, c.name, &[var, "auto".into()]));
        let no = format!("{{ {free}{refused} }}");
        match value {
            true => format!("if {test} {made} else {no}"),
            false => format!("if {test} {no} else {made}"),
        }
    }

    // ----- The lemma of `eq` -----

    /// `T.eq_true(a, b, h) -> Eq(T, a, b)`, when all fields may be copied, none is a proof or depends
    /// on another, and equality of each is known to say that they are the same.
    fn lemma(&self) -> Option<String> {
        // Every pair of constructors has an arm of its own.
        if self.linear || self.params.iter().any(|p| p.2 != ParamSort::Value) || self.ctors.len() > 12 {
            return None;
        }
        let whole = self.whole();
        let pargs: String = self.params.iter().map(|p| format!("{}, ", p.0)).collect();
        let ghosts: String = self.params.iter().map(|(p, ty, _)| format!("ghost {p}: {ty}, ")).collect();
        let (a, b, h, y) = (self.var("a"), self.var("b"), self.var("h"), self.var("y"));
        let mut arms = String::new();
        for c in &self.ctors {
            let left: Vec<String> = c.fields.iter().map(|f| self.field_var("a", f.name)).collect();
            let right: Vec<String> = c.fields.iter().map(|f| self.field_var("b", f.name)).collect();
            let built = |fields: &[String]| self.build(self.data, c.name, fields);
            arms += &format!("    {} => match {b} {{\n", self.pattern(c, "a", |_, _| true));
            for d in &self.ctors {
                if d.name != c.name {
                    let other: Vec<String> = d.fields.iter().map(|f| self.field_var("b", f.name)).collect();
                    let goal = format!("Eq({whole}, {}, {})", built(&left), self.build(self.data, d.name, &other));
                    arms += &format!(
                        "      {} => fn(ghost {h}: Eq(Bool, false, true)) => std.impossible({goal}, {h}),\n",
                        self.pattern(d, "b", |_, _| true)
                    );
                    continue;
                }
                // One field after the other, from the last: a step rewrites field `i` where the
                // fields before it are those of `b` already.
                let mut proof = String::new();
                for (i, f) in c.fields.iter().enumerate().rev() {
                    let names: Names = Names::new();
                    let ty = self.ty(f.ty, &names);
                    if f.ghost || is_proof(f.ty) || c.fields[..i].iter().any(|g| self.depends(&ty, g.name)) {
                        return None;
                    }
                    let (l, r) = (&left[i], &right[i]);
                    let same = match head(f.ty)? {
                        ("i64", _) => "auto".to_string(),
                        ("Unit", _) => format!("std.unit_same({l}, {r})"),
                        ("Bool", _) => format!("std.eq_bool_true({l}, {r}, auto)"),
                        (n, _) if n == self.data => format!("{n}.eq_same({pargs}{l}, {r})(auto)"),
                        (n, args) => {
                            self.globals.visible_kind(&format!("{n}.eq_true"), self.vis)?;
                            let args: String = args.iter().map(|x| self.ty(x, &names) + ", ").collect();
                            format!("{n}.eq_true({args}{l}, {r}, auto)")
                        }
                    };
                    let at = |with: &str| {
                        let fields: Vec<String> = (0..left.len())
                            .map(|j| {
                                if j < i {
                                    right[j].clone()
                                } else if j == i {
                                    with.to_string()
                                } else {
                                    left[j].clone()
                                }
                            })
                            .collect();
                        built(&fields)
                    };
                    let step = format!("std.cong({ty}, {whole}, fn({y}: {ty}) => {}, {l}, {r}, {same})", at(&y));
                    proof = match proof.is_empty() {
                        true => step,
                        false => format!("std.trans({whole}, {}, {}, {}, {step}, {proof})", at(l), at(r), built(&right)),
                    };
                }
                if proof.is_empty() {
                    proof = format!("refl({whole}, {})", built(&left));
                }
                let fact = format!("Eq(Bool, {}.eq({pargs}{}, {}), true)", self.data, built(&left), built(&right));
                arms += &format!("      {} => fn(ghost {h}: {fact}) => {proof},\n", self.pattern(d, "b", |_, _| true));
            }
            arms += "    },\n";
        }
        let fact = format!("Eq(Bool, {}.eq({pargs}{a}, {b}), true)", self.data);
        Some(format!(
            "fn {0}.eq_same({ghosts}{a}: {whole}, {b}: {whole}) -> (ghost {h}: {fact}) -> Eq({whole}, {a}, {b}) {{\n  match {a} {{\n{arms}  }}\n}}\nfn {0}.eq_true({ghosts}{a}: {whole}, {b}: {whole}, ghost {h}: {fact}) -> Eq({whole}, {a}, {b}) {{ {0}.eq_same({pargs}{a}, {b})({h}) }}\n",
            self.data
        ))
    }
}
