//! The interfaces of WASI 0.2 (`wasi.wit`): the part of them that a component uses, as text and as the types of what it imports.
//! (<https://github.com/WebAssembly/component-model>: `WIT.md`, `Binary.md`, `CanonicalABI.md`.)

use crate::component::{id, name, number_of_type, outer_name, uleb, FUNC, TYPE};
use std::collections::{HashMap, HashSet};
use std::fmt::Write;

/// The declarations, from which nothing is changed but the comments.
const WASI: &str = include_str!("wasi.wit");

/// An interface with its whole name, as `wasi:io/streams@0.2.0`.
#[derive(Clone, Debug)]
pub(crate) struct Interface {
    pub path: String,
    items: Vec<Item>,
    /// Of a [`part`]: its names, each behind those that it is made of.
    order: Vec<String>,
}

#[derive(Clone, Debug)]
enum Item {
    /// Types of another interface, each with its name there and here.
    Use(String, Vec<(String, String)>),
    Type(String, Def),
    Func(Func),
}

#[derive(Clone, Debug)]
enum Def {
    Alias(Type),
    Record(Vec<(String, Type)>),
    Variant(Vec<(String, Option<Type>)>),
    Enum(Vec<String>),
    Flags(Vec<String>),
    Resource(Vec<Func>),
}

/// A method has the name that it has in a module (`[method]pollable.block`), and the resource is its first parameter.
#[derive(Clone, Debug)]
pub(crate) struct Func {
    pub name: String,
    params: Vec<(String, Type)>,
    ret: Option<Type>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum Type {
    Number(u8),
    List(Box<Type>),
    Option(Box<Type>),
    Result(Option<Box<Type>>, Option<Box<Type>>),
    Tuple(Vec<Type>),
    Borrow(String),
    Named(String),
}

/// The types that have a byte of their own.
const NUMBERS: [(&str, u8); 13] = [
    ("bool", 0x7F),
    ("s8", 0x7E),
    ("u8", 0x7D),
    ("s16", 0x7C),
    ("u16", 0x7B),
    ("s32", 0x7A),
    ("u32", 0x79),
    ("s64", 0x78),
    ("u64", 0x77),
    ("f32", 0x76),
    ("f64", 0x75),
    ("char", 0x74),
    ("string", STRING.1),
];
const STRING: (&str, u8) = ("string", 0x73);

// ----- Reading -----

struct Reader<'a> {
    rest: &'a str,
}

impl<'a> Reader<'a> {
    /// The next name or sign, or nothing at the end.
    fn peek(&mut self) -> &'a str {
        loop {
            self.rest = self.rest.trim_start();
            match self.rest.strip_prefix("//") {
                Some(rest) => self.rest = rest.split_once('\n').map_or("", |(_, r)| r),
                None => break,
            }
        }
        let rest = self.rest;
        let word = rest.find(|c: char| !(c.is_ascii_alphanumeric() || "-%".contains(c))).unwrap_or(rest.len());
        match rest {
            _ if rest.starts_with("->") => &rest[..2],
            _ if word > 0 => &rest[..word],
            _ => &rest[..rest.len().min(1)],
        }
    }

    fn next(&mut self) -> &'a str {
        let t = self.peek();
        self.rest = &self.rest[t.len()..];
        t
    }

    fn is(&mut self, t: &str) -> bool {
        let is = self.peek() == t;
        if is {
            self.next();
        }
        is
    }

    fn want(&mut self, t: &str) {
        let got = self.next();
        assert!(got == t, "wasi.wit has `{got}` for `{t}`, before {:?}", self.rest.lines().next());
    }

    fn name(&mut self) -> String {
        self.next().trim_start_matches('%').into()
    }

    /// Things with `,` between them, up to `end`.
    fn list<T>(&mut self, end: &str, mut one: impl FnMut(&mut Reader<'a>) -> T) -> Vec<T> {
        let mut all = Vec::new();
        while !self.is(end) {
            all.push(one(self));
            if !self.is(",") {
                self.want(end);
                break;
            }
        }
        all
    }

    fn named_type(&mut self) -> (String, Type) {
        let name = self.name();
        self.want(":");
        (name, self.ty())
    }

    fn ty(&mut self) -> Type {
        let word = self.next();
        if let Some((_, n)) = NUMBERS.iter().find(|(name, _)| *name == word) {
            return Type::Number(*n);
        }
        if !matches!(word, "list" | "option" | "result" | "tuple" | "borrow") {
            return Type::Named(word.trim_start_matches('%').into());
        }
        if word == "result" && self.peek() != "<" {
            return Type::Result(None, None);
        }
        self.want("<");
        if word == "borrow" {
            let name = self.name();
            self.want(">");
            return Type::Borrow(name);
        }
        let mut parts = self.list(">", |r| if r.is("_") { None } else { Some(r.ty()) }).into_iter();
        let mut part = || parts.next().flatten().map(Box::new);
        match word {
            "list" => Type::List(part().expect("a type")),
            "option" => Type::Option(part().expect("a type")),
            "result" => Type::Result(part(), part()),
            _ => Type::Tuple(parts.flatten().collect()),
        }
    }

    /// What comes behind the name of a function. `own`: the resource that it is a method of.
    fn func(&mut self, name: String, own: Option<&str>) -> Func {
        self.want(":");
        self.want("func");
        self.want("(");
        let mut params: Vec<_> = own.map(|r| ("self".into(), Type::Borrow(r.into()))).into_iter().collect();
        params.extend(self.list(")", Reader::named_type));
        let ret = self.is("->").then(|| self.ty());
        self.want(";");
        Func { name, params, ret }
    }

    fn item(&mut self, package: (&str, &str)) -> Item {
        let word = self.next();
        match word {
            "use" => {
                // Either `error.{..}` or `wasi:io/error@0.2.0.{..}`.
                let from = self.rest.find('{').expect("names");
                let path = self.rest[..from].trim().trim_end_matches('.');
                let path = if path.contains('/') { path.into() } else { format!("{}/{path}@{}", package.0, package.1) };
                self.rest = &self.rest[from + 1..];
                let names = self.list("}", |r| {
                    let there = r.name();
                    let here = if r.is("as") { r.name() } else { there.clone() };
                    (there, here)
                });
                self.want(";");
                Item::Use(path, names)
            }
            "type" => {
                let name = self.name();
                self.want("=");
                let ty = self.ty();
                self.want(";");
                Item::Type(name, Def::Alias(ty))
            }
            "record" | "variant" | "enum" | "flags" | "resource" => {
                let name = self.name();
                if word == "resource" && self.is(";") {
                    return Item::Type(name, Def::Resource(Vec::new()));
                }
                self.want("{");
                let def = match word {
                    "record" => Def::Record(self.list("}", Reader::named_type)),
                    "enum" => Def::Enum(self.list("}", Reader::name)),
                    "flags" => Def::Flags(self.list("}", Reader::name)),
                    "variant" => Def::Variant(self.list("}", |r| {
                        let name = r.name();
                        let of = r.is("(").then(|| {
                            let ty = r.ty();
                            r.want(")");
                            ty
                        });
                        (name, of)
                    })),
                    _ => {
                        let mut methods = Vec::new();
                        while !self.is("}") {
                            let method = format!("[method]{name}.{}", self.name());
                            methods.push(self.func(method, Some(&name)));
                        }
                        Def::Resource(methods)
                    }
                };
                Item::Type(name, def)
            }
            _ => Item::Func(self.func(word.trim_start_matches('%').into(), None)),
        }
    }
}

/// All interfaces, each behind those that it uses.
pub(crate) fn wasi() -> Vec<Interface> {
    let mut r = Reader { rest: WASI };
    let mut all = Vec::new();
    while r.is("package") {
        let end = r.rest.find('{').expect("a package");
        let (package, version) = r.rest[..end].trim().split_once('@').expect("a version");
        r.rest = &r.rest[end + 1..];
        while r.is("interface") {
            let path = format!("{package}/{}@{version}", r.name());
            r.want("{");
            let mut items = Vec::new();
            while !r.is("}") {
                items.push(r.item((package, version)));
            }
            all.push(Interface { path, items, order: Vec::new() });
        }
        r.want("}");
    }
    assert_eq!(r.next(), "", "wasi.wit goes on");
    all
}

// ----- The part that is used -----

fn mentions(t: &Type, out: &mut Vec<String>) {
    match t {
        Type::Number(_) => {}
        Type::List(t) | Type::Option(t) => mentions(t, out),
        Type::Result(a, b) => a.iter().chain(b).for_each(|t| mentions(t, out)),
        Type::Tuple(ts) => ts.iter().for_each(|t| mentions(t, out)),
        Type::Borrow(n) | Type::Named(n) => out.push(n.clone()),
    }
}

impl Def {
    /// The types that it is made of.
    fn mentions(&self, out: &mut Vec<String>) {
        match self {
            Def::Alias(t) => mentions(t, out),
            Def::Record(fields) => fields.iter().for_each(|(_, t)| mentions(t, out)),
            Def::Variant(cases) => cases.iter().filter_map(|(_, t)| t.as_ref()).for_each(|t| mentions(t, out)),
            Def::Enum(_) | Def::Flags(_) | Def::Resource(_) => {}
        }
    }
}

/// The types and functions that are needed, by interface and name: each behind those that it is made of, which is the order in which
/// `wit-component` writes them.
#[derive(Default)]
struct Live {
    order: Vec<(String, String)>,
    known: HashSet<(String, String)>,
}

impl Live {
    fn add(&mut self, all: &[Interface], path: &str, name: &str) {
        let key = (path.to_owned(), name.to_owned());
        if self.known.contains(&key) {
            return;
        }
        let i = all.iter().find(|i| i.path == path).unwrap_or_else(|| panic!("no interface `{path}` in wasi.wit"));
        if let Some((from, there)) = i.used(name) {
            self.add(all, from, there);
        } else {
            let mut parts = Vec::new();
            match (i.def(name), i.functions().find(|f| f.name == name)) {
                (Some(def), _) => def.mentions(&mut parts),
                (None, Some(f)) => f.mentions(&mut parts),
                (None, None) => panic!("no `{name}` in `{path}` in wasi.wit"),
            }
            parts.iter().for_each(|part| self.add(all, path, part));
        }
        self.known.insert(key.clone());
        self.order.push(key);
    }
}

/// What of the interfaces the functions `(interface, function)` need. `[resource-drop]error` needs the resource.
pub(crate) fn part(all: &[Interface], functions: &[(String, String)]) -> Vec<Interface> {
    let mut live = Live::default();
    for (path, name) in functions {
        live.add(all, path, name.strip_prefix("[resource-drop]").unwrap_or(name));
    }
    let is = |path: &str, name: &str| live.known.contains(&(path.into(), name.into()));
    let mut out = Vec::new();
    for i in all {
        let mut items = Vec::new();
        for item in &i.items {
            match item {
                Item::Use(from, list) => {
                    let list: Vec<_> = list.iter().filter(|(_, here)| is(&i.path, here)).cloned().collect();
                    if !list.is_empty() {
                        items.push(Item::Use(from.clone(), list));
                    }
                }
                Item::Type(n, Def::Resource(methods)) if is(&i.path, n) => {
                    let methods = methods.iter().filter(|f| is(&i.path, &f.name)).cloned().collect();
                    items.push(Item::Type(n.clone(), Def::Resource(methods)));
                }
                Item::Type(n, _) if is(&i.path, n) => items.push(item.clone()),
                Item::Func(f) if is(&i.path, &f.name) => items.push(item.clone()),
                _ => {}
            }
        }
        if !items.is_empty() {
            let order = live.order.iter().filter(|(path, _)| *path == i.path).map(|(_, name)| name.clone()).collect();
            out.push(Interface { path: i.path.clone(), items, order });
        }
    }
    out
}

impl Interface {
    /// Its functions, those of its resources first.
    pub(crate) fn functions(&self) -> impl Iterator<Item = &Func> {
        let methods = self.items.iter().filter_map(|i| match i {
            Item::Type(_, Def::Resource(methods)) => Some(methods),
            _ => None,
        });
        let own = self.items.iter().filter_map(|i| match i {
            Item::Func(f) => Some(f),
            _ => None,
        });
        methods.flatten().chain(own)
    }

    fn def(&self, name: &str) -> Option<&Def> {
        self.items.iter().find_map(|i| match i {
            Item::Type(n, def) if n == name => Some(def),
            _ => None,
        })
    }

    /// Where a type comes from that this has from another interface.
    fn used(&self, name: &str) -> Option<(&str, &str)> {
        self.items.iter().find_map(|i| match i {
            Item::Use(from, list) => list.iter().find(|(_, here)| here == name).map(|(there, _)| (&**from, &**there)),
            _ => None,
        })
    }
}

// ----- In WebAssembly -----

/// What the canonical ABI makes of a function: the kinds of the numbers as in `vow_backend::abi`, and what the host has to have for it.
#[derive(Debug, Default, PartialEq, Eq)]
pub(crate) struct Flat {
    pub params: String,
    pub ret: String,
    pub memory: bool,
    /// It gives back something of any size, for which the host asks for memory.
    pub realloc: bool,
    pub text: bool,
}

/// The most numbers for the parameters, before they go through memory instead.
const MOST: usize = 16;

/// The numbers that a value is. The functions here have no `f32` or `f64`, so two cases of a variant share one of the larger kind.
fn flat(all: &[Interface], at: &Interface, t: &Type, out: &mut Vec<u8>, seen: &mut Flat) {
    let cases = |of: Vec<Option<&Type>>, out: &mut Vec<u8>, seen: &mut Flat| {
        out.push(b'4');
        let mut joined: Vec<u8> = Vec::new();
        for t in of.into_iter().flatten() {
            let mut one = Vec::new();
            flat(all, at, t, &mut one, seen);
            for (i, k) in one.into_iter().enumerate() {
                match joined.get_mut(i) {
                    Some(there) => *there = k.max(*there),
                    None => joined.push(k),
                }
            }
        }
        out.extend(joined);
    };
    match t {
        Type::Number(n) if *n == STRING.1 => {
            out.extend(b"44");
            (seen.memory, seen.realloc, seen.text) = (true, true, true);
        }
        Type::Number(0x77 | 0x78) => out.push(b'8'),
        Type::Number(n) => {
            assert!(![0x75, 0x76].contains(n), "a function of WASI has a number with a point");
            out.push(b'4');
        }
        Type::Borrow(_) => out.push(b'4'),
        Type::List(t) => {
            // What is in it may be a text.
            flat(all, at, t, &mut Vec::new(), seen);
            out.extend(b"44");
            (seen.memory, seen.realloc) = (true, true);
        }
        Type::Option(t) => cases(vec![None, Some(t)], out, seen),
        Type::Result(a, b) => cases(vec![a.as_deref(), b.as_deref()], out, seen),
        Type::Tuple(ts) => ts.iter().for_each(|t| flat(all, at, t, out, seen)),
        Type::Named(name) => {
            if let Some((from, there)) = at.used(name) {
                let other = all.iter().find(|i| i.path == from).expect("the interface of a type");
                return flat(all, other, &Type::Named(there.into()), out, seen);
            }
            match at.def(name).expect("a type") {
                Def::Alias(t) => flat(all, at, t, out, seen),
                Def::Record(fields) => fields.iter().for_each(|(_, t)| flat(all, at, t, out, seen)),
                Def::Variant(list) => cases(list.iter().map(|(_, t)| t.as_ref()).collect(), out, seen),
                Def::Enum(_) | Def::Resource(_) => out.push(b'4'),
                Def::Flags(names) => {
                    assert!(names.len() <= 32, "more flags than bits");
                    out.push(b'4');
                }
            }
        }
    }
}

impl Func {
    fn mentions(&self, out: &mut Vec<String>) {
        self.params.iter().map(|(_, t)| t).chain(&self.ret).for_each(|t| mentions(t, out));
    }

    /// What it is in a module. `all` are all interfaces, and `at` is that of the function.
    pub(crate) fn flat(&self, all: &[Interface], at: &Interface) -> Flat {
        let (mut params, mut ret) = (Vec::new(), Vec::new());
        let (mut given, mut back) = (Flat::default(), Flat::default());
        self.params.iter().for_each(|(_, t)| flat(all, at, t, &mut params, &mut given));
        self.ret.iter().for_each(|t| flat(all, at, t, &mut ret, &mut back));
        let (many, large) = (params.len() > MOST, ret.len() > 1);
        if many {
            params = b"4".to_vec();
        }
        if large {
            // The place for it is one more parameter.
            params.push(b'4');
            ret.clear();
        }
        let text = |b: Vec<u8>| String::from_utf8(b).expect("kinds");
        Flat {
            params: text(params),
            ret: text(ret),
            memory: given.memory || back.memory || many || large,
            realloc: back.realloc,
            text: given.text || back.text,
        }
    }
}

// ----- As bytes -----

fn is_resource(all: &[Interface], path: &str, name: &str) -> bool {
    let i = all.iter().find(|i| i.path == path).expect("the interface of a type");
    match i.used(name) {
        Some((from, there)) => is_resource(all, from, there),
        None => matches!(i.def(name), Some(Def::Resource(_))),
    }
}

/// The types of what an instance has, in the way of `wit-component`: each type that has a name is written, and then exported under the name,
/// which is another number for it.
pub(crate) struct Encoder<'a> {
    /// The number outside of the instance of a type that comes from another interface.
    outer: &'a mut dyn FnMut(&str, &str) -> usize,
    /// The names of its types whose values are handles.
    resources: HashSet<String>,
    /// How many declarations there are, and these.
    count: usize,
    bytes: Vec<u8>,
    types: usize,
    named: HashMap<String, usize>,
    known: HashMap<Vec<u8>, usize>,
}

impl Encoder<'_> {
    /// The type of an instance that is `i`, which is one of `all`. `outer`: the number of a type that another interface has.
    pub(crate) fn instance(all: &[Interface], i: &Interface, outer: &mut dyn FnMut(&str, &str) -> usize) -> Vec<u8> {
        let mut e = Encoder {
            outer,
            resources: HashSet::new(),
            count: 0,
            bytes: Vec::new(),
            types: 0,
            named: HashMap::new(),
            known: HashMap::new(),
        };
        for name in &i.order {
            if let Some((from, there)) = i.used(name) {
                // A type outside of this one.
                let mut b = vec![2, TYPE, 2, 1];
                uleb(&mut b, (e.outer)(from, there));
                e.declare(&b);
                e.types += 1;
                e.export_type(name, Some(e.types - 1));
                if is_resource(all, from, there) {
                    e.resources.insert(name.clone());
                }
            } else if let Some(Def::Resource(_)) = i.def(name) {
                e.export_type(name, None);
                e.resources.insert(name.clone());
            } else if let Some(def) = i.def(name) {
                let at = e.def(def);
                e.export_type(name, Some(at));
            }
        }
        for f in i.functions() {
            let mut b = vec![0x40];
            uleb(&mut b, f.params.len());
            for (n, t) in &f.params {
                name(&mut b, n);
                b.extend(e.value(t));
            }
            match &f.ret {
                Some(t) => {
                    b.push(0);
                    b.extend(e.value(t));
                }
                None => b.extend([1, 0]),
            }
            let at = e.ty(b);
            let mut b = vec![4];
            b.extend(outer_name(&f.name));
            b.push(FUNC);
            uleb(&mut b, at);
            e.declare(&b);
        }
        let mut out = vec![0x42];
        uleb(&mut out, e.count);
        out.extend(e.bytes);
        out
    }

    fn declare(&mut self, b: &[u8]) {
        self.count += 1;
        self.bytes.extend_from_slice(b);
    }

    fn ty(&mut self, b: Vec<u8>) -> usize {
        if let Some(at) = self.known.get(&b) {
            return *at;
        }
        self.declare(&[&[1], &b[..]].concat());
        self.types += 1;
        self.known.insert(b, self.types - 1);
        self.types - 1
    }

    /// Exports the type with this number, or a new resource.
    fn export_type(&mut self, name: &str, same: Option<usize>) {
        let mut b = vec![4];
        b.extend(outer_name(name));
        b.push(TYPE);
        match same {
            Some(at) => {
                b.push(0);
                uleb(&mut b, at);
            }
            None => b.push(1),
        }
        self.declare(&b);
        self.named.insert(name.into(), self.types);
        self.types += 1;
    }

    fn def(&mut self, def: &Def) -> usize {
        let mut b = Vec::new();
        match def {
            Def::Alias(Type::Number(n)) => {
                // Each of these is a type of its own.
                self.declare(&[1, *n]);
                self.types += 1;
                return self.types - 1;
            }
            Def::Alias(t) => return self.number(t),
            Def::Record(fields) => {
                b.push(0x72);
                uleb(&mut b, fields.len());
                for (n, t) in fields {
                    name(&mut b, n);
                    b.extend(self.value(t));
                }
            }
            Def::Variant(cases) => {
                b.push(0x71);
                uleb(&mut b, cases.len());
                for (n, t) in cases {
                    name(&mut b, n);
                    b.extend(self.maybe(t.as_ref()));
                    b.push(0);
                }
            }
            Def::Enum(names) | Def::Flags(names) => {
                b.push(if matches!(def, Def::Enum(_)) { 0x6D } else { 0x6E });
                uleb(&mut b, names.len());
                names.iter().for_each(|n| name(&mut b, n));
            }
            Def::Resource(_) => unreachable!("a resource is no value"),
        }
        self.ty(b)
    }

    fn maybe(&mut self, t: Option<&Type>) -> Vec<u8> {
        match t {
            Some(t) => [&[1], &self.value(t)[..]].concat(),
            None => vec![0],
        }
    }

    fn value(&mut self, t: &Type) -> Vec<u8> {
        match t {
            Type::Number(n) => vec![*n],
            _ => number_of_type(self.number(t)),
        }
    }

    fn number(&mut self, t: &Type) -> usize {
        let mut b = Vec::new();
        match t {
            Type::Number(n) => b.push(*n),
            Type::Named(n) => {
                if !self.resources.contains(n) {
                    return self.named[n];
                }
                b.push(0x69);
                uleb(&mut b, self.named[n]);
            }
            Type::Borrow(n) => {
                b.push(0x68);
                uleb(&mut b, self.named[n]);
            }
            Type::List(of) | Type::Option(of) => {
                b.push(if matches!(t, Type::List(_)) { 0x70 } else { 0x6B });
                b.extend(self.value(of));
            }
            Type::Result(a, z) => {
                let (a, z) = (self.maybe(a.as_deref()), self.maybe(z.as_deref()));
                b.push(0x6A);
                b.extend(a);
                b.extend(z);
            }
            Type::Tuple(ts) => {
                b.push(0x6F);
                uleb(&mut b, ts.len());
                for t in ts {
                    b.extend(self.value(t));
                }
            }
        }
        self.ty(b)
    }
}

// ----- As text -----

/// The packages with these interfaces.
pub(crate) fn text(interfaces: &[Interface]) -> String {
    let mut out = String::new();
    let mut last = None;
    for i in interfaces {
        let (package, rest) = i.path.split_once('/').expect("a package");
        let (name, version) = rest.split_once('@').expect("a version");
        if last != Some(package) {
            if last.is_some() {
                out += "}\n";
            }
            let _ = write!(out, "\npackage {package}@{version} {{\n");
            last = Some(package);
        }
        let _ = writeln!(out, "  interface {} {{", id(name));
        for item in &i.items {
            item_text(&mut out, item, (package, version));
        }
        out += "  }\n";
    }
    if last.is_some() {
        out += "}\n";
    }
    out
}

fn item_text(out: &mut String, item: &Item, (package, version): (&str, &str)) {
    let _ = match item {
        Item::Use(from, list) => {
            let one = |(there, here): &(String, String)| if there == here { id(there) } else { format!("{} as {}", id(there), id(here)) };
            // Within a package, the name alone.
            let near = from.strip_prefix(package).and_then(|p| p.strip_prefix('/')?.strip_suffix(version)?.strip_suffix('@'));
            let from = near.map_or(from.clone(), id);
            writeln!(out, "    use {from}.{{{}}};", list.iter().map(one).collect::<Vec<_>>().join(", "))
        }
        Item::Func(f) => writeln!(out, "    {}", func_text(f)),
        Item::Type(n, Def::Alias(t)) => writeln!(out, "    type {} = {};", id(n), type_text(t)),
        Item::Type(n, Def::Resource(methods)) if methods.is_empty() => writeln!(out, "    resource {};", id(n)),
        Item::Type(n, def) => {
            let (word, lines): (_, Vec<String>) = match def {
                Def::Record(fields) => ("record", fields.iter().map(|(n, t)| format!("{}: {},", id(n), type_text(t))).collect()),
                Def::Variant(cases) => {
                    let of = |t: &Option<Type>| t.as_ref().map_or(String::new(), |t| format!("({})", type_text(t)));
                    ("variant", cases.iter().map(|(n, t)| format!("{}{},", id(n), of(t))).collect())
                }
                Def::Enum(names) => ("enum", names.iter().map(|n| format!("{},", id(n))).collect()),
                Def::Flags(names) => ("flags", names.iter().map(|n| format!("{},", id(n))).collect()),
                Def::Resource(methods) => ("resource", methods.iter().map(func_text).collect()),
                Def::Alias(_) => unreachable!("above"),
            };
            let lines: String = lines.iter().map(|l| format!("      {l}\n")).collect();
            writeln!(out, "    {word} {} {{\n{lines}    }}", id(n))
        }
    };
}

fn func_text(f: &Func) -> String {
    let (name, params) = match f.name.split_once('.') {
        // The resource itself is not written.
        Some((_, method)) => (method, &f.params[1..]),
        None => (&*f.name, &f.params[..]),
    };
    let params: Vec<String> = params.iter().map(|(n, t)| format!("{}: {}", id(n), type_text(t))).collect();
    let ret = f.ret.as_ref().map_or(String::new(), |t| format!(" -> {}", type_text(t)));
    format!("{}: func({}){ret};", id(name), params.join(", "))
}

fn type_text(t: &Type) -> String {
    let maybe = |t: &Option<Box<Type>>| t.as_ref().map_or("_".into(), |t| type_text(t));
    match t {
        Type::Number(n) => NUMBERS.iter().find(|(_, b)| b == n).expect("a type").0.into(),
        Type::List(t) => format!("list<{}>", type_text(t)),
        Type::Option(t) => format!("option<{}>", type_text(t)),
        Type::Result(None, None) => "result".into(),
        Type::Result(Some(a), None) => format!("result<{}>", type_text(a)),
        Type::Result(a, b) => format!("result<{}, {}>", maybe(a), maybe(b)),
        Type::Tuple(ts) => format!("tuple<{}>", ts.iter().map(type_text).collect::<Vec<_>>().join(", ")),
        Type::Borrow(n) => format!("borrow<{}>", id(n)),
        Type::Named(n) => id(n),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use vow_lower::component::{FUNCTIONS, LISTS};

    fn whole(name: &str) -> String {
        format!("wasi:{name}@0.2.0")
    }

    /// The numbers with which a program calls each function are those of the canonical ABI.
    #[test]
    fn functions_are_as_declared() {
        let all = wasi();
        for (module, name, params, ret) in FUNCTIONS {
            let i = all.iter().find(|i| i.path == whole(module)).unwrap_or_else(|| panic!("{module}"));
            if let Some(resource) = name.strip_prefix("[resource-drop]") {
                assert!(matches!(i.def(resource), Some(Def::Resource(_))), "{module} {resource}");
                assert_eq!((*params, *ret), ("4", ""), "{name}");
                continue;
            }
            let f = i.functions().find(|f| f.name == *name).unwrap_or_else(|| panic!("no {name} in {module}"));
            let flat = f.flat(&all, i);
            assert_eq!((*params, *ret), (&*flat.params, &*flat.ret), "{module} {name}");
            assert_eq!(LISTS.contains(name), flat.realloc, "{module} {name}");
        }
    }

    /// What is written of all interfaces is read as the same, and a part has what it names.
    #[test]
    fn text_is_read_again() {
        let all = wasi();
        let functions: Vec<_> = all.iter().flat_map(|i| i.functions().map(|f| (i.path.clone(), f.name.clone()))).collect();
        assert!(functions.len() > 100);
        let whole_text = text(&part(&all, &functions));
        let mut r = Reader { rest: &whole_text };
        let mut lines = 0;
        while !r.next().is_empty() {
            lines += 1;
        }
        assert!(lines > 1000);
        let one = part(&all, &[(whole("io/streams"), "[method]output-stream.check-write".into())]);
        assert_eq!(
            text(&one),
            "\npackage wasi:io@0.2.0 {\n  interface error {\n    resource error;\n  }\n  interface streams {\n    \
             use error.{error};\n    variant stream-error {\n      last-operation-failed(error),\n      closed,\n    }\n    \
             resource output-stream {\n      check-write: func() -> result<u64, stream-error>;\n    }\n  }\n}\n"
        );
    }
}
