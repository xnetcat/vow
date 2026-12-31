//! `vow build --target component` and `--target wasi2`: the module of `vow_lower::lower_component` or `lower_wasi2` inside of a component,
//! and the `.wit` file that says what this has and needs. (<https://github.com/WebAssembly/component-model>: `Binary.md`, `CanonicalABI.md`, `WIT.md`.)

use vow_lower::component::{destructor_of, Wit, WitFunc, World};

use crate::wit::{self, Encoder, Flat, Interface};
use crate::{emit_module, Checked, Target};
use std::collections::HashMap;
use vow_core::{Diag, Name};

/// A program as a component.
pub struct Component {
    /// The module inside.
    pub module: Vec<u8>,
    pub bytes: Vec<u8>,
    pub wit: String,
}

/// Builds the exports of a checked program as the component `name`. What frees the values of its resources is declared in the program
/// for that, and checked like the rest.
pub fn build(checked: &mut Checked, name: &str, options: &vow_backend::Options) -> Result<Component, Vec<Diag>> {
    if !checked.ok() {
        return Err(checked.diags.clone());
    }
    let drops = destructors(checked)?;
    let (program, world) = vow_lower::lower_component(checked.given(), name, &drops)?;
    around(emit_module(checked, &program, Target::Component, options)?, &world)
}

/// Builds a checked program with a `main` as the component `name`, which a host of WASI 0.2 runs.
pub fn build_program(checked: &Checked, name: &str, options: &vow_backend::Options) -> Result<Component, Vec<Diag>> {
    if !checked.ok() {
        return Err(checked.diags.clone());
    }
    let (program, world) = vow_lower::lower_wasi2(checked.given(), name)?;
    around(emit_module(checked, &program, Target::Wasi2, options)?, &world)
}

fn around(module: Vec<u8>, world: &World) -> Result<Component, Vec<Diag>> {
    let (imports, _) = outside(&module);
    let used: Vec<_> = imports.iter().filter(|(module, _)| module.starts_with("wasi:")).cloned().collect();
    // Those of one interface together: `wit-component` looks at them in this order.
    let first = |module: &str| used.iter().position(|(m, _)| m == module);
    let mut grouped = used.clone();
    grouped.sort_by_key(|(module, _)| first(module));
    let all = wit::wasi();
    let wasi = Wasi { part: wit::part(&all, &grouped), all };
    let bytes = encode(&module, world, &wasi);
    Ok(Component { module, bytes, wit: text(world, &wasi) })
}

/// The interfaces of WASI 0.2, and what of them the module needs.
struct Wasi {
    all: Vec<Interface>,
    part: Vec<Interface>,
}

/// Declares a proc for each resource that frees a value of it, as `?` would.
fn destructors(checked: &mut Checked) -> Result<Vec<Name>, Vec<Diag>> {
    let (mut names, mut wrong) = (Vec::new(), Vec::new());
    for (i, r) in vow_lower::resources(checked.checker.env()).into_iter().enumerate() {
        // No name of a program has a bracket.
        let name = Name::from(format!("[dtor]{i}"));
        if !checked.checker.env().is_checked(&name) {
            let made = checked.checker.env().freeing(&name, &r.ty, r.at);
            let made = made.map_err(|why| vec![no_destructor(&r, why)]).and_then(|d| {
                checked.declarations += 1;
                checked.checker.check_decl(&d).map_err(|refused| match &refused[..] {
                    // A `T.free` that takes something else. Where the kernel has it, the second checker refused it, which is no matter of types.
                    [first, ..] if !checked.checker.env().is_checked(&name) => {
                        let why = format!("what would free it does not fit: {}", first.message);
                        vec![first.notes.iter().fold(no_destructor(&r, why), |d, n| d.note(n.clone()))]
                    }
                    _ => refused,
                })
            });
            if let Err(diags) = made {
                wrong.extend(diags);
                continue;
            }
        }
        names.push(name);
    }
    if wrong.is_empty() {
        return Ok(names);
    }
    // The kernel knows the ones that only the second checker refused, so another build would not ask again.
    checked.diags.extend_from_slice(&wrong);
    Err(wrong)
}

fn no_destructor(r: &vow_lower::Resource, why: String) -> Diag {
    let msg = format!("`{}` cannot be a resource of a component: its host may drop a value at any time, and nothing would free it", r.name);
    Diag::new(vow_lower::codes::E_NOT_THERE, r.at, msg).note(why)
}

// ----- Text -----

/// The words of WIT, which are names only behind a `%`.
const WORDS: [&str; 44] = [
    "error-context",
    "map",
    "union",
    "use",
    "type",
    "func",
    "u8",
    "u16",
    "u32",
    "u64",
    "s8",
    "s16",
    "s32",
    "s64",
    "f32",
    "f64",
    "char",
    "record",
    "resource",
    "own",
    "borrow",
    "flags",
    "variant",
    "enum",
    "bool",
    "string",
    "option",
    "result",
    "future",
    "stream",
    "list",
    "as",
    "from",
    "static",
    "interface",
    "tuple",
    "world",
    "import",
    "export",
    "package",
    "constructor",
    "include",
    "with",
    "async",
];

pub(crate) fn id(name: &str) -> String {
    format!("{}{name}", if WORDS.contains(&name) { "%" } else { "" })
}

fn text(world: &World, wasi: &Wasi) -> String {
    let ty = |t: Wit| match t {
        Wit::S64 => "s64".into(),
        Wit::F64 => "f64".into(),
        Wit::Bool => "bool".into(),
        Wit::String => "string".into(),
        Wit::Outcome => "result".into(),
        Wit::Own(r) => id(&world.resources[r]),
        Wit::Borrow(r) => format!("borrow<{}>", id(&world.resources[r])),
    };
    let func = |before: &str, word: &str, f: &WitFunc| {
        let conditions: String = f.conditions.iter().map(|c| format!("{before}/// Traps unless `{}`.\n", c.replace('\n', " "))).collect();
        let params: Vec<String> = f.params.iter().map(|(n, t)| format!("{}: {}", id(n), ty(*t))).collect();
        format!(
            "{conditions}{before}{word}{}: func({}){};\n",
            id(&f.name),
            params.join(", "),
            f.ret.map_or(String::new(), |t| format!(" -> {}", ty(t)))
        )
    };
    let mut text = format!(
        "// What a component of Vow has and needs.\n// Written by `vow build --target {}`, anew each time.\npackage vow:{};\n\n",
        if world.command { Target::Wasi2.name() } else { Target::Component.name() },
        id(&world.name)
    );
    if let Some(name) = world.interface.as_ref().filter(|_| !world.command) {
        text += &format!("interface {} {{\n", id(name));
        for r in &world.resources {
            text += &format!("  resource {};\n", id(r));
        }
        for f in &world.functions {
            text += &func("  ", "", f);
        }
        text += "}\n\n";
    }
    text += &format!("world {} {{\n", id(&world.name));
    for (module, functions) in &world.imports {
        text += &format!("  import {}: interface {{\n", id(module));
        for f in functions {
            text += &func("    ", "", f);
        }
        text += "  }\n";
    }
    for i in &wasi.part {
        text += &format!("  import {};\n", i.path);
    }
    match &world.interface {
        Some(name) if world.command => text += &format!("  export {name};\n"),
        Some(name) => text += &format!("  export {};\n", id(name)),
        None => {
            for f in &world.functions {
                text += &func("  ", "export ", f);
            }
        }
    }
    text += "}\n";
    let mut interfaces = wasi.part.clone();
    if world.command {
        let functions: Vec<_> = world.functions.iter().map(|f| (world.path().unwrap_or_default(), f.name.clone())).collect();
        interfaces.extend(wit::part(&wasi.all, &functions));
    }
    text + &wit::text(&interfaces)
}

// ----- Bytes -----

/// The kinds of sections of a component.
mod section {
    pub const MODULE: u8 = 1;
    pub const CORE_INSTANCE: u8 = 2;
    pub const COMPONENT: u8 = 4;
    pub const INSTANCE: u8 = 5;
    pub const ALIAS: u8 = 6;
    pub const TYPE: u8 = 7;
    pub const CANON: u8 = 8;
    pub const IMPORT: u8 = 10;
    pub const EXPORT: u8 = 11;
}

/// The kinds of things that have numbers of their own. Those of the module inside have a zero before them.
const CORE_FUNC: [u8; 2] = [0, 0];
const CORE_MEMORY: [u8; 2] = [0, 2];
pub(crate) const FUNC: u8 = 1;
pub(crate) const TYPE: u8 = 3;
const INSTANCE: u8 = 5;

pub(crate) fn uleb(out: &mut Vec<u8>, mut n: usize) {
    while n >= 128 {
        out.push((n % 128) as u8 | 128);
        n /= 128;
    }
    out.push(n as u8);
}

pub(crate) fn name(out: &mut Vec<u8>, s: &str) {
    uleb(out, s.len());
    out.extend_from_slice(s.as_bytes());
}

/// The name of an import or export: a zero comes first.
pub(crate) fn outer_name(s: &str) -> Vec<u8> {
    let mut out = vec![0];
    name(&mut out, s);
    out
}

/// A component as it is written: things of one kind that follow each other share a section.
#[derive(Default)]
struct Writer {
    sections: Vec<(u8, usize, Vec<u8>)>,
    types: usize,
    funcs: usize,
    core_funcs: usize,
    core_instances: usize,
}

impl Writer {
    fn item(&mut self, kind: u8, bytes: &[u8]) {
        match self.sections.last_mut() {
            Some((k, n, all)) if *k == kind => {
                *n += 1;
                all.extend_from_slice(bytes);
            }
            _ => self.sections.push((kind, 1, bytes.to_vec())),
        }
    }

    fn ty(&mut self, bytes: &[u8]) -> usize {
        self.item(section::TYPE, bytes);
        self.types += 1;
        self.types - 1
    }

    /// The type or function that an instance outside of the module exports under this name.
    fn alias(&mut self, sort: u8, instance: usize, field: &str) -> usize {
        let mut b = vec![sort, 0];
        uleb(&mut b, instance);
        name(&mut b, field);
        self.item(section::ALIAS, &b);
        let count = if sort == TYPE { &mut self.types } else { &mut self.funcs };
        *count += 1;
        *count - 1
    }

    /// An export of the instance `instance` of the module inside.
    fn core_alias(&mut self, sort: [u8; 2], instance: usize, field: &str) {
        let mut b = vec![sort[0], sort[1], 1];
        uleb(&mut b, instance);
        name(&mut b, field);
        self.item(section::ALIAS, &b);
    }

    fn core_func(&mut self, instance: usize, field: &str) -> usize {
        self.core_alias(CORE_FUNC, instance, field);
        self.core_funcs += 1;
        self.core_funcs - 1
    }

    /// An instance of the module `module` inside, which gets these instances for the modules it imports from.
    fn core_instance(&mut self, module: usize, given: &[(&str, usize)]) -> usize {
        let mut b = vec![0];
        uleb(&mut b, module);
        uleb(&mut b, given.len());
        for (from, instance) in given {
            name(&mut b, from);
            b.push(0x12);
            uleb(&mut b, *instance);
        }
        self.item(section::CORE_INSTANCE, &b);
        self.core_instances += 1;
        self.core_instances - 1
    }

    fn canon(&mut self, bytes: &[u8], more: usize) {
        let mut b = bytes.to_vec();
        uleb(&mut b, more);
        self.item(section::CANON, &b);
    }

    /// The function `func` of the component as one that a module can call.
    fn lower(&mut self, func: usize, options: &[(u8, Option<usize>)]) -> usize {
        let mut b = vec![1, 0];
        uleb(&mut b, func);
        self.item(section::CANON, &with_options(b, options));
        self.core_funcs += 1;
        self.core_funcs - 1
    }

    fn finish(self) -> Vec<u8> {
        let mut out = b"\0asm\x0d\0\x01\0".to_vec();
        for (kind, n, bytes) in self.sections {
            let mut body = Vec::new();
            // These two are one thing each and have no count.
            if kind != section::MODULE && kind != section::COMPONENT {
                uleb(&mut body, n);
            }
            body.extend(bytes);
            out.push(kind);
            uleb(&mut out, body.len());
            out.extend(body);
        }
        out
    }
}

/// Each option is a kind, and what it needs.
fn with_options(mut b: Vec<u8>, options: &[(u8, Option<usize>)]) -> Vec<u8> {
    uleb(&mut b, options.len());
    for (option, value) in options {
        b.push(*option);
        value.iter().for_each(|v| uleb(&mut b, *v));
    }
    b
}

/// The types of functions, each written once, for resources with these numbers.
struct Types {
    resources: Vec<usize>,
    known: HashMap<Vec<u8>, usize>,
}

impl Types {
    fn new(resources: Vec<usize>) -> Types {
        Types { resources, known: HashMap::new() }
    }

    fn once(&mut self, w: &mut Writer, bytes: Vec<u8>) -> usize {
        *self.known.entry(bytes).or_insert_with_key(|bytes| w.ty(bytes))
    }

    fn value(&mut self, w: &mut Writer, t: Wit) -> Vec<u8> {
        let (handle, r) = match t {
            Wit::S64 => return vec![0x78],
            Wit::F64 => return vec![0x75],
            Wit::Bool => return vec![0x7F],
            Wit::String => return vec![0x73],
            Wit::Outcome => return number_of_type(self.once(w, vec![0x6A, 0, 0])),
            Wit::Own(r) => (0x69, r),
            Wit::Borrow(r) => (0x68, r),
        };
        let mut b = vec![handle];
        uleb(&mut b, self.resources[r]);
        number_of_type(self.once(w, b))
    }

    fn func(&mut self, w: &mut Writer, f: &WitFunc) -> usize {
        let mut b = vec![0x40];
        uleb(&mut b, f.params.len());
        for (n, t) in &f.params {
            name(&mut b, n);
            b.extend(self.value(w, *t));
        }
        match f.ret {
            Some(t) => {
                b.push(0);
                b.extend(self.value(w, t));
            }
            None => b.extend([1, 0]),
        }
        self.once(w, b)
    }
}

/// The number of a type where a type itself could stand: with a sign, so that it takes a byte more from 64 on.
pub(crate) fn number_of_type(n: usize) -> Vec<u8> {
    let mut out = Vec::new();
    let mut n = n;
    while n >= 64 {
        out.push((n % 128) as u8 | 128);
        n /= 128;
    }
    out.push(n as u8);
    out
}

/// The modules and names that a module imports, in its order, and whether it exports a memory.
fn outside(module: &[u8]) -> (Vec<(String, String)>, bool) {
    let (mut imports, mut memory, mut at) = (Vec::new(), false, 8);
    let number = |at: &mut usize| {
        let (mut n, mut shift) = (0, 0);
        loop {
            let b = module[*at];
            *at += 1;
            n |= usize::from(b & 127) << shift;
            shift += 7;
            if b < 128 {
                return n;
            }
        }
    };
    let text = |at: &mut usize| {
        let n = number(at);
        *at += n;
        String::from_utf8_lossy(&module[*at - n..*at]).into_owned()
    };
    while at < module.len() {
        let kind = module[at];
        at += 1;
        let size = number(&mut at);
        let mut p = at;
        at += size;
        if kind == 2 || kind == 7 {
            for _ in 0..number(&mut p) {
                let first = text(&mut p);
                if kind == 2 {
                    imports.push((first, text(&mut p)));
                } else {
                    memory |= module[p] == 2;
                }
                // Only functions are imported, so a kind and a number follow in both.
                p += 1;
                number(&mut p);
            }
        }
    }
    (imports, memory)
}

/// The name of the table between the functions of [`through_table`] and those that [`fill_table`] puts there.
const TABLE: &str = "$imports";
/// What [`fill_table`] calls the modules that it imports the functions and the table from.
const ACTUAL: &str = "actual";
const SHIM: &str = "shim";

/// A module of these sections, each with its kind, how many things are in it, and these.
fn core_module(sections: &[(u8, usize, Vec<u8>)]) -> Vec<u8> {
    let mut out = b"\0asm\x01\0\0\0".to_vec();
    for (kind, n, bytes) in sections {
        let mut body = Vec::new();
        uleb(&mut body, *n);
        body.extend(bytes);
        out.push(*kind);
        uleb(&mut out, body.len());
        out.extend(body);
    }
    out
}

/// The kinds of the parameters and of the result of a function in a module (`vow_backend::abi`).
type Kinds = (String, String);

/// The types of these functions, each once, and the number of each function's.
fn core_types(functions: &[Kinds]) -> (Vec<&Kinds>, Vec<usize>, Vec<u8>) {
    let mut types: Vec<&Kinds> = Vec::new();
    let of = |f| {
        types.iter().position(|t| *t == f).unwrap_or_else(|| {
            types.push(f);
            types.len() - 1
        })
    };
    let numbers = functions.iter().map(of).collect();
    let mut bytes = Vec::new();
    for (params, ret) in &types {
        bytes.push(0x60);
        for kinds in [params, ret] {
            uleb(&mut bytes, kinds.len());
            bytes.extend(kinds.bytes().map(|k| if k == b'8' { 0x7E } else { 0x7F }));
        }
    }
    (types, numbers, bytes)
}

/// The type of a table of `n` functions.
fn table_of(n: usize) -> Vec<u8> {
    let mut b = vec![0x70, 1];
    uleb(&mut b, n);
    uleb(&mut b, n);
    b
}

/// A module with these functions, called `0`, `1`, .. Each calls the one at its place in the table [`TABLE`].
fn through_table(functions: &[Kinds]) -> Vec<u8> {
    let n = functions.len();
    let (types, numbers, bytes) = core_types(functions);
    let (mut exports, mut code, mut of) = (Vec::new(), Vec::new(), Vec::new());
    for (i, ty) in numbers.into_iter().enumerate() {
        uleb(&mut of, ty);
        name(&mut exports, &i.to_string());
        exports.push(0);
        uleb(&mut exports, i);
        // No locals; local.get of each parameter, i32.const i, call_indirect of the type in the table 0.
        let mut body = vec![0];
        (0..functions[i].0.len()).for_each(|p| body.extend([0x20, p as u8]));
        body.push(0x41);
        body.extend(number_of_type(i));
        body.push(0x11);
        uleb(&mut body, ty);
        body.extend([0, 0x0B]);
        uleb(&mut code, body.len());
        code.extend(body);
    }
    name(&mut exports, TABLE);
    exports.extend([1, 0]);
    core_module(&[(1, types.len(), bytes), (3, n, of), (4, 1, table_of(n)), (7, n + 1, exports), (10, n, code)])
}

/// A module that puts the functions that it gets into the table [`TABLE`].
fn fill_table(functions: &[Kinds]) -> Vec<u8> {
    let n = functions.len();
    let (types, numbers, bytes) = core_types(functions);
    let mut imports = Vec::new();
    // In the table 0, from `i32.const 0` on.
    let mut elements = vec![0, 0x41, 0, 0x0B];
    uleb(&mut elements, n);
    for (i, ty) in numbers.into_iter().enumerate() {
        name(&mut imports, ACTUAL);
        name(&mut imports, &i.to_string());
        imports.push(0);
        uleb(&mut imports, ty);
        uleb(&mut elements, i);
    }
    name(&mut imports, SHIM);
    name(&mut imports, TABLE);
    imports.push(1);
    imports.extend(table_of(n));
    core_module(&[(1, types.len(), bytes), (2, n + 1, imports), (9, 1, elements)])
}

/// The component around `module`: it gets the functions that it imports, and its exports become functions of the component. That
/// is laid out as `wit-component` of the Bytecode Alliance does it, so that the two can be compared.
fn encode(module: &[u8], world: &World, wasi: &Wasi) -> Vec<u8> {
    let mut w = Writer::default();
    // What the component has from outside: an instance for each interface.
    let import = |w: &mut Writer, module: &str, ty: &[u8]| {
        let ty = w.ty(ty);
        let mut import = outer_name(module);
        import.push(INSTANCE);
        uleb(&mut import, ty);
        w.item(section::IMPORT, &import);
    };
    for (module, functions) in &world.imports {
        let mut inner = Writer::default();
        let mut types = Types::new(Vec::new());
        let mut b = Vec::new();
        let mut count = 0;
        for f in functions {
            let before = inner.types;
            let ty = types.func(&mut inner, f);
            if inner.types > before {
                b.push(1);
                b.extend(inner.sections.drain(..).flat_map(|(_, _, bytes)| bytes));
                count += 1;
            }
            b.push(4);
            b.extend(outer_name(&f.name));
            b.push(FUNC);
            uleb(&mut b, ty);
            count += 1;
        }
        let mut ty = vec![0x42];
        uleb(&mut ty, count);
        ty.extend(b);
        import(&mut w, module, &ty);
    }
    let hosts: Vec<&str> = world.imports.iter().map(|(m, _)| &**m).chain(wasi.part.iter().map(|i| &*i.path)).collect();
    let host = |path: &str| hosts.iter().position(|h| *h == path);
    for i in &wasi.part {
        let ty = Encoder::instance(&wasi.part, i, &mut |from, name| {
            let instance = host(from).expect("an interface comes behind those that it uses");
            w.alias(TYPE, instance, name)
        });
        import(&mut w, &i.path, &ty);
    }
    w.sections.push((section::MODULE, 1, module.to_vec()));
    // What the module imports, by its modules.
    let (imports, memory) = outside(module);
    let mut groups: Vec<(&str, Vec<&str>)> = Vec::new();
    for (from, field) in &imports {
        match groups.iter_mut().find(|(m, _)| m == from) {
            Some((_, fields)) => fields.push(field),
            None => groups.push((from, vec![field])),
        }
    }
    // The functions of the host that read or write memory.
    let flat = |from: &str, field: &str| {
        let i = wasi.part.iter().find(|i| i.path == from)?;
        Some(i.functions().find(|f| f.name == field)?.flat(&wasi.all, i))
    };
    let indirect: Vec<(&str, &str, Flat)> = (groups.iter())
        .flat_map(|(from, fields)| fields.iter().filter_map(|field| Some((*from, *field, flat(from, field)?))))
        .filter(|(.., f)| f.memory)
        .collect();
    // They, and the destructor of a resource, are needed before there is the instance of the module that has the memory and the destructor,
    // because that imports functions for them. So a small module comes first, whose functions call through a table, and another one
    // fills the table at the end.
    let mut shims: Vec<Kinds> = indirect.iter().map(|(.., f)| (f.params.clone(), f.ret.clone())).collect();
    shims.extend(world.resources.iter().map(|_| ("4".into(), String::new())));
    let shim = (!shims.is_empty()).then(|| {
        w.sections.push((section::MODULE, 1, through_table(&shims)));
        w.core_instance(1, &[])
    });
    let mut resources: Vec<usize> = Vec::new();
    for i in 0..world.resources.len() {
        let mut b = vec![0x3F, 0x7F, 1];
        let destructor = w.core_func(shim.unwrap_or_default(), &(indirect.len() + i).to_string());
        uleb(&mut b, destructor);
        resources.push(w.ty(&b));
    }

    let mut given = Vec::new();
    for (from, fields) in &groups {
        let mut b = vec![1];
        uleb(&mut b, fields.len());
        for field in fields {
            let through = indirect.iter().position(|(f, n, _)| (f, n) == (from, field));
            let of = field.strip_prefix("[resource-drop]").zip(host(from));
            let func = if let (Some(i), Some(shim)) = (through, shim) {
                w.core_func(shim, &i.to_string())
            } else if let Some((resource, instance)) = of {
                let ty = w.alias(TYPE, instance, resource);
                w.canon(&[3], ty);
                w.core_funcs += 1;
                w.core_funcs - 1
            } else if let Some(instance) = host(from) {
                let func = w.alias(FUNC, instance, field);
                w.lower(func, &[])
            } else {
                let (what, resource) = field.trim_start_matches('[').split_once(']').unwrap_or_default();
                let at = world.resources.iter().position(|r| r == resource).unwrap_or_default();
                let kind = match what {
                    "resource-new" => 2,
                    "resource-drop" => 3,
                    _ => 4,
                };
                w.canon(&[kind], resources[at]);
                w.core_funcs += 1;
                w.core_funcs - 1
            };
            name(&mut b, field);
            b.extend(CORE_FUNC[1..].iter());
            uleb(&mut b, func);
        }
        w.item(section::CORE_INSTANCE, &b);
        given.push((*from, w.core_instances));
        w.core_instances += 1;
    }
    let main = w.core_instance(0, &given);
    if memory {
        w.core_alias(CORE_MEMORY, main, "memory");
    }
    let place = world.path().map_or(String::new(), |p| p + "#");
    let mut realloc = None;
    if let Some(shim) = shim {
        w.sections.push((section::MODULE, 1, fill_table(&shims)));
        let mut actual = Vec::new();
        for (from, field, f) in &indirect {
            let func = w.alias(FUNC, host(from).unwrap_or_default(), field);
            let mut options = vec![(3, Some(0))];
            if f.realloc {
                options.push((4, Some(*realloc.get_or_insert_with(|| w.core_func(main, "cabi_realloc")))));
            }
            if f.text {
                options.push((0, None)); // UTF-8
            }
            actual.push(w.lower(func, &options));
        }
        for r in &world.resources {
            actual.push(w.core_func(main, &format!("{place}{}", destructor_of(r))));
        }
        let mut b = vec![1];
        uleb(&mut b, actual.len());
        for (i, func) in actual.into_iter().enumerate() {
            name(&mut b, &i.to_string());
            b.push(CORE_FUNC[1]);
            uleb(&mut b, func);
        }
        w.item(section::CORE_INSTANCE, &b);
        w.core_instances += 1;
        let actual = w.core_instances - 1;
        w.core_instance(2, &[(ACTUAL, actual), (SHIM, shim)]);
    }

    // The functions.
    let mut types = Types::new(resources.clone());
    let mut lifted = Vec::new();
    for f in &world.functions {
        let ty = types.func(&mut w, f);
        let field = format!("{place}{}", f.name);
        let func = w.core_func(main, &field);
        let takes = f.params.iter().any(|(_, t)| *t == Wit::String);
        let gives = f.ret == Some(Wit::String);
        let mut options: Vec<(u8, Option<usize>)> = Vec::new();
        if takes || gives {
            options.push((3, Some(0)));
        }
        if takes {
            let realloc = *realloc.get_or_insert_with(|| w.core_func(main, "cabi_realloc"));
            options.push((4, Some(realloc)));
        }
        if takes || gives {
            options.push((0, None)); // UTF-8
        }
        if gives {
            options.push((5, Some(w.core_func(main, &format!("cabi_post_{field}")))));
        }
        let mut lift = vec![0, 0];
        uleb(&mut lift, func);
        w.canon(&with_options(lift, &options), ty);
        lifted.push(w.funcs);
        w.funcs += 1;
        if world.interface.is_none() {
            let mut b = outer_name(&f.name);
            b.push(FUNC);
            uleb(&mut b, w.funcs - 1);
            b.push(0);
            w.item(section::EXPORT, &b);
            w.funcs += 1;
        }
    }
    if let Some(path) = world.path() {
        w.sections.push((section::COMPONENT, 1, interface(world)));
        let mut b = vec![0, 0];
        uleb(&mut b, lifted.len() + resources.len());
        for (f, at) in world.functions.iter().zip(lifted) {
            name(&mut b, &format!("import-func-{}", f.name));
            b.push(FUNC);
            uleb(&mut b, at);
        }
        for (r, at) in world.resources.iter().zip(resources) {
            name(&mut b, &format!("import-type-{r}"));
            b.push(TYPE);
            uleb(&mut b, at);
        }
        w.item(section::INSTANCE, &b);
        let mut b = outer_name(&path);
        b.push(INSTANCE);
        uleb(&mut b, hosts.len());
        b.push(0);
        w.item(section::EXPORT, &b);
    }
    w.finish()
}

/// A component that gives back the types and functions it gets, as an interface in which the types have names.
fn interface(world: &World) -> Vec<u8> {
    let mut w = Writer::default();
    for r in &world.resources {
        let mut b = outer_name(&format!("import-type-{r}"));
        b.extend([TYPE, 1]); // any resource
        w.item(section::IMPORT, &b);
        w.types += 1;
    }
    let mut types = Types::new((0..world.resources.len()).collect());
    for f in &world.functions {
        let ty = types.func(&mut w, f);
        let mut b = outer_name(&format!("import-func-{}", f.name));
        b.push(FUNC);
        uleb(&mut b, ty);
        w.item(section::IMPORT, &b);
    }
    let mut named = Vec::new();
    for (i, r) in world.resources.iter().enumerate() {
        let mut b = outer_name(r);
        b.push(TYPE);
        uleb(&mut b, i);
        b.push(0);
        w.item(section::EXPORT, &b);
        named.push(w.types);
        w.types += 1;
    }
    let mut types = Types::new(named);
    for (i, f) in world.functions.iter().enumerate() {
        let ty = types.func(&mut w, f);
        let mut b = outer_name(&f.name);
        b.push(FUNC);
        uleb(&mut b, i);
        b.extend([1, FUNC]);
        uleb(&mut b, ty);
        w.item(section::EXPORT, &b);
    }
    w.finish()
}
