//! `vow build --target component`: the module of `vow_lower::lower_component` inside of a component, and the `.wit` file that says what
//! this has. (<https://github.com/WebAssembly/component-model>: `Binary.md`, `CanonicalABI.md`, `WIT.md`.)

use vow_lower::component::{destructor_of, Wit, WitFunc, World, RANDOM};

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
    let module = emit_module(checked, &program, Target::Component, options)?;
    let bytes = encode(&module, &world);
    Ok(Component { module, bytes, wit: wit(&world) })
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

fn id(name: &str) -> String {
    format!("{}{name}", if WORDS.contains(&name) { "%" } else { "" })
}

fn wit(world: &World) -> String {
    let ty = |t: Wit| match t {
        Wit::S64 => "s64".into(),
        Wit::F64 => "f64".into(),
        Wit::Bool => "bool".into(),
        Wit::String => "string".into(),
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
        "// What a component of Vow has and needs.\n// Written by `vow build --target component`, anew each time.\npackage vow:{};\n\n",
        id(&world.name)
    );
    if let Some(name) = &world.interface {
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
    if world.random {
        text += &format!("  import {};\n", RANDOM.0);
    }
    match &world.interface {
        Some(name) => text += &format!("  export {};\n", id(name)),
        None => {
            for f in &world.functions {
                text += &func("  ", "export ", f);
            }
        }
    }
    text += "}\n";
    if world.random {
        let (package, rest) = RANDOM.0.split_once('/').expect("a package");
        let (interface, version) = rest.split_once('@').expect("a version");
        text += &format!("\npackage {package}@{version} {{\n  interface {interface} {{\n    {}: func() -> u64;\n  }}\n}}\n", RANDOM.1);
    }
    text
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
const FUNC: u8 = 1;
const TYPE: u8 = 3;
const INSTANCE: u8 = 5;

fn uleb(out: &mut Vec<u8>, mut n: usize) {
    while n >= 128 {
        out.push((n % 128) as u8 | 128);
        n /= 128;
    }
    out.push(n as u8);
}

fn name(out: &mut Vec<u8>, s: &str) {
    uleb(out, s.len());
    out.extend_from_slice(s.as_bytes());
}

/// The name of an import or export: a zero comes first.
fn outer_name(s: &str) -> Vec<u8> {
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
fn number_of_type(n: usize) -> Vec<u8> {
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
const DESTRUCTORS: &str = "actual";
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

/// The type of a destructor in a module: `(func (param i32))`.
const DESTRUCTOR: [u8; 4] = [0x60, 1, 0x7F, 0];

/// The type of a table of `n` functions.
fn table_of(n: usize) -> Vec<u8> {
    let mut b = vec![0x70, 1];
    uleb(&mut b, n);
    uleb(&mut b, n);
    b
}

/// A module with `n` functions called `0`, `1`, .. Each calls the one at its place in the table [`TABLE`].
fn through_table(n: usize) -> Vec<u8> {
    let (mut exports, mut code) = (Vec::new(), Vec::new());
    for i in 0..n {
        name(&mut exports, &i.to_string());
        exports.push(0);
        uleb(&mut exports, i);
        // No locals; local.get 0, i32.const i, call_indirect of the type 0 in the table 0.
        let mut body = vec![0, 0x20, 0, 0x41];
        body.extend(number_of_type(i));
        body.extend([0x11, 0, 0, 0x0B]);
        uleb(&mut code, body.len());
        code.extend(body);
    }
    name(&mut exports, TABLE);
    exports.extend([1, 0]);
    core_module(&[(1, 1, DESTRUCTOR.to_vec()), (3, n, vec![0; n]), (4, 1, table_of(n)), (7, n + 1, exports), (10, n, code)])
}

/// A module that puts the `n` functions that it gets into the table [`TABLE`].
fn fill_table(n: usize) -> Vec<u8> {
    let mut imports = Vec::new();
    // In the table 0, from `i32.const 0` on.
    let mut elements = vec![0, 0x41, 0, 0x0B];
    uleb(&mut elements, n);
    for i in 0..n {
        name(&mut imports, DESTRUCTORS);
        name(&mut imports, &i.to_string());
        imports.extend([0, 0]);
        uleb(&mut elements, i);
    }
    name(&mut imports, SHIM);
    name(&mut imports, TABLE);
    imports.push(1);
    imports.extend(table_of(n));
    core_module(&[(1, 1, DESTRUCTOR.to_vec()), (2, n + 1, imports), (9, 1, elements)])
}

/// The component around `module`: it gets the functions that it imports, and its exports become functions of the component. That
/// is laid out as `wit-component` of the Bytecode Alliance does it, so that the two can be compared.
fn encode(module: &[u8], world: &World) -> Vec<u8> {
    let mut w = Writer::default();
    // What the component has from outside: an instance for each interface.
    let random = || WitFunc { conditions: vec![], name: RANDOM.1.into(), params: vec![], ret: None };
    let mut hosts: Vec<(&str, Vec<WitFunc>)> = world.imports.iter().map(|(m, f)| (&m[..], f.clone())).collect();
    if world.random {
        hosts.push((RANDOM.0, vec![random()]));
    }
    for (module, functions) in &hosts {
        let mut inner = Writer::default();
        let mut types = Types::new(Vec::new());
        let mut b = Vec::new();
        let mut count = 0;
        for f in functions {
            let before = inner.types;
            let ty = if *module == RANDOM.0 {
                inner.ty(&[0x40, 0, 0, 0x77]) // a number without a sign
            } else {
                types.func(&mut inner, f)
            };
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
        let ty = w.ty(&ty);
        let mut import = outer_name(module);
        import.push(INSTANCE);
        uleb(&mut import, ty);
        w.item(section::IMPORT, &import);
    }
    w.sections.push((section::MODULE, 1, module.to_vec()));
    // A resource needs its destructor before there is the instance of the module that has it, because that imports functions for the
    // resource. So a small module comes first, whose functions call through a table, and another one fills the table at the end.
    let shim = (!world.resources.is_empty()).then(|| {
        w.sections.push((section::MODULE, 1, through_table(world.resources.len())));
        w.core_instance(1, &[])
    });
    let mut resources: Vec<usize> = Vec::new();
    for i in 0..world.resources.len() {
        let mut b = vec![0x3F, 0x7F, 1];
        let destructor = w.core_func(shim.unwrap_or_default(), &i.to_string());
        uleb(&mut b, destructor);
        resources.push(w.ty(&b));
    }

    // What the module imports, by its modules.
    let (imports, memory) = outside(module);
    let mut groups: Vec<(&str, Vec<&str>)> = Vec::new();
    for (from, field) in &imports {
        match groups.iter_mut().find(|(m, _)| m == from) {
            Some((_, fields)) => fields.push(field),
            None => groups.push((from, vec![field])),
        }
    }
    let mut given = Vec::new();
    for (from, fields) in &groups {
        let host = hosts.iter().position(|(m, _)| m == from);
        let mut b = vec![1];
        uleb(&mut b, fields.len());
        for field in fields {
            if let Some(host) = host {
                let mut alias = vec![FUNC, 0];
                uleb(&mut alias, host);
                name(&mut alias, field);
                w.item(section::ALIAS, &alias);
                let mut lower = vec![1, 0];
                uleb(&mut lower, w.funcs);
                w.canon(&lower, 0);
                w.funcs += 1;
            } else {
                let (what, resource) = field.trim_start_matches('[').split_once(']').unwrap_or_default();
                let at = world.resources.iter().position(|r| r == resource).unwrap_or_default();
                let kind = match what {
                    "resource-new" => 2,
                    "resource-drop" => 3,
                    _ => 4,
                };
                w.canon(&[kind], resources[at]);
            }
            name(&mut b, field);
            b.extend(CORE_FUNC[1..].iter());
            uleb(&mut b, w.core_funcs);
            w.core_funcs += 1;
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
    if let Some(shim) = shim {
        w.sections.push((section::MODULE, 1, fill_table(world.resources.len())));
        let mut b = vec![1];
        uleb(&mut b, world.resources.len());
        for (i, r) in world.resources.iter().enumerate() {
            let destructor = w.core_func(main, &format!("{place}{}", destructor_of(r)));
            name(&mut b, &i.to_string());
            b.push(CORE_FUNC[1]);
            uleb(&mut b, destructor);
        }
        w.item(section::CORE_INSTANCE, &b);
        w.core_instances += 1;
        let destructors = w.core_instances - 1;
        w.core_instance(2, &[(DESTRUCTORS, destructors), (SHIM, shim)]);
    }

    // The functions.
    let mut types = Types::new(resources.clone());
    let mut realloc = None;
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
        uleb(&mut lift, options.len());
        for (option, value) in options {
            lift.push(option);
            value.into_iter().for_each(|v| uleb(&mut lift, v));
        }
        w.canon(&lift, ty);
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
