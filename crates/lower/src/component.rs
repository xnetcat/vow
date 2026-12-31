//! Programs as components (`vow build --target component`): functions with the canonical ABI of the component model around the exports
//! of a program, and what these are to somebody who uses them ([`World`]).
//!
//! | Vow | WIT | in WebAssembly |
//! |---|---|---|
//! | `i64` | `s64` | an `i64` |
//! | `f64` | `f64` | an `f64` |
//! | `Bool` | `bool` | an `i32` |
//! | `Str`, `ref Str` | `string` | address and length; as a result the address of both, which `cabi_post_*` gets to free it |
//! | a linear type `T` | a resource `t`, given away | the number of a handle, exchanged for the address of the value |
//! | `ref T` | `borrow<t>` | the address |
//!
//! Each resource has a destructor, `[dtor]t`, which frees the value that a host drops. The canonical ABI calls it for every handle of
//! the kind `own` that ends, also for one that the component ends itself because an export takes the value. That one is not to be
//! freed again, so a word in memory is 1 while such a handle ends, and then the destructor does nothing.
//!
//! The host writes a string into memory that `cabi_realloc` gives it, and that is the inside of a `Str`, so nothing is
//! copied. Without resources the functions belong to the world itself, and with them to an interface, as only
//! that can have types.

use super::*;
use crate::rt::{add, call, eq, if_, int, load, lt, store, sub, EMPTY_STR, STR_BYTES};
use crate::wasi::{load32, rewrite, store32, word, Steps};
use vow_backend::abi::canonical;

pub use crate::wasi::two::{FUNCTIONS, LISTS};

/// A type of a function of a component. A resource has its number in [`World::resources`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Wit {
    S64,
    F64,
    Bool,
    String,
    Own(usize),
    Borrow(usize),
    /// `result`: 0 if it is well, and 1 if it is not.
    Outcome,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WitFunc {
    /// What has to be true of the arguments: the component traps if it is not.
    pub conditions: Vec<String>,
    pub name: String,
    pub params: Vec<(String, Wit)>,
    pub ret: Option<Wit>,
}

/// What a component has and needs, by the names that the component model allows.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct World {
    pub name: String,
    /// The interface with the resources and all functions, if there is a resource. That of a program is one of WASI, with its whole name.
    pub interface: Option<String>,
    pub resources: Vec<String>,
    pub functions: Vec<WitFunc>,
    /// The functions that it has from its host, by their interfaces.
    pub imports: Vec<(String, Vec<WitFunc>)>,
    /// It has a `main`, which its host runs, and nothing else.
    pub command: bool,
}

impl World {
    /// The interface as others name it.
    pub fn path(&self) -> Option<String> {
        self.interface.as_ref().map(|i| if self.command { i.clone() } else { format!("vow:{}/{i}", self.name) })
    }
}

/// A type whose values the host of a component owns.
pub struct Resource {
    /// As a program writes it.
    pub name: String,
    pub ty: TermRef,
    /// The first export with it.
    pub at: Span,
}

/// The types that are resources in the component of a checked program, in the order of [`World::resources`].
pub fn resources(env: &Env) -> Vec<Resource> {
    on_big_stack(|| {
        let mut l = Lowerer::new(env);
        let mut out: Vec<Resource> = Vec::new();
        for f in l.export_decls() {
            if l.export_sig(&f).is_ok() {
                let new = l.interface.types.iter().zip(&l.handle_terms).skip(out.len());
                out.extend(new.map(|(name, ty)| Resource { name: name.clone(), ty: ty.clone(), at: f.span }).collect::<Vec<_>>());
            }
        }
        out
    })
}

/// The most numbers that a function takes without another way to pass them.
const MOST: usize = 16;

/// The words of a name in small letters with a `-` between them, each beginning with a letter.
pub fn kebab(name: &str) -> String {
    let mut out = String::new();
    let mut before = ' ';
    for c in name.chars() {
        if c.is_ascii_alphanumeric() {
            let begins = !before.is_ascii_alphanumeric() || (before.is_ascii_lowercase() && c.is_ascii_uppercase());
            if begins && !out.is_empty() {
                out.push('-');
            }
            if begins && c.is_ascii_digit() {
                out.push('n');
            }
            out.push(c.to_ascii_lowercase());
        }
        before = c;
    }
    if out.is_empty() {
        out.push('x');
    }
    out
}

impl Lowerer<'_> {
    /// Instantiates the functions that free the values of the resources. `drops`: their declarations.
    pub(crate) fn destructors(&mut self, drops: &[Name]) {
        for (i, name) in drops.iter().enumerate() {
            match self.destructor(i, name) {
                Ok(func) => self.destructors.push(func),
                Err(d) => self.push_diag(d),
            }
        }
    }

    fn destructor(&mut self, resource: usize, name: &Name) -> LResult<FuncId> {
        let Some(Decl::Fn(f)) = self.env.decl(name).cloned() else {
            return Err(internal(Span::NONE, format!("no function `{name}` frees a resource")));
        };
        let sig = self.export_sig(&f)?;
        if sig.params != [(HostType::Handle(resource), false)] || sig.ret != HostType::Unit {
            return Err(internal(f.span, format!("`{name}` does not free the resource {resource}")));
        }
        self.export_entry(&f, &sig, false)
    }

    /// Puts the functions of a component in the place of the exports, once everything is lowered. Says what of the program
    /// a component cannot have, if there is anything.
    pub(crate) fn component(&mut self, name: &str) -> Result<World, String> {
        let mut world = World { name: kebab(name), ..World::default() };
        world.resources = self.interface.types.iter().map(|t| kebab(t)).collect();
        if !world.resources.is_empty() {
            world.interface = Some(if world.name == "api" { "functions".into() } else { "api".into() });
        }
        let made: Vec<(ExportSig, FuncId)> = self.interface.exports.iter().cloned().zip(self.exports.iter().map(|e| e.func)).collect();
        if made.is_empty() {
            return Err(
                "a component is there for its exports, and the program has none; --target wasi2 makes a component that runs `main`".into(),
            );
        }
        self.exports.clear();
        if self.destructors.len() != world.resources.len() {
            return Err("a resource has no destructor (a mistake in vow)".into());
        }
        let strings = made.iter().any(|(e, _)| e.ret == HostType::Str || e.params.iter().any(|(t, _)| *t == HostType::Str));
        // Where a result of two numbers is given back.
        let area = if strings { self.fns.static_block(&[0; 8]) } else { 0 };
        let takes = made.iter().any(|(e, _)| e.params.iter().any(|(t, borrowed)| matches!(t, HostType::Handle(_)) && !borrowed));
        let taking = takes.then(|| self.fns.static_block(&[0; 8]));
        let place = world.path().map_or(String::new(), |p| p + "#");
        for (name, free) in world.resources.iter().zip(self.destructors.clone()) {
            let func = self.canonical_destructor(name, free, taking);
            self.exports.push(Export { name: canonical("4", "", &format!("{place}{}", destructor_of(name))), func });
        }
        for (sig, func) in &made {
            let f = WitFunc {
                conditions: sig.conditions.iter().map(|c| c.text.clone()).collect(),
                name: kebab(&sig.name),
                params: sig.params.iter().zip(&sig.names).map(|((t, borrowed), n)| (kebab(n), wit(t, *borrowed))).collect(),
                ret: (sig.ret != HostType::Unit).then(|| wit(&sig.ret, false)),
            };
            self.canonical_export(&f, &world, &place, *func, (area, taking))?;
            world.functions.push(f);
        }
        if made.iter().any(|(e, _)| e.params.iter().any(|(t, _)| *t == HostType::Str)) {
            self.exports.push(realloc(&mut self.fns));
        }
        self.canonical_imports(&mut world)?;
        self.outside_world();

        if world.interface.is_none() && world.functions.iter().any(|f| f.name == "memory") {
            return Err("an export is `memory` in a component, which is the name that its memory has".into());
        }
        let names = world.functions.iter().map(|f| &f.name).chain(&world.resources);
        let names = names.chain(world.imports.iter().map(|(n, _)| n).filter(|_| world.interface.is_none()));
        let mut seen = HashSet::new();
        for name in names {
            if !seen.insert(name) {
                return Err(format!("two names of the program are `{name}` in a component"));
            }
        }
        for f in world.functions.iter().chain(world.imports.iter().flat_map(|(_, f)| f)) {
            let mut seen = HashSet::new();
            if let Some((name, _)) = f.params.iter().find(|(n, _)| !seen.insert(n)) {
                return Err(format!("two parameters of `{}` are `{name}` in a component", f.name));
            }
        }
        Ok(world)
    }

    /// What the host calls when a handle of the resource `name` ends, with the value: `free`, unless the word at `taking` says that an
    /// export has the value.
    fn canonical_destructor(&mut self, name: &str, free: FuncId, taking: Option<i64>) -> FuncId {
        let steps = Steps::new(&[Ty::I64]);
        let free = call(free, vec![steps.p(0)]);
        let body = match taking {
            Some(at) => if_(eq(load(int(at)), int(0)), free, Expr::Unit, Ty::Unit),
            None => free,
        };
        let id = self.fns.reserve();
        self.fns.define(id, steps.fb.finish(&format!("component {}", destructor_of(name)), Ty::Unit, body));
        id
    }

    /// `area`: where a result of two numbers is given back. `taking`: the word that is 1 while a handle ends whose value the program has.
    fn canonical_export(
        &mut self,
        f: &WitFunc,
        world: &World,
        place: &str,
        target: FuncId,
        (area, taking): (i64, Option<i64>),
    ) -> Result<(), String> {
        let (mut types, mut kinds) = (Vec::new(), String::new());
        for (_, t) in &f.params {
            match t {
                Wit::F64 => types.push(Ty::F64),
                Wit::String => types.extend([Ty::I64, Ty::I64]),
                _ => types.push(Ty::I64),
            }
            kinds += kind(*t);
        }
        if types.len() > MOST {
            return Err(format!("`{}` takes more than {MOST} numbers (a string counts as two), which a component of Vow cannot", f.name));
        }
        let module = format!("[export]{}", world.path().unwrap_or_default());
        let mut steps = Steps::new(&types);
        let mut at = 0;
        let mut p = |b: &Steps| {
            at += 1;
            b.p(at - 1)
        };
        let mut args = Vec::new();
        let body = steps.branch(|b| {
            for (_, t) in &f.params {
                let given = p(b);
                args.push(match t {
                    Wit::S64 | Wit::F64 | Wit::Borrow(_) | Wit::Outcome => given,
                    Wit::Bool => lt(int(0), given),
                    Wit::String => {
                        let n = p(b);
                        let s = b.set(word(eq(n.clone(), int(0)), int(EMPTY_STR), sub(given, int(STR_BYTES))));
                        b.run(if_(eq(n.clone(), int(0)), Expr::Unit, store(s.clone(), n), Ty::Unit));
                        s
                    }
                    Wit::Own(r) => {
                        // The program has the value from now on. The handle ends, which calls the destructor before it returns.
                        let name = &world.resources[*r];
                        let rep = canonical_import(&mut self.imports, &module, &format!("[resource-rep]{name}"), "4", "4");
                        let drop = canonical_import(&mut self.imports, &module, &format!("[resource-drop]{name}"), "4", "");
                        let value = b.set(Expr::CallImport { import: rep, args: vec![given.clone()] });
                        let mark = |n: i64| taking.map_or(Expr::Unit, |at| store(int(at), int(n)));
                        b.run(mark(1));
                        b.run(Expr::CallImport { import: drop, args: vec![given] });
                        b.run(mark(0));
                        value
                    }
                });
            }
            let result = call(target, args);
            match f.ret {
                None | Some(Wit::S64 | Wit::F64 | Wit::Borrow(_) | Wit::Outcome) => result,
                Some(Wit::Bool) => if_(result, int(1), int(0), Ty::I64),
                Some(Wit::Own(r)) => {
                    let name = format!("[resource-new]{}", world.resources[r]);
                    let new = canonical_import(&mut self.imports, &module, &name, "4", "4");
                    Expr::CallImport { import: new, args: vec![result] }
                }
                Some(Wit::String) => {
                    let s = b.set(result);
                    b.run(store32(int(area), add(s.clone(), int(STR_BYTES))));
                    b.run(store32(int(area + 4), load(s)));
                    int(area)
                }
            }
        });
        let ret = match f.ret {
            None => Ty::Unit,
            Some(Wit::F64) => Ty::F64,
            Some(_) => Ty::I64,
        };
        let ret_kind = f.ret.map_or("", |t| if t == Wit::String { "4" } else { kind(t) });
        let name = format!("{place}{}", f.name);
        let id = self.fns.reserve();
        self.fns.define(id, steps.fb.finish(&format!("component {name}"), ret, body));
        self.exports.push(Export { name: canonical(&kinds, ret_kind, &name), func: id });
        if f.ret == Some(Wit::String) {
            let free = self.fns.str_drop();
            let func = self.fns.memo("component.post", |_, _| {
                let steps = Steps::new(&[Ty::I64]);
                let body = call(free, vec![sub(load32(steps.p(0)), int(STR_BYTES))]);
                steps.fb.finish("component.post", Ty::Unit, body)
            });
            self.exports.push(Export { name: canonical("4", "", &format!("cabi_post_{name}")), func });
        }
        Ok(())
    }

    /// Names the imports of the program as the component does.
    fn canonical_imports(&mut self, world: &mut World) -> Result<(), String> {
        let externs: Vec<ExternDecl> = (self.env.decls().into_iter())
            .filter_map(|d| match d {
                Decl::Extern(e) => Some(e.clone()),
                _ => None,
            })
            .collect();
        // What each name was in the program.
        let mut functions: HashMap<(String, String), Name> = HashMap::new();
        let mut modules: HashMap<String, Name> = HashMap::new();
        for e in externs {
            let Some((id, params)) = self.import_by_name.get(&e.name).cloned() else { continue };
            let Link::Import { module: own_module, name: own_name } = &e.link else { continue };
            let import = &mut self.imports[id.0 as usize];
            let host = |t: Ty| match t {
                Ty::F64 => Wit::F64,
                Ty::Bool => Wit::Bool,
                _ => Wit::S64,
            };
            let mut f = WitFunc {
                conditions: Vec::new(),
                name: kebab(own_name),
                params: Vec::new(),
                ret: (import.ret != Ty::Unit).then(|| host(import.ret)),
            };
            for (p, param) in params.iter().zip(&e.params) {
                match p {
                    HostParam::Scalar(t) => f.params.push((kebab(&param.name), host(*t))),
                    HostParam::RefStr => {
                        return Err(format!("`{}` takes a string, which a component of Vow cannot pass to its host", e.name))
                    }
                }
            }
            if f.params.len() > MOST {
                return Err(format!("`{}` takes more than {MOST} numbers, which a component of Vow cannot", e.name));
            }
            let module = kebab(own_module);
            let first = modules.entry(module.clone()).or_insert_with(|| own_module.clone());
            if first != own_module {
                return Err(format!("the hosts \"{first}\" and \"{own_module}\" are both `{module}` in a component"));
            }
            let first = functions.entry((module.clone(), f.name.clone())).or_insert_with(|| own_name.clone());
            if first != own_name {
                return Err(format!("\"{first}\" and \"{own_name}\" of the host \"{own_module}\" are both `{}` in a component", f.name));
            }
            let kinds: String = f.params.iter().map(|(_, t)| kind(*t)).collect();
            import.name = f.name.clone();
            import.module = canonical(&kinds, f.ret.map_or("", kind), &module);
            let at = world.imports.iter().position(|(m, _)| *m == module).unwrap_or_else(|| {
                world.imports.push((module.clone(), Vec::new()));
                world.imports.len() - 1
            });
            let there = &mut world.imports[at].1;
            // Two externs may stand for one function, and then they have the same types (`E3014`).
            if there.iter().all(|g| g.name != f.name) {
                there.push(f);
            }
        }
        Ok(())
    }

    /// What the exports do with what is outside of the component becomes calls of WASI 0.2.
    fn outside_world(&mut self) {
        let (mut outside, mut secret) = (false, false);
        for f in self.fns.funcs.iter_mut().flatten() {
            rewrite(&mut f.body, &mut |op, _| {
                match op {
                    PrimOp::Secret(_) => secret = true,
                    // The processor is not outside.
                    PrimOp::Sys(op) => outside |= !op.is_instruction(),
                    PrimOp::PrintI64 | PrimOp::PrintBytes => outside = true,
                    _ => outside |= wasi::two::is_for_threads(op),
                }
                None
            });
        }
        if outside {
            let two = wasi::two::Two::new(&mut self.fns, false);
            let exports = wasi::adapt(&mut self.fns, &mut self.imports, None, self.concurrency.opens, Some(two), &mut self.exports);
            for e in exports {
                if self.exports.iter().all(|other| other.name != e.name) {
                    self.exports.push(e);
                }
            }
        } else if secret {
            let secret = self::secret(&mut self.fns, &mut self.imports);
            for f in self.fns.funcs.iter_mut().flatten() {
                rewrite(&mut f.body, &mut |op, _| match op {
                    PrimOp::Secret(k) => Some(call(secret, vec![int(i64::from(k))])),
                    _ => None,
                });
            }
        }
    }

    /// What a program with a `main` is as a component, once it is adapted.
    pub(crate) fn command(&mut self, name: &str) -> Result<World, String> {
        let run = WitFunc { conditions: Vec::new(), name: "run".into(), params: Vec::new(), ret: Some(Wit::Outcome) };
        let interface = Some(wasi::two::interface(wasi::two::RUN));
        let mut world = World { name: kebab(name), command: true, interface, functions: vec![run], ..World::default() };
        self.canonical_imports(&mut world)?;
        Ok(world)
    }
}

/// The import with these kinds, by which the program calls its host.
pub(crate) fn canonical_import(imports: &mut Vec<Import>, module: &str, name: &str, params: &str, ret: &str) -> ImportId {
    let import = Import {
        module: canonical(params, ret, module),
        name: name.into(),
        params: vec![Ty::I64; params.len()],
        ret: if ret.is_empty() { Ty::Unit } else { Ty::I64 },
        c: None,
    };
    let at = imports.iter().position(|i| *i == import).unwrap_or_else(|| {
        imports.push(import);
        imports.len() - 1
    });
    ImportId(at as u32)
}

/// `cabi_realloc(old, old_size, align, size)`: the inside of a string with room for `size` bytes. A host makes a string longer when it
/// has it in another encoding.
pub(crate) fn realloc(fns: &mut FnTable) -> Export {
    let (new, drop, copy) = (fns.str_with_cap(), fns.str_drop(), fns.copy_bytes());
    let func = fns.memo("component.realloc", |_, _| {
        let mut steps = Steps::new(&[Ty::I64; 4]);
        let (old, had, size) = (steps.p(0), steps.p(1), steps.p(3));
        let body = steps.branch(|b| {
            let some = b.branch(|b| {
                let to = b.set(add(call(new, vec![size.clone()]), int(STR_BYTES)));
                let n = b.set(word(lt(had.clone(), size.clone()), had.clone(), size.clone()));
                let move_ = b.branch(|b| {
                    b.run(call(copy, vec![to.clone(), old.clone(), add(old.clone(), n)]));
                    call(drop, vec![sub(old.clone(), int(STR_BYTES))])
                });
                b.run(if_(eq(had.clone(), int(0)), Expr::Unit, move_, Ty::Unit));
                to
            });
            // Nothing is written there.
            let empty = b.branch(|b| {
                let free = call(drop, vec![sub(old.clone(), int(STR_BYTES))]);
                b.run(if_(eq(had.clone(), int(0)), Expr::Unit, free, Ty::Unit));
                int(EMPTY_STR + STR_BYTES)
            });
            word(eq(size.clone(), int(0)), empty, some)
        });
        steps.fb.finish("component.realloc", Ty::I64, body)
    });
    Export { name: canonical("4444", "4", "cabi_realloc"), func }
}

/// `component.secret(k)`: this word of the secret of the hash maps, which are drawn when the first is needed.
pub(crate) fn secret(fns: &mut FnTable, imports: &mut Vec<Import>) -> FuncId {
    let at = fns.static_block(&[0; 8 + 8 * SECRET_WORDS as usize]);
    let random = canonical_import(imports, &wasi::two::interface("random/random"), "get-random-u64", "", "8");
    fns.memo("component.secret", |_, _| {
        let mut steps = Steps::new(&[Ty::I64]);
        let body = steps.branch(|b| {
            let draw = b.branch(|b| {
                for k in 1..=i64::from(SECRET_WORDS) {
                    b.run(store(int(at + 8 * k), Expr::CallImport { import: random, args: vec![] }));
                }
                store(int(at), int(1))
            });
            b.run(if_(eq(load(int(at)), int(0)), draw, Expr::Unit, Ty::Unit));
            load(add(int(at + 8), rt::mul(b.p(0), int(8))))
        });
        steps.fb.finish("component.secret", Ty::I64, body)
    })
}

/// The export of the module that is the destructor of the resource `name`, without the interface before it.
pub fn destructor_of(name: &str) -> String {
    format!("[dtor]{name}")
}

fn wit(t: &HostType, borrowed: bool) -> Wit {
    match t {
        HostType::I64 | HostType::Unit => Wit::S64,
        HostType::F64 => Wit::F64,
        HostType::Bool => Wit::Bool,
        HostType::Str => Wit::String,
        HostType::Handle(n) if borrowed => Wit::Borrow(*n),
        HostType::Handle(n) => Wit::Own(*n),
    }
}

/// How a value is passed: see `vow_backend::abi`.
fn kind(t: Wit) -> &'static str {
    match t {
        Wit::S64 => "8",
        Wit::F64 => "d",
        Wit::Bool | Wit::Own(_) | Wit::Borrow(_) | Wit::Outcome => "4",
        Wit::String => "44",
    }
}

#[cfg(test)]
mod tests {
    use super::kebab;

    #[test]
    fn names() {
        for (name, want) in [
            ("add", "add"),
            ("app.step_one", "app-step-one"),
            ("Tally", "tally"),
            ("vec.Vec(Str)", "vec-vec-str"),
            ("parseURL2", "parse-url2"),
            ("Array(i64, 3)", "array-i64-n3"),
            ("_a__b_", "a-b"),
            ("__", "x"),
        ] {
            assert_eq!(kebab(name), want);
        }
    }
}
