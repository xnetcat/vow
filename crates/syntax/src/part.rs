//! What one file adds to [`Globals`], as bytes, so that a file that was parsed before need not be parsed again for the
//! files that import it.
//!
//! The bytes are the same for two texts exactly if every other file is parsed the same after them: they say which names
//! there are, of which kind, what calls may leave out, and what a type of C is in C, which nothing else says to a file that
//! gives C a value of it. They do not say what the names mean; that is for the checkers.
//! A file with services or interfaces has no such bytes: what it adds is source text, which other files copy.

use std::collections::HashSet;
use std::rc::Rc;

use vow_core::builtins::GlobalKind;
use vow_core::foreign::{CType, Foreign};

use crate::by::Defaults;
use crate::derive::{ParamSort, Shape, TypeInfo};
use crate::foreign::Known;
use crate::implied::{Gives, Implied};
use crate::interfaces::{Bounds, Declared};
use crate::{Globals, Vis, DERIVE_TYPE};

struct Reader<'a>(&'a [u8]);

impl<'a> Reader<'a> {
    fn bytes(&mut self, n: usize) -> Option<&'a [u8]> {
        let (head, rest) = self.0.split_at_checked(n)?;
        self.0 = rest;
        Some(head)
    }

    fn u8(&mut self) -> Option<u8> {
        self.bytes(1).map(|b| b[0])
    }

    fn u32(&mut self) -> Option<u32> {
        Some(u32::from_le_bytes(self.bytes(4)?.try_into().ok()?))
    }

    fn str(&mut self) -> Option<&'a str> {
        let n = self.u32()? as usize;
        std::str::from_utf8(self.bytes(n)?).ok()
    }

    /// A list, whose length is not believed before there is as much.
    fn list<T>(&mut self, mut one: impl FnMut(&mut Self) -> Option<T>) -> Option<Vec<T>> {
        let n = self.u32()? as usize;
        if n > self.0.len() {
            return None;
        }
        (0..n).map(|_| one(self)).collect()
    }
}

fn put(out: &mut Vec<u8>, n: usize) {
    out.extend_from_slice(&u32::try_from(n).unwrap_or(u32::MAX).to_le_bytes());
}

fn put_str(out: &mut Vec<u8>, s: &str) {
    put(out, s.len());
    out.extend_from_slice(s.as_bytes());
}

fn put_kind(out: &mut Vec<u8>, k: GlobalKind) {
    let (tag, a, b) = match k {
        GlobalKind::Data { params } => (0, params, 0),
        GlobalKind::Ctor { params, fields } => (1, params, fields),
        GlobalKind::Fn { params } => (2, params, 0),
        GlobalKind::Proc { params } => (3, params, 0),
        GlobalKind::Const => (4, 0, 0),
        GlobalKind::TypeConst { params } => (5, params, 0),
    };
    out.push(tag);
    out.extend_from_slice(&a.to_le_bytes());
    out.extend_from_slice(&b.to_le_bytes());
}

fn kind(r: &mut Reader) -> Option<GlobalKind> {
    let (tag, params, fields) = (r.u8()?, r.u32()?, r.u32()?);
    Some(match tag {
        0 => GlobalKind::Data { params },
        1 => GlobalKind::Ctor { params, fields },
        2 => GlobalKind::Fn { params },
        3 => GlobalKind::Proc { params },
        4 => GlobalKind::Const,
        5 => GlobalKind::TypeConst { params },
        _ => return None,
    })
}

fn put_implied(out: &mut Vec<u8>, i: &Implied) {
    let Implied { params, facts, first, first_is_type, gives, renames } = *i;
    for n in [params, facts, first] {
        out.extend_from_slice(&n.to_le_bytes());
    }
    let gives = match gives {
        Gives::Bool => 0,
        Gives::Type => 1,
        Gives::Other => 2,
    };
    out.extend([u8::from(first_is_type), gives, u8::from(renames)]);
}

fn implied(r: &mut Reader) -> Option<Implied> {
    let (params, facts, first) = (r.u32()?, r.u32()?, r.u32()?);
    let first_is_type = r.u8()? == 1;
    let gives = match r.u8()? {
        0 => Gives::Bool,
        1 => Gives::Type,
        2 => Gives::Other,
        _ => return None,
    };
    Some(Implied { params, facts, first, first_is_type, gives, renames: r.u8()? == 1 })
}

fn put_type(out: &mut Vec<u8>, t: &TypeInfo) {
    let TypeInfo { linear, params, read_with, shape, refines } = t;
    out.push(u8::from(*linear));
    put(out, params.len());
    out.extend(params.iter().map(|p| match p {
        ParamSort::Copied => 0,
        ParamSort::Owned => 1,
        ParamSort::Value => 2,
    }));
    put(out, read_with.len());
    for n in read_with {
        put(out, *n);
    }
    put_option(out, shape.as_ref(), put_shape);
    put_option(out, refines.as_deref(), put_str);
}

fn put_shape(out: &mut Vec<u8>, s: &Shape) {
    let Shape { ctors, layers, within, eq } = s;
    out.extend([u8::from(*within), u8::from(*eq)]);
    put(out, ctors.len());
    for (name, compared) in ctors {
        put_str(out, name);
        put(out, compared.len());
        out.extend(compared.iter().map(|c| u8::from(*c)));
    }
    put(out, layers.len());
    for fields in layers {
        put(out, fields.len());
        fields.iter().for_each(|n| put(out, *n));
    }
}

fn shape(r: &mut Reader) -> Option<Shape> {
    let (within, eq) = (r.u8()? == 1, r.u8()? == 1);
    let ctors = r.list(|r| Some((r.str()?.to_string(), r.list(|r| Some(r.u8()? == 1))?)))?;
    let layers = r.list(|r| r.list(|r| r.u32().map(|n| n as usize)))?;
    Some(Shape { ctors, layers, within, eq })
}

fn type_info(r: &mut Reader) -> Option<TypeInfo> {
    let linear = r.u8()? == 1;
    let params = r.list(|r| {
        Some(match r.u8()? {
            0 => ParamSort::Copied,
            1 => ParamSort::Owned,
            2 => ParamSort::Value,
            _ => return None,
        })
    })?;
    let read_with = r.list(|r| r.u32().map(|n| n as usize))?;
    let shape = if r.u8()? == 1 { Some(shape(r)?) } else { None };
    let refines = if r.u8()? == 1 { Some(r.str()?.to_string()) } else { None };
    Some(TypeInfo { linear, params, read_with, shape, refines })
}

/// A struct as what a function of C gives, for which there is a text that is read as it was written.
fn put_foreign(out: &mut Vec<u8>, k: &Known) {
    let ret = match k {
        Known::Opaque => None,
        Known::Struct(s) => Some(CType::Struct(s.clone())),
    };
    put_str(out, &Foreign { library: "".into(), symbol: "".into(), args: Vec::new(), ret }.to_text());
}

fn foreign(r: &mut Reader) -> Option<Known> {
    match Foreign::from_text(r.str()?)?.ret {
        None => Some(Known::Opaque),
        Some(CType::Struct(s)) => Some(Known::Struct(s)),
        Some(_) => None,
    }
}

fn put_option<T>(out: &mut Vec<u8>, x: Option<T>, one: impl FnOnce(&mut Vec<u8>, T)) {
    out.push(u8::from(x.is_some()));
    if let Some(x) = x {
        one(out, x);
    }
}

impl Globals {
    /// What `file`, which parsed without an error, added. `None` when it has services, procs that need some, or interfaces.
    pub fn part(&self, file: u32) -> Option<Vec<u8>> {
        let mut own: Vec<(&String, GlobalKind)> =
            self.map.iter().filter(|(_, (_, f))| *f == Some(file)).map(|(n, (k, _))| (n, *k)).collect();
        if own.iter().any(|(n, _)| self.services.contains_key(*n) || self.needs.contains_key(*n)) {
            return None;
        }
        if self.interfaces.values().any(|i| i.file == file) {
            return None;
        }
        own.sort_by_key(|(n, _)| *n);
        let mut out = vec![u8::from(self.library.contains(&file))];
        put(&mut out, own.len());
        for (name, kind) in own {
            put_str(&mut out, name);
            put_kind(&mut out, kind);
            out.push(u8::from(self.constants.contains_key(name)));
            put_option(&mut out, self.types.get(name), put_type);
            put_option(&mut out, self.implied.get(name), put_implied);
            put_option(&mut out, self.names.get(name), |out, names| {
                put(out, names.len());
                names.iter().for_each(|n| put_str(out, n));
            });
            put_option(&mut out, self.foreign.get(name), put_foreign);
            put_option(&mut out, self.bounds.get(name), |out, b| {
                put(out, b.given.len());
                for (of, member) in &b.given {
                    put(out, *of);
                    put_str(out, member);
                }
            });
            put_option(&mut out, self.defaults.get(name), |out, d| {
                put(out, d.params);
                put(out, d.by.len());
                for (at, what) in &d.by {
                    put(out, *at);
                    put_str(out, what);
                }
            });
            put_option(&mut out, self.members.get(name), |out, note| put_option(out, note.as_deref(), put_str));
        }
        let mut instances: Vec<_> = self.instances.iter().filter(|(_, d)| d.file == file).map(|(of, _)| of).collect();
        instances.sort();
        put(&mut out, instances.len());
        for (interface, of) in instances {
            put_str(&mut out, interface);
            put_str(&mut out, of);
        }
        Some(out)
    }

    /// Adds what [`Globals::part`] gave for a file as `file`. `None`, with some of it added, when it is damaged or declares
    /// what is there already.
    pub fn add_part(&mut self, file: u32, part: &[u8]) -> Option<()> {
        let mut r = Reader(part);
        if r.u8()? == 1 {
            self.library.insert(file);
        }
        let n = r.u32()?;
        for _ in 0..n {
            let name = r.str()?.to_string();
            let kind = kind(&mut r)?;
            if self.is_taken(&name) {
                return None;
            }
            if r.u8()? == 1 {
                self.constants.insert(name.clone(), ());
            }
            if r.u8()? == 1 {
                let info = type_info(&mut r)?;
                self.insert_type(name.clone(), info);
            }
            if r.u8()? == 1 {
                let i = implied(&mut r)?;
                self.implied.insert(name.clone(), i);
            }
            if r.u8()? == 1 {
                let names: Rc<[String]> = r.list(|r| r.str().map(str::to_string))?.into();
                self.names.insert(name.clone(), names);
            }
            if r.u8()? == 1 {
                let known = foreign(&mut r)?;
                self.foreign.insert(name.clone(), known);
            }
            if r.u8()? == 1 {
                let given = r.list(|r| Some((r.u32()? as usize, r.str()?.to_string())))?;
                self.bounds.insert(name.clone(), Rc::new(Bounds { given }));
            }
            if r.u8()? == 1 {
                let params = r.u32()? as usize;
                let by = r.list(|r| Some((r.u32()? as usize, r.str()?.to_string())))?;
                self.defaults.insert(name.clone(), Rc::new(Defaults { params, by }));
            }
            if r.u8()? == 1 {
                let note = if r.u8()? == 1 { Some(r.str()?.to_string()) } else { None };
                self.members.insert(name.clone(), note);
            }
            self.insert(name, kind, file);
        }
        for of in r.list(|r| Some((r.str()?.to_string(), r.str()?.to_string())))? {
            if self.instances.insert(of, Declared { file, good: true }).is_some() {
                return None;
            }
        }
        r.0.is_empty().then_some(())
    }

    /// Whether two constants of different files are in each other's way ([`Globals::overlapping_constant`]).
    pub fn constants_overlap<'a>(constants: impl IntoIterator<Item = &'a str>) -> bool {
        let mut all: Vec<&str> = constants.into_iter().collect();
        all.sort_unstable();
        let known: HashSet<&str> = all.iter().copied().collect();
        // One goes on where another ends: `a.b.c` and `a.b`.
        all.iter().any(|c| c.match_indices('.').skip(1).any(|(n, _)| known.contains(&c[..n])))
    }

    /// The names that `file` declares, those of its interfaces included.
    pub fn declared_in(&self, file: u32) -> impl Iterator<Item = &str> {
        let interfaces = self.interfaces.iter().filter(move |(_, i)| i.file == file).map(|(n, _)| n.as_str());
        self.map.iter().filter(move |(_, (_, f))| *f == Some(file)).map(|(n, _)| n.as_str()).chain(interfaces)
    }

    /// Takes out all that `file` declares, which then can be parsed again.
    pub fn forget(&mut self, file: u32) {
        let own: Vec<String> = self.declared_in(file).map(str::to_string).collect();
        for n in own {
            self.map.remove(&n);
            self.implied.remove(&n);
            self.names.remove(&n);
            self.types.remove(&n);
            self.services.remove(&n);
            self.operations.remove(&n);
            self.needs.remove(&n);
            self.constants.remove(&n);
            self.foreign.remove(&n);
            self.bounds.remove(&n);
            self.defaults.remove(&n);
            self.members.remove(&n);
        }
        self.interfaces.retain(|_, i| i.file != file);
        self.instances.retain(|_, d| d.file != file);
        self.library.remove(&file);
        self.sees.remove(&file);
    }

    /// Notes which files the file sees, if a `derive` of the program can be in it: what that makes sees them, too.
    pub fn sees(&mut self, file: u32, visible: &HashSet<u32>) {
        if self.visible_kind(DERIVE_TYPE, Vis { file, visible: Some(visible) }).is_some() {
            self.sees.insert(file, Rc::new(visible.clone()));
        }
    }

    /// The constants of `file`, by their names: what is written of them must not depend on the order of a table.
    pub fn constants_of(&self, file: u32) -> Vec<&str> {
        let mut all: Vec<&str> = self.constants.iter().map(|(c, _)| c.as_str()).filter(|c| self.file_of(c) == Some(file)).collect();
        all.sort_unstable();
        all
    }
}
