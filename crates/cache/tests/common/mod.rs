//! Shared helpers for the cache tests.
#![allow(dead_code)]

use std::path::{Path, PathBuf};
use std::rc::Rc;
use std::sync::atomic::{AtomicU64, Ordering};

use vow_cache::{testing, Cache, CachedEnv};
use vow_core::{Decl, Diag, FnDecl, FnKind, Name, Span, Term, TermRef};
use vow_kernel::{pretty, Env};
use vow_syntax::{parse_file, Globals, ParseOptions};

pub const FIXTURES: &[(&str, &str)] = &[
    ("nat.vow", include_str!("../../../syntax/tests/fixtures/nat.vow")),
    ("eq.vow", include_str!("../../../syntax/tests/fixtures/eq.vow")),
    ("div.vow", include_str!("../../../syntax/tests/fixtures/div.vow")),
    ("bounded.vow", include_str!("../../../syntax/tests/fixtures/bounded.vow")),
    ("fib.vow", include_str!("../../../syntax/tests/fixtures/fib.vow")),
    ("light.vow", include_str!("../../../syntax/tests/fixtures/light.vow")),
    ("misc.vow", include_str!("../../../syntax/tests/fixtures/misc.vow")),
];

/// The standard library, in load order: the builtin declarations, then `std.vow`.
pub const STD: &[(&str, &str)] =
    &[("builtins.vow", include_str!("../../../../std/builtins.vow")), ("std.vow", include_str!("../../../../std/std.vow"))];

/// The single-file version 1 fixtures of the front end, and the files of the
/// multi-file one (dependencies first).
pub const V1_FIXTURES: &[(&str, &[&str])] = &[
    ("array_max.vow", &[include_str!("../../../syntax/tests/fixtures/v1/array_max.vow")]),
    ("array_sum.vow", &[include_str!("../../../syntax/tests/fixtures/v1/array_sum.vow")]),
    ("countdown.vow", &[include_str!("../../../syntax/tests/fixtures/v1/countdown.vow")]),
    ("group.vow", &[include_str!("../../../syntax/tests/fixtures/v1/group.vow")]),
    ("host.vow", &[include_str!("../../../syntax/tests/fixtures/v1/host.vow")]),
    ("invariant.vow", &[include_str!("../../../syntax/tests/fixtures/v1/invariant.vow")]),
    ("list.vow", &[include_str!("../../../syntax/tests/fixtures/v1/list.vow")]),
    ("strings.vow", &[include_str!("../../../syntax/tests/fixtures/v1/strings.vow")]),
    (
        "geometry",
        &[
            include_str!("../../../syntax/tests/fixtures/v1/geometry/shapes.vow"),
            include_str!("../../../syntax/tests/fixtures/v1/geometry/main.vow"),
        ],
    ),
];

/// The declarations of the standard library followed by those of `files` (file numbers
/// 0 and 1 for the library, then 2 onwards), as the driver parses them. Every user file
/// sees every earlier file.
pub fn parse_with_std(files: &[&str]) -> Vec<Decl> {
    let mut g = Globals::with_builtins();
    let mut out = Vec::new();
    for (i, (name, src)) in STD.iter().enumerate() {
        let o = ParseOptions { allow_builtin: true, visible: None };
        match parse_file(&mut g, i as u32, src, &o) {
            Ok(d) => out.extend(d),
            Err(e) => panic!("{name}: parse failed: {e:?}"),
        }
    }
    g.reserve_prefix("std");
    for (i, src) in files.iter().enumerate() {
        match parse_file(&mut g, (STD.len() + i) as u32, src, &ParseOptions::default()) {
            Ok(d) => out.extend(d),
            Err(e) => panic!("file {i}: parse failed: {e:?}"),
        }
    }
    out
}

/// A fresh empty directory under Cargo's per-target temporary directory, removed on drop.
pub struct TempDir(pub PathBuf);

impl TempDir {
    pub fn new(tag: &str) -> TempDir {
        static N: AtomicU64 = AtomicU64::new(0);
        let n = N.fetch_add(1, Ordering::Relaxed);
        let p = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("vow-cache-{tag}-{}-{n}", std::process::id()));
        let _ = std::fs::remove_dir_all(&p);
        std::fs::create_dir_all(&p).expect("create temp dir");
        // It is a cache in most tests.
        #[cfg(unix)]
        std::fs::set_permissions(&p, std::os::unix::fs::PermissionsExt::from_mode(0o700)).expect("chmod");
        TempDir(p)
    }

    pub fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

pub fn parse(src: &str) -> Vec<Decl> {
    parse_in(0, src)
}

pub fn parse_in(file: u32, src: &str) -> Vec<Decl> {
    let mut g = Globals::with_builtins();
    match parse_file(&mut g, file, src, &ParseOptions::default()) {
        Ok(d) => d,
        Err(e) => panic!("parse failed: {e:?}"),
    }
}

pub fn open(dir: &Path) -> Cache {
    Cache::open(dir).expect("open cache")
}

pub fn cached(dir: &Path) -> CachedEnv {
    CachedEnv::new(Some(open(dir)))
}

pub type Out = Result<Decl, Vec<Diag>>;

pub fn run(env: &mut CachedEnv, decls: &[Decl]) -> Vec<Out> {
    decls.iter().map(|d| env.check_decl(d)).collect()
}

/// Every global name a declaration introduces.
pub fn names_of(d: &Decl) -> Vec<Name> {
    let mut v: Vec<Name> = d.names().cloned().collect();
    match d {
        Decl::Data(dd) => v.extend(dd.ctors.iter().map(|c| Name::from(format!("{}.{}", dd.name, c.name)))),
        Decl::Fn(f) if f.decreases.is_some() => v.push(format!("{}.unfold", f.name).into()),
        _ => {}
    }
    v
}

/// Every term of a declaration printed in scope, one per line.
pub fn pretty_decl(d: &Decl) -> String {
    let mut out = String::new();
    let mut names: Vec<Name> = Vec::new();
    let mut line = |t: &Term, names: &[Name]| {
        out.push_str(&pretty(t, names));
        out.push('\n');
    };
    match d {
        Decl::Data(dd) => {
            for p in &dd.params {
                line(&p.ty, &names);
                names.push(p.name.clone());
            }
            for c in &dd.ctors {
                let mut ns = names.clone();
                for f in &c.fields {
                    line(&f.ty, &ns);
                    ns.push(f.name.clone());
                }
            }
        }
        Decl::Fn(f) => {
            for p in &f.params {
                line(&p.ty, &names);
                names.push(p.name.clone());
            }
            line(&f.ret, &names);
            if let Some(m) = &f.decreases {
                line(m, &names);
            }
            line(&f.body, &names);
        }
        Decl::Rec(r) => return r.members().map(|f| pretty_decl(&Decl::Fn(f.clone()))).collect(),
        Decl::Axiom(a) => line(&a.ty, &names),
        Decl::Extern(e) => {
            for p in &e.params {
                line(&p.ty, &names);
                names.push(p.name.clone());
            }
            line(&e.ret, &names);
        }
        Decl::TypeConst(c) => {
            for p in &c.params {
                line(&p.ty, &names);
                names.push(p.name.clone());
            }
        }
    }
    out
}

/// A complete, comparable description of a check result: the full serialisation
/// (names and spans included), the printed terms, or the diagnostics.
pub fn describe(r: &Out) -> String {
    match r {
        Ok(d) => format!("ok {:?}\n{}", testing::encode_decl(d), pretty_decl(d)),
        Err(diags) => format!("err {diags:?}"),
    }
}

pub fn describe_all(rs: &[Out]) -> Vec<String> {
    rs.iter().map(describe).collect()
}

/// What the environment says about each of `names`.
pub fn env_report(env: &Env, names: &[Name]) -> String {
    let mut out = String::new();
    for n in names {
        let decl = env.decl(n).map(|d| describe(&Ok(d.clone())));
        let ty = env.global_type(n).map(|t| pretty(&t, &[]));
        out.push_str(&format!(
            "{n}: checked={} derived={} rec_arg={:?} type={ty:?} decl={decl:?}\n",
            env.is_checked(n),
            env.is_derived(n),
            env.rec_arg(n)
        ));
    }
    out.push_str(&format!("axioms={:?} has_errors={}\n", env.axioms(), env.has_errors()));
    out
}

fn mk(t: Term) -> TermRef {
    Rc::new(t)
}

/// Further declarations that use each of `names`: for a global `g` of type `T`, one that
/// checks (`fn probe_ok_i() -> T { g }`), one with a hole and one with an ill-typed body,
/// all at distinct spans so diagnostic spans can be compared.
pub fn probes(env: &Env, names: &[Name]) -> Vec<Decl> {
    let mut out = Vec::new();
    for (i, n) in names.iter().enumerate() {
        let Some(ty) = env.global_type(n) else { continue };
        let at = |k: u32| Span::new(7, 10_000 + 100 * i as u32 + k, 10_000 + 100 * i as u32 + k + 5);
        let bodies = [
            ("ok", mk(Term::Global { name: n.clone(), span: at(1) })),
            ("hole", mk(Term::Hole { span: at(2) })),
            ("bad", mk(Term::Type { level: 7, span: at(3) })),
        ];
        for (tag, body) in bodies {
            out.push(Decl::Fn(FnDecl {
                assumes: Vec::new(),
                limits: Vec::new(),
                kind: FnKind::Total,
                name: format!("probe_{tag}_{i}").into(),
                params: Vec::new(),
                ret: ty.clone(),
                body,
                compile: false,
                export: false,
                constant: false,
                member: None,
                decreases: None,
                ends: vow_core::Ends::Unsaid,
                span: at(0),
                lends: None,
            }));
        }
    }
    out
}

/// Number of entry files (not temporaries) in a cache.
pub fn entry_count(cache: &Cache) -> usize {
    std::fs::read_dir(cache.entries_dir())
        .map(|it| it.filter_map(|e| e.ok()).filter(|e| !e.file_name().to_string_lossy().starts_with('.')).count())
        .unwrap_or(0)
}

/// Leftover temporary files in a cache.
pub fn tmp_count(cache: &Cache) -> usize {
    std::fs::read_dir(cache.entries_dir())
        .map(|it| it.filter_map(|e| e.ok()).filter(|e| e.file_name().to_string_lossy().starts_with('.')).count())
        .unwrap_or(0)
}
