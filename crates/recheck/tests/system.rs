//! The procs that the compiler gives to `std/process.vow`, `std/pty.vow` and `std/term.vow`: a call with an argument or a result
//! of another type is refused by both checkers, and the call that only hands on its own parameters is accepted.

mod common;

use common::terms::*;
use common::*;
use std::collections::HashSet;
use vow_core::{Decl, ExternDecl, FnDecl, Overflow, Param, Span, Term, TermRef};
use vow_kernel::Env;
use vow_recheck::Rechecker;
use vow_syntax::{parse_file, Globals, ParseOptions};

/// `path` after everything that it imports.
fn with_imports(path: &str, seen: &mut HashSet<String>, all: &mut Vec<(String, bool)>) {
    if !seen.insert(path.into()) {
        return;
    }
    let text = std::fs::read_to_string(repo().join(path)).expect(path);
    for line in text.lines() {
        if let Some(rest) = line.strip_prefix("import \"") {
            with_imports(rest.split('"').next().expect("a path"), seen, all);
        }
    }
    all.push((text, true));
}

/// Other types than `ty`: one that has nothing to do with it but is copied or owned like it, and the same with another size.
fn others(ty: &TermRef, proof: bool) -> Vec<TermRef> {
    let is = |n: &str| matches!(&**ty, Term::Global { name, .. } if &**name == n);
    let other = if proof {
        "i64"
    } else if is("i64") || is("Unit") {
        "Bool"
    } else if is("Str") {
        "io.Handle"
    } else {
        "Str"
    };
    let mut sized = false;
    let smaller = rewrite(ty, &mut |t| match &**t {
        Term::Int { value, .. } => {
            sized = true;
            Some(int(value - 1))
        }
        _ => None,
    });
    let mut all = vec![gl(other)];
    // `0 <= len` has numbers, too, and `-1 <= len` says less.
    all.extend(sized.then_some(smaller));
    all
}

/// `proc wrong(the parameters of b, x: extra) -> ret { b(..) }`, with `x` in the place `at`.
fn call(b: &ExternDecl, ret: &TermRef, extra: Option<(usize, TermRef)>) -> Decl {
    let mut params: Vec<Param> = b.params.clone();
    if let Some((at, ty)) = &extra {
        params.push(Param { name: "wrong".into(), ty: ty.clone(), ..b.params[*at].clone() });
    }
    let last = params.len() as u32 - u32::from(!params.is_empty());
    let args: Vec<TermRef> = (0..b.params.len())
        .map(|i| match &extra {
            Some((at, _)) if *at == i => var(0),
            _ => var(last - i as u32),
        })
        .collect();
    Decl::Fn(FnDecl {
        assumes: Vec::new(),
        limits: Vec::new(),
        kind: b.kind,
        name: "calls".into(),
        params,
        ret: ret.clone(),
        lends: None,
        body: app(gl(&b.name), &args),
        export: false,
        compile: false,
        constant: false,
        member: None,
        ends: vow_core::Ends::Unsaid,
        decreases: None,
        span: Span::NONE,
    })
}

#[test]
fn a_wrong_type_is_refused_for_each() {
    vow_kernel::with_big_stack(|| {
        let mut files = std_sources();
        let mut seen = HashSet::new();
        for path in ["std/pty.vow", "std/term.vow"] {
            with_imports(path, &mut seen, &mut files);
        }
        let (mut g, mut env, mut rc) = (Globals::with_builtins(), Env::new(), Rechecker::new());
        let mut found = Vec::new();
        for (i, (text, b)) in files.iter().enumerate() {
            // As the compiler reads these modules: a loop that counts its rounds ends because the sum is tested.
            g.set_overflow(i as u32, Overflow::Trap);
            for d in parse_file(&mut g, i as u32, text, &ParseOptions { allow_builtin: *b, visible: None }).expect("std parses") {
                let d = env.check_decl(&d).unwrap_or_else(|e| panic!("`{}`: {e:?}", d.name()));
                rc.add(&d).unwrap_or_else(|e| panic!("`{}`: {e:?}", d.name()));
                match d {
                    Decl::Extern(d) if ["process.", "pty.", "term."].iter().any(|m| d.name.starts_with(m)) => found.push(d),
                    _ => {}
                }
            }
        }
        let names: Vec<&str> = found.iter().map(|d| &*d.name).collect();
        let want = [
            "process.pipe_once",
            "process.start_once",
            "process.wait_once",
            "process.signal_once",
            "process.id_once",
            "process.end",
            "process.share",
            "pty.open_once",
            "term.screen_once",
            "term.hold_once",
            "term.release_once",
        ];
        assert!(want.iter().all(|w| names.contains(w)), "{names:?}");
        let refused = |d: &Decl, what: String| {
            let codes = |r: Result<(), Vec<vow_core::Diag>>| match r {
                Ok(()) => Vec::new(),
                Err(e) => e.iter().map(|d| d.code).collect::<Vec<_>>(),
            };
            let ours = codes(rc.clone().add(d));
            assert!(ours.contains(&"E2602"), "the second checker about {what}: {ours:?}");
            let kernel = codes(env.clone().check_decl(d).map(|_| ()));
            assert!(!kernel.is_empty(), "the kernel accepts {what}");
        };
        for b in &found {
            let good = call(b, &b.ret, None);
            let good = env.clone().check_decl(&good).unwrap_or_else(|e| panic!("{}: {e:?}", b.name));
            rc.clone().add(&good).unwrap_or_else(|e| panic!("{}: {e:?}", b.name));
            for (i, p) in b.params.iter().enumerate() {
                for ty in others(&p.ty, p.mult == vow_core::Mult::Ghost) {
                    refused(&call(b, &b.ret, Some((i, ty.clone()))), format!("{}, argument {i}: {ty:?}", b.name));
                }
            }
            for ty in others(&b.ret, false) {
                refused(&call(b, &ty, None), format!("{}, result: {ty:?}", b.name));
            }
        }
    });
}
