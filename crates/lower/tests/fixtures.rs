//! Every v1 fixture of the parser (crates/syntax/tests/fixtures/v1) type-checks and,
//! where it has a `main`, prints what its header promises, identically in the reference
//! interpreter, under Node as WebAssembly and as a native executable, freeing everything.

mod common;

use common::*;

fn fixture(rel: &str) -> String {
    std::fs::read_to_string(repo().join("crates/syntax/tests/fixtures/v1").join(rel)).unwrap()
}

/// The output and result a fixture's header comment promises.
fn expected(src: &str) -> (String, i64) {
    let mut lines = src.lines().map(|l| l.strip_prefix("//").map(str::trim));
    lines.find(|l| l.is_some_and(|l| l.ends_with("Expected output:"))).expect("an expected-output header");
    let mut out = String::new();
    for l in lines {
        let l = l.expect("the header ends with `main: N`");
        if let Some(code) = l.strip_prefix("main: ") {
            return (out, code.parse().unwrap());
        }
        out.push_str(l);
        out.push('\n');
    }
    panic!("no `main:` line")
}

fn single(name: &str) {
    let src = fixture(name);
    assert_eq!(run_all(&src), expected(&src), "{name}");
}

#[test]
fn array_max() {
    single("array_max.vow");
}

#[test]
fn array_sum() {
    single("array_sum.vow");
}

#[test]
fn countdown() {
    single("countdown.vow");
}

#[test]
fn group() {
    single("group.vow");
}

#[test]
fn host() {
    single("host.vow");
}

#[test]
fn invariant() {
    single("invariant.vow");
}

#[test]
fn list() {
    single("list.vow");
}

#[test]
fn strings() {
    single("strings.vow");
}

#[test]
fn geometry() {
    let main = fixture("geometry/main.vow");
    let shapes = fixture("geometry/shapes.vow");
    assert_eq!(run_all_files(&[&shapes, &main]), expected(&main));
}

#[test]
fn host_exports_and_imports_under_node() {
    let env = check(&fixture("host.vow"));
    let p = vow_lower::lower(&env).unwrap();
    let s = wasm_session(&p, &[("main", vec![]), ("add", vec![2, 3]), ("greet", vec![7]), ("greet", vec![-1])]);
    assert_eq!(s.imports, "vow.print_i64,vow.abort,env.log");
    assert_eq!(s.exports, "main,add,greet,memory");
    assert_eq!(String::from_utf8(s.output).unwrap(), "42\n[7] hello from vow\n[-1] hello from vow\n");
    assert_eq!(
        s.exits,
        vec![vow_backend::Exit::Return(0), vow_backend::Exit::Return(5), vow_backend::Exit::Return(0), vow_backend::Exit::Return(0)]
    );
    assert_eq!((s.live_blocks, s.live_bytes), (0, 0));
    // For Linux, exports have no effect, so the extern is unreachable and the program builds.
    let linux = vow_lower::lower_for(&env, vow_backend::Target::X86_64Linux).unwrap();
    assert!(linux.imports.is_empty() && linux.exports.is_empty());
    // The Wasm lowering reaches the extern through `greet`, so it cannot target Linux.
    let e = vow_backend::validate_for(&p, vow_backend::Target::X86_64Linux).unwrap_err();
    assert_eq!(e.kind, vow_backend::ErrorKind::Unsupported);
}
