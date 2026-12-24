//! The sample programs under `tests/fixtures` must parse and resolve.

mod common;
use common::*;
use vow_syntax::{parse_file, Globals, ParseOptions};

const FIXTURES: &[(&str, &str)] = &[
    ("nat.vow", include_str!("fixtures/nat.vow")),
    ("eq.vow", include_str!("fixtures/eq.vow")),
    ("div.vow", include_str!("fixtures/div.vow")),
    ("bounded.vow", include_str!("fixtures/bounded.vow")),
    ("fib.vow", include_str!("fixtures/fib.vow")),
    ("light.vow", include_str!("fixtures/light.vow")),
    ("misc.vow", include_str!("fixtures/misc.vow")),
];

#[test]
fn every_fixture_parses() {
    let dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures");
    // Only the programs: a runnable fixture also has a `.expected` output file, which the
    // end-to-end tests in vow-cli compare against.
    let on_disk = std::fs::read_dir(&dir)
        .expect("fixtures dir")
        .filter(|e| {
            e.as_ref()
                .is_ok_and(|e| e.path().extension().is_some_and(|x| x == "vow"))
        })
        .count();
    assert_eq!(on_disk, FIXTURES.len(), "every fixture file is listed here");
    for (name, src) in FIXTURES {
        let mut globals = Globals::with_builtins();
        if let Err(diags) = parse_file(&mut globals, 0, src, &ParseOptions::default()) {
            panic!("{name} failed:\n{}", render(&diags));
        }
    }
}

#[test]
fn nat_fixture_golden() {
    let expected = "\
type Nat() : Type(0) { zero | succ(n: Nat) }
fn add(n: Nat, m: Nat) -> Nat = (match n@1 with _ | zero => m@1 | succ(k) => (Nat.succ (add k@1 m@2)))
fn cong_succ(a: Nat, b: Nat, ghost h: (Eq Nat a@1 b@0)) -> (Eq Nat (Nat.succ a@2) (Nat.succ b@1)) = \
(Eq.elim Nat a@2 b@1 (lam y: Nat. (lam e: (Eq Nat a@3 y@0). (Eq Nat (Nat.succ a@4) (Nat.succ y@1)))) h@0 (refl Nat (Nat.succ a@2)))
fn add_zero(n: Nat) -> (Eq Nat (add n@0 Nat.zero) n@0) = \
(match n@0 with _ | zero => (refl Nat Nat.zero) | succ(k) => (cong_succ (add k@1 Nat.zero) k@1 (add_zero k@1)))
fn to_i64(n: Nat) -> i64 = (match n@0 with _ | zero => 0 | succ(k) => (i64.add (to_i64 k@1) 1))
fn three() -> Nat = (Nat.succ (Nat.succ (Nat.succ Nat.zero)))
fn three_plus_zero() -> (Eq Nat (add three Nat.zero) three) = (add_zero three)";
    assert_eq!(ok(FIXTURES[0].1), expected);
}

#[test]
fn fib_fixture_hoists_in_order() {
    let printed = ok(FIXTURES[4].1);
    let main = printed
        .lines()
        .find(|l| l.starts_with("proc main"))
        .expect("main");
    assert_eq!(
        main,
        "proc main() -> i64 = \
(let t0 = (fib 10). (let _ = (io.print_i64 t0@0). \
(let t1 = (fib 50). (let _ = (io.print_i64 t1@0). \
(let x = (fib_slow 15). (let _ = (io.print_i64 x@0). \
(let t2 = (fib 20). (let t3 = (fib_slow 20). (let _ = (io.print_i64 (i64.sub t2@1 t3@0)). 0)))))))))"
    );
    let slow = printed
        .lines()
        .find(|l| l.starts_with("proc fib_slow"))
        .expect("fib_slow");
    assert_eq!(
        slow,
        "proc fib_slow(n: i64) -> i64 = (match (i64.lt n@0 2) with _ | true => n@1 | false => (let t0 = (fib_slow (i64.sub n@1 1)). (let t1 = (fib_slow (i64.sub n@2 2)). (i64.add t0@1 t1@0))))"
    );
}

#[test]
fn fixtures_as_stdlib_then_user_file() {
    // The driver parses an embedded library first and the user's file second.
    let mut globals = Globals::with_builtins();
    parse_file(&mut globals, 0, FIXTURES[0].1, &ParseOptions::default()).expect("library parses");
    let user = "proc main() -> i64 { to_i64(add(three(), three())) }";
    let decls =
        parse_file(&mut globals, 1, user, &ParseOptions::default()).expect("user file parses");
    assert_eq!(
        decl(&decls[0]),
        "proc main() -> i64 = (to_i64 (add three three))"
    );
    // Redeclaring a library name in the user file is a duplicate.
    let diags = parse_file(
        &mut globals,
        1,
        "fn add(a: i64) -> i64 { a }",
        &ParseOptions::default(),
    )
    .unwrap_err();
    assert_eq!(diags[0].code, "E1003");
}

/// The version 1 programs under `tests/fixtures/v1`, each parsed after the standard
/// library. They are end-to-end tests for the later stages too.
const V1: &[(&str, &str)] = &[
    ("array_sum.vow", include_str!("fixtures/v1/array_sum.vow")),
    ("array_max.vow", include_str!("fixtures/v1/array_max.vow")),
    ("strings.vow", include_str!("fixtures/v1/strings.vow")),
    ("list.vow", include_str!("fixtures/v1/list.vow")),
    ("invariant.vow", include_str!("fixtures/v1/invariant.vow")),
    ("countdown.vow", include_str!("fixtures/v1/countdown.vow")),
    ("group.vow", include_str!("fixtures/v1/group.vow")),
    ("host.vow", include_str!("fixtures/v1/host.vow")),
];
const SHAPES: &str = include_str!("fixtures/v1/geometry/shapes.vow");
const GEOMETRY_MAIN: &str = include_str!("fixtures/v1/geometry/main.vow");

#[test]
fn every_v1_fixture_parses() {
    let dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/v1");
    let on_disk = std::fs::read_dir(&dir)
        .expect("v1 fixtures dir")
        .filter(|e| {
            e.as_ref()
                .is_ok_and(|e| e.path().extension().is_some_and(|x| x == "vow"))
        })
        .count();
    assert_eq!(
        on_disk,
        V1.len(),
        "every single-file v1 fixture is listed here"
    );
    for (name, src) in V1 {
        assert_eq!(vow_syntax::imports(1, src), Ok(Vec::new()), "{name}");
        if let Err(diags) = parse_std(src) {
            panic!("{name} failed:\n{}", render(&diags));
        }
        assert!(
            src.contains("Expected output:"),
            "{name} documents its output"
        );
    }
}

#[test]
fn geometry_fixture_resolves_its_import() {
    use std::collections::HashSet;
    let mut globals = std_globals();
    // The driver reads the root's imports first, then loads them in dependency order.
    let imports = vow_syntax::imports(2, GEOMETRY_MAIN).expect("imports parse");
    assert_eq!(imports.len(), 1);
    assert_eq!(imports[0].path, "shapes.vow");
    let at = GEOMETRY_MAIN.find("\"shapes.vow\"").unwrap() as u32;
    assert_eq!(imports[0].span, vow_core::Span::new(2, at, at + 12));
    let std_only: HashSet<u32> = [0].into();
    let options = ParseOptions {
        allow_builtin: false,
        visible: Some(&std_only),
    };
    parse_file(&mut globals, 1, SHAPES, &options).unwrap_or_else(|d| panic!("{}", render(&d)));
    let both: HashSet<u32> = [0, 1].into();
    let options = ParseOptions {
        allow_builtin: false,
        visible: Some(&both),
    };
    let decls = parse_file(&mut globals, 2, GEOMETRY_MAIN, &options)
        .unwrap_or_else(|d| panic!("{}", render(&d)));
    assert_eq!(
        decl(&decls[0]),
        "proc main() -> i64 = (let _ = (io.print_i64 (Rect.area (Rect.mk 3 4))). \
(let _ = (io.print_i64 (Rect.area (Rect.square 5))). 0))"
    );
    // Without the import the same file cannot see the shapes.
    let mut globals2 = std_globals();
    parse_file(&mut globals2, 1, SHAPES, &ParseOptions::default()).expect("shapes");
    let diags = parse_file(
        &mut globals2,
        2,
        GEOMETRY_MAIN,
        &ParseOptions {
            allow_builtin: false,
            visible: Some(&std_only),
        },
    )
    .unwrap_err();
    assert!(
        diags.iter().all(|d| d.code == "E1015"),
        "{}",
        render(&diags)
    );
    assert_eq!(diags.len(), 4);
}
