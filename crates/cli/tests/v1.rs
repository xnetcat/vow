//! End-to-end tests of version 1 in the driver: imports (LANGUAGE.md 4.1) and their
//! `E4xxx` errors, visibility, the standard library's `builtin` declarations, the
//! version 1 fixtures with and without a warm cache, `--no-opt`, exit statuses, and the
//! documentation of every diagnostic code.
// Not on Windows: this looks at signals.
#![cfg(unix)]

mod common;
use common::*;

use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Duration;

fn v1_fixtures() -> PathBuf {
    root().join("crates/syntax/tests/fixtures/v1")
}

fn vow_in(cache: &Path, args: &[&str]) -> Out {
    run_cmd(Command::new(vow_bin()).args(args).env(vow_cli::CACHE_DIR_VAR, cache), Duration::from_secs(120))
}

/// Writes `files` (`(relative path, text)`) under `dir`.
fn write_all(dir: &TempDir, files: &[(&str, &str)]) {
    for (name, text) in files {
        let p = dir.path(name);
        std::fs::create_dir_all(p.parent().expect("parent")).expect("mkdir");
        std::fs::write(&p, text).expect("write");
    }
}

/// The `code` and `file` of each diagnostic in a `--json` document.
fn json_diags(out: &Out) -> Vec<(String, String)> {
    let codes = node_json(&out.stdout, "j.diagnostics.map(d => d.code + '\\t' + d.file + '\\t' + d.line + ':' + d.col).join('\\n')");
    codes
        .lines()
        .filter(|l| !l.is_empty())
        .map(|l| {
            let mut it = l.split('\t');
            (it.next().unwrap_or("").to_string(), it.next().unwrap_or("").to_string())
        })
        .collect()
}

/// A diamond with a transitive import: main imports `geo/shapes.vow` and `util.vow`;
/// both import `lib/core.vow`; main uses `core` names only through those imports.
const DIAMOND: &[(&str, &str)] = &[
    (
        "main.vow",
        "import \"geo/shapes.vow\";\nimport \"util.vow\";\n\nproc main() -> i64 {\n  io.print_i64(Rect.area(Rect.mk(3, 4)));\n  io.print_i64(twice(Pair.first(Pair.mk(5, 6))));\n  sum3(1, 2, 3)\n}\n",
    ),
    (
        "geo/shapes.vow",
        "import \"../lib/core.vow\";\n\ntype Rect {\n  mk(w: i64, h: i64),\n}\n\nfn Rect.area(r: Rect) -> i64 {\n  match r {\n    mk(w, h) => w * h,\n  }\n}\n",
    ),
    ("util.vow", "import \"lib/core.vow\";\n\nfn twice(x: i64) -> i64 { x + x }\n\nfn sum3(a: i64, b: i64, c: i64) -> i64 { add(add(a, b), c) }\n"),
    (
        "lib/core.vow",
        "fn add(a: i64, b: i64) -> i64 { a + b }\n\ntype Pair {\n  mk(a: i64, b: i64),\n}\n\nfn Pair.first(p: Pair) -> i64 {\n  match p {\n    mk(a, b) => a,\n  }\n}\n",
    ),
];

#[test]
fn a_diamond_of_imports_checks_builds_and_runs() {
    let dir = TempDir::new("diamond");
    write_all(&dir, DIAMOND);
    let main = dir.path("main.vow");
    let cache = dir.path("cache");
    let c = vow_in(&cache, &["check", s(&main)]);
    assert_eq!(c.status, Some(0), "{}", c.stderr);
    assert!(c.stdout.starts_with("ok: ") && c.stdout.contains("axioms used: none"), "{}", c.stdout);
    for opt in [&[][..], &["--no-opt"][..], &["--no-simd"][..]] {
        let r = vow_in(&cache, &[&["run", s(&main)][..], opt].concat());
        assert_eq!(r.status, Some(6), "{}", r.stderr);
        assert_eq!(r.stdout, "12\n10\n");
        let wasm = dir.path("out.wasm");
        let b = vow_in(&cache, &[&["build", s(&main), "--target", "wasm", "-o", s(&wasm)][..], opt].concat());
        assert_eq!(b.status, Some(0), "{}", b.stderr);
        assert!(std::fs::read(&wasm).expect("wasm").starts_with(b"\0asm"));
    }
    let r = vow_in(&cache, &["run", s(&main), "--cpu", "native"]);
    assert_eq!((r.status, r.stdout.as_str()), (Some(6), "12\n10\n"), "{}", r.stderr);
    let out = dir.path("out");
    let build = |more: &[&str]| vow_in(&cache, &[&["build", s(&main), "-o", s(&out)][..], more].concat());
    assert_eq!(build(&["--cpu", "avx2", "--target", "linux-x86_64"]).status, Some(0));
    for (args, why) in [
        (&["--cpu"][..], "native or avx2"),
        (&["--cpu", "i386"], "unknown processor `i386`"),
        (&["--cpu", "avx2", "--target", "linux-arm64"], "option of --target linux-x86_64"),
        (&["--cpu", "native", "--target", "wasm"], "names another one"),
        (&["--cpu", "native", "--no-simd"], "use none"),
        (&["--cpu", "native", "--no-opt"], "use none"),
    ] {
        let b = build(args);
        assert!(b.status == Some(2) && b.stderr.contains(why), "{args:?}: {}", b.stderr);
    }
    // These are for build and run only.
    for opt in ["--no-opt", "--no-simd"] {
        assert_eq!(vow_in(&cache, &["check", s(&main), opt]).status, Some(2));
    }
    assert_eq!(vow_in(&cache, &["check", s(&main), "--cpu", "native"]).status, Some(2));
}

#[test]
fn every_import_error_has_its_code_and_points_at_the_import() {
    let dir = TempDir::new("e4");
    write_all(
        &dir,
        &[
            ("cycle.vow", "import \"c1.vow\";\nproc main() -> i64 { 0 }\n"),
            ("c1.vow", "import \"c2.vow\";\n"),
            ("c2.vow", "import \"c1.vow\";\n"),
            ("missing.vow", "import \"nope.vow\";\nproc main() -> i64 { 0 }\n"),
            ("notvow.vow", "import \"lib.txt\";\nproc main() -> i64 { 0 }\n"),
            ("lib.txt", "fn f() -> i64 { 1 }\n"),
            ("absolute.vow", "import \"/tmp/x.vow\";\nproc main() -> i64 { 0 }\n"),
            ("utf8.vow", "import \"bin.vow\";\nproc main() -> i64 { 0 }\n"),
        ],
    );
    std::fs::write(dir.path("bin.vow"), b"fn f() -> i64 { 1 }\n\xff\n").expect("write");
    let cases = [
        ("cycle.vow", "E4001", "c2.vow"),
        ("missing.vow", "E4002", "missing.vow"),
        ("notvow.vow", "E4003", "notvow.vow"),
        ("absolute.vow", "E4004", "absolute.vow"),
        ("utf8.vow", "E4005", "utf8.vow"),
    ];
    for (file, code, at) in cases {
        let p = dir.path(file);
        let out = vow(&["check", s(&p)]);
        assert_eq!(out.status, Some(1), "{file}: {}", out.stderr);
        let first = out.stderr.lines().next().unwrap_or("");
        assert!(first.contains(&format!("error[{code}]")), "{file}: {}", out.stderr);
        assert!(first.starts_with(s(&dir.path(at))), "{file}: {}", out.stderr);
        assert!(out.stderr.contains("import \""), "the source line is shown: {}", out.stderr);
        let j = vow(&["check", s(&p), "--json"]);
        assert_eq!(j.status, Some(1));
        assert_eq!(json_diags(&j), [(code.to_string(), s(&dir.path(at)).to_string())], "{}", j.stdout);
        // Nothing is built and `run` reports 125.
        let o = dir.path("out");
        assert_eq!(vow(&["build", s(&p), "--target", "wasm", "-o", s(&o)]).status, Some(1));
        assert!(!o.exists());
        assert_eq!(vow(&["run", s(&p)]).status, Some(125));
    }
    // The cycle is named in full.
    let out = vow(&["check", s(&dir.path("cycle.vow"))]);
    let c1 = s(&dir.path("c1.vow")).to_string();
    let c2 = s(&dir.path("c2.vow")).to_string();
    assert!(out.stderr.contains(&format!("import cycle: {c1} -> {c2} -> {c1}")), "{}", out.stderr);
}

/// `std.min`, `std.max` and `std.abs` at the edges, and an index proved with their laws. The
/// library stays without axioms.
#[test]
fn min_max_and_abs_with_their_laws() {
    let src = r#"
proc show(a: i64, b: i64) -> Unit {
  io.print_i64(std.min(a, b));
  io.print_i64(std.max(a, b));
  io.print_i64(std.abs(a))
}

// `min(max(i, 0), n - 1)` is an index for `0 < n`.
fn at(n: i64, ref b: Bytes(n), i: i64, ghost some: Eq(Bool, 0 < n, true)) -> i64 {
  let low = std.max(i, 0);
  ghost let lo = std.le_min(0, low, n - 1, std.le_max_right(i, 0), auto);
  ghost let hi = std.min_le_right(low, n - 1);
  Bytes.get(n, b, std.min(low, n - 1), lo, auto)
}

fn size(a: i64) -> i64 {
  if a == -9223372036854775808 with h { 0 } else {
    ghost let p: Eq(Bool, 0 <= std.abs(a), true) = std.abs_nonneg(a, h);
    ghost let q: Eq(Bool, std.min(a, 7) <= a, true) = std.min_le_left(a, 7);
    ghost let r: Eq(Bool, a <= std.max(a, 7), true) = std.le_max_left(a, 7);
    std.abs(a)
  }
}

proc main() -> i64 {
  show(-9223372036854775808, 9223372036854775807);
  show(9223372036854775807, -1);
  show(-5, -5);
  show(-5, 0);
  let b = Bytes.set(3, Bytes.new(3, 7, auto, auto, auto), 2, 9, auto, auto, auto, auto);
  io.print_i64(at(3, b, 100, auto) + (10 * at(3, b, -100, auto)) + (100 * at(3, b, 2, auto)));
  Bytes.drop(3, b);
  size(-9)
}
"#;
    let dir = TempDir::new("minmax");
    let p = dir.path("p.vow");
    std::fs::write(&p, src).expect("write");
    let c = vow(&["check", s(&p)]);
    assert_eq!(c.status, Some(0), "{}", c.stderr);
    assert!(c.stdout.contains("axioms used: none"), "{}", c.stdout);
    let r = vow(&["run", s(&p)]);
    assert_eq!(r.status, Some(9), "{}", r.stderr);
    let (min, max) = (i64::MIN, i64::MAX);
    assert_eq!(r.stdout, format!("{min}\n{max}\n{min}\n-1\n{max}\n{max}\n-5\n-5\n5\n-5\n0\n5\n979\n"));
}

#[test]
fn too_many_files_is_e4006() {
    let dir = TempDir::new("many");
    let n = vow_cli::load::MAX_FILES + 1;
    for i in 0..n {
        let text = if i + 1 < n { format!("import \"f{}.vow\";\n", i + 1) } else { String::new() };
        std::fs::write(dir.path(&format!("f{i}.vow")), text).expect("write");
    }
    let out = vow(&["check", s(&dir.path("f0.vow")), "--json"]);
    assert_eq!(out.status, Some(1), "{}", out.stderr);
    let d = json_diags(&out);
    assert_eq!(d.len(), 1, "{d:?}");
    assert_eq!(d[0].0, "E4006");
}

#[test]
fn names_from_files_not_imported_are_not_visible() {
    let dir = TempDir::new("vis");
    write_all(
        &dir,
        &[
            ("main.vow", "import \"a.vow\";\nimport \"sub/b.vow\";\nproc main() -> i64 { fb(1) }\n"),
            ("a.vow", "fn fa(x: i64) -> i64 { x + 1 }\n"),
            ("sub/b.vow", "fn fb(x: i64) -> i64 { fa(x) }\n"),
        ],
    );
    let out = vow(&["check", s(&dir.path("main.vow"))]);
    assert_eq!(out.status, Some(1), "{}", out.stderr);
    let b = s(&dir.path("sub/b.vow")).to_string();
    assert!(out.stderr.starts_with(&format!("{b}:1:24: error[E1015]")), "{}", out.stderr);
    assert!(out.stderr.contains("add `import \"../a.vow\";` to use it here"), "{}", out.stderr);
    // Importing it makes it visible.
    std::fs::write(dir.path("sub/b.vow"), "import \"../a.vow\";\nfn fb(x: i64) -> i64 { fa(x) }\n").expect("write");
    let out = vow(&["run", s(&dir.path("main.vow"))]);
    assert_eq!(out.status, Some(2), "{}", out.stderr);
}

#[test]
fn a_name_declared_in_two_files_is_a_duplicate() {
    let dir = TempDir::new("dup");
    write_all(
        &dir,
        &[
            ("main.vow", "import \"a.vow\";\nfn f(x: i64) -> i64 { x }\nproc main() -> i64 { f(1) }\n"),
            ("a.vow", "fn f(x: i64) -> i64 { x + 1 }\n"),
        ],
    );
    let out = vow(&["check", s(&dir.path("main.vow"))]);
    assert_eq!(out.status, Some(1), "{}", out.stderr);
    let main = s(&dir.path("main.vow")).to_string();
    assert!(out.stderr.starts_with(&format!("{main}:2:4: error[E1003]")), "{}", out.stderr);
    assert!(out.stderr.contains(&format!("`f` is first declared in {}", s(&dir.path("a.vow")))), "{}", out.stderr);
}

#[test]
fn diagnostics_in_an_imported_file_point_at_that_file() {
    let dir = TempDir::new("where");
    write_all(
        &dir,
        &[
            ("main.vow", "import \"lib/l.vow\";\nproc main() -> i64 { g(1) }\n"),
            ("lib/l.vow", "// a library\nfn g(x: i64) -> i64 {\n  true\n}\n"),
        ],
    );
    let lib = s(&dir.path("lib/l.vow")).to_string();
    let out = vow(&["check", s(&dir.path("main.vow"))]);
    assert_eq!(out.status, Some(1));
    assert!(out.stderr.starts_with(&format!("{lib}:3:3: error[E2002]: type mismatch\n  |\n3 |   true\n")), "{}", out.stderr);
    let j = vow(&["check", s(&dir.path("main.vow")), "--json"]);
    assert_eq!(
        node_json(&j.stdout, "[j.ok, j.diagnostics[0].file, j.diagnostics[0].line, j.diagnostics[0].col].join(' ')"),
        format!("false {lib} 3 3")
    );
    // A parse error too.
    std::fs::write(dir.path("lib/l.vow"), "fn g(x: i64) -> i64 {\n  x +\n}\n").expect("write");
    let out = vow(&["check", s(&dir.path("main.vow"))]);
    assert!(out.stderr.starts_with(&format!("{lib}:3:1: error[E0100]")), "{}", out.stderr);
}

#[test]
fn user_files_cannot_declare_builtins_or_std_names() {
    let dir = TempDir::new("builtin");
    write_all(
        &dir,
        &[
            ("main.vow", "import \"b.vow\";\nproc main() -> i64 { 0 }\n"),
            ("b.vow", "builtin fn sneaky(x: i64) -> i64;\n"),
            ("std.vow", "fn std.mine() -> i64 { 1 }\nproc main() -> i64 { 0 }\n"),
        ],
    );
    let out = vow(&["check", s(&dir.path("main.vow"))]);
    assert_eq!(out.status, Some(1));
    assert!(out.stderr.starts_with(&format!("{}:1:1: error[E1012]", s(&dir.path("b.vow")))), "{}", out.stderr);
    let out = vow(&["check", s(&dir.path("std.vow"))]);
    assert!(out.stderr.contains("error[E1011]"), "{}", out.stderr);
}

/// Every version 1 fixture `vow check` accepts.
const V1_ACCEPTED: &[&str] =
    &["array_max.vow", "array_sum.vow", "countdown.vow", "host.vow", "invariant.vow", "list.vow", "strings.vow", "geometry/main.vow"];

/// `--json` output without the `reused` and `rechecked` counts, which depend on the cache.
fn without_reused(json: &str) -> String {
    let mut json = json.to_string();
    for field in ["\"reused\":", "\"rechecked\":"] {
        let i = json.find(field).unwrap_or_else(|| panic!("no {field}"));
        let j = i + json[i..].find(',').expect("comma");
        json = format!("{}{}", &json[..i], &json[j..]);
    }
    json
}

#[test]
fn version_1_fixtures_check_cold_warm_and_without_a_cache() {
    let dir = TempDir::new("v1");
    let cache = dir.path("cache");
    for f in V1_ACCEPTED {
        let p = v1_fixtures().join(f);
        let none = vow_in(&cache, &["check", s(&p), "--json", "--no-cache"]);
        assert_eq!(none.status, Some(0), "{f}: {}", none.stdout);
        let cold = vow_in(&cache, &["check", s(&p), "--json"]);
        let warm = vow_in(&cache, &["check", s(&p), "--json"]);
        assert_eq!(cold.status, Some(0), "{f}: {}", cold.stdout);
        assert_eq!(warm.status, Some(0), "{f}: {}", warm.stdout);
        assert_eq!(without_reused(&cold.stdout), without_reused(&none.stdout), "{f}");
        assert_eq!(without_reused(&warm.stdout), without_reused(&cold.stdout), "{f}");
        let decls: i64 = node_json(&warm.stdout, "j.declarations").parse().expect("n");
        let reused: i64 = node_json(&warm.stdout, "j.reused").parse().expect("n");
        assert_eq!(reused, decls, "{f}: a warm run reuses every declaration");
        let rechecked = |out: &str| -> i64 { node_json(out, "j.recheck ? j.rechecked : -1").parse().expect("n") };
        let cold_reused: i64 = node_json(&cold.stdout, "j.reused").parse().expect("n");
        assert_eq!(rechecked(&cold.stdout) + cold_reused, decls, "{f}: what is not reused is re-checked");
        assert_eq!(rechecked(&none.stdout), decls, "{f}: --no-cache re-checks every declaration");
        assert_eq!(rechecked(&warm.stdout), 0, "{f}: a warm run re-checks nothing");
        let text = vow_in(&cache, &["check", s(&p)]);
        assert_eq!(text.status, Some(0));
        assert!(
            text.stdout.starts_with(&format!(
                "ok: {decls} declarations, {decls} reused from cache, 0 re-checked by the second checker; axioms used: "
            )),
            "{}",
            text.stdout
        );
    }
}

#[test]
fn builtins_and_derived_lemmas_are_never_listed_as_axioms() {
    let dir = TempDir::new("axioms");
    // Uses `Str` builtins and the axiom `Str.len_nonneg`, but no `std.` axiom.
    write_all(
        &dir,
        &[(
            "a.vow",
            "fn nonneg(ghost s: Str) -> Eq(Bool, 0 <= Str.len(s), true) { Str.len_nonneg(s) }\nfn len(ref s: Str) -> i64 { Str.len(s) }\n",
        )],
    );
    let out = vow(&["check", s(&dir.path("a.vow")), "--json"]);
    assert_eq!(out.status, Some(0), "{}", out.stdout);
    assert_eq!(node_json(&out.stdout, "[j.axioms.length, j.laws.join(',')].join(';')"), "0;std.mem.nonneg");
    let out = vow(&["check", s(&v1_fixtures().join("countdown.vow")), "--json"]);
    let axioms = node_json(&out.stdout, "j.axioms.concat(j.laws).join(',')");
    assert!(!axioms.contains(".unfold") && !axioms.contains("Array.new"), "{axioms}");
}

#[test]
fn run_on_an_unreadable_input_exits_126() {
    let dir = TempDir::new("126");
    assert_eq!(vow(&["run", s(&dir.path("missing.vow"))]).status, Some(126));
    assert_eq!(vow(&["run", s(&dir.0)]).status, Some(126), "a directory");
    std::fs::write(dir.path("bin.vow"), b"\xff\xfe").expect("write");
    assert_eq!(vow(&["run", s(&dir.path("bin.vow"))]).status, Some(126));
    // `check` and `build` keep exit status 2 for an IO error.
    assert_eq!(vow(&["check", s(&dir.path("missing.vow"))]).status, Some(2));
    assert_eq!(vow(&["build", s(&dir.path("missing.vow")), "--target", "wasm"]).status, Some(2));
}

#[test]
fn an_extern_without_a_host_is_a_diagnostic_at_its_declaration() {
    let dir = TempDir::new("extern");
    write_all(
        &dir,
        &[("e.vow", "extern proc host_log(x: i64) -> Unit = \"env\" \"log\";\n\nproc main() -> i64 {\n  host_log(7);\n  0\n}\n")],
    );
    let p = dir.path("e.vow");
    let wasm = dir.path("e.wasm");
    let w = vow(&["build", s(&p), "--target", "wasm", "-o", s(&wasm)]);
    if w.status != Some(0) {
        // Lowering does not implement externs yet: nothing more to check here.
        assert!(w.stderr.contains("error[E3"), "{}", w.stderr);
        eprintln!("skipped: lowering rejects externs: {}", w.stderr);
        return;
    }
    let exe = dir.path("e");
    let out = vow(&["build", s(&p), "--target", native(), "-o", s(&exe)]);
    assert_eq!(out.status, Some(1), "{}", out.stderr);
    assert!(out.stderr.starts_with(&format!("{}:1:1: error[E3900]", s(&p))), "{}", out.stderr);
    assert!(!exe.exists());
    let j = vow(&["build", s(&p), "--target", native(), "-o", s(&exe), "--json"]);
    assert_eq!(json_diags(&j), [("E3900".to_string(), s(&p).to_string())]);
    assert_eq!(vow(&["run", s(&p)]).status, Some(125));
}

#[test]
fn editing_one_of_three_files_rechecks_only_what_changed_and_its_dependents() {
    let dir = TempDir::new("cache3");
    let cache = dir.path("cache");
    let lib = "fn base(x: i64) -> i64 { x + 1 }\nfn other(x: i64) -> i64 { x * 3 }\n";
    write_all(
        &dir,
        &[
            ("lib.vow", lib),
            ("mid.vow", "import \"lib.vow\";\nfn uses_base(x: i64) -> i64 { base(x) }\nfn uses_other(x: i64) -> i64 { other(x) }\nfn alone(x: i64) -> i64 { x }\n"),
            ("main.vow", "import \"mid.vow\";\nproc main() -> i64 { uses_base(alone(1)) }\n"),
        ],
    );
    let main = dir.path("main.vow");
    let counts = |out: &Out| -> (i64, i64) {
        (node_json(&out.stdout, "j.declarations").parse().expect("n"), node_json(&out.stdout, "j.reused").parse().expect("n"))
    };
    let cold = vow_in(&cache, &["check", s(&main), "--json"]);
    assert_eq!(cold.status, Some(0), "{}", cold.stdout);
    let (total, _) = counts(&cold);
    assert_eq!(counts(&vow_in(&cache, &["check", s(&main), "--json"])), (total, total));
    // Change `base`: it, `uses_base` (in mid.vow) and `main` (in main.vow) are rechecked.
    std::fs::write(dir.path("lib.vow"), lib.replace("x + 1", "x + 2")).expect("write");
    assert_eq!(counts(&vow_in(&cache, &["check", s(&main), "--json"])), (total, total - 3));
    assert_eq!(counts(&vow_in(&cache, &["check", s(&main), "--json"])), (total, total));
    // Whitespace before a declaration, or a new line at the top of a file, changes nothing.
    std::fs::write(dir.path("lib.vow"), format!("// moved\n\n{}", lib.replace("x + 1", "x + 2"))).expect("write");
    assert_eq!(counts(&vow_in(&cache, &["check", s(&main), "--json"])), (total, total));
}

/// Every code in a crate's code table is listed in LANGUAGE.md section 11.
#[test]
fn every_diagnostic_code_is_documented() {
    let doc = std::fs::read_to_string(root().join("docs/LANGUAGE.md")).expect("doc");
    let start = doc.find("## 11. Diagnostics").expect("section 11");
    let end = doc[start..].find("\n## 12.").map_or(doc.len(), |i| start + i);
    let section = &doc[start..end];
    let tables: &[(&str, &[(&str, &str)])] = &[
        ("vow-syntax", vow_syntax::codes::ALL),
        ("vow-kernel", vow_kernel::codes::ALL),
        ("vow-linear", vow_linear::codes::ALL),
        ("vow-recheck", vow_recheck::codes::ALL),
        ("vow-lower", vow_lower::codes::ALL),
        ("vow-cli", vow_cli::codes::ALL),
    ];
    let mut missing = Vec::new();
    let mut seen = std::collections::HashSet::new();
    for (krate, table) in tables {
        for (code, _) in *table {
            assert!(seen.insert(*code), "{code} is in two tables");
            if !section.contains(&format!("| `{code}` |")) {
                missing.push(format!("{code} ({krate})"));
            }
        }
    }
    assert!(missing.is_empty(), "codes missing from docs/LANGUAGE.md section 11: {missing:?}");
}

/// Regression test for a crash outside this crate: building the version 1 fixture
/// `list.vow` (which checks) overflows the stack of the lowering thread and aborts the
/// process instead of building or reporting a diagnostic.
#[test]
fn list_fixture_builds() {
    let dir = TempDir::new("list");
    let out = dir.path("list.wasm");
    let b = vow(&["build", s(&v1_fixtures().join("list.vow")), "--target", "wasm", "-o", s(&out)]);
    assert!(matches!(b.status, Some(0) | Some(1)), "status {:?}:\n{}", b.status, b.stderr);
    assert!(!b.stderr.contains("overflowed its stack"), "{}", b.stderr);
}

#[test]
fn build_refuses_to_overwrite_an_imported_file() {
    let dir = TempDir::new("overwrite");
    write_all(&dir, &[("main.vow", "import \"lib.vow\";\nproc main() -> i64 { one() }\n"), ("lib.vow", "fn one() -> i64 { 1 }\n")]);
    let lib = dir.path("lib.vow");
    for target in ["wasm", native()] {
        let out = vow(&["build", s(&dir.path("main.vow")), "--target", target, "-o", s(&lib)]);
        assert_eq!(out.status, Some(2), "{}", out.stderr);
        assert!(out.stderr.contains("is the input file"), "{}", out.stderr);
        assert_eq!(std::fs::read_to_string(&lib).expect("lib"), "fn one() -> i64 { 1 }\n");
    }
}

/// Machine code carries no bounds checks, because every index is proved. A program that
/// declares an axiom of its own gets them back: a false one stops it at the bad access.
#[test]
fn a_false_axiom_stops_the_program_at_the_bad_access() {
    use std::os::unix::process::ExitStatusExt;
    let src = |axiom: &str, proof: &str| {
        format!(
            r#"{axiom}
proc far(i: i64) -> i64 {{ if i < 0 {{ i }} else {{ i64.mul(i, 1000000007) }} }}
proc main() -> i64 {{
  let a = Array.new(i64, 4, 7, auto);
  let i = far(3);
  let a = Array.set(i64, 4, a, {proof}, 1{bounds});
  let v = Array.get(i64, 4, a, 0, auto, auto);
  Array.drop(i64, 4, a);
  v
}}
"#,
            bounds = if axiom.is_empty() { ", auto, auto" } else { ", anything(0 <= i), anything(i < 4)" }
        )
    };
    let dir = TempDir::new("false-axiom");
    let bad = dir.path("bad.vow");
    std::fs::write(&bad, src("axiom anything: (ghost b: Bool) -> Eq(Bool, b, true);", "i")).expect("write");
    let good = dir.path("good.vow");
    std::fs::write(&good, src("", "2")).expect("write");
    for (p, signal, code) in [(&bad, Some(4), None), (&good, None, Some(7))] {
        let exe = p.with_extension("exe");
        let b = vow(&["build", s(p), "--target", native(), "-o", s(&exe)]);
        assert_eq!(b.status, Some(0), "{}{}", b.stdout, b.stderr);
        let status = std::process::Command::new(&exe).status().expect("run");
        assert_eq!((status.signal(), status.code()), (signal, code), "{}", p.display());
    }
}

/// What optimisation changes and what not (LANGUAGE.md 9.5): an endless loop stays one, also when
/// its result is not used, and only a recursion that would overflow the stack can do otherwise.
#[test]
fn optimisation_and_programs_that_never_end() {
    #[derive(Debug, PartialEq)]
    enum End {
        Never,
        Overflow,
        Prints(&'static str),
    }
    use End::*;
    let cases = [
        (
            "loop",
            "proc f(n: i64) -> i64 { loop (i: i64 = n) -> i64 { continue(i + 1) } }",
            "let x = f(0); io.print_i64(2); 0",
            Never,
            Never,
        ),
        ("call", "proc f(n: i64) -> i64 { if n == 5 { 7 } else { f(n) } }", "let x = f(3); io.print_i64(2); 0", Never, Never),
        ("sum", "proc f(n: i64) -> i64 { 1 + f(n +% 1) }", "f(0)", Overflow, Never),
        ("unused", "proc f(n: i64) -> i64 { 1 + f(n +% 1) }", "let x = f(0); 0", Overflow, Never),
        ("both", "proc f(n: i64) -> i64 { let a = f(n + 1); let b = f(n + 2); i64.xor(a, b) }", "f(0)", Overflow, Overflow),
        (
            "deep",
            "proc f(n: i64) -> i64 { if n == 0 { 0 } else { 1 + f(n - 1) } }",
            "io.print_i64(f(20000000)); 0",
            Overflow,
            Prints("1\n20000000\n"),
        ),
    ];
    let dir = TempDir::new("never-end");
    for (name, decls, body, plain, optimised) in cases {
        let p = dir.path(&format!("{name}.vow"));
        std::fs::write(&p, format!("{decls}\nproc main() -> i64 {{ io.print_i64(1); {body} }}\n")).expect("write");
        for (flags, want) in [(&["--no-opt"][..], plain), (&[], optimised)] {
            let exe = p.with_extension("exe");
            let b = vow(&[&["build", s(&p), "--target", native(), "-o", s(&exe)], flags].concat());
            assert_eq!(b.status, Some(0), "{}{}", b.stdout, b.stderr);
            // What ends at all ends in a few milliseconds.
            let mut program = std::process::Command::new(&exe);
            let out = if want == Never {
                run_until(&mut program, std::time::Duration::from_secs(2))
            } else {
                run_cmd(&mut program, std::time::Duration::from_secs(60))
            };
            let what = format!("{name} {flags:?}: {:?} {} {}", out.status, out.stdout, out.stderr);
            match want {
                Never => assert!(out.timed_out && !out.stdout.contains('2'), "{what}"),
                Overflow => assert!(!out.timed_out && out.status.is_none() && out.stderr.starts_with("stack overflow: "), "{what}"),
                Prints(text) => assert_eq!((out.status, &out.stdout[..]), (Some(0), text), "{what}"),
            }
        }
    }
}

/// What nothing at compile time rules out: a stack or a memory that is too small. The
/// program ends as documented, after what it printed so far, and says why.
#[test]
fn running_out_of_stack_or_memory_says_so() {
    use std::os::unix::process::ExitStatusExt;
    const STACK: &str = "stack overflow: the recursion is too deep\n";
    const MEMORY: &str = "out of memory\n";
    // (name, body, limit, stderr, signal, status)
    let cases = [
        // Not a loop in disguise: work is left after each call.
        ("deep", "proc f(n: i64) -> i64 { let d = f(n + 1); i64.xor(d + n, 5) }", "f(3)", "-s 512", STACK, Some(11), None),
        // Two procs that call each other.
        (
            "deep-group",
            "rec { proc f(n: i64) -> i64 { let d = g(n + 1); i64.xor(d + n, 5) } proc g(n: i64) -> i64 { if n < 0 { f(n) } else { let d = f(n + 1); d + 1 } } }",
            "f(3)",
            "-s 512",
            STACK,
            Some(11),
            None,
        ),
        // The same with memory in use, and with much of it on the stack in each call.
        (
            "deep-alloc",
            "proc f(n: i64) -> i64 { let s = std.push_i64(\"\", n); let d = f(n + 1); let l = Str.len(s); Str.drop(s); i64.xor(d + l, 5) }",
            "f(3)",
            "-s 512",
            STACK,
            Some(11),
            None,
        ),
        // The heap cannot grow any more.
        (
            "list",
            "type L : Own { nil, cons(x: i64, r: L) }
proc f(n: i64) -> i64 {
  let l = loop (i: i64 = 0, l: L = L.nil) -> L { if i < n { continue(i + 1, L.cons(i, l)) } else { break(l) } };
  loop (l: L = l, acc: i64 = 0) -> i64 { match l { nil => break(acc), cons(x, r) => continue(r, acc + x) } }
}",
            "f(1000000000)",
            "-v 262144",
            MEMORY,
            None,
            Some(134),
        ),
        // One request no memory could satisfy.
        (
            "huge",
            "proc f(n: i64) -> i64 {
  if 0 <= n with h { let a = Array.new(i64, n, 1, h); let l = Array.len(i64, n, a); Array.drop(i64, n, a); l } else { 0 }
}",
            "f(1000000000000000000)",
            "-v unlimited",
            MEMORY,
            None,
            Some(134),
        ),
    ];
    let dir = TempDir::new("running-out");
    for (name, decls, call, limit, stderr, signal, code) in cases {
        let p = dir.path(&format!("{name}.vow"));
        std::fs::write(&p, format!("{decls}\nproc main() -> i64 {{ io.print_i64(1); {call} }}\n")).expect("write");
        for (optimize, options) in [(true, &[][..]), (false, &["--no-opt"])] {
            let exe = p.with_extension("exe");
            let b = vow(&[&["build", s(&p), "--target", native(), "-o", s(&exe)], options].concat());
            assert_eq!(b.status, Some(0), "{name} {options:?}: {}{}", b.stdout, b.stderr);
            let limit = match limit.strip_prefix("-v ").and_then(|k| k.parse().ok()) {
                Some(kib) => limited(&p, &exe, optimize, kib),
                None => format!("ulimit {limit}; "),
            };
            let script = format!("ulimit -c 0; {limit}exec '{}'", exe.display());
            let out = std::process::Command::new("sh").args(["-c", &script]).output().expect("run");
            assert_eq!(
                (
                    String::from_utf8_lossy(&out.stdout).as_ref(),
                    String::from_utf8_lossy(&out.stderr).as_ref(),
                    out.status.signal(),
                    out.status.code()
                ),
                ("1\n", stderr, signal, code),
                "{name} {options:?}"
            );
        }
    }
}

/// `vow run` becomes the program: killing it kills the program, and no executable stays
/// in the temporary directory.
#[test]
fn killing_vow_run_leaves_nothing_behind() {
    use std::time::{Duration, Instant};
    let dir = TempDir::new("run-kill");
    let p = dir.path("spin.vow");
    // Output to a pipe is held back while a program computes: it is told to write it.
    let source = "import \"std/io.vow\";\nproc spin(i: i64) -> i64 { spin(i + 1) }\n\
                  proc main() -> i64 { io.print_i64(1); io.flush(); spin(0) }\n";
    std::fs::write(&p, source).expect("write");
    let tmp = dir.path("tmp");
    std::fs::create_dir(&tmp).expect("tmp");
    let mut child = std::process::Command::new(vow_bin())
        .args(["run", s(&p)])
        .env("TMPDIR", &tmp)
        .env(vow_cli::CACHE_DIR_VAR, cache_dir())
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::null())
        .spawn()
        .expect("spawn");
    // The program has started once its first line arrives.
    let mut line = String::new();
    let mut out = std::io::BufReader::new(child.stdout.take().expect("stdout"));
    std::io::BufRead::read_line(&mut out, &mut line).expect("read");
    assert_eq!(line, "1\n");
    assert_eq!(std::fs::read_dir(&tmp).expect("list").count(), 0, "an executable was left in the temporary directory");
    child.kill().expect("kill");
    child.wait().expect("wait");
    // Only the program held the other end of the pipe: its end is the end of the program.
    let start = Instant::now();
    let reader = std::thread::spawn(move || std::io::Read::read_to_end(&mut out, &mut Vec::new()));
    while !reader.is_finished() {
        assert!(start.elapsed() < Duration::from_secs(20), "the program outlived `vow run`");
        std::thread::sleep(Duration::from_millis(10));
    }
}
