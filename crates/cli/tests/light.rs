//! The short forms of LANGUAGE.md 3.7 in whole programs: each is the same core term as the long
//! form, over every example and the whole library too, and none of them gets a program accepted
//! that is refused in full. `vow fmt --light` and `vow expand` go from one to the other.

mod common;
use common::*;

use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Mutex;

use vow_cli::fmt::light::{in_full, lighten_from, Before, Meaning};
use vow_cli::STD_MODULES;

/// Both checkers, with a cache of their verdicts for the library.
fn checker() -> Box<dyn vow_cli::DeclChecker> {
    let cache = vow_cache::Cache::open(cache_dir()).expect("a cache");
    Box::new(vow_cache::CachedEnv::with_second_checker(Some(cache), Some(Box::new(vow_recheck::Rechecker::new()))))
}

/// The names of the declarations of `src` with the hashes of their core terms, after both checkers
/// accepted them.
#[track_caller]
fn meaning(src: &str) -> Meaning {
    meaning_of(vow_cli::check_program(checker(), "p.vow", src), src)
}

#[track_caller]
fn meaning_of(checked: vow_cli::Checked, src: &str) -> Meaning {
    let said: Vec<String> = checked.diags.iter().map(|d| format!("{} {} {}", d.code, d.message, d.notes.join("; "))).collect();
    assert!(checked.ok(), "{src}\n{}", said.join("\n"));
    let named = |n: &str| Some(vow_kernel::sha256(n.as_bytes()));
    checked.user_decls.iter().map(|d| (d.name().to_string(), vow_kernel::decl_hash(d, &named))).collect()
}

/// Both texts are the same declarations.
#[track_caller]
fn same(short: &str, long: &str) {
    let (a, b) = (meaning(short), meaning(long));
    let differ: Vec<&String> = a.iter().zip(&b).filter(|(x, y)| x != y).map(|(x, _)| &x.0).collect();
    assert!(a.len() == b.len() && differ.is_empty(), "{differ:?} of\n{short}");
}

/// The codes and messages of `src`, which has to be refused.
#[track_caller]
fn refused(src: &str) -> Vec<(&'static str, String)> {
    let checked = vow_cli::check_program(checker(), "p.vow", src);
    assert!(!checked.ok(), "accepted:\n{src}");
    checked.diags.iter().map(|d| (d.code, format!("{} | {}", d.message, d.notes.join(" | ")))).collect()
}

/// The only diagnostic of `src` has the code `code`; its message and notes.
#[track_caller]
fn one(code: &str, src: &str) -> String {
    let d = refused(src);
    assert!(d.len() == 1 && d[0].0 == code, "{src}\n{d:#?}");
    d[0].1.clone()
}

/// Runs `src` with and without the optimiser and returns what it prints. Its status is 0.
#[track_caller]
fn prints(src: &str) -> String {
    let dir = TempDir::new("light");
    let file = dir.path("p.vow");
    std::fs::write(&file, src).expect("write");
    let out = vow(&["run", s(&file), "--no-cache"]);
    let plain = vow(&["run", s(&file), "--no-cache", "--no-opt"]);
    assert_eq!((out.status, &out.stdout), (plain.status, &plain.stdout), "{}", out.stderr);
    assert_eq!(out.status, Some(0), "{src}\n{}", out.stderr);
    out.stdout
}

// ----- the same core terms -----------------------------------------------------------------

#[test]
fn the_program_of_the_guide() {
    let short = "fn book(ghost n: i64, seats: Array(i64, n), at: i64) -> Array(i64, n) where 0 <= at && at < n {
  Array.set(seats, at, 1)
}
proc main() {
  let seats = book(Array.new(40, 0), 12);
  print($\"seat 12: {seats[12]}\\n\");
  Array.drop(seats);
}
";
    let long = "fn book(ghost n: i64, seats: Array(i64, n), at: i64, ghost ok: Eq(Bool, 0 <= at && at < n, true)) -> Array(i64, n) {
  Array.set(i64, n, seats, at, 1, auto, auto)
}
proc main() -> i64 {
  let seats = book(40, Array.new(i64, 40, 0, auto), 12, auto);
  std.print(Str.concat(std.push_i64(\"seat 12: \", Array.get(i64, 40, seats, 12, auto, auto)), \"\\n\"));
  Array.drop(i64, 40, seats);
  0
}
";
    same(short, long);
    assert_eq!(prints(short), "seat 12: 1\n");
}

#[test]
fn what_a_call_leaves_out_is_what_the_long_one_says() {
    let lib = "import \"std/vec.vow\";\nimport \"std/option.vow\";\nimport \"std/list.vow\";\n";
    for (short, long) in [
        // From an argument, from two of them, and from the type that is expected.
        ("fn t(ref v: vec.Vec(i64)) -> i64 { vec.len(v) }", "fn t(ref v: vec.Vec(i64)) -> i64 { vec.len(i64, v) }"),
        ("fn t(v: vec.Vec(i64)) -> vec.Vec(i64) { vec.push(v, 1) }", "fn t(v: vec.Vec(i64)) -> vec.Vec(i64) { vec.push(i64, v, 1) }"),
        ("fn t() -> vec.Vec(i64) { vec.new() }", "fn t() -> vec.Vec(i64) { vec.new(i64) }"),
        ("fn t() -> option.Option(i64) { option.Option.none() }", "fn t() -> option.Option(i64) { option.Option.none(i64) }"),
        ("fn t() -> option.Option(i64) { option.Option.some(3) }", "fn t() -> option.Option(i64) { option.Option.some(i64, 3) }"),
        // A lambda without types.
        (
            "fn t(ref v: vec.Vec(i64)) -> i64 { vec.fold(v, 0, fn(acc, ref x) => acc + x) }",
            "fn t(ref v: vec.Vec(i64)) -> i64 { vec.fold(i64, i64, v, 0, fn(acc: i64, ref x: i64) => acc + x) }",
        ),
        (
            "fn t(v: list.List(i64)) -> list.List(i64) { list.map(v, fn(x) => x + 1) }",
            "fn t(v: list.List(i64)) -> list.List(i64) { list.map(i64, i64, v, fn(x: i64) => x + 1) }",
        ),
        (
            "fn t(f: i64 -> i64) -> i64 { f(1) } fn u() -> i64 { t(fn(x) => x * 2) }",
            "fn t(f: i64 -> i64) -> i64 { f(1) } fn u() -> i64 { t(fn(x: i64) => x * 2) }",
        ),
        // Equations show their parts.
        (
            "fn t(ghost a: i64, ghost b: i64, ghost h: Eq(i64, a, b)) -> Eq(i64, b, a) { std.sym(h) }",
            "fn t(ghost a: i64, ghost b: i64, ghost h: Eq(i64, a, b)) -> Eq(i64, b, a) { std.sym(i64, a, b, h) }",
        ),
        // One that a later parameter with its name hides from the types after it, not from the one before.
        (
            "fn f(ghost n: i64, ref b: Bytes(n), n: i64) -> i64 { n } fn t(ref b: Bytes(4)) -> i64 { f(b, 7) }",
            "fn f(ghost n: i64, ref b: Bytes(n), n: i64) -> i64 { n } fn t(ref b: Bytes(4)) -> i64 { f(4, b, 7) }",
        ),
        // A type parameter of the declaration itself.
        (
            "fn t(ghost T: Own, v: vec.Vec(T), x: T) -> vec.Vec(T) { vec.push(v, x) }",
            "fn t(ghost T: Own, v: vec.Vec(T), x: T) -> vec.Vec(T) { vec.push(T, v, x) }",
        ),
    ] {
        same(&format!("{lib}{short}"), &format!("{lib}{long}"));
    }
}

/// A size that is there at run time is the variable that has it, not the way it was computed.
#[test]
fn a_size_is_not_computed_again() {
    let f = "fn len(n: i64, ref a: Array(i64, n)) -> i64 { n }
fn slow(n: i64) -> i64 decreases n { if 0 < n { slow(n - 1) + slow(n - 1) } else { 1 } }
proc make(n: i64) -> Array(i64, n) where 0 <= n { Array.new(n, 0) }\n";
    let proc = |call: &str| {
        format!(
            "{f}proc t(k: i64) {{ let n = slow(k); if 0 <= n {{ let a = make(n); print({call}); Array.drop(a); }} else {{ Unit.unit }} }}"
        )
    };
    same(&proc("len(a)"), &proc("len(n, a)"));
    let proc = |call: &str| {
        format!("{f}proc t(k: i64) {{ if 0 <= slow(k) {{ let a = make(slow(k)); print({call}); Array.drop(a); }} else {{ Unit.unit }} }}")
    };
    meaning(&proc("len(slow(k), a)"));
    let said = one("E2070", &proc("len(a)"));
    assert!(said.contains("`n` and would compute it again: `slow(k)`") && said.contains("`len(n, a)`"), "{said}");
    // Arithmetic and fields are what they cost.
    let proc = |call: &str| {
        format!("{f}type P {{ mk(w: i64, h: i64) }}\nproc t(p: P) {{ if 0 <= p.w * p.h {{ let a = make(p.w * p.h); print({call}); Array.drop(a); }} else {{ Unit.unit }} }}")
    };
    meaning(&proc("len(p.w * p.h, a)"));
}

#[test]
fn elements_by_number() {
    let lib = "import \"std/vec.vow\";\n";
    same(
        &format!("{lib}fn t(ghost n: i64, ref a: Array(i64, n), ref v: vec.Vec(i64), ref b: Bytes(4), ref s: Str) -> i64 where 1 < n, 0 < vec.len(v), 2 < Str.len(s) {{ a[1] + v[0] + b[3] + s[2] }}"),
        &format!("{lib}fn t(ghost n: i64, ref a: Array(i64, n), ref v: vec.Vec(i64), ref b: Bytes(4), ref s: Str, ghost _: Eq(Bool, 1 < n, true), ghost _: Eq(Bool, 0 < vec.len(i64, v), true), ghost _: Eq(Bool, 2 < Str.len(s), true)) -> i64 {{ Array.get(i64, n, a, 1, auto, auto) + vec.at(i64, v, 0, auto, auto) + Bytes.get(4, b, 3, auto, auto) + Str.byte(s, 2, auto, auto) }}"),
    );
    // An element that owns something is lent.
    let own = "type D : Own { mk(name: Str, n: i64) } derive (free)\n";
    let t = |ret: &str, body: &str| format!("{lib}{own}fn t(ref v: vec.Vec(D), ghost h: 1 < vec.len(D, v)) -> {ret} {{ {body} }}");
    same(&t("i64", "Str.len(v[1].name) + v[0].n"), &t("i64", "Str.len(vec.at(D, v, 1, auto, auto).name) + vec.at(D, v, 0, auto, auto).n"));
    for body in ["v[1]", "{ let d = v[1]; d }", "{ D.free(v[1]); D.mk(\"\", 1) }"] {
        let long = body.replace("v[1]", "vec.at(D, v, 1, auto, auto)");
        let codes = |body: &str| refused(&t("D", body)).into_iter().map(|d| d.0).collect::<Vec<_>>();
        assert_eq!(codes(body), codes(&long), "{body}");
    }
    // The proofs are asked for as in the long form.
    for i in ["2", "-1", "i"] {
        let short = refused(&format!("fn t(ref a: Array(i64, 2), i: i64) -> i64 {{ a[{i}] }}"));
        let long = refused(&format!("fn t(ref a: Array(i64, 2), i: i64) -> i64 {{ Array.get(i64, 2, a, {i}, auto, auto) }}"));
        assert_eq!(short.iter().map(|d| d.0).collect::<Vec<_>>(), long.iter().map(|d| d.0).collect::<Vec<_>>());
    }
    let said = one("E2072", "fn t(n: i64) -> i64 { n[0] }");
    assert!(said.contains("actual: i64") && said.contains("`Array`"), "{said}");
    // A type of the program is another one, whatever its functions are called.
    one("E2072", "type my.Vec(T: Type) { mk(x: i64) }\nfn my.at(ghost T: Type, v: my.Vec(T), i: i64) -> i64 { 7 }\nfn t(v: my.Vec(i64)) -> i64 { v[100] }");
}

#[test]
fn texts() {
    let lib = "import \"std/float.vow\";\n";
    let head = "type T { a(n: i64), b } derive (show)\n";
    same(
        &format!("{lib}{head}fn t(n: i64, x: f64, b: Bool, ref s: Str, y: T) -> Str {{ $\"n {{n}} {{x}}{{b}}, {{s}} {{y}}.\" }}"),
        &format!(
            "{lib}{head}fn t(n: i64, x: f64, b: Bool, ref s: Str, y: T) -> Str {{ Str.concat(std.append(Str.concat(Str.concat(Str.concat(std.append(float.push(Str.concat(std.push_i64(\"n \", n), \" \"), x), std.show_bool(b)), \", \"), s), \" \"), T.show(y)), \".\") }}"
        ),
    );
    // What a call gives is freed after it was added.
    same(
        "fn f(n: i64) -> Str { \"x\" } fn t() -> Str { $\"{f(1)}\" }",
        "fn f(n: i64) -> Str { \"x\" } fn t() -> Str { std.append(\"\", f(1)) }",
    );
    same("proc t(ref s: Str, n: i64) { print(n); print_line(n); print(s); print_line($\"{n}\") }", "proc t(ref s: Str, n: i64) -> Unit { std.print(std.push_i64(\"\", n)); std.print(Str.concat(std.push_i64(\"\", n), \"\\n\")); std.print(Str.concat(\"\", s)); std.print(Str.concat(std.push_i64(\"\", n), \"\\n\")) }");
}

#[test]
fn what_texts_print() {
    let out = prints(
        r#"import "std/float.vow";
type P : Own { mk(name: Str, n: i64) } derive (free, show)
type Box(ghost T: Type) { mk(x: T, n: i64) }
fn Box.show(ghost T: Type, b: Box(T)) -> Str { $"box {b.n}" }
proc next(x: i64) -> i64 { print($"<{x}>"); x }
proc main() {
  let p = P.mk(Str.concat("a", "b"), 3);
  print_line($"{p.name} {p.n} {p.name} {p}");
  print_line($"{next(1)}{next(2)}{next(3) + next(4)}");
  print_line($"{{}} {1.5} {-0x10} {1 < 2 && 2 < 1} {if 1 < 2 { "yes" } else { "no" }} {$"in {$"side {1}"}"}");
  print_line(Box.mk(true, 7));
  print_line("{p}");
  print_line($"");
  print($"{'a'}\n");
  P.free(p);
}
"#,
    );
    assert_eq!(out, "ab 3 ab mk(\"ab\", 3)\n<1><2><3><4>127\n{} 1.5 -16 false yes in side 1\nbox 7\n{p}\n\n97\n");
}

/// Texts that are printed, or built and dropped, leave nothing behind.
#[test]
fn texts_leak_nothing() {
    let src = "type T { a(n: i64), b } derive (show)
proc main() -> i64 {
  loop (i: i64 = 0, k: i64 = 0) -> i64 {
    if i < 300000 {
      let s = $\"{T.a(i)} {i} {Str.concat(\"0123456789012345678901234567890123456789\", \"x\")} {i < 7}\";
      let n = Str.len(s);
      Str.drop(s);
      continue(i + 1, k + n)
    } else { print_line(k); break(0) }
  }
}";
    in_32_mib(src);
}

/// Builds `src` and runs it with room for 32 MiB.
#[track_caller]
fn in_32_mib(src: &str) {
    let dir = TempDir::new("light");
    let (file, exe) = (dir.path("p.vow"), dir.path(&format!("p{}", std::env::consts::EXE_SUFFIX)));
    std::fs::write(&file, src).expect("write");
    let built = vow(&["build", s(&file), "--target", native(), "-o", s(&exe)]);
    assert_eq!(built.status, Some(0), "{}", built.stderr);
    let limit = limited(&file, &exe, true, 32 << 10);
    let out = run_cmd(
        std::process::Command::new("sh").arg("-c").arg(format!("{limit}exec \"$0\"")).arg(&exe),
        std::time::Duration::from_secs(60),
    );
    assert_eq!(out.status, Some(0), "{}{}", out.stdout, out.stderr);
}

/// `derive (schema)` reads the comments of a type: `vow fmt --light` and `vow expand` leave it the same schema.
#[test]
fn a_schema_keeps_its_comments_both_ways() {
    let before = "import \"std/json.vow\";

// What to look at.
//   In two lines.
type About : Own {
  about(
    // A name.
    topic: Str, most: i64, ghost ok: Eq(Bool, 0 < most, true)
  ),
} derive (free, schema)

type Bare : Own { bare(n: i64, ghost ok: Eq(Bool, 0 < n, true)) } derive (free, schema)
";
    let start = Before::new("p.vow", before, &|_| None).expect("a program");
    let mut hidden = Vec::new();
    let short = both_ways("p.vow", &start, before, &mut hidden);
    assert_eq!(hidden, [""; 0]);
    for kept in ["// What to look at.", "//   In two lines.", "// A name.", "0 < most"] {
        assert!(short.contains(kept) && !short.contains("Eq("), "{short}");
    }
    let long = in_full(start, &short).expect("it checks");
    let texts: Vec<&str> = long.iter().filter_map(|l| l.text.as_ref()).map(|(t, _)| &t[..]).collect();
    assert!(texts.len() == 2 && texts[0].contains("// A name.") && !texts[0].contains("What to look"), "{texts:?}");
}

/// A text with so many parts that it would be nested too deeply in full stays, and what is in its values is written out. One with fewer is
/// written out itself.
#[test]
fn long_texts_stay() {
    for (values, stays) in [(60, false), (100, true), (300, true)] {
        let src = format!("proc f(n: i64) -> Str {{ $\"// {}\" }}\n", "{n + 1} // ".repeat(values));
        let start = Before::new("p.vow", &src, &|_| None).expect("a program");
        let mut hidden = Vec::new();
        both_ways("p.vow", &start, &src, &mut hidden);
        assert_eq!(hidden, [""; 0], "{values}");
        let long = in_full(start, &src).expect("it checks");
        let kept = long.first().and_then(|l| l.text.as_ref()).is_none_or(|(t, _)| t.contains("$\""));
        assert_eq!(kept, stays, "{values}");
    }
}

/// `//` in a text with values is no comment, and one between its values stays.
#[test]
fn addresses_in_texts_with_values() {
    let src = "proc main() {
  let host = i64.add(4, 5);
  print_line($\"http://{host}/{1}\");
  let n = i64.add(1, 2); // a sum
  print_line($\"{n} // {n}\")
}
";
    let start = Before::new("p.vow", src, &|_| None).expect("a program");
    let mut hidden = Vec::new();
    let short = both_ways("p.vow", &start, src, &mut hidden);
    assert_eq!(hidden, [""; 0]);
    assert!(short.contains("// a sum") && short.contains("$\"http://{host}/{1}\""), "{short}");
    let long = in_full(start, &short).expect("it checks");
    let (text, exact) = long[0].text.as_ref().expect("in full");
    assert!(*exact && text.contains("\"http://\"") && !text.contains("$\""), "{text}");
}

// ----- every file ----------------------------------------------------------------------------

/// Calls `f` with each of `all`, a few at a time.
fn each<T: Sync>(all: &[T], f: impl Fn(&T) + Sync) {
    let next = AtomicUsize::new(0);
    std::thread::scope(|scope| {
        for _ in 0..4 {
            scope.spawn(|| {
                while let Some(x) = all.get(next.fetch_add(1, Ordering::SeqCst)) {
                    f(x);
                }
            });
        }
    });
}

/// `src` with short forms, and that without short forms again: always the same core terms. Returns
/// the text with short forms. `hidden` gets the declarations whose text in full has a variable that
/// another one hides.
fn both_ways(what: &str, before: &Before, src: &str, hidden: &mut Vec<String>) -> String {
    let wanted = before.meaning(src).unwrap_or_else(|d| panic!("{what}: {d:?}"));
    let short = lighten_from(before.clone(), src).unwrap_or_else(|e| panic!("{what}: {e:?}"));
    assert!(before.meaning(&short).is_ok_and(|m| m == wanted), "{what}: the short forms are another program");
    let mut long = short.clone();
    for l in in_full(before.clone(), &short).unwrap_or_else(|d| panic!("{what}: {d:?}")).into_iter().rev() {
        match l.text {
            // In full it is a type without the function `T.check`, which others may use.
            Some((text, true)) if is_refinement(&text) => {}
            Some((text, true)) => long.replace_range(l.span.start as usize..l.span.end as usize, &text),
            Some((_, false)) => hidden.push(format!("{what}: {}", l.name)),
            None => panic!("{what}: `{}` has no text in full", l.name),
        }
    }
    let now =
        before.meaning(&long).unwrap_or_else(|d| panic!("{what}: in full it does not check: {:?}\n{}", d[0], around(&long, d[0].span)));
    let differ: Vec<&String> = now.iter().zip(&wanted).filter(|(x, y)| x != y).map(|(x, _)| &x.0).collect();
    assert!(now.len() == wanted.len() && differ.is_empty(), "{what}: in full {differ:?} are other declarations");
    let left = in_full(before.clone(), &long).unwrap_or_default();
    for l in &left {
        if let Some((text, true)) = l.text.as_ref().filter(|(text, _)| !is_refinement(text)) {
            panic!(
                "{what}: a short form is left in `{}`:\n{}\nwhich is in full\n{text}",
                l.name,
                &long[l.span.start as usize..l.span.end as usize]
            );
        }
    }
    short
}

fn is_refinement(text: &str) -> bool {
    text.contains("{ of(self: ")
}

/// The text of `src` near `span`.
fn around(src: &str, span: vow_core::Span) -> String {
    let lines: Vec<&str> = src.lines().collect();
    let line = src.bytes().take(span.start as usize).filter(|b| *b == b'\n').count();
    lines[line.saturating_sub(3)..lines.len().min(line + 3)].join("\n")
}

fn vow_files_under(dir: &Path) -> Vec<PathBuf> {
    let mut out = vow_files(dir);
    for d in std::fs::read_dir(dir).expect("a directory").flatten().filter(|e| e.path().is_dir()) {
        out.extend(vow_files_under(&d.path()));
    }
    out
}

#[test]
fn every_example_both_ways() {
    let rejected = root().join("examples/rejected");
    let files: Vec<PathBuf> = vow_files_under(&root().join("examples")).into_iter().filter(|p| !p.starts_with(&rejected)).collect();
    assert!(files.len() > 50, "{}", files.len());
    let hidden = Mutex::new(Vec::new());
    each(&files, |p| {
        let src = std::fs::read_to_string(p).expect("read");
        let before = Before::new(s(p), &src, &|_| None).unwrap_or_else(|d| panic!("{}: {d:?}", p.display()));
        let mut here = Vec::new();
        let short = both_ways(s(p), &before, &src, &mut here);
        hidden.lock().expect("no panic").extend(here);
        assert_eq!(lighten_from(before, &short).ok().as_ref(), Some(&short), "{}: not done at once", p.display());
    });
    assert_eq!(hidden.into_inner().expect("no panic"), [""; 0]);
}

/// It takes an hour of processor time and has the same answer on every system, so one of them does it all.
#[test]
fn every_module_of_the_library_both_ways() {
    let step = if cfg!(all(target_os = "linux", target_arch = "x86_64")) { 1 } else { 8 };
    let own = [("std.vow", vow_cli::STD_SOURCE)];
    let files: Vec<(&str, &str)> = own.iter().chain(STD_MODULES).step_by(step).copied().collect();
    let hidden = Mutex::new(Vec::new());
    each(&files, |(name, src)| {
        let before = Before::library(name, src).unwrap_or_else(|d| panic!("{name}: {d:?}"));
        let mut here = Vec::new();
        both_ways(name, &before, src, &mut here);
        hidden.lock().expect("no panic").extend(here);
    });
    // What these stand for in full cannot be written with the names that they have: a type in it needs a variable that another one
    // of that name hides, or a field that another field's type needs, or an `auto` that would be a `refl` if it were read again.
    // A new declaration does better without; if it cannot, it goes here.
    let known = [
        "bigint.vow: bigint.joined",
        "heap.vow: heap.fast",
        "heap.vow: heap.order.push_items",
        "heap.vow: heap.order.top_ordered",
        "heap.vow: heap.replace",
        "laws/bigdiv.vow: bigdiv.div_rem_is",
        "laws/bigdiv.vow: bigdiv.div_within",
        "laws/bigdiv.vow: bigdiv.divide_less",
        "laws/bigint.vow: bigint.digits.all_below",
        "laws/bigint.vow: bigint.digits.less_past",
        "laws/bigint.vow: bigint.of_above",
        "laws/bigint.vow: bigint.of_below",
        "laws/natural.vow: natural.less_more",
        "laws/ordcut.vow: ordcut.deep_to",
        "laws/ordcut.vow: ordcut.pop_leaf",
        "laws/ordcut.vow: ordcut.pop_some",
        "laws/ordmap.vow: ordmap.edge_is",
        "laws/ordmap.vow: ordmap.find_none",
        "laws/ordtree.vow: ordtree.fill_is",
        "laws/ordtree.vow: ordtree.out_twice",
        "laws/sort.vow: sort.check_saw",
        "laws/sort.vow: sort.finish_is",
        "laws/table.vow: table.change_here",
        "laws/table.vow: table.change_on",
        "laws/table.vow: table.renumber_is",
        "regex.vow: regex.start_from",
        "soa.vow: soa.last",
        "soa.vow: soa.set_other",
        "sort.vow: sort.check",
        "sort.vow: sort.risen",
        // The proof of a size is about a sum that is tested in front of it, and that has no name in the text.
        "bigint.vow: bigint.power_of_base",
        "bigint.vow: bigint.reduced",
        "regex.vow: regex.room",
        "regex.vow: regex.wide_room",
    ];
    let mut new = hidden.into_inner().expect("no panic");
    new.retain(|n| !known.contains(&n.as_str()));
    new.sort();
    assert_eq!(new, [""; 0]);
}

/// Writes the modules of `std/` with short forms, for a time when nobody else changes them:
/// `cargo test -p vow-cli --test light -- --ignored write_the_library`. It leaves out `builtins.vow` and
/// `std.vow`, whose signatures docs/LANGUAGE.md lists. Tests that name lines of `std/` need the new ones then.
#[test]
#[ignore = "changes the files of std/"]
fn write_the_library() {
    each(STD_MODULES, |(name, src)| {
        let before = Before::library(name, src).unwrap_or_else(|d| panic!("{name}: {d:?}"));
        let short = lighten_from(before, src).unwrap_or_else(|e| panic!("{name}: {e:?}"));
        let laid_out = |text: &str| vow_cli::fmt::format(text).unwrap_or_else(|e| panic!("{name}: {e:?}"));
        // A module with a layout of its own keeps it.
        let text = if laid_out(src) == *src { laid_out(&short) } else { short };
        std::fs::write(root().join("std").join(name), text).expect("write");
    });
}

// ----- attacks ---------------------------------------------------------------------------------

/// The names of the language in a short form are those of the language, whatever they mean around it.
#[test]
fn short_forms_capture_nothing() {
    let f = "fn f(ghost n: i64, i: i64) -> i64 where 0 <= i, i < n { i }\n";
    for name in ["Bool", "Eq", "i64", "Unit", "Str", "std", "auto_", "_n"] {
        let t = |x: &str| {
            format!("fn t({x}: i64, n: i64, ref s: Str) -> Str where 0 <= n, 1 <= n && n < {x} {{ $\"{{n}} {{s}} {{n < {x}}}\" }}")
        };
        // A type of the header would be the parameter.
        if !["i64", "Str"].contains(&name) {
            same(&t(name), &t("other"));
        }
        let t = |x: &str| format!("proc t({x}: i64) {{ print({x}); print_line($\"{{{x}}}\"); }}");
        same(&t(name), &t("other"));
    }
    // A condition without a name is not the variable before it, nor that of the caller.
    same(
        &format!("{f}fn t(a: i64) -> i64 where 0 <= a, a < 9 {{ f(9, a) }}"),
        &format!("{f}fn t(a: i64, ghost x: Eq(Bool, 0 <= a, true), ghost y: Eq(Bool, a < 9, true)) -> i64 {{ f(9, a, auto, auto) }}"),
    );
    // Two conditions, two facts: none of them hides the other.
    meaning("fn t(a: i64, b: i64) -> i64 < 3 where 0 <= a, a < b, b < 3 { auto }".replace("i64 < 3", "a < 3").as_str());
}

/// `print` is the program's when it declares one, before or after.
#[test]
fn a_print_of_the_program_is_its_own() {
    let own = "fn print(n: i64) -> i64 { n + 1 }\n";
    assert_eq!(prints(&format!("{own}proc main() {{ print_line(print(1)); }}")), "2\n");
    assert_eq!(refused(&format!("fn t() -> i64 {{ print(1) }}\n{own}"))[0].0, "E1001");
    same("fn t(print: i64 -> i64) -> i64 { print(1) }", "fn t(f: i64 -> i64) -> i64 { f(1) }");
    assert!(refused("proc t() { print(1, 2); }").iter().all(|d| d.0 == "E1001"));
}

/// Each of these is wrong in full, and as wrong in short.
#[test]
fn nothing_wrong_gets_in() {
    let book = "fn book(ghost n: i64, seats: Array(i64, n), at: i64) -> Array(i64, n) where 0 <= at, at < n { Array.set(seats, at, 1) }\n";
    let twice = "type Two(ghost T: Type) { mk(a: T, b: T) }\nfn twice(ghost T: Type, x: T) -> Two(T) { Two.mk(x, x) }\n";
    let sized = "type Box(ghost n: i64) { mk(i: i64) }\nfn both(ghost n: i64, a: Box(n), b: Box(n)) -> i64 { 0 }\nfn len(n: i64, b: Box(n)) -> i64 { n }\n";
    for (head, short, long) in [
        // Conditions that do not hold.
        (
            book,
            "proc t() { let a = book(Array.new(40, 0), 40); Array.drop(a); }",
            "proc t() { let a = book(40, Array.new(i64, 40, 0, auto), 40, auto, auto); Array.drop(i64, 40, a); }",
        ),
        ("type T { mk(n: i64) where 0 <= n }\n", "fn t(n: i64) -> T { T.mk(n) }", "fn t(n: i64) -> T { T.mk(n, auto) }"),
        (
            "",
            "proc t(n: i64) -> i64 { loop (i: i64 = n) -> i64 where 0 <= i { break(i) } }",
            "proc t(n: i64) -> i64 { loop (i: i64 = n, ghost l: Eq(Bool, 0 <= i, true) = auto) -> i64 { break(i) } }",
        ),
        (
            "",
            "proc t() -> i64 { loop (i: i64 = 0) -> i64 where 0 <= i { continue(i - 1) } }",
            "proc t() -> i64 { loop (i: i64 = 0, ghost l: Eq(Bool, 0 <= i, true) = auto) -> i64 { continue(i - 1, auto) } }",
        ),
        (
            "",
            "fn t(n: i64) -> 0 < n where 0 <= n { auto }",
            "fn t(n: i64, ghost h: Eq(Bool, 0 <= n, true)) -> Eq(Bool, 0 < n, true) { auto }",
        ),
        // Something that owns memory as a value that may be copied.
        (twice, "fn t(s: Str) -> i64 { let p = twice(s); 0 }", "fn t(s: Str) -> i64 { let p = twice(Str, s); 0 }"),
        // Two sizes for one, and a size that is not the one shown.
        (sized, "fn t(a: Box(1), b: Box(2)) -> i64 { both(a, b) }", "fn t(a: Box(1), b: Box(2)) -> i64 { both(1, a, b) }"),
        (
            "type P(ghost a: i64, ghost b: i64) { mk(i: i64) }\nfn same(ghost n: i64, p: P(n, n)) -> i64 { 0 }\n",
            "fn t(p: P(1, 2)) -> i64 { same(p) }",
            "fn t(p: P(1, 2)) -> i64 { same(1, p) }",
        ),
        // A size that is another one for each argument of a function value is none of the call's.
        (
            "type Box(ghost n: i64) { mk(i: i64) }\nfn of(ghost n: i64, g: (x: i64) -> Box(n)) -> i64 { 0 }\n",
            "fn t(g: (x: i64) -> Box(x)) -> i64 { of(g) }",
            "fn t(g: (x: i64) -> Box(x)) -> i64 { of(0, g) }",
        ),
        // What exists only while a program is checked, at run time.
        (sized, "fn t(ghost n: i64, b: Box(n)) -> i64 { len(b) }", "fn t(ghost n: i64, b: Box(n)) -> i64 { len(n, b) }"),
        // A recursive call that does not get smaller.
        (
            sized,
            "fn t(n: i64, b: Box(n)) -> i64 decreases n { if 0 < n { t(b) } else { 0 } }",
            "fn t(n: i64, b: Box(n)) -> i64 decreases n { if 0 < n { t(n, b) } else { 0 } }",
        ),
        // Effects, moves and leaks inside a text.
        ("proc p() -> i64 { 1 }\n", "fn t() -> Str { $\"{p()}\" }", "fn t() -> Str { std.push_i64(\"\", p()) }"),
        (
            "",
            "proc t(s: Str) { print($\"{s}\"); print($\"{Str.concat(s, \"\")}{s}\"); }",
            "proc t(s: Str) -> Unit { io.print_str(s); std.print(Str.concat(std.append(\"\", Str.concat(s, \"\")), s)); }",
        ),
        ("", "proc t(s: Str) { print($\"{s}\"); }", "proc t(s: Str) -> Unit { io.print_str(s); }"),
        ("", "proc t(s: Str) { Str.drop(s); print(s); }", "proc t(s: Str) -> Unit { Str.drop(s); io.print_str(s); }"),
        (
            "",
            "proc t() { let s = Str.concat(\"a\", \"b\"); print(s); }",
            "proc t() -> Unit { let s = Str.concat(\"a\", \"b\"); io.print_str(s); }",
        ),
        // A lambda that takes what it may only look at.
        (
            "import \"std/vec.vow\";\n",
            "fn t(ref v: vec.Vec(Str)) -> i64 { vec.fold(v, 0, fn(n, ref x) => { Str.drop(x); n }) }",
            "fn t(ref v: vec.Vec(Str)) -> i64 { vec.fold(Str, i64, v, 0, fn(n: i64, ref x: Str) => { Str.drop(x); n }) }",
        ),
        (
            "import \"std/vec.vow\";\n",
            "fn t(ref v: vec.Vec(Str)) -> i64 { vec.fold(v, 0, fn(n, x) => n) }",
            "fn t(ref v: vec.Vec(Str)) -> i64 { vec.fold(Str, i64, v, 0, fn(n: i64, x: Str) => n) }",
        ),
    ] {
        let codes = |text: &str| refused(&format!("{head}{text}")).into_iter().map(|d| d.0).collect::<Vec<_>>();
        assert_eq!(codes(short), codes(long), "{short}");
    }
}

/// A call never takes a value that it leaves out.
#[test]
fn what_is_given_away_is_written() {
    let head = "type Wrap(ghost s: Str) { mk(n: i64) }\nproc eat(s: Str, w: Wrap(s)) -> i64 { Str.drop(s); w.n }\nproc t() -> i64 { let s = Str.concat(\"a\", \"b\"); let w: Wrap(s) = Wrap.mk(3); ";
    meaning(&format!("{head}eat(s, w) }}"));
    let said = one("E2070", &format!("{head}eat(w) }}"));
    assert!(said.contains("this call would take") && said.contains("`eat(s, w)`"), "{said}");
}

/// What follows from nothing is an error that names what to write; nothing is tried.
#[test]
fn what_does_not_follow_is_an_error() {
    let lib = "import \"std/vec.vow\";\n";
    let said = one("E2070", &format!("{lib}fn t() -> i64 {{ let v = vec.new(); 0 }}"));
    assert!(said.contains("cannot tell `T`") && said.contains("`vec.new(T)`") && said.contains("let x: T = .."), "{said}");
    // The first argument would follow from what is expected, but only its own type may say it.
    let said = one("E2070", &format!("{lib}fn t() -> vec.Vec(i64) {{ vec.push(vec.new(), 1) }}"));
    assert!(said.contains("cannot tell `T`"), "{said}");
    let said = one("E2071", "fn t() -> i64 { let f = fn(x) => x; f(1) }");
    assert!(said.contains("the type of `x` is not known here"), "{said}");
    // A number of arguments that is neither all nor all but the first ones.
    let said = one("E2002", &format!("{lib}fn t(ref v: vec.Vec(i64)) -> i64 {{ vec.fold(v, 0) }}"));
    assert!(said.contains("gives 2 of 5 arguments"), "{said}");
    let said = one("E2002", &format!("{lib}fn t(ref v: vec.Vec(i64)) -> i64 {{ vec.fold(i64, v, 0, fn(a: i64, ref x: i64) => a) }}"));
    assert!(said.contains("gives 4 of 5 arguments"), "{said}");
    // A function that waits for its last arguments has the look of a short call.
    let size =
        "type Box(n: i64) { mk(x: i64) }\nfn size(n: i64, b: Box(n)) -> i64 { n }\nfn on(f: (b: Box(3)) -> i64) -> i64 { f(Box.mk(4)) }\n";
    let said = one("E2002", &format!("{size}fn t() -> i64 {{ on(size(3)) }}"));
    assert!(said.contains("leaves out `n`") && said.contains("`fn(b) => size(n, b)`"), "{said}");
    meaning(&format!("{size}fn t() -> i64 {{ on(fn(b) => size(3, b)) }}"));
    let said = one("E2002", &format!("{lib}fn t(v: vec.Vec(i64)) -> vec.Vec(i64) {{ vec.push(v, true) }}"));
    assert!(!said.contains("waits"), "{said}");
}

/// Which text a value has does not depend on what else a program contains.
#[test]
fn a_text_comes_from_the_file_of_the_type_or_this_one() {
    let dir = TempDir::new("light");
    let write = |name: &str, text: &str| std::fs::write(dir.path(name), text).expect("write");
    write("a.vow", "type D { d(n: i64) }\n");
    write("b.vow", "import \"a.vow\";\nexport fn D.show(x: D) -> Str { \"from b\" }\n");
    write("c.vow", "import \"a.vow\";\nimport \"b.vow\";\nproc main() { print_line(D.d(1)); }\n");
    let out = vow(&["check", s(&dir.path("c.vow")), "--no-cache"]);
    assert!(out.status == Some(1) && out.stderr.contains("error[E2073]"), "{}", out.stderr);
    write("c.vow", "import \"a.vow\";\nfn D.show(x: D) -> Str { \"from c\" }\nproc main() { print_line(D.d(1)); }\n");
    let out = vow(&["run", s(&dir.path("c.vow")), "--no-cache"]);
    assert_eq!((out.status, out.stdout.as_str()), (Some(0), "from c\n"), "{}", out.stderr);
}

/// The text of an `f64` is that of the library, whatever a program calls its own functions, and the
/// cache remembers no other.
#[test]
fn the_text_of_a_float_is_the_one_of_the_library() {
    let dir = TempDir::new("light");
    let (cache, file) = (dir.path("cache"), dir.path("p.vow"));
    let write = |name: &str, text: &str| std::fs::write(dir.path(name), text).expect("write");
    let run = |text: &str| {
        std::fs::write(&file, text).expect("write");
        let mut c = std::process::Command::new(vow_bin());
        c.args(["run", s(&file)]).env("VOW_CACHE_DIR", &cache);
        run_cmd(&mut c, std::time::Duration::from_secs(120))
    };
    let main = "proc main() { print_line(1.5); }\n";
    let own = "fn my_float.push(s: Str, x: f64) -> Str { Str.concat(s, \"own\") }\n";
    write("own.vow", own);
    write("lib.vow", "import \"std/float.vow\";\n");
    for refused in
        [format!("{own}{main}"), format!("import \"own.vow\";\n{main}"), format!("fn f64.show(x: f64) -> Str {{ \"own\" }}\n{main}")]
    {
        let out = run(&refused);
        assert!(
            out.status == Some(125) && out.stderr.contains("error[E2073]") && out.stderr.contains("import \"std/float.vow\";"),
            "{refused}{}{}",
            out.stdout,
            out.stderr
        );
    }
    // The same declarations with the library, which the first ones in the cache must not answer for.
    for shown in [
        format!("import \"std/float.vow\";\n{main}"),
        format!("import \"lib.vow\";\n{main}"),
        format!("import \"std/float.vow\";\nfn f64.show(x: f64) -> Str {{ \"own\" }}\n{main}"),
    ] {
        let out = run(&shown);
        assert_eq!((out.status, out.stdout.as_str()), (Some(0), "1.5\n"), "{shown}{}", out.stderr);
    }
    assert_eq!(run(main).status, Some(125));
}

#[test]
fn functions_that_are_no_text() {
    for show in [
        "fn D.show(x: D) -> i64 { 1 }",
        "fn D.show(x: D) -> Str where 1 < 0 { \"\" }",
        "fn D.show(n: i64, x: D) -> Str { \"\" }",
        "proc D.show(x: D) -> Str { \"\" }",
        "fn D.show(ghost x: D) -> Str { \"\" }",
    ] {
        let said = one("E2073", &format!("type D {{ d }}\n{show}\nfn t(x: D) -> Str {{ $\"{{x}}\" }}"));
        assert!(said.contains("actual: D") && said.contains("derive (show)"), "{said}");
    }
    assert!(one("E2073", "fn t(x: f64) -> Str { $\"{x}\" }").contains("import \"std/float.vow\";"));
    assert!(one("E2073", "fn t(ghost T: Type, x: T) -> Str { $\"{x}\" }").contains("actual: T"));
}

// ----- what people read -----------------------------------------------------------------------

/// A condition without a name is called what it says, and people read conditions, while `--json` has
/// the propositions.
#[test]
fn conditions_in_diagnostics() {
    let dir = TempDir::new("light");
    let file = dir.path("p.vow");
    let check = |src: &str| {
        std::fs::write(&file, src).expect("write");
        let out = vow(&["check", s(&file), "--no-cache"]);
        assert_eq!(out.status, Some(1), "{}", out.stdout);
        let json = vow(&["check", s(&file), "--no-cache", "--json"]);
        (out.stderr, json.stdout)
    };
    let (text, json) = check("fn f(n: i64) -> i64 where 0 <= n, n < 9 { n }\nfn t(n: i64) -> i64 where 0 <= n { f(n) }\n");
    assert!(text.contains("could not prove `n < 9`, argument 3 of `f`, which was left out") && text.contains("goal: n < 9"), "{text}");
    assert!(json.contains("could not prove `Eq(Bool, n < 9, true)`") && json.contains("goal: Eq(Bool, n < 9, true)"), "{json}");
    let (text, _) = check("proc t(n: i64) -> i64 { loop (i: i64 = n) -> i64 where 0 <= i { continue(i - 1) } }\n");
    assert!(text.contains("could not prove `0 <= i`, which has to hold when the loop starts"), "{text}");
    let (text, _) = check("proc t(f: proc(i: i64) where 0 <= i, n: i64) { f(n, auto) }\n");
    assert!(text.contains("could not prove a condition, argument 2 of `f`"), "{text}");
    let (text, json) = check("fn t(n: i64, ghost h: Eq(Bool, 0 <= n, false)) -> i64 { ghost let x: Eq(i64, n, 1) = h; 0 }\n");
    assert!(text.contains("actual: not 0 <= n") || text.contains("actual: not (0 <= n)"), "{text}");
    assert!(json.contains("actual: Eq(Bool, 0 <= n, false)"), "{json}");
}

// ----- the commands ------------------------------------------------------------------------------

const LONG: &str = "// Seats.
import \"std/vec.vow\";

// Marks one.
fn book( // where
  ghost n: i64, seats: Array(i64, n), at: i64,
  ghost lo: Eq(Bool, 0 <= at, true), ghost hi: Eq(Bool, at < n, true)
) -> Array(i64, n) {
  // In bounds by `lo` and `hi`.
  Array.set(i64, n, seats, at, 1, lo, hi)
}

fn kept(
  n: i64, // the number
  ghost lo: Eq(Bool, 0 <= n, true)
) -> i64 {
  n
}

fn sum(ref v: vec.Vec(i64)) -> i64 { vec.fold(i64, i64, v, 0, fn(acc: i64, ref x: i64) => acc + x) }

proc main() -> i64 {
  let seats = book(40, Array.new(i64, 40, 0, auto), 12, auto, auto);
  io.print_str(\"seat 12: \"); // the first
  std.print_line(std.push_i64(\"\", Array.get(i64, 40, seats, 12, auto, auto)));
  Array.drop(i64, 40, seats);
  0
}
";

#[test]
fn the_commands() {
    let dir = TempDir::new("light");
    let file = dir.path("p.vow");
    let cmd = |args: &[&str]| {
        let mut all = args.to_vec();
        all.push(s(&file));
        vow(&all)
    };
    let read = || std::fs::read_to_string(&file).expect("read");
    std::fs::write(&file, LONG).expect("write");
    let out = cmd(&["fmt", "--light", "--check"]);
    assert_eq!((out.status, read().as_str()), (Some(1), LONG), "{}", out.stderr);
    assert_eq!(cmd(&["fmt", "--light"]).status, Some(0));
    let short = read();
    same(&short, LONG);
    for line in [
        "// Marks one.",
        "// where",
        "// In bounds by `lo` and `hi`.",
        "where lo: 0 <= at, hi: at < n {",
        // Whoever gives the proofs gives everything.
        "  Array.set(i64, n, seats, at, 1, lo, hi)",
        // A comment stands in the way.
        "  n: i64, // the number\n  ghost lo: 0 <= n\n)",
        "vec.fold(v, 0, fn(acc, ref x) => acc + x)",
        "proc main() {",
        "book(Array.new(40, 0), 12)",
        "// the first",
        "seats[12]",
        "  Array.drop(seats)",
    ] {
        assert!(short.contains(line), "no {line:?} in\n{short}");
    }
    // Once is enough, and `vow fmt` writes neither form for the other.
    assert_eq!(cmd(&["fmt", "--light", "--check"]).status, Some(0));
    for text in [short.as_str(), LONG] {
        std::fs::write(&file, text).expect("write");
        assert_eq!(cmd(&["fmt"]).status, Some(0));
        let kept = read();
        assert_eq!(kept.contains(" where "), text == short, "{kept}");
        assert_eq!(kept.contains("Eq(Bool"), text != short, "{kept}");
    }
    // In full again.
    std::fs::write(&file, &short).expect("write");
    let out = cmd(&["expand"]);
    assert_eq!(out.status, Some(0), "{}", out.stderr);
    same(&format!("import \"std/vec.vow\";\n{}", out.stdout), LONG);
    assert!(!out.stdout.contains(" where ") && out.stdout.contains("// `book` in full\n"), "{}", out.stdout);
    // What does not check stays as it is, and the diagnostic is about its own text.
    let wrong = "fn a() -> i64 { 1 }\nfn t(n: i64, ghost h: Eq(Bool, 0 <= n, true)) -> i64 { true }\n";
    std::fs::write(&file, wrong).expect("write");
    let out = cmd(&["fmt", "--light"]);
    assert_eq!((out.status, read().as_str()), (Some(1), wrong));
    assert!(out.stderr.contains("p.vow:2:56: error[E2002]"), "{}", out.stderr);
    // An import that does not check is named.
    std::fs::write(dir.path("q.vow"), wrong).expect("write");
    std::fs::write(&file, "import \"q.vow\";\nproc main() {}\n").expect("write");
    let out = cmd(&["fmt", "--light"]);
    assert!(out.status == Some(1) && out.stderr.contains("E2002"), "{}", out.stderr);
}

/// `vow expand` names a declaration that does not check, and still shows the others.
#[test]
fn expand_of_what_does_not_check() {
    let dir = TempDir::new("light");
    let file = dir.path("p.vow");
    std::fs::write(&file, "fn a(n: i64) -> i64 where 0 <= n { n }\nfn b(n: i64) -> i64 { a(n) }\nfn c(n: i64) -> i64 where 1 <= n { a(n) }\ntype D { d } derive (show)\n").expect("write");
    let out = vow(&["expand", s(&file)]);
    assert_eq!(out.status, Some(0), "{}", out.stderr);
    for text in [
        "// `show` of `D`",
        "// `a` in full\nfn a(n: i64, ghost _: Eq(Bool, 0 <= n, true))",
        "// `b` uses short forms and does not check",
        "{ a(n, auto) }",
    ] {
        assert!(out.stdout.contains(text), "no {text:?} in\n{}", out.stdout);
    }
    // A `//` in a string is no comment.
    std::fs::write(&file, "proc main() { print_line(r\"//\"); print_line(\"a//b\") }\n").expect("write");
    let out = vow(&["expand", s(&file)]);
    assert!(
        out.stdout.contains("// `main` in full\n") && !out.stdout.contains("print_line(\"") && !out.stdout.contains("print_line(r"),
        "{}",
        out.stdout
    );
    // A name that another one hides.
    std::fs::write(&file, "type Box(ghost n: i64) { mk(i: i64) }\nfn len(n: i64, b: Box(n)) -> i64 { n }\nfn t(n: i64, b: Box(n)) -> i64 { let n = 3; len(b) + n }\n").expect("write");
    let out = vow(&["expand", s(&file)]);
    assert!(out.stdout.contains("has a number after its name"), "{}", out.stdout);
}

/// Comments between any two tokens are in nobody's way, whatever they say.
#[test]
fn comments_in_short_forms() {
    let src = r#"// c0
fn f( // where
  n: i64, // a
  // b "x
  m: i64 // c
) -> // d
  i64 // e
  // f
  where // g
  // h
  lo: 0 <= n, // i
  n < m // j
{ // k
  // l "http://a"
  let a = $"http://{n}//{m}"; // m
  // n
  let k = Str.len(a);
  Str.drop(a);
  k // o
  // p
}
proc // where
main // x
( // y
) // z
{ print_line // a
  ( // b
   f // c
   ( // d
    1 // e
    , 2 // f
   ) // g
  ) // h
}
"#;
    let before = Before::new("p.vow", src, &|_| None).expect("no imports");
    let mut hidden = Vec::new();
    let short = both_ways("comments", &before, src, &mut hidden);
    assert_eq!((short.matches("//").count(), hidden.len()), (src.matches("//").count(), 0), "{short}");
}

// ----- next to `?`, services and functions that borrow --------------------------------------

/// Results with failures, functions that give them, and services.
const FAILING: &str = "import \"std/vec.vow\";
type R { ok(n: i64), error(code: i64) }
type S : Own { ok(s: Str), error(code: i64) } derive (free)
fn half(n: i64) -> R where 0 <= n { if i64.rem(n, 2) == 0 { R.ok(i64.div(n, 2)) } else { R.error(n) } }
fn at(n: i64, ref a: Array(i64, n), i: i64) -> R { if 0 <= i && i < n { R.ok(a[i]) } else { R.error(i) } }
proc read(i: i64) -> i64 where 0 <= i { i * 2 }
proc put(ghost n: i64, ref a: Array(i64, n), i: i64) where 0 <= i && i < n { print_line(a[i]); }
service Disk { read(i: i64) -> i64 where 0 <= i = read, log(n: i64) = shout }
service Shelf(T: Type) { load(i: i64) -> T where 0 <= i, all(ghost n: i64, ref a: Array(T, n)) -> i64, last() -> T }
proc fake.read(i: i64) -> i64 where 0 <= i { i + 100 }
proc fake.log(n: i64) { print_line(n); }
proc sum(ghost n: i64, ref a: Array(i64, n), i: i64) -> i64 where 0 <= i && i < n needs Disk {
  Disk.log(i);
  a[i] + Disk.read(i)
}
";

fn failing() -> String {
    // Declared before the service.
    FAILING.replace("proc read(", "proc shout(n: i64) { print_line(n); }\nproc read(")
}

/// The long form of each short one around a `?`, a `provide`, an operation and a lambda that borrows.
#[test]
fn short_forms_next_to_failures_and_services() {
    let lib = failing();
    for (short, long) in [
        // A call that leaves out arguments, an element and a text under `?`.
        ("fn t(ref a: Array(i64, 3)) -> R { R.ok(at(a, 1)? + half(6)?) }", "fn t(ref a: Array(i64, 3)) -> R { let x = at(3, a, 1)?; let y = half(6, auto)?; R.ok(x + y) }"),
        ("fn t(ref a: Array(R, 3)) -> R { R.ok(a[1]? + 1) }", "fn t(ref a: Array(R, 3)) -> R { let x = Array.get(R, 3, a, 1, auto, auto)?; R.ok(x + 1) }"),
        (
            "fn t(n: i64) -> S where 0 <= n { S.ok($\"n {half(n)?}, {half(n)? + 1}\") }",
            "fn t(n: i64, ghost h: Eq(Bool, 0 <= n, true)) -> S { let x = half(n, auto)?; let y = half(n, auto)?; S.ok(std.push_i64(Str.concat(std.push_i64(\"n \", x), \", \"), y + 1)) }",
        ),
        ("proc t() -> R { print_line($\"{half(6)?} is it\"); R.ok(0) }", "proc t() -> R { let x = half(6, auto)?; let _ = std.print(Str.concat(std.push_i64(\"\", x), \" is it\\n\")); R.ok(0) }"),
        // What is alive is freed, also when it is lent to the text or to the call.
        ("fn t(s: Str) -> S { let r = $\"{s} {half(3)?}\"; Str.drop(s); S.ok(r) }", "fn t(s: Str) -> S { let x = half(3, auto)?; let r = std.push_i64(Str.concat(Str.concat(\"\", s), \" \"), x); Str.drop(s); S.ok(r) }"),
        // In a loop, whose conditions hold at the `?`, and in a lambda without types.
        (
            "proc t(n: i64) -> R { loop (i: i64 = 0) -> R where 0 <= i { let k = half(i)?; if i < n { continue(i + 1) } else { break(R.ok(k)) } } }",
            "proc t(n: i64) -> R { loop (i: i64 = 0, ghost h: Eq(Bool, 0 <= i, true) = auto) -> R { let k = half(i, auto)?; if i < n { continue(i + 1, auto) } else { break(R.ok(k)) } } }",
        ),
        (
            "fn t(ref v: vec.Vec(i64)) -> R { vec.fold(v, R.ok(0), fn(acc, ref x) => R.ok(acc? + half(4)? + x)) }",
            "fn t(ref v: vec.Vec(i64)) -> R { vec.fold(i64, R, v, R.ok(0), fn(acc: R, ref x: i64) => { let a = acc?; let b = half(4, auto)?; R.ok(a + b + x) }) }",
        ),
        // A function that needs a service: its conditions come before the operations.
        ("proc t(ref a: Array(i64, 3)) -> i64 needs Disk { sum(a, 1) }", "proc t(ref a: Array(i64, 3)) -> i64 needs Disk { sum(3, a, 1, auto) }"),
        ("proc t(ref a: Array(R, 3)) -> R needs Disk { R.ok(Disk.read(a[1]? * 0) + Disk.read(2)) }", "proc t(ref a: Array(R, 3)) -> R needs Disk { let x = Array.get(R, 3, a, 1, auto, auto)?; R.ok(Disk.read(x * 0, auto) + Disk.read(2, auto)) }"),
        ("proc main() needs Disk { Disk.log(Disk.read(3)); }", "proc main() -> i64 needs Disk { let _ = Disk.log(Disk.read(3, auto)); 0 }"),
        // An operation: its condition, what follows from another argument, and the type of the service.
        (
            "proc t(ref a: Array(i64, 3)) -> i64 needs Shelf(i64) { Shelf.load(1) + Shelf.all(a) + Shelf.last() }",
            "proc t(ref a: Array(i64, 3)) -> i64 needs Shelf(i64) { Shelf.load(1, auto) + Shelf.all(3, a) + Shelf.last() }",
        ),
        // `provide`: the condition of an operation holds in what it does, with a name or without.
        (
            "proc t(k: i64) -> i64 { let a = Array.new(3, 5); let n = provide Disk { read(i) => fake.read(i) + k, log(n) => print($\"<{n}>\") } { sum(a, 1) }; Array.drop(a); n }",
            "proc t(k: i64) -> i64 { let a = Array.new(i64, 3, 5, auto); let n = provide Disk { read(i, h) => fake.read(i, auto) + k, log(n) => std.print(Str.concat(std.push_i64(\"<\", n), \">\")) } { sum(3, a, 1, auto) }; let _ = Array.drop(i64, 3, a); n }",
        ),
        ("proc t() -> i64 { provide Disk = fake { Disk.read(3) } }", "proc t() -> i64 { provide Disk { read(i, h) => fake.read(i, h), log(n) => fake.log(n) } { Disk.read(3, auto) } }"),
        // A lambda without types that borrows what is around it.
        (
            "proc t(ref v: vec.Vec(i64), s: Str) { vec.each(v, proc(i, ref x) => print($\"{s} {x}\")); Str.drop(s); }",
            "proc t(ref v: vec.Vec(i64), s: Str) -> Unit { let _ = vec.each(i64, v, proc(i: i64, ref x: i64) => std.print(std.push_i64(Str.concat(Str.concat(\"\", s), \" \"), x))); let _ = Str.drop(s); Unit.unit }",
        ),
    ] {
        same(&format!("{lib}{short}"), &format!("{lib}{long}"));
    }
    // The declaration of a service. A condition has no name, so the real proc gets a proof that is found.
    let short = "proc r(i: i64) -> i64 where 0 <= i { i }\nproc l(n: i64) {}\nservice A { read(i: i64) -> i64 where 0 <= i = r, log(n: i64) = l, put(s: Str) where small: Str.len(s) < 9 }";
    let long = "proc r(i: i64, ghost h: Eq(Bool, 0 <= i, true)) -> i64 { i }\nproc l(n: i64) -> Unit { Unit.unit }\n\
                service A { read(i: i64, ghost _: Eq(Bool, 0 <= i, true)) -> i64 = r, log(n: i64) -> Unit = l, put(s: Str, ghost small: Eq(Bool, Str.len(s) < 9, true)) -> Unit }";
    same(short, long);
}

/// What such programs do, and that a failure frees what a text or a call has so far.
#[test]
fn failures_and_services_run() {
    let lib = failing();
    let src = format!(
        "{lib}fn even(n: i64) -> R {{ if i64.rem(n, 2) == 0 {{ R.ok(n) }} else {{ R.error(n) }} }}
proc made(n: i64) -> Str {{ $\"made {{n}}\" }}
proc says(n: i64) -> S needs Disk {{
  let own = $\"own {{n}}\";
  let text = $\"{{made(n)}} {{own}} {{even(Disk.read(3) - 6 + n)?}} {{made(n + 1)}}\";
  Str.drop(own);
  S.ok(text)
}}
proc show(r: S) {{ match r {{ ok(s) => {{ print_line(s); Str.drop(s); }}, error(code) => print_line($\"error {{code}}\") }} }}
proc main() needs Disk {{
  let a = Array.new(3, 7);
  print_line(sum(a, 2));
  provide Disk {{ read(i) => i + a[2], log(n) => print_line($\"log {{n}}\") }} {{ print_line(sum(a, 1)); }}
  provide Disk = fake {{ print_line(sum(a, 0)); }}
  show(says(4));
  show(says(5));
  Array.drop(a);
}}
"
    );
    assert_eq!(prints(&src), "2\n11\nlog 1\n15\n0\n107\nmade 4 own 4 4 made 5\nerror 5\n");
}

#[test]
fn failures_in_texts_leak_nothing() {
    let src = "type S : Own { ok(s: Str), error(code: i64) } derive (free)
proc made(i: i64) -> Str { $\"0123456789012345678901234567890123456789 {i}\" }
fn odd(i: i64) -> S { if i64.rem(i, 2) == 0 { S.error(i) } else { S.ok($\"0123456789012345678901234567890123456789 {i}\") } }
proc one(i: i64) -> S {
  let own = made(i);
  let s = $\"{made(i)} {own} {odd(i)?} {odd(i + 2)?}\";
  Str.drop(own);
  S.ok(s)
}
proc main() {
  loop (i: i64 = 0) -> Unit {
    if i < 300000 { S.free(one(i)); continue(i + 1) } else { break(Unit.unit) }
  }
}";
    in_32_mib(src);
}

/// Conditions of an operation are asked for and may be left out nowhere else; what `needs` adds is not
/// counted as an argument.
#[test]
fn wrong_calls_next_to_services() {
    let lib = failing();
    let refused = |code: &str, src: &str| one(code, &format!("{lib}{src}"));
    let said = refused("E2035", "proc t() -> i64 needs Disk { Disk.read(0 - 1) }");
    assert!(said.contains("0 <="), "{said}");
    refused("E2035", "proc t(ref a: Array(i64, 3)) -> i64 needs Disk { sum(a, 3) }");
    // An operation given without what its condition says.
    let said = refused("E2035", "proc t() -> i64 { provide Disk { read(i) => fake.read(i - 1), log(n) => Unit.unit } { 1 } }");
    assert!(said.contains("0 <= i"), "{said}");
    // The number of arguments is that of the declaration.
    let said = refused("E1008", "proc t(ref a: Array(i64, 3)) -> i64 needs Disk { sum(3, a, 1, auto, 1) }");
    assert!(said.contains("expected exactly 4, found 5"), "{said}");
    let said = refused("E1008", "proc t() -> i64 needs Disk { Disk.read() }");
    assert!(said.contains("`Disk.read` must be called with all its arguments: expected exactly 2, found 0"), "{said}");
    let said = refused("E1053", "proc t() -> i64 { provide Disk { read() => 1, log(n) => Unit.unit } { 1 } }");
    assert!(said.contains("expected `read(i)`, found 0"), "{said}");
    // A type calls nothing, whatever the proc needs.
    let said = refused("E1055", "proc t(n: i64) -> i64 where n < Disk.read(1) needs Disk { n }");
    assert!(said.contains("found a `fn` or a type"), "{said}");
    refused("E1058", "proc t(n: i64) -> R where half(n)? < 3 { R.ok(n) }");
    // `where` is before `needs`, and an operation has one condition.
    let said = refused("E0100", "proc t(n: i64) -> i64 needs Disk where 0 <= n { n }");
    assert!(said.contains("`where` comes before `needs`"), "{said}");
    for src in ["service A { read(i: i64) -> i64 where 0 <= i, i < 9 }", "service A { read(i: i64) -> i64 where 0 <= i, 3 < i }"] {
        let said = refused("E0100", src);
        assert!(said.contains("an operation has one condition after `where`"), "{said}");
    }
    // A lambda with a parameter too few: the call in it is not where it is wrong.
    let said = refused("E2015", "proc t(ref v: vec.Vec(i64)) { vec.each(v, proc(i) => print_line(i)); }");
    assert!(said.contains("expected: one more parameter, `ref x`"), "{said}");
    // Nothing says what the text is, and the failure is not lost.
    refused("E2061", "fn t(n: i64) -> i64 where 0 <= n { half(n)? }");
    refused("E2073", "fn t(n: i64) -> S where 0 <= n { S.ok($\"{half(n)}\") }");
}

/// `vow expand` and `vow fmt --light` over such a program.
#[test]
fn both_ways_next_to_failures_and_services() {
    let lib = failing();
    let long = "proc a(n: i64, ref a: Array(i64, n), ref b: Array(i64, 3), i: i64, ghost h: Eq(Bool, 0 <= i && i < n, true)) -> R needs Disk {
  let x = at(n, a, i)?;
  let _ = Disk.log(Disk.read(x * 0, auto));
  let _ = provide Disk { read(i) => { let k = Array.get(i64, 3, b, 0, auto, auto); k + i }, log(n) => std.print_i64(n) } { std.print_i64(sum(n, a, i, auto)) };
  R.ok(x)
}
service Put(T: Type) { put(x: T, i: i64, ghost ok: Eq(Bool, 0 <= i, true)) -> Unit, get(ghost n: i64, ref a: Array(T, n)) -> T }
proc b(ref a: Array(i64, 3), s: Str) -> S needs Put(i64) {
  let _ = Put.put(4, 1, auto);
  let t = Str.concat(std.push_i64(\"got \", Put.get(3, a)), \"!\");
  let k = half(6, auto)?;
  let _ = Str.drop(s);
  S.ok(std.push_i64(t, k))
}
"
    .replace("std.print_i64(n)", "std.print(std.push_i64(\"\", n))")
    .replace("std.print_i64(sum(n, a, i, auto))", "std.print(std.push_i64(\"\", sum(n, a, i, auto)))");
    // `vow fmt` takes a final `auto` out of a call before `--light` looks at it.
    let src = vow_cli::fmt::format_file("p.vow", &format!("{lib}{long}")).unwrap_or_else(|_| panic!("{long}"));
    let before = Before::new("p.vow", &src, &|_| None).expect("the library");
    let mut hidden = Vec::new();
    let short =
        vow_cli::fmt::format_file("p.vow", &both_ways("services", &before, &src, &mut hidden)).unwrap_or_else(|_| panic!("the layout"));
    for part in [
        "i: i64) -> R where i in 0..n needs Disk {",
        "at(a, i)?",
        "Disk.log(Disk.read(x * 0))",
        "print($\"{sum(a, i)}\")",
        "put(x: T, i: i64) where ok: 0 <= i,\n  get(",
        "Put.put(4, 1)",
        "$\"got {Put.get(a)}!\"",
        "half(6)?",
    ] {
        assert!(short.contains(part), "no `{part}` in\n{short}");
    }
    assert!(hidden.is_empty(), "{hidden:?}");
    // The command: every declaration in full, and what `needs` and each `?` add.
    let dir = TempDir::new("light");
    std::fs::write(dir.path("p.vow"), &short).expect("write");
    let out = vow(&["expand", s(&dir.path("p.vow"))]);
    assert_eq!(out.status, Some(0), "{}", out.stderr);
    for part in [
        "// `sum` takes what it `needs` after its other arguments\n",
        "\n// `sum` in full\n",
        "at(n, a, i)?",
        "Disk.read(x * 0, auto)",
        "\n// `Put` in full\nservice Put(",
        "Put.put(4, 1, auto)",
        "Put.get(3, a)",
        "// `?` at ",
    ] {
        assert!(out.stdout.contains(part), "no `{part}` in\n{}", out.stdout);
    }
}

/// A test with parameters: also what `vow test` writes for it is the same for the short form.
#[test]
fn tests_with_parameters() {
    let short = "import \"std/gen.vow\";
import \"std/vec.vow\";
type Even { even(n: i64) where even: 0 <= n } derive (show, gen)
service Log { put(n: i64) -> Unit where 0 <= n }
proc test.a(e: Even, ref v: vec.Vec(i64), i: i64) -> Bool where 0 <= i && i < 9, big: e.n < i {
  if i < vec.len(v) { v[i] == e.n } else { true }
}
";
    let long = "import \"std/gen.vow\";
import \"std/vec.vow\";
type Even { even(n: i64, ghost even: Eq(Bool, 0 <= n, true)) } derive (show, gen)
service Log { put(n: i64, ghost ok: Eq(Bool, 0 <= n, true)) -> Unit }
proc test.a(e: Even, ref v: vec.Vec(i64), i: i64, ghost _: Eq(Bool, 0 <= i && i < 9, true), ghost big: Eq(Bool, e.n < i, true)) -> Bool {
  if i < vec.len(i64, v) { vec.at(i64, v, i, auto, auto) == e.n } else { true }
}
";
    let with_cases = |src: &str| {
        let loaded = vow_cli::load::load("p.vow", Some(src.to_string()), vow_cli::FIRST_USER_FILE).expect("a program");
        meaning_of(vow_cli::check_tests(checker(), &loaded), src)
    };
    let (a, b) = (with_cases(short), with_cases(long));
    assert!(a.iter().any(|(n, _)| n == "test.a.Case.serve") && a.iter().any(|(n, _)| n == "Even.gen"), "{a:?}");
    let differ: Vec<&String> = a.iter().zip(&b).filter(|(x, y)| x != y).map(|(x, _)| &x.0).collect();
    assert!(a.len() == b.len() && differ.is_empty(), "{differ:?}");
}

/// A range in a condition, whose last bound ends where the condition does, and the loop of a `for`, which is written nowhere.
#[test]
fn ranges_in_conditions_in_full() {
    let head = "fn f(ref a: Array(i64, 3), i: i64";
    same(
        &format!("{head}) -> i64 where i in 0..3 {{ a[i] }}"),
        &format!("{head}, ghost _: Eq(Bool, 0 <= i && i < 3, true)) -> i64 {{ Array.get(i64, 3, a, i, auto, auto) }}"),
    );
    // What is left out comes after a range that ends an argument.
    let head = "fn g(b: Bool, n: i64) -> i64 where 0 <= n { n }\nfn f(b: Bool, n: i64) -> i64";
    same(
        &format!("{head} {{ g(b || n in 1..=g(b, 5), 3) + g(b || n in 1..=i64.rem(n, 7), 3) }}"),
        &format!("{head} {{ g(b || (1 <= n && n <= g(b, 5, auto)), 3, auto) + g(b || (1 <= n && n <= i64.rem(n, 7)), 3, auto) }}"),
    );
    same(
        "fn h(b: Bool, ghost _: Eq(Bool, 0 < 1, true)) -> Bool { b } fn t(n: i64, k: i64) -> Bool { h(n == 3 || n in 0..k) }",
        "fn h(b: Bool, ghost _: Eq(Bool, 0 < 1, true)) -> Bool { b } fn t(n: i64, k: i64) -> Bool { h(n == 3 || (0 <= n && n < k), auto) }",
    );
    let src = "fn f(ref a: Array(i64, 3), i: i64) -> i64 where i in 0..3 { a[i] }
proc g(ref a: Array(i64, 3), n: i64) -> i64 where n in 0..=3 {
  for i in 0..n with s: i64 = 0 where i in 0..=n { s + f(a, i) }
}
proc h(ref a: Array(i64, 3)) { for x in a { print(x) } }
fn m(b: Bool, n: i64) -> i64 where 0 <= n { n }
fn k(b: Bool, n: i64) -> i64 { m(b || n in 1..=m(b, 5), 3) + m(b || n in 1..=i64.rem(n, 7), 3) }
fn only(b: Bool, ghost _: Eq(Bool, 0 < 1, true)) -> Bool { b }
fn q(n: i64, k: i64) -> Bool { only(n == 3 || n in 0..k) && only(n in \"ab\") && only(n + 1 in 0..k) }
type Month = i64 where self in 1..=12
type Below(n: i64) = i64 where 0 <= self && self < n derive (eq)
type Full : Own = Bytes(4) where Bytes.get(4, self, 0) == 1
";
    let before = Before::new("p.vow", src, &|_| None).expect("the library");
    let mut hidden = Vec::new();
    both_ways("ranges", &before, src, &mut hidden);
    assert!(hidden.is_empty(), "{hidden:?}");
}

/// With and without the names of the arguments it is the same declaration.
#[test]
fn names_of_arguments_mean_nothing_more() {
    let program = |named: bool| {
        let n = |name: &str| if named { format!("{name} = ") } else { String::new() };
        let (x, y, a, i, s) = (n("x"), n("y"), n("a"), n("i"), n("s"));
        format!(
            "import \"std/vec.vow\";\ntype P {{ p(x: i64, y: i64) }}\nfn sub(x: i64, y: i64) -> i64 where 0 <= y {{ x - y }}\n\
             fn f(p: P) -> P where p.y in 0..9 {{ P.p({x}sub({x}p.x, {y}p.y), {y}i64.div({a}p.y, 2)) }}\n\
             proc g() -> i64 {{ loop (i: i64 = 0, s: i64 = 1) -> i64 where 0 <= i {{ if i < 3 {{ continue({i}i + 1, {s}s) }} else {{ break(s) }} }} }}\n\
             proc h() -> i64 {{ for k in 0..3 with s: i64 = 0 {{ continue({s}s + k) }} }}\nproc main() {{}}\n"
        )
    };
    same(&program(true), &program(false));
}

// ----- `for`, `with`, a last arm with a name, values of refinement types ----------------------------

const SHAPES: &str = "import \"std/vec.vow\";
type P { p(x: i64, y: i64) }
type Q { q(a: P, n: i64) }
type G(T: Type) { g(a: T, b: i64) }
type R { r(lo: i64, hi: i64) where lo <= hi }
type L : Own { l(items: vec.Vec(i64), n: i64) }
type O : Own { o(p: P, s: Str) }
type B : Own { b(l: L, p: P) }
type Row : Own { row(name: Str, n: i64) }
type V : Own { v(p: P, q: Q, s: Str) }
type K { a(n: i64), b(n: i64), c }
type W { w(k: K, n: i64) }
type T : Own { s(t: Str), u(n: i64) }
type Month = i64 where self in 1..=12
type N { ok(n: i64), error(n: i64) }
type M { ok(p: P), error(n: i64) }
fn mk(n: i64) -> P { P.p(n, n) }
fn kk(n: i64) -> K { K.a(n) }
fn see(k: K) -> i64 { match k { a(n) => n, b(n) => n, c => 7 } }
";

/// The text in full of the last declaration of `src`, which comes after [`SHAPES`], and whether it means the same.
#[track_caller]
fn full(src: &str) -> (String, bool) {
    let src = format!("{SHAPES}{src}");
    let before = Before::new("p.vow", &src, &|_| None).unwrap_or_else(|d| panic!("{src}\n{d:?}"));
    let from = SHAPES.len() as u32;
    let mut all = in_full(before, &src).unwrap_or_else(|d| panic!("{src}\n{d:?}"));
    match all.pop().filter(|l| l.span.start >= from) {
        Some(l) => l.text.unwrap_or_else(|| panic!("{src}\ndoes not check")),
        None => (src[from as usize..].to_string(), true),
    }
}

#[track_caller]
fn laid_out(src: &str) -> String {
    vow_cli::fmt::format(src).unwrap_or_else(|_| panic!("{src}\ndoes not parse"))
}

/// `short` in full is `long`, and both are the same declarations.
#[track_caller]
fn in_full_is(short: &str, long: &str) {
    let (text, exact) = full(short);
    assert!(exact, "{short}\nis not exact:\n{text}");
    assert_eq!(laid_out(&text), laid_out(long), "{short}");
    same(&format!("{SHAPES}{short}"), &format!("{SHAPES}{long}"));
}

#[test]
fn rounds_in_full() {
    for (short, long) in [
        (
            "proc t(n: i64) { for i in 0..n { print(i); } }",
            "proc t(n: i64) -> Unit { loop (i: i64 = 0, ghost _: Eq(Bool, 0 <= i, true) = auto) -> Unit {
               if i < n { std.print(std.push_i64(\"\", i)); continue(i + 1, auto) } else { break(Unit.unit) } } }",
        ),
        // A value, a condition, `break`, `continue` and an arm alone.
        (
            "proc t(n: i64) -> i64 where 0 <= n { for i in 0..n with s: i64 = 1 where small: i <= n {
               if i == 3 { continue(s) } else if i == 7 { break(s) } else { match i { 1 => s, _ => { let k = i * s; k } } } } }",
            "proc t(n: i64, ghost _: Eq(Bool, 0 <= n, true)) -> i64 {
               loop (i: i64 = 0, s: i64 = 1, ghost _: Eq(Bool, 0 <= i, true) = auto, ghost small: Eq(Bool, i <= n, true) = auto) -> i64 {
                 if i < n {
                   if i == 3 { continue(i + 1, s, auto, auto) } else if i == 7 { break(s) }
                   else { match i { 1 => continue(i + 1, s, auto, auto), _ => { let k = i * s; continue(i + 1, k, auto, auto) } } }
                 } else { break(s) } } }",
        ),
        // The last number has no next one, and a bound that is computed is computed once.
        (
            "proc t(n: i64) -> i64 { for i in n..=n * 2 with s: i64 = 0 { s + i } }",
            "proc t(n: i64) -> i64 { { let to: i64 = n * 2; loop (i: i64 = n, s: i64 = 0, ghost _: Eq(Bool, n <= i, true) = auto) -> i64 {
               if i <= to { let next = s + i; if i < to { continue(i + 1, next, auto) } else { break(next) } } else { break(s) } } } }",
        ),
        // Elements: copied, and still owned by the value.
        (
            "proc t(ref v: vec.Vec(i64)) -> i64 { for x in v with s: i64 = 0 { s + x } }",
            "proc t(ref v: vec.Vec(i64)) -> i64 { { let to: i64 = vec.len(i64, v);
               loop (i: i64 = 0, s: i64 = 0, ghost _: Eq(Bool, 0 <= i, true) = auto) -> i64 {
                 if i < to { let x = vec.at(i64, v, i, auto, auto); continue(i + 1, s + x, auto) } else { break(s) } } } }",
        ),
        (
            "proc t(ref v: vec.Vec(Row)) -> i64 { for x in v with s: i64 = 0 { s + x.n } }",
            "proc t(ref v: vec.Vec(Row)) -> i64 { { let to: i64 = vec.len(Row, v);
               loop (i: i64 = 0, s: i64 = 0, ghost _: Eq(Bool, 0 <= i, true) = auto) -> i64 {
                 if i < to { continue(i + 1, s + vec.at(Row, v, i, auto, auto).n, auto) } else { break(s) } } } }",
        ),
        // A part of an element of something else.
        (
            "proc t(ref v: vec.Vec(L), n: i64) -> i64 where 0 <= n, n < vec.len(v) { for x in v[n].items with s: i64 = 0 { s + x } }",
            "proc t(ref v: vec.Vec(L), n: i64, ghost _: Eq(Bool, 0 <= n, true), ghost _: Eq(Bool, n < vec.len(L, v), true)) -> i64 {
               { let to: i64 = vec.len(i64, vec.at(L, v, n, auto, auto).items);
               loop (i: i64 = 0, s: i64 = 0, ghost _: Eq(Bool, 0 <= i, true) = auto) -> i64 {
                 if i < to { let x = vec.at(i64, vec.at(L, v, n, auto, auto).items, i, auto, auto); continue(i + 1, s + x, auto) } else { break(s) } } } }",
        ),
        // The variable of the round is called as its own bound is.
        (
            "proc t(n: i64) { for n in 0..n { print(n); } }",
            "proc t(n: i64) -> Unit { loop (n1: i64 = 0, ghost _: Eq(Bool, 0 <= n1, true) = auto) -> Unit {
               if n1 < n { std.print(std.push_i64(\"\", n1)); continue(n1 + 1, auto) } else { break(Unit.unit) } } }",
        ),
        // The program has variables with the names that a long form would take.
        (
            "proc t(to: i64, i: i64, ref v: vec.Vec(i64)) -> i64 { for x in v with s: i64 = to { s + x * i } }",
            "proc t(to: i64, i: i64, ref v: vec.Vec(i64)) -> i64 { { let to1: i64 = vec.len(i64, v);
               loop (i1: i64 = 0, s: i64 = to, ghost _: Eq(Bool, 0 <= i1, true) = auto) -> i64 {
                 if i1 < to1 { let x = vec.at(i64, v, i1, auto, auto); continue(i1 + 1, s + x * i, auto) } else { break(s) } } } }",
        ),
    ] {
        in_full_is(short, long);
    }
}

/// A variable that hides a constant gets a number where the text in full needs the constant.
#[test]
fn hidden_constants_in_full() {
    for name in ["hidden_constants", "hidden_constants_in_procs", "hidden_constants_in_rounds"] {
        let read = |end: &str| std::fs::read_to_string(root().join(format!("crates/cli/tests/programs/{name}.{end}"))).expect("read");
        let (src, expected) = (read("vow"), read("expected"));
        let expected = expected.strip_suffix("main: 0\n").expect("the last line");
        let before = Before::new("p.vow", &src, &|_| None).unwrap_or_else(|d| panic!("{name}: {d:?}"));
        let mut long = src.clone();
        for l in in_full(before, &src).unwrap_or_else(|d| panic!("{name}: {d:?}")).into_iter().rev() {
            let (text, _) = l.text.unwrap_or_else(|| panic!("{name}: `{}` has no text in full", l.name));
            long.replace_range(l.span.start as usize..l.span.end as usize, &text);
        }
        assert_ne!(long, src);
        assert_eq!(prints(&long), expected, "{long}");
        assert_eq!(prints(&vow_cli::fmt::format_light("p.vow", &src).unwrap_or_else(|_| panic!("{name}"))), expected);
    }
}

#[test]
fn new_fields_in_full() {
    for (short, long) in [
        ("fn t(p: P) -> P { p with { x = p.y, y = p.x } }", "fn t(p: P) -> P { P.p(p.y, p.x) }"),
        ("fn t(n: i64) -> P { mk(n) with { x = n } }", "fn t(n: i64) -> P { { let old = mk(n); P.p(n, old.y) } }"),
        ("fn t(old: i64) -> P { mk(old) with { x = old } }", "fn t(old: i64) -> P { { let old1 = mk(old); P.p(old, old1.y) } }"),
        (
            "fn t(q: Q) -> Q { q with { a = q.a with { x = q.n, y = q.a.x } } }",
            "fn t(q: Q) -> Q { Q.q({ let old1 = q.a; P.p(q.n, old1.x) }, q.n) }",
        ),
        (
            "fn t(r: R) -> R where r.hi < 9 { r with { hi = 9 } }",
            "fn t(r: R, ghost _: Eq(Bool, r.hi < 9, true)) -> R { R.r(r.lo, 9, auto) }",
        ),
        // An owned value is taken apart, and a field that has the name of a variable has a number.
        (
            "fn t(l: L, n: i64) -> L { l with { items = vec.push(l.items, n) } }",
            "fn t(l: L, n: i64) -> L { match l { l(items, n1) => L.l(vec.push(i64, items, n), n1) } }",
        ),
        // One whose old value nothing uses has no name.
        (
            "fn t(l: L, n: i64) -> L { l with { items = vec.push(l.items, n), n = 1 } }",
            "fn t(l: L, n: i64) -> L { match l { l(items, _) => L.l(vec.push(i64, items, n), 1) } }",
        ),
        // One without an owner in one that has one: what is left of it is that of the field.
        (
            "fn t(v: V, n: i64) -> V { v with { p = v.p with { x = n } } }",
            "fn t(v: V, n: i64) -> V { match v { v(p, q, s) => V.v(P.p(n, p.y), q, s) } }",
        ),
        (
            "fn t(v: V) -> V { v with { q = v.q with { n = 1 }, p = v.p with { y = v.q.n } } }",
            "fn t(v: V) -> V { match v { v(p, q, s) => V.v(P.p(p.x, q.n), Q.q(q.a, 1), s) } }",
        ),
        // The new value reads the old one, and there are three of them.
        (
            "fn t(v: V) -> V { v with { p = v.p with { y = v.p.x + v.p.y } } }",
            "fn t(v: V) -> V { match v { v(p, q, s) => V.v(P.p(p.x, p.x + p.y), q, s) } }",
        ),
        (
            "fn t(v: V) -> V { v with { q = v.q with { a = v.q.a with { x = v.q.a.y } } } }",
            "fn t(v: V) -> V { match v { v(p, q, s) => V.v(p, Q.q({ let old2 = q.a; P.p(old2.y, old2.y) }, q.n), s) } }",
        ),
        // The inner one uses a field that the outer one takes out.
        (
            "fn t(b: B, n: i64) -> B { b with { p = b.p with { x = n } } }",
            "fn t(b: B, n: i64) -> B { match b { b(l, p) => B.b(l, P.p(n, p.y)) } }",
        ),
        (
            "fn t(o: O) -> O { o with { p = o.p with { x = o.p.y, y = o.p.x } } }",
            "fn t(o: O) -> O { match o { o(p, s) => O.o(P.p(p.y, p.x), s) } }",
        ),
    ] {
        in_full_is(short, long);
    }
}

#[test]
fn last_arms_in_full() {
    for (short, long) in [
        ("fn t(k: K) -> K { match k { a(_) => K.c, other => other } }", "fn t(k: K) -> K { match k { a(_) => K.c, _ => k } }"),
        (
            "fn t(n: i64) -> i64 { match kk(n) { a(n) => n, other => see(other) } }",
            "fn t(n: i64) -> i64 { { let other = kk(n); match other { a(n) => n, _ => see(other) } } }",
        ),
        (
            "fn t(w: W) -> i64 { match w.k { a(n) => n * w.n, other => see(other) } }",
            "fn t(w: W) -> i64 { { let other = w.k; match other { a(n) => n * w.n, _ => see(other) } } }",
        ),
        // An owned value was taken apart: what is left is put together again.
        (
            "fn t(x: T) -> T { match x { s(t) => T.s(t), other => other } }",
            "fn t(x: T) -> T { match x { s(t) => T.s(t), u(n) => { let other = T.u(n); other } } }",
        ),
    ] {
        in_full_is(short, long);
    }
}

/// `auto` knows of the value that `other` names what it knows of a variable, also when it is a field.
#[test]
fn what_is_known_of_the_rest() {
    let f = "fn is_a(k: K) -> Bool { match k { a(_) => true, _ => false } }\nfn not_a(k: K) -> i64 where !is_a(k) { see(k) }\n";
    meaning(&format!("{SHAPES}{f}fn t(w: W) -> i64 {{ match w.k {{ a(n) => n, other => not_a(other) }} }}"));
    let wrong = format!("{SHAPES}{f}fn t(w: W) -> i64 {{ match w.k {{ b(n) => n, other => not_a(other) }} }}");
    assert!(one("E2035", &wrong).contains("is_a"));
}

#[test]
fn values_of_refinements_in_full() {
    in_full_is(
        "fn t(m: Month) -> Month { if m == 12 { 1 } else { m + 1 } }",
        "fn t(m: Month) -> Month { if m == 12 { Month.of(1, auto) } else { Month.of(m + 1, auto) } }",
    );
    in_full_is(
        "proc t(m: Month) -> Month { for i in 0..3 with s: Month = m { if s == 1 { 2 } else { s } } }",
        "proc t(m: Month) -> Month { loop (i: i64 = 0, s: Month = m, ghost _: Eq(Bool, 0 <= i, true) = auto) -> Month {
           if i < 3 { if s == 1 { continue(i + 1, Month.of(2, auto), auto) } else { continue(i + 1, s, auto) } } else { break(s) } } }",
    );
}

/// Where a name that the long form needs is hidden, or it is another program, the short form stays. The text is
/// still the same program, and nothing in it is another variable than before.
#[test]
fn what_stays_in_full() {
    for (src, stays) in [
        // The body hides the end, which the last number is compared with.
        ("proc t(n: i64) { for i in 0..=n { let n = i; print(n); } }", "for i in 0..=n"),
        ("proc t(ref v: vec.Vec(i64)) -> i64 { for x in v with s: i64 = 0 { let v = x; s + v } }", "for x in v"),
        // The value after `with` hides it.
        ("proc t(n: i64) -> i64 { for i in 0..n with n: i64 = n { n + i } }", "for i in 0..n"),
        // A `?` leaves before anything of the new value is made.
        ("fn t(p: P, x: N) -> M { M.ok(p with { x = x? }) }", "p with {"),
        // An arm beside patterns in patterns, and one that hides the value.
        ("fn t(k: K, n: i64) -> i64 { match k { a(1) => 1, other => see(other) + n } }", "other =>"),
        ("fn t(k: K) -> i64 { match k { a(n) => n, other => { let k = 3; see(other) + k } } }", "other =>"),
    ] {
        let (text, exact) = full(src);
        assert!(exact && text.contains(stays), "{src}\n{text}");
        same(&format!("{SHAPES}{src}"), &format!("{SHAPES}{text}"));
    }
}

/// `src`, which comes after [`SHAPES`], with short forms, and in full again: always the same declarations.
#[track_caller]
fn short_of(src: &str) -> String {
    let src = format!("{}{src}", laid_out(SHAPES));
    let before = Before::new("p.vow", &src, &|_| None).unwrap_or_else(|d| panic!("{src}\n{d:?}"));
    let short = both_ways("shapes", &before, &src, &mut Vec::new());
    assert_eq!(lighten_from(before, &short).ok().as_ref(), Some(&short), "not done at once");
    let new = ["\nfn t(", "\nproc t("].iter().find_map(|t| short.find(t)).expect("the declaration");
    laid_out(&short[new..])
}

#[test]
fn rounds_and_new_fields_in_short() {
    for (long, short) in [
        (
            "proc t(n: i64) { loop (i: i64 = 0) -> Unit where 0 <= i { if i < n { print(i); continue(i + 1) } else { break(Unit.unit) } } }",
            "proc t(n: i64) { for i in 0..n { print(i); } }",
        ),
        (
            "proc t(n: i64) -> i64 where 0 <= n { loop (i: i64 = 0, s: i64 = 1, ghost _: Eq(Bool, 0 <= i, true) = auto, ghost small: Eq(Bool, i <= n, true) = auto) -> i64 {
               if i < n { if s == 7 { break(s) } else { match i { 3 => continue(i + 1, s), _ => { let k = i * s; continue(i + 1, k) } } } } else { break(s) } } }",
            "proc t(n: i64) -> i64 where 0 <= n { for i in 0..n with s: i64 = 1 where i <= n {
               if s == 7 { break(s) } else { match i { 3 => s, _ => { let k = i * s; k } } } } }",
        ),
        (
            "proc t(n: i64) { loop (i: i64 = 0) -> Unit where 0 <= i { if i < n {
               loop (j: i64 = i) -> Unit where i <= j { if j < 3 { if j == 2 { break(Unit.unit) } else { print(j); continue(j = j + 1) } } else { break(Unit.unit) } }
               continue(i + 1) } else { break(Unit.unit) } } }",
            "proc t(n: i64) { for i in 0..n { for j in i..3 { if j == 2 { break() } else { print(j); } } } }",
        ),
        ("fn t(p: P) -> P { P.p(p.x, 3) }", "fn t(p: P) -> P { p with { y = 3 } }"),
        ("fn t(p: P, q: P) -> P { P.p(q.x + p.y, p.y) }", "fn t(p: P, q: P) -> P { p with { x = q.x + p.y } }"),
        ("fn t(q: Q) -> Q { Q.q(q.a, n = q.n + 1) }", "fn t(q: Q) -> Q { q with { n = q.n + 1 } }"),
        ("fn t(g: G(i64)) -> G(i64) { G.g(i64, g.a, 1) }", "fn t(g: G(i64)) -> G(i64) { g with { b = 1 } }"),
        ("fn t(r: R) -> R where r.hi < 9 { R.r(r.lo, 9, auto) }", "fn t(r: R) -> R where r.hi < 9 { r with { hi = 9 } }"),
    ] {
        assert_eq!(short_of(long), laid_out(short), "{long}");
    }
}

/// What looks like a `for` or a `with` and is another program stays.
#[test]
fn what_is_no_round_stays() {
    for src in [
        // Another step, end, value at the end or start of the condition.
        "proc t() { loop (i: i64 = 0) -> Unit where 0 <= i { if i < 9 { continue(i + 2) } else { break(Unit.unit) } } }",
        "proc t(n: i64) { loop (i: i64 = 0) -> Unit where 0 <= i { if i <= n && i < 9 { continue(i + 1) } else { break(Unit.unit) } } }",
        "proc t(n: i64) -> i64 { loop (i: i64 = 0, s: i64 = 0) -> i64 where 0 <= i { if i < n { continue(i + 1, s + i) } else { break(s + 1) } } }",
        "proc t(n: i64) -> i64 { loop (i: i64 = 0) -> i64 where 0 <= i { if i < n { continue(i + 1) } else { break(i) } } }",
        "proc t(n: i64) { loop (i: i64 = 1) -> Unit where 0 <= i { if i < n { continue(i + 1) } else { break(Unit.unit) } } }",
        // The end is computed in each round, or changes.
        "proc t(ref v: vec.Vec(i64)) -> i64 { loop (i: i64 = 0, s: i64 = 0) -> i64 where 0 <= i { if i < vec.len(v) { continue(i + 1, s + i) } else { break(s) } } }",
        "proc t(n: i64) -> i64 { loop (i: i64 = 0, n: i64 = n) -> i64 where 0 <= i { if i < n { continue(i + 1, n - 1) } else { break(n) } } }",
        // Another variable of that name goes on, and two values.
        "proc t(n: i64) { loop (i: i64 = 0) -> Unit where 0 <= i { if i < n { let i = 7; continue(i + 1) } else { break(Unit.unit) } } }",
        "proc t(n: i64) -> i64 { loop (i: i64 = 0, a: i64 = 0, b: i64 = 1) -> i64 where 0 <= i { if i < n { continue(i + 1, b, a) } else { break(a) } } }",
        // Something else has the fields.
        "fn t(p: P) -> P { P.p(p.y, p.x) }",
        "fn t(q: Q) -> Q { Q.q(P.p(q.n, q.a.x), q.a.y) }",
    ] {
        let laid = laid_out(src);
        assert_eq!(short_of(src), laid);
    }
    // A comment that has no place in the short form keeps the long one.
    let src = "proc t(n: i64) -> i64 { loop (i: i64 = 0, s: i64 = 0) -> i64 where 0 <= i { // why\n if i < n { continue(i + 1, s + i) } else { break(s) } } }";
    assert!(short_of(src).contains("// why") && short_of(src).contains("loop ("));
}

/// One run of `vow fmt --light` is enough.
#[test]
fn light_is_done_at_once() {
    let src = "proc main() { loop (i: i64 = 0) -> Unit where 0 <= i { if i < 5 { if i == 2 { break(Unit.unit) } else { continue(i + 1) } } else { break(Unit.unit) } } }\n";
    let once = vow_cli::fmt::format_light("p.vow", src).unwrap_or_else(|_| panic!("{src}"));
    assert_eq!(once, "proc main() { for i in 0..5 { if i == 2 { break() } } }\n");
    assert_eq!(vow_cli::fmt::format_light("p.vow", &once).ok(), Some(once.clone()));
    // Without the comparisons there is no need for the brackets.
    let src = "fn f(b: i64) -> Bool { (97 <= b && b <= 122) || (48 <= b && b <= 57) }\n\nproc main() { print(f(1)); }\n";
    let once = vow_cli::fmt::format_light("p.vow", src).unwrap_or_else(|_| panic!("{src}"));
    assert!(once.starts_with("fn f(b: i64) -> Bool { b in 97..=122 || b in 48..=57 }\n"), "{once}");
    assert_eq!(vow_cli::fmt::format_light("p.vow", &once).ok(), Some(once.clone()));
}

/// Both ways read a file as the compiler does: here `+` is tested when the program runs, and the loop ends for that reason alone.
#[test]
fn sums_are_tested_in_both_ways() {
    let src = "import \"std/json.vow\";\n\nproc f(n: i64) -> i64 ends {\n  loop (i: i64 = 0) -> i64 {\n    if i == n || (97 <= n && n <= 122) { break(i) } else { continue(i + 1) }\n  }\n}\n";
    let once = vow_cli::fmt::format_light("p.vow", src).unwrap_or_else(|_| panic!("{src}"));
    assert!(once.contains("n in 97..=122") && once.contains("continue(i + 1)"), "{once}");
    let before = Before::new("p.vow", &once, &|_| None).expect("the imports check");
    assert!(in_full(before, &once).is_ok());
}

/// A function after `derive` can say what the type says, so its text stays; everything else is written in full.
#[test]
fn a_type_that_a_derive_reads_keeps_what_it_says() {
    let src = "import \"std/cli.vow\";\ntype Some { some(n: i64) where 1 <= n } derive (cli)\ntype Other { other(n: i64) where 1 <= n } derive (show)\n";
    let before = Before::new("t.vow", src, &|_| None).expect("the imports check");
    let full = in_full(before.clone(), src).expect("it checks");
    let texts: Vec<(&str, bool)> = full.iter().map(|l| (l.name.as_str(), l.text.as_ref().is_some_and(|t| t.1))).collect();
    assert_eq!(texts, [("Other", true)]);
    both_ways("types", &before, src, &mut Vec::new());
    // This one says a comment and no condition.
    let about =
        "import \"std/derive.vow\";\nproc about.derive(ref d: derive.Data) -> derive.Made { let c = for c in d.ctors with s: Str = \"\" { \
                 for f in c.fields with s: Str = s { std.append(s, derive.quote(f.doc)) } }; \
                 let code = $\"fn {d.name}.about() -> Str {{ {c} }}\"; Str.drop(c); derive.Made.made(\"\", code) }\n";
    let src = "import \"about.vow\";\ntype Some {\n  some(\n    n: i64, // How many.\n  ) where 1 <= n,\n} derive (about)\n";
    let before = Before::new("t.vow", src, &|p| p.ends_with("about.vow").then(|| about.to_string())).expect("the import checks");
    let full = in_full(before.clone(), src).expect("it checks");
    assert!(matches!(&full[..], [l] if l.text.as_ref().is_some_and(|t| t.1 && t.0.contains("// How many.") && t.0 != src)));
    both_ways("comments of types", &before, src, &mut Vec::new());
}
