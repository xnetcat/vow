//! What the library does with input that a stranger chooses costs time that grows linearly with
//! its size. Counted in steps of the interpreter, which do not depend on the machine: each case
//! is run at sizes that double, and the work for the larger size must be about twice that for the
//! smaller one, not four times. The one exception is recorded as it is: `html.add` with children
//! nested as deep as the tree is large (`html_nested_deeply`).

mod common;

use common::*;
use vow_backend::{Exit, Interpreter};

const VEC: &str = "std/vec.vow";
const OPTION: &str = "std/option.vow";
const KEY: &str = "std/table/key.vow";
const TABLE: &str = "std/table.vow";
const TEXT: &str = "std/text.vow";
const HTML: &str = "std/html.vow";
const UI: &str = "std/ui.vow";
const JSON: &str = "std/json.vow";

/// Repeats a piece of text.
const REPEAT: &str = r#"
proc repeat(s: Str, piece: Str, n: i64) -> Str {
  let r = loop (i: i64 = 0, s: Str = s) -> Str { if i < n { continue(i + 1, Str.concat(s, piece)) } else { break(s) } };
  Str.drop(piece);
  r
}
"#;

/// Appends the module `file` to `all`, after those that it imports and that are not there yet.
fn with_imports(file: &str, all: &mut Vec<String>) {
    // `check_files` puts this one first.
    if file == "std/eq.vow" || all.iter().any(|f| f == file) {
        return;
    }
    let text = std::fs::read_to_string(repo().join(file)).expect("a module of the library");
    for line in text.lines() {
        if let Some(import) = line.strip_prefix("import \"").and_then(|l| l.split('"').next()) {
            with_imports(import, all);
        }
    }
    all.push(file.to_string());
}

/// The module `file` after all that it needs.
fn module(file: &str) -> Vec<String> {
    let mut files = Vec::new();
    with_imports(file, &mut files);
    files
}

/// The steps of `main` in `src`, which is given the size as `@N` and whether to do the work that
/// is measured as `@WORK` (1) or only to make its input (0).
fn steps(files: &[&str], src: &str, n: i64, work: bool) -> u64 {
    let src = format!("{REPEAT}\n{}", src.replace("@WORK", if work { "1" } else { "0" }).replace("@N", &n.to_string()));
    let mut all = files.to_vec();
    all.push(&src);
    let env = check_files(&all).unwrap_or_else(|d| panic!("{d:#?}"));
    let p = vow_lower::lower(&env).unwrap_or_else(|d| panic!("{d:#?}"));
    let mut it = Interpreter::new(&p).expect("valid");
    let fuel = 1 << 42;
    it.set_fuel(fuel);
    assert_eq!(it.run_main().expect("runs"), Exit::Return(0), "{}", String::from_utf8_lossy(it.output()));
    fuel - it.fuel()
}

/// The steps of the work alone at each size.
fn work(files: &[&str], src: &str, sizes: &[i64]) -> Vec<u64> {
    sizes.iter().map(|n| steps(files, src, *n, true) - steps(files, src, *n, false)).collect()
}

/// Asserts that each doubling at most `most` times the work, and reports it.
fn linear(name: &str, files: &[&str], src: &str, sizes: &[i64], most: f64) {
    let w = work(files, src, sizes);
    let ratios: Vec<f64> = w.windows(2).map(|p| p[1] as f64 / p[0] as f64).collect();
    eprintln!("{name}: {:?} steps at {sizes:?}, ratios {ratios:.2?}", w);
    for r in &ratios {
        assert!(*r < most, "{name}: {w:?} steps at {sizes:?}");
    }
}

const SIZES: [i64; 4] = [500, 1000, 2000, 4000];

#[test]
fn a_query_without_values() {
    // `/?a&a&a&..`, of up to 8 KiB as the first line of a request may be, searched for a parameter it does not have.
    let src = r#"
proc main() -> i64 {
  let t = repeat("/?", "a&", @N);
  let name = "x";
  let r = if @WORK == 1 { match http.query(t, name) { none => 0, some(v) => { Str.drop(v); 1 } } } else { 0 };
  Str.drop(t); Str.drop(name);
  r
}
"#;
    let files = module("std/http.vow");
    let files: Vec<&str> = files.iter().map(String::as_str).collect();
    linear("http.query", &files, src, &SIZES, 2.4);
}

/// `aaaa..` split by `aa..abaa..a`, whose first and last bytes stand at every place: the search
/// compares up to the middle of the separator at each place, so the work is the product of the two
/// lengths. With a separator of the program's, of a length that does not grow, that is linear in the
/// text; when a stranger chooses both, it is not (`text.find`, docs/internals/speed.md).
#[test]
fn split_by_a_separator_that_nearly_stands_everywhere() {
    let src = r#"
proc main() -> i64 {
  let s = repeat("", "a", @N);
  let half = repeat("", "a", 32);
  let sep = Str.concat(Str.push(Str.clone(half), 98), half);
  Str.drop(half);
  let n = if @WORK == 1 { let parts = text.split(s, sep); let n = text.length(parts); text.drop_list(parts); n } else { 1 };
  Str.drop(s); Str.drop(sep);
  n - 1
}
"#;
    linear("text.split", &[VEC, OPTION, TEXT], src, &SIZES, 2.4);
}

#[test]
fn json_with_many_members() {
    let src = r#"
proc main() -> i64 {
  let s = Str.concat(repeat("{", "\"a\": [1, 2.5, \"x\\u0041\"], ", @N), "\"b\": 0}");
  let r = if @WORK == 1 { match json.parse(s) { ok(v) => { json.free(v); 0 }, error(e) => 1 } } else { 0 };
  Str.drop(s);
  r
}
"#;
    let files = module(JSON);
    let files: Vec<&str> = files.iter().map(String::as_str).collect();
    linear("json.parse", &files, src, &SIZES, 2.4);
}

#[test]
fn json_with_numbers_that_are_hard_to_round() {
    let src = r#"
proc main() -> i64 {
  let s = Str.concat(repeat("[", "2.2250738585072011e-308, 9007199254740993.0, 1.00000000000000011102230246251565404236316680908203125, ", @N), "0]");
  let r = if @WORK == 1 { match json.parse(s) { ok(v) => { json.free(v); 0 }, error(e) => 1 } } else { 0 };
  Str.drop(s);
  r
}
"#;
    let files = module(JSON);
    let files: Vec<&str> = files.iter().map(String::as_str).collect();
    linear("json.parse of hard numbers", &files, src, &SIZES, 2.4);
}

#[test]
fn html_nested_deeply() {
    let src = r#"
proc main() -> i64 {
  let e = loop (i: i64 = 0, e: html.Node(Unit) = html.label(Unit, "p", "x")) -> html.Node(Unit) {
    if @WORK == 1 && i < @N { continue(i + 1, html.add(Unit, html.el(Unit, "div"), e)) } else { break(e) }
  };
  html.free(Unit, e);
  0
}
"#;
    // Each `html.add` copies the child into its parent: a tree as deep as it is large costs the square of its size.
    let w = work(&[VEC, OPTION, KEY, TABLE, TEXT, HTML], src, &SIZES[..3]);
    eprintln!("html.add, nested: {w:?} steps at {:?}", &SIZES[..3]);
    assert!(w[2] > 3 * w[1], "html.add copies no longer: make this a test that it is linear");
}

/// Two lists of `@N` children with keys, the second with the last child moved to the front, and the
/// changes from the first to the second. `mode` 0: the keys 0, 1, ..; 1: all the same but that of
/// the child that moves; 2: keys that the fixed hash of before put into one slot.
fn keyed(mode: i64) -> String {
    format!(
        r#"
fn better(a: i64, x: i64) -> i64 {{ x * (2 - (a * x)) }}
fn inverse(a: i64) -> i64 {{ better(a, better(a, better(a, better(a, better(a, a))))) }}
fn key(j: i64, n: i64) -> i64 {{
  if {mode} == 0 {{ j }} else {{ if {mode} == 1 {{ if j == n - 1 {{ 9 }} else {{ 7 }} }} else {{ ((j * 4294967296) + j) * inverse(-7046029254386353131) }} }}
}}
proc list(n: i64, moved: Bool) -> html.Node(Unit) {{
  loop (i: i64 = 0, e: html.Node(Unit) = html.el(Unit, "ul")) -> html.Node(Unit) {{
    if i < n {{
      let j = if moved {{ if i == 0 {{ n - 1 }} else {{ i - 1 }} }} else {{ i }};
      continue(i + 1, html.add(Unit, e, html.key(Unit, html.label(Unit, "li", Str.from_i64(j)), key(j, n))))
    }} else {{ break(e) }}
  }}
}}
proc main() -> i64 {{
  let e = list(@N, false);
  let f = list(@N, true);
  let a = html.frame(Unit, e);
  let b = html.frame(Unit, f);
  html.free(Unit, e);
  html.free(Unit, f);
  let u = if @WORK == 1 {{
    match ui.children(ui.Out.out("", ""), a, 0, Str.len(a), b, 0, Str.len(b), true) {{ out(ops, texts) => {{ Str.drop(ops); Str.drop(texts) }} }}
  }} else {{ Unit.unit }};
  Str.drop(a); Str.drop(b);
  0
}}
"#
    )
}

const UI_FILES: [&str; 7] = [VEC, OPTION, KEY, TABLE, TEXT, HTML, UI];

#[test]
fn children_with_keys() {
    linear("ui.children, distinct keys", &UI_FILES, &keyed(0), &SIZES, 2.4);
}

#[test]
fn children_with_the_same_key() {
    linear("ui.children, the same key", &UI_FILES, &keyed(1), &SIZES, 2.4);
}

#[test]
fn children_with_keys_that_collided() {
    linear("ui.children, keys in one slot", &UI_FILES, &keyed(2), &SIZES, 2.4);
}
