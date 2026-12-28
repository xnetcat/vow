//! `u64` and `i128` with operators, literals and the interfaces of the library (docs/LANGUAGE.md 5.13 and 5.14): against the types of
//! Rust with these names, natively, without the optimiser and in Node; where a program ends; what is refused; and claims that are false.

mod common;
use common::*;

use std::fmt::Write as _;
use std::process::Command;
use std::time::Duration;

/// What the program `text` does natively, optimised and not, and as WebAssembly in Node: the output and the end. All three do the same.
fn everywhere(name: &str, text: &str) -> Out {
    let dir = TempDir::new(name);
    let main = dir.path("main.vow");
    std::fs::write(&main, text).expect("write");
    let out = vow(&["run", s(&main)]);
    let plain = vow(&["run", s(&main), "--no-opt"]);
    assert_eq!((&plain.stdout, &plain.stderr, plain.status), (&out.stdout, &out.stderr, out.status), "{name} without the optimiser");
    let module = dir.path("m.wasm");
    let built = vow(&["build", s(&main), "--target", "wasm", "-o", s(&module)]);
    assert_eq!(built.status, Some(0), "{name}: {}", built.stderr);
    let runner = root().join("crates/cli/tests/run_wasm.mjs");
    let wasm = run_cmd(Command::new("node").arg(runner).arg(&module), Duration::from_secs(100));
    if out.status == Some(0) {
        assert_eq!((wasm.stdout, wasm.status), (format!("{}main: 0\n", out.stdout), Some(0)), "{name} in Node: {}", wasm.stderr);
    } else {
        assert_eq!(wasm.stdout, out.stdout, "{name} in Node: {}", wasm.stderr);
        let said = format!("vow abort 134: {}", out.stderr.trim());
        assert!(wasm.stderr.lines().any(|l| l.ends_with(&said)), "{name} in Node: {}", wasm.stderr);
    }
    out
}

/// The random numbers of `next` in [`PAIRS`].
struct Mix(u64);

impl Mix {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let z = (self.0 ^ (self.0 >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        let z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    /// 64 bits: a number at an edge, or random ones of any length.
    fn word(&mut self) -> u64 {
        let (r, x) = (self.next(), self.next());
        match r & 7 {
            0 => EDGES[(r >> 8) as usize % EDGES.len()] as u64,
            1 => (EDGES[(r >> 8) as usize % EDGES.len()] as u64).wrapping_add(x & 3),
            _ => x >> ((r >> 8) & 63),
        }
    }

    /// 128 bits, every second time the sign of the lower half over and over.
    fn wide(&mut self) -> i128 {
        let (r, low, high) = (self.next(), self.word(), self.word());
        if r & 1 == 0 {
            i128::from(low as i64)
        } else {
            ((u128::from(high) << 64) | u128::from(low)) as i128
        }
    }
}

const EDGES: [i64; 12] = [0, 1, -1, 2, i64::MAX, i64::MIN, i64::MAX - 1, i64::MIN + 1, 4294967296, 4294967295, -4294967296, 3037000500];

const PAIRS: &str = r#"
import "std/i128.vow";
import "std/u64.vow";
import "std/vec.vow";

const EDGES: vec.Table(i64, _) = [0, 1, -1, 2, 9223372036854775807, -9223372036854775808, 9223372036854775806,
  -9223372036854775807, 4294967296, 4294967295, -4294967296, 3037000500];

fn next(at: i64) -> i64 {
  let z = i64.xor(at, i64.shr_u(at, 30)) *% -4658895280553007687;
  let z = i64.xor(z, i64.shr_u(z, 27)) *% -7723592293110705685;
  i64.xor(z, i64.shr_u(z, 31))
}
const STEP: i64 = -7046029254386353131;
fn edge(i: i64) -> i64 { let i = i64.rem(i64.shr_u(i, 8), 12); if 0 <= i { EDGES[i] } else { 0 } }
// Of two random numbers.
fn word(r: i64, x: i64) -> i64 {
  let kind = i64.and(r, 7);
  if kind == 0 { edge(r) } else if kind == 1 { edge(r) +% i64.and(x, 3) } else { i64.shr_u(x, i64.and(i64.shr_u(r, 8), 63)) }
}
fn wide(at: i64) -> i128 {
  let low = word(next(at +% STEP *% 2), next(at +% STEP *% 3));
  let high = word(next(at +% STEP *% 4), next(at +% STEP *% 5));
  if i64.and(next(at +% STEP), 1) == 0 { i128.of(low) } else { i128.of_words(high, low) }
}

fn bit(b: Bool) -> Str { if b { "1" } else { "0" } }
fn order(ghost T: Type, a: T, b: T) -> Str where T: std.Ord, T: std.Equal {
  $"{a < b} {a <= b} {a > b} {a >= b} {a == b} {a != b}"
}
fn small(ghost T: Type, a: T, b: T) -> T where T: std.Ord { std.min_of(a, b) }

proc main() {
  loop (i: i64 = 0, at: i64 = SEED) -> Unit {
    if i < COUNT {
      let a = u64.of_bits(word(next(at +% STEP), next(at +% STEP *% 2)));
      let b = u64.of_bits(word(next(at +% STEP *% 3), next(at +% STEP *% 4)));
      print_line($"{a} {b} {order(a, b)} {a < b} {b <= a} {a == b} {u64.cmp(a, b)} {small(a, b)}");
      match u64.try_add(a, b) { some(x) => print_line($"{x} {x == a + b}"), none => print_line("-") }
      match u64.try_sub(a, b) { some(x) => print_line($"{x} {x == a - b}"), none => print_line("-") }
      match u64.try_mul(a, b) { some(x) => print_line($"{x} {x == a * b}"), none => print_line("-") }
      let x = wide(at +% STEP *% 4);
      let y = wide(at +% STEP *% 9);
      print_line($"{x} {y} {order(x, y)} {x < y} {y <= x} {x == y} {i128.cmp(x, y)} {small(x, y)}");
      match i128.try_add(x, y) { some(z) => print_line($"{z} {z == x + y}"), none => print_line("-") }
      match i128.try_sub(x, y) { some(z) => print_line($"{z} {z == x - y}"), none => print_line("-") }
      match i128.try_mul(x, y) { some(z) => print_line($"{z} {z == x * y}"), none => print_line("-") }
      print_line($"{i128.mul_wraps(x, y)}");
      let s = $"{x}";
      let t = $"{a}";
      let back = match i128.parse(s) { some(z) => z == x, none => false };
      let same = match u64.parse(t) { some(z) => z == a, none => false };
      if !(back && same) { print_line("not read back"); }
      Str.drop(s);
      Str.drop(t);
      continue(i + 1, at +% STEP *% 14)
    } else {
      break(Unit.unit)
    }
  }
}
"#;

fn compared<T: Ord + Copy + std::fmt::Display>(out: &mut String, a: T, b: T) {
    let order = format!("{} {} {} {} {} {}", a < b, a <= b, a > b, a >= b, a == b, a != b);
    writeln!(out, "{a} {b} {order} {} {} {} {} {}", a < b, b <= a, a == b, a.cmp(&b) as i8, a.min(b)).expect("write");
}

fn result<T: std::fmt::Display>(out: &mut String, x: Option<T>) {
    writeln!(out, "{}", x.map_or("-".to_string(), |x| format!("{x} true"))).expect("write");
}

/// Four thousand pairs of each type, a third of them with a number at an edge.
#[test]
fn like_those_of_rust() {
    for seed in [1i64, 20_260_101] {
        let text = PAIRS.replace("SEED", &seed.to_string()).replace("COUNT", "2000");
        let out = everywhere("wide-pairs", &text);
        assert_eq!(out.status, Some(0), "{}", out.stderr);
        let mut mix = Mix(seed as u64);
        let mut want = String::new();
        let mut large = [0; 2];
        for _ in 0..2000 {
            let (a, b) = (mix.word(), mix.word());
            compared(&mut want, a, b);
            result(&mut want, a.checked_add(b));
            result(&mut want, a.checked_sub(b));
            result(&mut want, a.checked_mul(b));
            let (x, y) = (mix.wide(), mix.wide());
            compared(&mut want, x, y);
            result(&mut want, x.checked_add(y));
            result(&mut want, x.checked_sub(y));
            result(&mut want, x.checked_mul(y));
            writeln!(want, "{}", x.wrapping_mul(y)).expect("write");
            large[0] += usize::from(a.checked_mul(b).is_none());
            large[1] += usize::from(x.checked_mul(y).is_none());
        }
        assert!(large.iter().all(|n| (100..1900).contains(n)), "{large:?} products do not fit");
        for (i, (got, want)) in out.stdout.lines().zip(want.lines()).enumerate() {
            assert_eq!(got, want, "line {i} for the seed {seed}");
        }
        assert_eq!(out.stdout.len(), want.len());
    }
}

/// A literal where one of the two is expected, comparisons with one, also in types and in a refinement.
#[test]
fn literals() {
    let out = everywhere("wide-literals", LITERALS);
    assert_eq!(out.status, Some(0), "{}", out.stderr);
    let lines = [
        r#"6 true 8 4 10"#,
        r#"true true false true true true false true true true true"#,
        r#"true true true true false false true true true true"#,
        r#"true true true true true true"#,
        r#"true false true true"#,
        r#"true false true 6"#,
    ];
    assert_eq!(out.stdout.lines().collect::<Vec<_>>(), lines);
}

const LITERALS: &str = r#"import "std/u64.vow";
import "std/i128.vow";
import "std/vec.vow";
type P { p(id: u64, n: i128) } derive (eq)
type Small = u64 where self <= 1000
fn f(ref v: vec.Vec(u64), i: i64) -> Bool where 0 <= i, i < vec.len(v) { v[i] == 5 }
fn bump(x: u64) -> u64 where x in 1..=100 { x + 1 }
fn ascii(x: u64) -> Bool { x in "ab" }
fn Pick(x: u64) -> Type { if x == 5 { i64 } else { Bool } }
fn picked(k: Pick(5)) -> i64 { k }
fn char(x: u64) -> i64 where x in "abc" { 4 }
const TEN: u64 = 10;
proc main() {
  print_line($"{bump(5)} {ascii(97)} {picked(8)} {char(98)} {TEN}");
  let x: u64 = 9;
  let y: i128 = -9;
  let q = P.p(7, -7);
  print_line($"{x == 9} {9 == x} {x != 9} {x > 5} {x >= 9} {5 < x} {10 <= x} {x < 10} {x in 1..=12} {x in 9..9223372036854775807} {x + 1 == 10}");
  print_line($"{y == -9} {-9 == y} {y != 9} {y > -10} {y >= -8} {-5 < y} {-10 <= y} {y < 0} {y in -12..=12} {y + 1 == -8}");
  print_line($"{q.id == 7} {q.id > 6} {q.n < -6} {0 > q.n} {q with { id = 3 } == P.p(3, -7)} {x == x * 2 - 9}");
  let v = vec.push(vec.new(u64), 5);
  print_line($"{f(v, 0)} {5 < v[0]} {v[0] == 5} {v[0] > 4}");
  let s: Small = 5;
  print_line($"{s == 5} {s > 5} {s < 6} {s + 1}");
  vec.drop(v);
}
"#;

/// Functions that ask for an instance, `derive`, JSON, sorting and a map with keys in order.
#[test]
fn with_the_library() {
    let out = everywhere("wide-library", LIBRARY);
    assert_eq!(out.status, Some(0), "{}", out.stderr);
    let lines = [
        r#"true true false false false true 12 18446744073709551610 15 5"#,
        r#"true false true 170141183460469231731687303715884105722 -8507059173023461585 170141183460469231731687303715884105726 -170141183460469231731687303715884105728 -6"#,
        r#"1006 -2 true 7 7 3"#,
        r#"account(18446744073709551, -3) account(18446744073709551615, 170141183460469231731687303715884105727) true false -1 true"#,
        r#"{"id":"18446744073709551615","balance":"170141183460469231731687303715884105727"}"#,
        r#"true"#,
        r#".id: a text with a whole number that fits into its type is expected"#,
        r#"account(1, -3)"#,
        r#"0 18354049207970225331"#,
        r#"1 2 0"#,
    ];
    assert_eq!(out.stdout.lines().collect::<Vec<_>>(), lines);
}

const LIBRARY: &str = r#"import "std/u64.vow";
import "std/i128.vow";
import "std/hash.vow";
import "std/json.vow";
import "std/ordmap.vow";
import "std/heap.vow";
import "std/sorted.vow";
import "std/option.vow";
import "std/vec.vow";

type Account { account(id: u64, balance: i128) } derive (eq, cmp, hash, show, json, schema)
instance std.Ord(Account) by derive
instance std.Equal(Account) by derive

fn total(ghost T: Type, a: T, b: T, c: T) -> T where T: std.Add { a + b + c }
fn same(ghost T: Type, a: T, b: T) -> Bool where T: std.Equal { a == b }
fn middle(ghost T: Type, a: T, b: T, c: T) -> T where T: std.Ord { std.max_of(std.min_of(a, b), std.min_of(std.max_of(a, b), c)) }

const START: u64 = 1000;

proc main() {
  let a: u64 = 5;
  let b = u64.max();
  print_line($"{a < b} {a <= b} {a > b} {a >= b} {a == b} {a != b} {a + 7} {b - a} {a * 3} {a}");
  let x: i128 = -5;
  let y = i128.largest();
  print_line($"{x < y} {x > y} {x == -5} {x + y} {x * 1701411834604692317} {y - 1} {i128.least()} {x - 1}");
  print_line($"{total(a, 1, START)} {total(x, 1, 2)} {same(a, 5)} {middle(a, b, 7)} {middle(x, y, 7)} {std.min_of(a, 3)}");
  let p = Account.account(18446744073709551, -3);
  let q = Account.account(b, y);
  print_line($"{p} {q} {p < q} {p == q} {Account.cmp(p, q)} {Account.hash(p) == Account.hash(p)}");
  let s = json.write(q, Account.to_json);
  print_line(s);
  match json.read(s, Account.from_json) { ok(r) => print_line(r == q), error(why) => std.print_line(why) }
  Str.drop(s);
  match json.read("{\"id\":-1,\"balance\":3}", Account.from_json) { ok(r) => print_line(r), error(why) => std.print_line(why) }
  match json.read("{\"id\":1,\"balance\":-3}", Account.from_json) { ok(r) => print_line(r), error(why) => std.print_line(why) }
  let v = for i in 0..200 with v: vec.Vec(u64) = vec.new() { vec.push(v, u64.of_bits(i *% 7046029254386353131)) };
  let v = sorted.vec(v);
  if vec.len(v) == 200 { print_line($"{v[0]} {v[199]}"); }
  vec.drop(v);
  let m = ordmap.new(u64, i64, u64.le);
  let m = ordmap.set(u64, i64, u64.le, m, b, 1);
  let m = ordmap.set(u64, i64, u64.le, m, 7, 2);
  print_line($"{ordmap.get(u64, i64, u64.le, m, u64.max(), 0)} {ordmap.get(u64, i64, u64.le, m, 7, 0)} {ordmap.get(u64, i64, u64.le, m, 8, 0)}");
  ordmap.free(u64, i64, u64.le, m, fn(k) => Unit.unit, fn(v) => Unit.unit);
}
"#;

/// The last sum, difference and product that fit, and the first that do not: the program ends there and says so.
#[test]
fn a_program_ends_where_a_result_does_not_fit() {
    let (top, least, largest) = ("u64.max()", "i128.least()", "i128.largest()");
    let half = "i128.of_words(4611686018427387904, 0)";
    let cases = [
        ("u64", format!("({top} - 2) + x"), 2, u64::MAX.to_string(), "sum does not fit into a `u64`"),
        ("u64", "u64.of(2) - x".into(), 2, "0".into(), "difference does not fit into a `u64`"),
        ("u64", "u64.of_bits(-9223372036854775808) * (x - 1)".into(), 2, (1u64 << 63).to_string(), "product does not fit into a `u64`"),
        ("i128", format!("({largest} - 2) + x"), 2, i128::MAX.to_string(), "sum does not fit into an `i128`"),
        ("i128", format!("({least} + 2) + (i128.of(0) - x)"), 2, i128::MIN.to_string(), "sum does not fit into an `i128`"),
        ("i128", format!("({least} + 2) - x"), 2, i128::MIN.to_string(), "difference does not fit into an `i128`"),
        ("i128", format!("{half} * (x - 1)"), 2, (1i128 << 126).to_string(), "product does not fit into an `i128`"),
        ("i128", format!("{half} * (i128.of(0) - x)"), 2, i128::MIN.to_string(), "product does not fit into an `i128`"),
    ];
    for (i, (of, sum, last, printed, message)) in cases.into_iter().enumerate() {
        // The number is not known to the compiler.
        let text = |n: usize| {
            format!(
                "import \"std/{of}.vow\";\nproc size(s: Str) -> {of} {{ let n = Str.len(s); Str.drop(s); {of}.of(n) }}\n\
                 proc f(x: {of}) {{ let r = {sum}; print_line(r); }}\n\
                 proc main() {{ print_line(1); f(size(\"{}\")); print_line(2); }}\n",
                "x".repeat(n)
            )
        };
        let out = everywhere(&format!("wide-end-{i}"), &text(last));
        assert_eq!((out.stdout, out.status), (format!("1\n{printed}\n2\n"), Some(0)), "{sum}: {}", out.stderr);
        let out = everywhere(&format!("wide-past-{i}"), &text(last + 1));
        assert_eq!((out.stdout.as_str(), out.status), ("1\n", Some(134)), "{sum}: {}", out.stderr);
        let said = out.stderr.trim();
        assert!(said.starts_with(&format!("std/{of}.vow:")) && said.ends_with(message), "{sum}: {said}");
    }
}

fn check(name: &str, line: &str) -> Out {
    let dir = TempDir::new(name);
    let main = dir.path("main.vow");
    let text = format!("import \"std/i128.vow\";\nimport \"std/u64.vow\";\n{line}\nproc main() {{ print_line(1); }}\n");
    std::fs::write(&main, text).expect("write");
    vow(&["check", s(&main)])
}

/// In a proof the operators wrap around, and no claim holds that this makes false.
#[test]
fn what_is_proved_and_what_is_not() {
    for of in ["u64", "i128"] {
        let good = [
            "fn f(a: T, b: T, c: T) -> a <= c where a <= b, b <= c { auto }",
            "fn f(a: T, b: T) -> a <= b || b <= a { auto }",
            "fn f(a: T, b: T) -> !(a < b && b < a) { auto }",
            "fn f(a: T, b: T) -> Eq(T, a, b) where a == b { auto }",
            "fn f(a: T, b: T) -> Eq(T, a + b, T.add_wraps(a, b)) { T.sum_is(a, b) }",
            "fn f(a: T, b: T) -> Eq(T, a - b, T.sub_wraps(a, b)) { T.difference_is(a, b) }",
            "fn f(a: T, b: T) -> Eq(T, a * b, T.mul_wraps(a, b)) { T.product_is(a, b) }",
            "fn f() -> Eq(T, 5, T.of(5)) { auto }",
            "fn f(c: Bool, a: T) -> T { let b = if c { a } else { 1 }; (if c { b } else { 1 }) - 1 }",
            "fn f(c: Bool, a: T) -> Bool { 5 < (if c { a } else { 1 }) && (if c { a } else { 1 }) == 1 && (match c { true => a, false => 1 }) <= a }",
        ];
        let bad = [
            ("fn f(a: T, b: T) -> a <= a + b { auto }", "E2035"),
            ("fn f(a: T) -> a < a + 1 { auto }", "E2035"),
            ("fn f(a: T, b: T) -> a - b <= a { auto }", "E2035"),
            ("fn f(a: T, b: T) -> a < b || b < a { auto }", "E2035"),
            ("fn f(a: T) -> T { 1 + a }", "`T.of(n)` makes one of a number"),
            ("fn f(a: T, b: i64) -> T { a + b }", "E2002"),
            ("fn f(a: T, b: i64) -> Bool { b < a }", "E2002"),
            ("fn f() -> Eq(i64, 5, T.of(5)) { auto }", "E2002"),
            ("type S = T where self <= 9\nfn f() -> S { 10 }", "E1104"),
        ];
        for line in good {
            let out = check("wide-good", &line.replace('T', of).replace(&format!("{of}rue"), "True"));
            assert_eq!(out.status, Some(0), "{of}: {line}\n{}", out.stderr);
            assert!(out.stdout.contains("axioms used: none"), "{}", out.stdout);
        }
        for (line, says) in bad {
            let out = check("wide-bad", &line.replace('T', of));
            assert_eq!(out.status, Some(1), "{of}: {line}");
            assert!(out.stderr.contains(&says.replace('T', of)), "{of}: {line}\n{}", out.stderr);
        }
    }
    // With another type than these two the error is the one that it was.
    for (line, says) in [
        ("fn f(ref s: Str) -> Bool { s == 'a' }", "expected: i64\n  = actual: Str\n  = hint: operators are for numbers"),
        ("type P { p(x: i64) } derive (eq)\nfn f(p: P) -> Bool { p == 5 }", "actual: P"),
        ("fn f(ref s: Str) -> Bool { ((s == 1) == 1) == 1 }", "E2002"),
    ] {
        let out = check("wide-other", line);
        assert!(out.status == Some(1) && out.stderr.contains(says) && out.stderr.contains("1 error(s)"), "{line}\n{}", out.stderr);
    }
    for line in [
        "fn f() -> u64 { -1 }",
        "fn f(a: u64) -> Bool { a > -1 }",
        "fn f(a: u64) -> Bool { -1 == a }",
        "fn f(a: u64) -> 0 <= a.bits { auto }",
    ] {
        let out = check("wide-below", line);
        assert_eq!(out.status, Some(1), "{line}");
        assert!(line.contains("bits") || out.stderr.contains("-1 is no `u64`"), "{line}\n{}", out.stderr);
    }
}

/// The derived formats: a command line, an HTTP API, a container with an array for each field, and refinements of the two types in all of them.
#[test]
fn derived_formats() {
    let out = everywhere("wide-cli", CLI);
    let lines = [
        "args(18446744073709551615, -170141183460469231731687303715884105728, 80, [1, 9223372036854775808], some(12))",
        "args(5, -3, 1000, [], none)",
        "--port: \"1001\" does not fit: self in 1..=1000",
        "--size: \"18446744073709551616\" is not a whole number that fits",
        "--size: \"-1\" is not a whole number that fits",
        "--maybe: \"170141183460469231731687303715884105728\" is not a whole number that fits",
    ];
    assert_eq!((out.stdout.lines().collect::<Vec<_>>(), out.status), (lines.to_vec(), Some(0)), "{}", out.stderr);

    let out = everywhere("wide-api", API);
    let wrong = "a text with a whole number that fits into its type is expected";
    let lines = [
        r#"200 {"id":"18446744073709551615","sum":"-18446744073709551615","all":["18446744073709551615"]}"#.to_string(),
        format!(r#"400 {{"error":"id: {wrong}"}}"#),
        format!(r#"400 {{"error":"id: {wrong}"}}"#),
        r#"200 "18446744073709551615""#.to_string(),
        format!(r#"400 {{"error":".sum: {wrong}"}}"#),
        "GET /coins/18446744073709551615 []".to_string(),
    ];
    let (said, described): (Vec<_>, Vec<_>) = out.stdout.lines().partition(|l| !l.starts_with("{\"openapi\""));
    assert_eq!((said, out.status), (lines.iter().map(String::as_str).collect(), Some(0)), "{}", out.stderr);
    for part in [r#""sum":{"type":"string","pattern":"^-?[0-9]+$"}"#, r#""schema":{"type":"string","pattern":"^[0-9]+$"}"#] {
        assert!(described[0].contains(part), "{part}: {described:?}");
    }

    let out = everywhere("wide-refined", REFINED);
    let lines = [
        "dot(18446744073709551615, -170141183460469231731687303715884105728)",
        "box(5, -170141183460469231731687303715884105728)",
        ".p: this does not hold: self in 1..=1000",
        ".l: this does not hold: self <= 5",
    ];
    assert_eq!((out.stdout.lines().collect::<Vec<_>>(), out.status), (lines.to_vec(), Some(0)), "{}", out.stderr);
}

const CLI: &str = r#"import "std/cli.vow";
import "std/i128.vow";
import "std/text.vow";
import "std/u64.vow";
import "std/vec.vow";

type Port = u64 where self in 1..=1000 derive (cli, show)

// Counts.
type Args : Own {
  args(size: u64 @default(5), low: i128 @default(i128.of(-3)), port: Port @default(80), more: vec.Vec(u64), maybe: option.Option(i128)),
} derive (cli, free, show)

proc told(ref line: Str) {
  match Args.parse(text.split(line, " ")) {
    ok(o) => { print_line(o); Args.free(o); },
    help(s) => { print(s); Str.drop(s); },
    error(s) => { print_line(s); Str.drop(s); },
  }
}

proc main() {
  told("--size 18446744073709551615 --low -170141183460469231731687303715884105728 --more 1 --more 9223372036854775808 --maybe 12");
  told("--port 1000");
  told("--port 1001");
  told("--size 18446744073709551616");
  told("--size -1");
  told("--maybe 170141183460469231731687303715884105728");
}
"#;

const API: &str = r##"import "std/vec.vow";
import "std/api.vow";
import "std/i128.vow";
import "std/u64.vow";

type Coin : Own { coin(id: u64, sum: i128, all: vec.Vec(u64)) } derive (free, json, api.schema)
type Bank : Own {
  one(id: u64) @get("/coins/{id}", Coin),
  add(sum: i128, more: option.Option(u64)) @post("/coins", u64),
} derive (free, api)

proc asked(method: Str, target: Str, body: Str) {
  let s = "";
  let r = Bank.route(
    s, method, target, body,
    one = proc(ref s: Str, id: u64) => {
      api.Answer.ok(Coin.coin(id, i128.of(0) - i128.of_words(0, id.bits), vec.push(vec.new(u64), id))) },
    add = proc(ref s: Str, sum: i128, more: option.Option(u64)) => api.Answer.ok(u64.of_bits(sum.low))
  );
  match r {
    none => print_line("none"),
    some(r) => { let reply(status, allow, body) = r; Str.drop(allow); print_line($"{status} {body}"); Str.drop(body); },
  };
  Str.drop(s); Str.drop(method); Str.drop(target); Str.drop(body);
}

proc main() {
  asked("GET", "/coins/18446744073709551615", "");
  asked("GET", "/coins/18446744073709551616", "");
  asked("GET", "/coins/-1", "");
  asked("POST", "/coins", "{\"sum\": \"18446744073709551615\", \"more\": 5}");
  asked("POST", "/coins", "{\"sum\": \"x\"}");
  let d = Bank.openapi("Bank", "1");
  let s = json.to_str(d); print_line(s); Str.drop(s);
  match Bank.request(Bank.one(u64.max())) { request(m, t, b) => { print_line($"{m} {t} [{b}]"); Str.drop(m); Str.drop(t); Str.drop(b); } };
}
"##;

const REFINED: &str = r#"import "std/gen.vow";
import "std/hash.vow";
import "std/i128.vow";
import "std/json.vow";
import "std/soa.vow";
import "std/u64.vow";

type Port = u64 where self in 1..=1000 derive (json, schema, gen, show, hash, eq, cmp)
type Low = i128 where self <= 5 derive (json, schema, gen, show, hash, eq, cmp)
type Box { box(p: Port, l: Low) } derive (json, schema, gen, show, hash, eq, cmp)
type Dot { dot(a: u64, b: i128) } derive (soa, show)

proc test.fits(b: Box) -> Bool { match b { box(p, l) => p <= u64.of(1000) && l <= i128.of(5) } }
proc back(s: Str) {
  let v = json.parse(s);
  match v { ok(v) => { match Box.from_json(v) { ok(b) => { print_line(b); }, error(w) => { print_line(w); Str.drop(w); } }; json.free(v); }, error(e) => { print_line("bad"); } };
  Str.drop(s);
}
proc main() {
  let v = Dot.Soa.push(Dot.Soa.new(), Dot.dot(u64.max(), i128.least()));
  if 0 < Dot.Soa.len(v) { print_line(Dot.Soa.get(v, 0)); }
  Dot.Soa.free(v);
  back("{\"p\": 5, \"l\": \"-170141183460469231731687303715884105728\"}");
  back("{\"p\": \"1001\", \"l\": \"6\"}");
  back("{\"p\": \"1000\", \"l\": \"6\"}");
}
"#;

/// `vow test` makes values of the two types, makes them smaller when a test fails, and takes them again with `--replay`.
#[test]
fn tests_with_parameters() {
    let dir = TempDir::new("wide-tests");
    let main = dir.path("main.vow");
    std::fs::write(&main, format!("{REFINED}{TESTS}")).expect("write");
    let out = vow(&["test", s(&main)]);
    assert_eq!(out.status, Some(1), "{}", out.stderr);
    for part in [
        "test.fits (200 cases)",
        "test.fine (200 cases)",
        "p = pair(100000, 1000)\n",
        "x = 18446744073709551616\n",
        "x = 9223372036854775808\n",
        "the sum does not fit into a `u64`",
        "2 passed, 4 failed",
    ] {
        assert!(out.stdout.contains(part), "{part}\n{}", out.stdout);
    }
    let again = vow(&["test", s(&main), "--filter", "test.high", "--replay", "9223372036854775808"]);
    assert!(again.stdout.contains("x = 9223372036854775808\n") && again.status == Some(1), "{}", again.stdout);
}

const TESTS: &str = r#"
type Pair { pair(a: u64, b: i128) } derive (gen, show, eq, hash)
proc test.fine(p: Pair) -> Bool { let q = p; p == q && Pair.hash(p) == Pair.hash(q) }
proc test.small(p: Pair) -> Bool { match p { pair(a, b) => a < 100000 || b < 1000 } }
proc test.wide(x: i128) -> Bool { x <= i128.of(9223372036854775807) }
proc test.high(x: u64) -> Bool { x <= u64.of(9223372036854775807) }
proc test.ends(x: u64) -> Bool { x <= x + 1000 }
"#;

/// A cell of a row is an `i64`.
#[test]
fn no_cells_of_rows() {
    for of in ["u64", "i128"] {
        let line = format!("import \"std/row.vow\";\ntype R : Own {{ r(id: i64 @key, n: {of}) }} derive (free, row)");
        let out = check("wide-row", &line);
        assert!(out.status == Some(1) && out.stderr.contains(&format!("a value of `{of}` is no cell of a row")), "{}", out.stderr);
    }
}

/// A program that had functions of its own for `u64` before the library had them does what it did.
#[test]
fn functions_of_the_program() {
    let out = everywhere("wide-own", OWN);
    assert_eq!((out.stdout.as_str(), out.status), ("{\"x\":5}\ntrue\n", Some(0)), "{}", out.stderr);
    let dir = TempDir::new("wide-own-test");
    let main = dir.path("main.vow");
    std::fs::write(&main, OWN).expect("write");
    let out = vow(&["test", s(&main)]);
    assert!(out.status == Some(0) && out.stdout.contains("1 passed, 0 failed"), "{}", out.stdout);
}

const OWN: &str = r#"import "std/gen.vow";
import "std/hash.vow";
import "std/i128.vow";
import "std/json.vow";
import "std/option.vow";
import "std/u64.vow";

proc u64.to_json(x: u64) -> json.Value { json.Value.int(x.bits) }
proc u64.from_json(ref v: json.Value) -> json.As(u64) {
  match json.read_int(v) { ok(n) => json.As.ok(u64.of_bits(n)), error(w) => json.As.error(w) }
}
fn u64.hash(x: u64) -> i64 { 7 }
proc u64.gen(ref t: gen.Tape) -> gen.Of(u64) { gen.Of.made(u64, u64.of_bits(3)) }

type A { a(x: u64) } derive (json, hash, gen, show)

proc test.three(a: A, n: u64) -> Bool { match a { a(x) => x.bits == 3 && n.bits == 3 } }

proc main() {
  let s = json.to_str(A.to_json(A.a(u64.of_bits(5))));
  print_line(s);
  Str.drop(s);
  print_line(A.hash(A.a(u64.of_bits(5))) == A.hash(A.a(u64.of_bits(6))));
}
"#;
