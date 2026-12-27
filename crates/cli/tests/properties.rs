//! Tests with parameters: what they find, how small the values get that they show, the ways in which a
//! test can fail, and that the same seed gives the same values wherever a program runs.

mod common;
use common::*;

use std::path::Path;
use std::process::Command;
use std::time::{Duration, Instant};

fn run_in(dir: &Path, args: &[&str]) -> Out {
    let mut c = Command::new(vow_bin());
    c.arg("test").args(args).current_dir(dir);
    run_cmd(&mut c, Duration::from_secs(300))
}

/// Each test of `file` that failed, with why, the smallest values and the notes, a line each.
fn failures(file: &str, extra: &[&str]) -> Vec<String> {
    let out = run_in(&root().join("crates/cli/tests/properties"), &[&[file, "--json"], extra].concat());
    assert_eq!(out.status, Some(1), "{}{}", out.stdout, out.stderr);
    let line = "t.name.slice(5) + ' ' + t.reason + ': ' + (p => p ? [...p.values.map(v => v.value), ...p.notes, ...(p.stopped ? ['stopped'] : [])].join(' | ') : '')(t.property.failed)";
    let expr = format!("j.errors.length ? JSON.stringify(j.errors) : j.tests.map(t => {line}).join('\\n')");
    node_json(&out.stdout, &expr).lines().map(String::from).collect()
}

/// The problems with which such libraries are compared. Where Hypothesis has a report, these are the values in it:
/// `bound5`, `large_union_list`, `reverse`, `calculator` and `length_list`; for the others they are the smallest there are.
/// They must not depend on where the search starts.
#[test]
fn the_smallest_values_are_found_from_everywhere() {
    for seed in ["0", "1", "77"] {
        let found = failures("challenge.vow", &["--seed", seed]);
        let expected = [
            "bound5 returned false: shorts([]) | shorts([]) | shorts([]) | shorts([-1]) | shorts([-32768])",
            "large_union_list returned false: [[0, 1, -1, 2, -2]]",
            "reverse returned false: [0, 1]",
            "calculator returned false: div(num(0), add(num(0), num(0)))",
            "length_list returned false: counted([900])",
            "difference_not_zero returned false: 10 | 10",
            "difference_not_small returned false: 10 | 6",
            "difference_not_one returned false: 10 | 9",
            "binheap returned false: heap(0, heap(0, heap(1, nil, nil), heap(0, nil, nil)), nil)",
            "coupling returned false: links([1, 0])",
            "deletion returned false: [0, 0] | 0",
            "distinct returned false: [0, 1, -1]",
            "nested_lists returned false: [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]",
        ];
        assert_eq!(found, expected, "seed {seed}");
    }
}

/// Programs with a mistake, and three that do not return: a process that ends, or has to be stopped, does not
/// end the search.
#[test]
fn mistakes_are_shown_with_small_values() {
    // Each in a run of its own. Only the one that never ends waits for its time to be over; the others have as much as they need on a busy
    // machine.
    let found = |name: &str| {
        let (time, memory) = match name {
            "never_ends" => ("5", "128"),
            "takes_all_memory" => ("120", "128"),
            _ => ("120", "1024"),
        };
        failures("wrong.vow", &["--timeout", time, "--memory", memory, "--filter", &format!("test.{name}")])
    };
    let expected = [
        "sort_keeps_all returned false: [0, 0]",
        "a_field_more_than_commas returned false: \",\"",
        "middle_is_between wrong.vow:61:19: the sum does not fit into an `i64` (status 134): 1 | 9223372036854775807",
        "cache_has_the_last_two returned false: [put(0, 0), put(-1, 0), put(1, 0), get(-1)]",
        "search_finds_all returned false: [0]",
        "cut_is_text returned false: text(\"é\") | 1",
        "runs_come_back returned false: [false, false, false, false]",
        "leap_years returned false: year(100)",
        "never_ends timed out after 5 s: [7]",
        "takes_all_memory out of memory (status 134): -1001",
        "too_deep stack overflow: 1001",
    ];
    // None is forgotten here.
    let text = std::fs::read_to_string(root().join("crates/cli/tests/properties/wrong.vow")).expect("read");
    assert_eq!(text.lines().filter(|l| l.starts_with("proc test.")).count(), expected.len());
    let next = std::sync::atomic::AtomicUsize::new(0);
    std::thread::scope(|scope| {
        for _ in 0..3 {
            scope.spawn(|| {
                while let Some(line) = expected.get(next.fetch_add(1, std::sync::atomic::Ordering::Relaxed)) {
                    let name = line.split(' ').next().expect("a name");
                    assert_eq!(found(name), [*line]);
                }
            });
        }
    });
}

const PLAIN: &str = r#"import "std/gen.vow";
import "std/vec.vow";

type Even { even(n: i64, ghost h: Eq(i64, i64.and(n, 1), 0)) } derive (show, gen)

proc test.holds(a: i64, ref s: Str, v: vec.Vec(Even), o: Even) -> Bool {
  vec.drop(Even, v);
  match o { even(n) => i64.and(n, 1) == 0 && Str.len(s) >= 0 }
}
proc test.small(n: i64) -> Bool { io.print_i64(n); n < 50 }
proc test.small_too(n: i64) -> Bool { n < 60 }
proc test.without() -> Bool { true }
proc test.never(n: i64, ghost h: Eq(Bool, n < n, true)) -> Bool { true }
proc test.rarely(n: i64, ghost h: Eq(i64, i64.and(n, 63), 17)) -> Bool { i64.and(n, 63) == 17 }
proc test.hardly(n: i64, ghost h: Eq(i64, i64.and(n, 8191), 4099)) -> Bool { true }
proc main() -> i64 { 0 }
"#;

#[test]
fn what_is_reported() {
    let dir = TempDir::new("properties");
    std::fs::write(dir.path("t.vow"), PLAIN).expect("write");
    let out = run_in(&dir.0, &["t.vow"]);
    assert_eq!(out.status, Some(1), "{}", out.stderr);
    let lines: Vec<&str> = out.stdout.lines().collect();
    assert_eq!(lines[0], "ok   t.vow: test.holds (200 cases)", "{}", out.stdout);
    assert_eq!(lines[1..3], ["FAIL t.vow: test.small: returned false", "  n = 50"], "{}", out.stdout);
    assert!(lines[3].starts_with("  case ") && lines[3].contains(" of 200 with seed 0; made smaller in "), "{}", lines[3]);
    assert_eq!(lines[4..7], ["  again: vow test t.vow --filter test.small --replay 99", "  stdout:", "  | 50"], "{}", out.stdout);
    assert!(out.stdout.contains("\nok   t.vow: test.without\n"), "{}", out.stdout);
    assert!(out.stdout.contains("test.never: no case was run: the conditions refused every value that was made\n"), "{}", out.stdout);
    assert!(out.stdout.contains("test.rarely (200 cases; the conditions refused "), "{}", out.stdout);
    assert!(out.stdout.contains(" more had no values, because the conditions refused all that were made)"), "{}", out.stdout);
    // The line to run it again names one test, though its name is the start of another's.
    let out = run_in(&dir.0, &["t.vow", "--filter", "test.small", "--replay", "99"]);
    let again = "FAIL t.vow: test.small: returned false\n  n = 50\n  again: vow test t.vow --filter test.small --replay 99\n  stdout:\n  | 50\n0 passed, 1 failed, 6 filtered out\n";
    assert_eq!((out.status, &*out.stdout), (Some(1), again), "{}", out.stderr);
    let out = run_in(&dir.0, &["t.vow", "--filter", "test.small", "--replay", "97"]);
    assert_eq!(out.stdout, "ok   t.vow: test.small (the case of these choices)\n1 passed, 0 failed, 6 filtered out\n");
    let out = run_in(&dir.0, &["t.vow", "--filter", "test.never", "--replay", "5"]);
    assert!(out.status == Some(1) && out.stdout.contains("no value is made from these choices"), "{}", out.stdout);
    // The same as JSON.
    let out = run_in(&dir.0, &["t.vow", "--json", "--cases", "50", "--seed", "3"]);
    let holds = "(p => [p.cases, p.without_values, p.refused > 0, p.seed, p.failed].join())(j.tests[0].property)";
    assert_eq!(node_json(&out.stdout, holds), "50,0,true,3,");
    let small = "(p => [p.values[0].name, p.values[0].value, p.stopped, p.replay, p.steps > 0, p.tried > p.steps, p.case <= 50, p.again].join())(j.tests[1].property.failed)";
    assert_eq!(node_json(&out.stdout, small), "n,50,false,99,true,true,true,vow test t.vow --filter test.small --replay 99");
    assert_eq!(node_json(&out.stdout, "j.tests[3].property"), "null");
    // What makes no sense.
    for wrong in [
        &["--replay", "1"][..],
        &["--filter", "test.without", "--replay", "1"],
        &["--filter", "small", "--replay", "1,"],
        &["--cases", "0"],
        &["--seed", "-1"],
    ] {
        assert_eq!(run_in(&dir.0, &[&["t.vow"], wrong].concat()).status, Some(2), "{wrong:?}");
    }
    // One of three times nothing fails. What was made smaller stays so for a seed.
    let twice: Vec<String> = (0..2).map(|_| run_in(&dir.0, &["t.vow", "--filter", "small", "--shrink", "0"]).stdout).collect();
    let values = |t: &str| t.lines().filter(|l| !l.contains("case ")).map(String::from).collect::<Vec<_>>();
    assert_eq!(values(&twice[0]), values(&twice[1]));
    assert!(twice[0].contains("lack of time (--shrink SECONDS)"), "{}", twice[0]);
}

/// Tests that depend on more than their values, and generators and `show`s that do not end well.
#[test]
fn what_else_can_go_wrong() {
    let dir = TempDir::new("properties-odd");
    // Two seconds are for what never ends: on a busy machine a crash can take that long.
    let run_for = |name: &str, seconds: &str, body: &str| {
        let text = format!("import \"std/gen.vow\";\nimport \"std/time.vow\";\nproc deep(n: i64) -> i64 {{ if n <= 0 {{ 0 }} else {{ let r = deep(n - 1); i64.xor(r * 3, n) }} }}\n{body}\n");
        std::fs::write(dir.path(name), text).expect("write");
        let out = run_in(&dir.0, &[name, "--timeout", seconds, "--shrink", "3"]);
        assert_eq!(out.status, Some(1), "{}{}", out.stdout, out.stderr);
        out.stdout
    };
    let run = |name: &str, body: &str| run_for(name, "2", body);
    // Two times in three it fails, so what one run says is chance: about every second one notices. Thirty that do not are none.
    let _ = run("a.vow", "proc test.a(n: i64) -> Bool { i64.rem(time.now(), 3) == 0 }");
    let notices = |seed: i32| {
        let out = run_in(&dir.0, &["a.vow", "--shrink", "3", "--seed", &seed.to_string()]);
        ["the test depends on more than its values", "smaller values failed too, but not each time"].iter().any(|t| out.stdout.contains(t))
    };
    assert!((0..30).any(notices), "no run says that the test depends on more than its values");
    let gen = |n: &str| {
        format!("type P {{ p(x: i64) }} derive (show)\nproc P.gen(ref t: gen.Tape) -> gen.Of(P) {{ let n = gen.int(t); gen.Of.made(P, P.p(if n > 100 {{ {n} }} else {{ n }})) }}\nproc test.a(p: P) -> Bool {{ true }}")
    };
    let text = run_for("b.vow", "20", &gen("deep(1000000000)"));
    assert!(text.contains("test.a: stack overflow\n") && text.contains("this happened while the values were made"), "{text}");
    assert!(text.contains("again: vow test b.vow --filter test.a --cases 200 --seed 0 --timeout 20\n"), "{text}");
    let text = run("c.vow", &gen("loop (i: i64 = 0) -> i64 { continue(i + 1) }"));
    assert!(text.contains("test.a: timed out after 2 s\n") && text.contains("this happened while the values were made"), "{text}");
    let show = |s: &str| {
        format!("type P {{ p(x: i64) }} derive (gen)\nproc P.show(p: P) -> Str {{ match p {{ p(x) => {s} }} }}\nproc test.a(p: P) -> Bool {{ match p {{ p(x) => x < 10 }} }}")
    };
    let text = run_for("d.vow", "20", &show("Str.from_i64(deep(1000000000))"));
    assert!(
        text.contains("test.a: returned false\n")
            && text.contains("the values cannot be shown: stack overflow")
            && text.contains("--replay 19 "),
        "{text}"
    );
    let text = run("e.vow", &show("\"one\\ntwo\""));
    assert!(text.contains("\n  p = one\n      two\n"), "{text}");
    // Slow, but only the larger values too slow: what is shown must have failed with the whole time.
    let text = run(
        "f.vow",
        "proc until(end: i64) -> Unit { loop (i: i64 = 0) -> Unit { if time.now() < end { continue(i + 1) } else { break(Unit.unit) } } }
proc test.a(n: i64) -> Bool { if n > 20 { until(time.now() + (if n > 40 { 60000000000 } else { 1000000000 })) } else { Unit.unit }; true }",
    );
    let n: i64 = text.lines().find_map(|l| l.strip_prefix("  n = ")?.parse().ok()).expect("a value");
    assert!(n > 40 && text.contains("test.a: timed out after 2 s\n"), "{text}");
}

#[test]
fn a_test_that_cannot_be_made_is_an_error() {
    let dir = TempDir::new("properties-errors");
    let gen = "import \"std/gen.vow\";\n";
    for (text, code, needles) in [
        ("proc test.a(n: i64) -> Bool { true }", "E1041", &["`test.a` cannot be tested", "add `import \"std/gen.vow\";`"][..]),
        (
            &format!("{gen}type P {{ p(x: i64) }} derive (show)\nproc test.a(p: P) -> Bool {{ true }}"),
            "E1041",
            &["`P.gen`", "add `gen` to the `derive` of `P`"],
        ),
        (
            &format!("{gen}type P {{ p(x: i64) }} derive (gen)\nproc test.a(p: P) -> Bool {{ true }}"),
            "E1041",
            &["`P.show`", "add `show` to the `derive` of `P`"],
        ),
        (&format!("{gen}proc test.a(n: i64, ref a: Array(i64, n)) -> Bool {{ true }}"), "E1041", &["`Array` is built in"]),
        (&format!("{gen}proc test.a(f: (i64) -> i64) -> Bool {{ true }}"), "E1061", &["`f` is a function"]),
        (&format!("{gen}proc test.a(ghost T: Type, n: i64) -> Bool {{ true }}"), "E1061", &["`T` is a type"]),
        (&format!("{gen}proc test.a(ghost n: i64) -> Bool {{ true }}"), "E1061", &["the ghost parameter `n` is no equation"]),
        (&format!("{gen}proc test.a(_: i64) -> Bool {{ true }}"), "E1061", &["a name of its own"]),
        (&format!("{gen}proc test.a(ghost _: i64) -> Bool {{ true }}"), "E1061", &["a name of its own"]),
        (&format!("{gen}type P : Own {{ p(x: P) }} derive (free, show, gen)"), "E1060", &["no value of `P` ever ends"]),
        (&format!("{gen}fn flag() -> Type {{ Bool }}\nproc test.a(n: i64) -> flag() {{ true }}"), "E4028", &["in this very word"]),
        (
            &format!("{gen}type test.a.Case {{ c }}\nproc test.a(n: i64) -> Bool {{ true }}"),
            "E1061",
            &["`test.a.Case` is what `vow test` declares"],
        ),
        (
            &format!("{gen}proc test.a(n: i64) -> Bool {{ true }}\nproc test.a.Case.serve() -> Bool {{ true }}"),
            "E1003",
            &["test.a.Case.serve"],
        ),
    ] {
        std::fs::write(dir.path("t.vow"), format!("{text}\n")).expect("write");
        let out = run_in(&dir.0, &["t.vow"]);
        assert_eq!(out.status, Some(1), "{text}: {}", out.stdout);
        assert_eq!(out.stderr.matches("error[").count(), 1, "{text}: {}", out.stderr);
        assert!(out.stderr.contains(&format!("error[{code}]")) && needles.iter().all(|n| out.stderr.contains(n)), "{text}: {}", out.stderr);
    }
    // To `vow check` and `vow run` a test with parameters is a proc like others.
    std::fs::write(
        dir.path("t.vow"),
        "proc test.a(f: (i64) -> i64) -> Bool { f(1) == 1 }\nproc main() -> i64 { if test.a(fn(x: i64) => x) { 3 } else { 4 } }\n",
    )
    .expect("write");
    assert_eq!(vow(&["run", s(&dir.path("t.vow"))]).status, Some(3));
}

const SAME: &str = r#"import "std/float.vow";
import "std/gen.vow";
import "std/intmap.vow";
import "std/list.vow";
import "std/map.vow";
import "std/option.vow";
import "std/vec.vow";

type Low { low(n: i64, ghost h: Eq(Bool, 0 <= n && n < 1000, true)) } derive (free, show, gen)

type Tree(T: Own) : Own { leaf, node(l: Tree(T), x: T, r: Tree(T)) } derive (free, show, gen)

type All : Own {
  all(
    n: i64, b: Bool, f: f64, s: Str, u: Unit, low: Low, t: Tree(Str), v: vec.Vec(f64), l: list.List(Low),
    m: map.Map(vec.Vec(Bool)), i: intmap.Map(Low), o: option.Owned(Str), p: option.Option(i64)
  ),
} derive (free, show, gen)

proc others(ref t: gen.Tape) -> Unit {
  std.print_line(gen.utf8(t));
  std.print_line(gen.ascii(t));
  std.print_line(gen.str_of(t, "xyz"));
  std.print_line(Str.from_i64(gen.between(t, -5, 1000000)))
}

proc main() -> i64 {
  loop (case: i64 = 0) -> Unit {
    if case < 60 {
      let t = gen.tape(12345, case, 60);
      match All.gen(t) {
        made(x) => { std.print_line(All.show(x)); All.free(x) },
        refused => std.print_line("refused"),
      }
      others(t);
      gen.end(t);
      continue(case + 1)
    } else { break(Unit.unit) }
  };
  // In a program there is nobody who asks for cases.
  let asked = gen.serve(Low, Low.gen, proc(l: Low) => true, proc(l: Low) => vec.new(Str), proc(l: Low) => Unit.unit);
  if asked { 1 } else { gen.check(Low, 9, 300, Low.gen, proc(l: Low) => match l { low(n) => n < 900 }) }
}
"#;

/// A seed stands for the same values in the optimised program, in the plain one and in WebAssembly.
#[test]
fn the_same_values_on_every_target() {
    let dir = TempDir::new("properties-same");
    let file = dir.path("same.vow");
    std::fs::write(&file, SAME).expect("write");
    let native = vow(&["run", s(&file)]);
    assert_eq!(native.stdout.matches("\nall(").count(), 59, "{}{}", native.stdout, native.stderr);
    assert!(!native.stdout.contains("refused") && native.status.is_some_and(|n| n > 0), "{:?}: {}", native.status, native.stdout);
    let plain = vow(&["run", "--no-opt", s(&file)]);
    assert_eq!((plain.status, &plain.stdout), (native.status, &native.stdout));
    let module = dir.path("same.wasm");
    let built = vow(&["build", s(&file), "--target", "wasm", "-o", s(&module)]);
    assert_eq!(built.status, Some(0), "{}", built.stderr);
    for engine in engines() {
        let out = run_cmd(&mut in_engine(engine, &module), Duration::from_secs(60));
        assert_eq!((out.status, &out.stdout), (native.status, &native.stdout), "{engine}: {}", out.stderr);
    }
}

/// The search is over after the time it is given, though each try takes long.
#[test]
fn the_search_keeps_its_time() {
    let dir = TempDir::new("properties-time");
    let slow = "import \"std/gen.vow\";\nimport \"std/time.vow\";\nimport \"std/vec.vow\";\n\
                proc test.slow(ref v: vec.Vec(i64)) -> Bool { time.sleep(100000000); vec.len(i64, v) <= 3 }\n";
    std::fs::write(dir.path("t.vow"), slow).expect("write");
    let start = Instant::now();
    let out = run_in(&dir.0, &["t.vow", "--shrink", "2"]);
    assert!(out.stdout.contains("and stopped there for lack of time (--shrink SECONDS)"), "{}", out.stdout);
    assert!(start.elapsed() < Duration::from_secs(60));
}

/// Round trips, laws, and comparisons with a slow and simple way for the modules of the library.
#[test]
fn what_must_hold_for_the_library() {
    let dir = root().join("crates/cli/tests/properties");
    for (file, count) in [("library_text.vow", 21), ("library_data.vow", 24)] {
        let out = run_in(&dir, &[file, "--cases", "500"]);
        assert_eq!(out.status, Some(0), "{}{}", out.stdout, out.stderr);
        assert!(out.stdout.ends_with(&format!("{count} passed, 0 failed\n")), "{}", out.stdout);
    }
}

/// What makes the values passes the services on: a test with parameters gets the real ones, like one without, or gives them itself.
#[test]
fn a_test_with_values_may_need_a_service() {
    let dir = TempDir::new("properties-needs");
    let text = "import \"std/fake.vow\";\nimport \"std/fs.vow\";\nimport \"std/gen.vow\";\n\
                proc double(n: i64) -> i64 { n *% 2 }\nservice Bank { rate(n: i64) -> i64 = double }\n\
                proc total(n: i64) -> i64 needs Bank { Bank.rate(n) +% 1 }\n\
                proc test.real(n: i64) -> Bool needs Bank { total(n) == n *% 2 +% 1 }\n\
                proc test.real_text(ref s: Str, n: i64) -> Bool needs Bank { 0 <= Str.len(s) && total(n) == n *% 2 +% 1 }\n\
                proc test.given(n: i64, k: i64) -> Bool { provide Bank { rate(x) => x +% k } { total(n) } == n +% k +% 1 }\n\
                proc test.wrong(n: i64) -> Bool needs Bank, fs.Files { total(n) != 21 }\n";
    std::fs::write(dir.path("t.vow"), text).expect("write");
    let out = run_in(&dir.0, &["t.vow", "--no-cache"]);
    assert!(out.stdout.contains("FAIL t.vow: test.wrong: returned false\n  n = 10\n"), "{}{}", out.stdout, out.stderr);
    assert!(out.stdout.ends_with("3 passed, 1 failed\n"), "{}{}", out.stdout, out.stderr);
}

/// The short forms in tests with parameters: a condition needs no name, in a test or in a type that `derive (gen)` makes,
/// and a name that is made for it is none that the test has.
#[test]
fn conditions_in_short_form() {
    let dir = TempDir::new("properties-short");
    let text = r#"import "std/gen.vow";
import "std/vec.vow";

type Even { even(n: i64) where even: i64.rem(n, 2) == 0 } derive (show, gen)
type Span : Own { span(from: i64, to: i64, name: Str) where from <= to && 0 <= from } derive (show, gen, free)
type R { ok(x: i64), error(x: i64) }

proc double(n: i64) -> i64 { n * 2 }
service Bank { rate(n: i64) -> i64 = double }
proc total(n: i64) -> i64 where 0 <= n needs Bank { Bank.rate(n) }
proc checked(n: i64) -> R { if n < 0 { R.error(n) } else { R.ok(n) } }
proc twice(n: i64) -> R { let a = checked(n)?; R.ok(a) }

proc test.half(e: Even) -> Bool where 0 <= e.n { i64.div(e.n, 2) * 2 == e.n }
proc test.span(ref s: Span, h0: i64, h1: i64) -> Bool where small: 0 <= h0 && h0 <= 9, h1 < h0, 0 <= h1 {
  s.from <= s.to && h1 < 9
}
proc test.element(ref v: vec.Vec(i64), i: i64) -> Bool where 0 <= i && i < 9 {
  if i < vec.len(v) { v[i] == vec.at(v, i) } else { true }
}
proc test.text(n: i64, b: Bool) -> Bool { let s = $"{n} {b}"; let l = Str.len(s); Str.drop(s); 5 < l }
proc test.needs(n: i64) -> Bool where 0 <= n && n < 1000 needs Bank { total(n) == n + n }
proc test.fails(n: i64) -> Bool where 0 <= n { match twice(n) { ok(x) => x == n, error(_) => false } }
proc test.wrong(e: Even, x: i64) -> Bool where e.n < x { e.n < 20 }
"#;
    std::fs::write(dir.path("t.vow"), text).expect("write");
    let out = run_in(&dir.0, &["t.vow", "--no-cache"]);
    assert!(out.stdout.ends_with("6 passed, 1 failed\n"), "{}{}", out.stdout, out.stderr);
    assert!(out.stdout.contains("FAIL t.vow: test.wrong: returned false\n  e = even(20)\n  x = 21\n"), "{}", out.stdout);
}
