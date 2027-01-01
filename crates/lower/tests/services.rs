//! Services (docs/LANGUAGE.md 5.10): `service`, `needs` and `provide`, run on all three targets with
//! leak checks. What is wrong with one is tested in `crates/syntax/tests/errors.rs`.

mod common;
use common::*;

fn run(src: &str) -> String {
    let (out, code) = run_all_files(&["std/vec.vow", "std/fun.vow", src]);
    assert_eq!(code, 0, "{out}");
    out
}

/// The codes of the errors of the kernel.
fn wrong(src: &str) -> Vec<&'static str> {
    match check_files(&["std/vec.vow", "std/fun.vow", src]) {
        Ok(_) => panic!("accepted: {src}"),
        Err(d) => d.iter().map(|d| d.code).collect(),
    }
}

const TALK: &str = r#"
proc say(ref s: Str) -> i64 { io.print_str(s); io.print_str("\n"); Str.len(s) }
proc three() -> i64 { 3 }
// One with a real operation each.
service Talk { say(ref s: Str) -> i64 = say, count() -> i64 = three }
proc greet(ref name: Str) -> i64 needs Talk { Talk.say("hello"); Talk.say(name) * Talk.count() }
proc both(ref name: Str) -> i64 needs Talk { let a = greet(name); a + greet("you") }
"#;

/// `main` gets the real operations; a `provide` gives others, to what is called from it only.
#[test]
fn real_ones_and_given_ones() {
    let out = run(&format!(
        "{TALK}
proc main() -> i64 needs Talk {{
  io.print_i64(both(\"me\"));
  let quiet = provide Talk {{ say(s) => Str.len(s) * 100, count() => 1 }} {{ both(\"me\") }};
  io.print_i64(quiet);
  io.print_i64(Talk.count());
  0
}}"
    ));
    assert_eq!(out, "hello\nme\nhello\nyou\n15\n500\n3\n");
}

/// What stands before the arguments of the operations runs once, in the order in which it is written, however
/// many operations there are and however often they are called. What runs nothing stays where it is.
#[test]
fn arguments_of_a_provide_run_once() {
    let out = run(&format!(
        "{TALK}
proc loud(n: i64) -> i64 {{ io.print_i64(n); n }}
proc m.say(f: proc(n: i64) -> i64, ref by: Str, k: i64, ref s: Str) -> i64 {{ f(k) + Str.len(by) + Str.len(s) }}
proc m.count(f: proc(n: i64) -> i64, ref by: Str, k: i64) -> i64 {{ f(k) }}
proc go() -> i64 needs Talk {{ Talk.count() + Talk.count() + Talk.say(\"four\") }}
proc main() -> i64 needs Talk {{
  let by = Str.clone(\"by\");
  let times = loud(2);
  let sum = provide Talk = m(proc(n: i64) => n * times, by, loud(10) + loud(Talk.count())) {{ go() }};
  Str.drop(by);
  io.print_i64(sum);
  0
}}"
    ));
    assert_eq!(out, "2\n10\n3\n84\n");
}

/// Also what is called through a variable of the argument itself, or is a member of an interface.
#[test]
fn an_argument_that_calls_a_variable_runs_once() {
    let out = run(&format!(
        "{TALK}
proc loud(n: i64) -> i64 {{ io.print_i64(n); n }}
proc m.say(k: i64, ref s: Str) -> i64 {{ k + Str.len(s) }}
proc m.count(k: i64) -> i64 {{ k }}
proc go() -> i64 needs Talk {{ Talk.count() + Talk.count() + Talk.say(\"four\") }}
proc main() -> i64 needs Talk {{
  let sum = provide Talk = m({{ let h: proc(n: i64) -> i64 = proc(n: i64) => loud(n); h(5) }}) {{ go() }};
  io.print_i64(sum);
  0
}}"
    ));
    assert_eq!(out, "5\n19\n");
}

/// The compiler ended with a fault of its own: both had the same name for the parameter of `Get.get`.
#[test]
fn a_provide_in_the_argument_of_one_of_the_same_service() {
    let out = run("service Get { get(n: i64) -> i64 }
proc by.get(f: proc(n: i64) -> i64, n: i64) -> i64 { f(n) }
proc one(n: i64) -> i64 needs Get { Get.get(n) }
proc main() -> i64 {
  let a = provide Get = by(proc(m) => provide Get = by(proc(k) => k * 2) { one(m + 1) }) { one(5) };
  io.print_i64(a);
  0
}");
    assert_eq!(out, "12\n");
}

/// The nearest `provide` counts, and an operation that it gives may use the service from around.
#[test]
fn one_provide_inside_of_another() {
    let out = run(&format!(
        "{TALK}
proc louder(ref name: Str) -> i64 needs Talk {{
  provide Talk {{ say(s) => {{ let n = Talk.say(s); Talk.say(\"!\"); n }}, count() => Talk.count() + 1 }} {{
    let a = greet(name);
    let b = provide Talk {{ say(s) => 1000, count() => Talk.count() * 2 }} {{ greet(name) }};
    a + b
  }}
}}
proc main() -> i64 needs Talk {{ io.print_i64(louder(\"me\")); 0 }}"
    ));
    // 2 * 4, and 1000 * ((3 + 1) * 2).
    assert_eq!(out, "hello\n!\nme\n!\n8008\n");
}

const STORE: &str = r#"
type Maybe(T: Own) : Own { some(x: T), none }
type Text : Own { text(s: Str), none }
proc nothing(n: i64) -> Unit { Unit.unit }
service Tick { tick(n: i64) -> Unit = nothing }
// Generic, with linear results, borrowed and dependent parameters, and a function as a parameter.
service Store(T: Own) {
  get(key: i64) -> Maybe(T),
  put(key: i64, value: T) -> Unit,
  both(ref a: Str, i: i64, ghost h: Eq(Bool, 0 <= i, true)) -> i64,
  each(f: proc(n: i64) -> i64, x: i64) -> i64,
}
proc lose(ghost T: Own, k: i64) -> T needs Store(T) {
  match Store.get(k) { some(x) => x, none => lose(T, k + 1) }
}
proc fetch(ghost T: Own, k: i64, other: T) -> T needs Store(T) {
  Store.put(k, other);
  match Store.get(k) { some(x) => x, none => fetch(T, k + 1, lose(T, k)) }
}
"#;

/// Two instances of a generic service, whose types depend on each other and on its parameter.
#[test]
fn a_generic_service() {
    let out = run(&format!(
        "{STORE}
proc numbers() -> i64 {{
  provide Store(i64) {{
    get(k) => if k == 4 {{ Maybe.some(i64, 44) }} else {{ Maybe.none(i64) }},
    put(k, v) => io.print_i64(v),
    both(a, i, _) => i, each(f, x) => x,
  }} {{ fetch(i64, 1, 7) }}
}}
proc main() -> i64 {{
  let s = provide Store(Str) {{
    get(k) => if k > 5 {{ Maybe.some(Str, Str.clone(\"found\")) }} else {{ Maybe.none(Str) }},
    put(_, v) => {{ io.print_str(v); Str.drop(v) }},
    both(a, i, _) => Str.len(a) + i,
    each(f, x) => f(x) * 2,
  }} {{ fetch(Str, 1, Str.clone(\"a\")) }};
  io.print_str(s);
  Str.drop(s);
  io.print_i64(numbers());
  0
}}"
    ));
    // From round 2 to 6 `fetch` puts what `lose` found, and the last word is the result.
    assert_eq!(out, "afoundfoundfoundfoundfoundfound7\n44\n44\n44\n44\n");
}

/// The variables of the program hide the names in the types of the service, and in what is given one has
/// the name of a type that a later parameter mentions.
#[test]
fn names_that_hide_those_of_the_service() {
    let out = run(&format!(
        "{STORE}
proc hide(lib: i64, Bool: i64, Str_: i64, a: Str) -> i64 needs Store(Str) {{
  let i = 3;
  let Maybe = 100;
  let n = Store.both(a, i);
  Str.drop(a);
  n + Maybe + Store.each(proc(n: i64) => n + Store.each(proc(q: i64) => q, n), 4) + Store.both(\"xy\", 1, auto)
}}
proc none(k: i64) -> Maybe(Str) {{ Maybe.none(Str) }}
proc main() -> i64 {{
  let Unit = 1;
  let n = provide Store(Str) {{
    get(k) => none(k),
    put(_, v) => Str.drop(v),
    both(a, Str, _) => Str.len(a) + Str,
    each(f, x) => f(x) * 2,
  }} {{ hide(1, 2, 3, Str.clone(\"four\")) }};
  io.print_i64(n + Unit);
  0
}}"
    ));
    // 7 + 100 + (4 + 8) * 2 + 3 + 1.
    assert_eq!(out, "135\n");
}

/// In a group, in loops and lambdas, in both kinds of threads.
#[test]
fn where_services_are_passed_on() {
    let out = run(&format!(
        "{STORE}
rec {{
  proc even(n: i64) -> Bool needs Tick {{ Tick.tick(n); if n <= 0 {{ true }} else {{ odd(n - 1) }} }}
  proc odd(n: i64) -> Bool needs Tick {{ if n <= 0 {{ false }} else {{ even(n - 1) }} }}
}}
proc sum(n: i64) -> i64 needs Tick {{
  loop (i: i64 = 0, all: i64 = 0) -> i64 {{
    Tick.tick(i);
    if i < n {{ continue(i + 1, all + i) }} else {{ break(all) }}
  }}
}}
proc twice(f: proc(n: i64) -> i64) -> i64 {{ let a = f(1); a + f(2) }}
proc main() -> i64 needs Tick {{
  let n = provide Tick {{ tick(n) => io.print_i64(n) }} {{
    if even(3) {{ 100 }} else {{ twice(proc(n: i64) => sum(n)) }}
  }};
  par let a = sum(3), b = sum(4);
  io.print_i64(n + a + b);
  0
}}"
    ));
    assert_eq!(out, "3\n1\n0\n1\n0\n1\n2\n10\n");
}

/// A fake that counts and one that records borrow what they need from around them.
#[test]
fn a_fake_that_borrows() {
    let out = run(r#"
service Files { read(ref path: Str) -> Str, size(ref path: Str) -> i64 }
proc total(ref a: Str, ref b: Str) -> i64 needs Files {
  let x = Files.read(a);
  let n = Files.size(b) + Str.len(x);
  Str.drop(x);
  n
}
proc main() -> i64 {
  let content = Str.clone("content");
  let n = provide Files { read(path) => Str.clone(content), size(path) => Str.len(content) * Str.len(path) } { total("a", "bc") };
  Str.drop(content);
  io.print_i64(n);
  0
}"#);
    assert_eq!(out, "21\n");
}

/// What is left for the kernel and the ownership checker is checked like anything else, with the
/// errors at what the program says.
#[test]
fn the_types_are_checked() {
    let store = |src: &str| wrong(&format!("{STORE}{src}"));
    let get = |body: &str| {
        format!("proc main() -> i64 {{ provide Store(Str) {{ get(k) => {body}, put(k, v) => Str.drop(v), both(a, i, _) => 1, each(f, x) => 1 }} {{ 0 }} }}")
    };
    check_files(&["std/vec.vow", "std/fun.vow", &format!("{STORE}{}", get("Maybe.none(Str)"))]).expect("the right one");
    assert_eq!(store(&get("Maybe.none(i64)")), ["E2002"]);
    assert_eq!(store(&get("Maybe.none(Str)").replace("Str.drop(v)", "Unit.unit")), ["E2503"]);
    assert_eq!(store(&get("Maybe.none(Str)").replace("both(a, i, _) => 1", "both(a, i, _) => { Str.drop(a); 1 }")), ["E2505"]);
    // The real operation has the wrong type, and an operation is called with the wrong ones.
    assert_eq!(store("service Wrong { a(n: i64) -> Str = nothing } proc main() -> i64 { 0 }"), ["E2002"]);
    assert_eq!(store("proc f() -> i64 needs Store(Str) { Store.put(1, 2); 1 } proc main() -> i64 { 0 }"), ["E2002"]);
    assert_eq!(store("proc f() -> i64 needs Store(i64) { fetch(Str, 1, \"\") ; 1 } proc main() -> i64 { 0 }").first(), Some(&"E2002"));
    // An operation given as something that is no proc.
    assert_eq!(store("service Bad { a(x: Foo) -> i64 } proc main() -> i64 { 0 }"), ["E1001"]);
}
