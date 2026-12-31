//! Constructors that a program never builds (`src/built.rs`): what only their arms need is no
//! part of the program, and every other program gives what it gave before. Each program runs on
//! all three executors, which must agree and leave no live block.

mod common;

use common::*;

/// A connection in two forms, as `std/http.vow` has them; `dear` is what only one form needs.
const WIRE: &str = r#"
type State : Own { mk(key: Str, count: i64) }
type Wire : Own { plain, secure(s: State), broken(code: i64, s: State) }
proc dear(s: State, text: Str) -> State {
  let mk(key, count) = s;
  io.print_str(key);
  io.print_i64(count);
  let all = Str.concat(key, text);
  Str.drop(text);
  State.mk(all, count + 1)
}
proc say(w: Wire, text: Str) -> Wire {
  match w {
    plain => { io.print_str(text); Str.drop(text); Wire.plain },
    secure(s) => Wire.secure(dear(s, text)),
    broken(code, s) => { io.print_i64(code); Wire.secure(dear(s, text)) },
  }
}
proc close(w: Wire) -> Unit {
  match w {
    plain => Unit.unit,
    secure(s) => { let mk(key, count) = s; Str.drop(key) },
    broken(code, s) => { let mk(key, count) = s; Str.drop(key) },
  }
}
"#;

fn has(p: &vow_ir::Program, name: &str) -> bool {
    p.funcs.iter().any(|f| f.name == name || f.name.starts_with(&format!("{name}(")))
}

#[test]
fn what_only_arms_that_never_run_need_is_left_out() {
    let src = format!("{WIRE} proc main() -> i64 {{ let w = say(say(Wire.plain, \"a\\n\"), \"b\\n\"); close(w); 7 }}");
    assert_eq!(run_all(&src), ("a\nb\n".to_string(), 7));
    // `secure` is built only where a `secure` or a `broken` came in.
    assert!(!has(&lower(&src), "dear") && has(&lower(&src), "say"));
}

#[test]
fn an_arm_counts_as_soon_as_its_constructor_is_built_anywhere() {
    // `broken` is built, and its arm builds `secure`: both arms are needed.
    let src = format!(
        "{WIRE} proc main() -> i64 {{
           let w = say(say(Wire.broken(4, State.mk(\"key\\n\", 1)), \"a\\n\"), \"b\\n\");
           close(w);
           close(say(Wire.plain, \"c\\n\"));
           8
         }}"
    );
    assert_eq!(run_all(&src), ("4\nkey\n1\nkey\na\n2\nc\n".to_string(), 8));
    assert!(has(&lower(&src), "dear"));
}

#[test]
fn constructors_that_are_built_late_or_as_functions() {
    // `b` is built in an arm of `a`, and `c` in an arm of `b` that stands before it in the text.
    // `made` gets a constructor as a function.
    let src = r#"
type Step { a, b, c(n: i64), d(n: i64) }
proc turn(s: Step) -> Step {
  match s { d(n) => { io.print_i64(n); Step.d(n + 1) }, c(n) => Step.c(n + 1), b => Step.c(10), a => Step.b }
}
proc made(f: (n: i64) -> Step, n: i64) -> Step { f(n) }
proc number(s: Step) -> i64 { match s { a => 1, b => 2, c(n) => n, d(n) => 0 - n } }
proc main() -> i64 {
  io.print_i64(number(turn(Step.a)));
  io.print_i64(number(turn(turn(Step.a))));
  io.print_i64(number(turn(turn(turn(Step.a)))));
  io.print_i64(number(made(Step.d, 5)));
  number(turn(made(Step.c, 40)))
}
"#;
    assert_eq!(run_all(src), ("2\n10\n11\n-5\n".to_string(), 41));
    // The same without the function that makes a `d`: nothing prints from its arm.
    let less = src.replace("  io.print_i64(number(made(Step.d, 5)));\n", "");
    assert_eq!(run_all(&less), ("2\n10\n11\n".to_string(), 41));
}

#[test]
fn values_in_memory_with_constructors_that_nobody_builds() {
    // The unbuilt ones stand first, in the middle and last; the values go through arrays,
    // boxes and vectors, where they are told apart by the number of their constructor.
    let src = r#"
type Kind { x(a: i64, b: i64, c: i64), one(n: i64), y(a: i64, b: Bool), two(n: i64, m: i64), z(a: i64, b: i64, c: i64, d: i64) }
type Tree : Own { none, odd(l: Tree, k: Kind, r: Tree, s: Str), node(l: Tree, k: Kind, r: Tree) }
proc number(k: Kind) -> i64 {
  match k { x(a, b, c) => a + b + c, one(n) => n, y(a, b) => a, two(n, m) => n * m, z(a, b, c, d) => a + b + c + d }
}
proc grow(n: i64) -> Tree {
  if n <= 0 { Tree.none } else {
    let l = grow(n - 1);
    let r = grow(n - 2);
    Tree.node(l, if n < 3 { Kind.one(n) } else { Kind.two(n, 2) }, r)
  }
}
proc sum(t: Tree) -> i64 {
  match t {
    none => 0,
    odd(l, k, r, s) => { Str.drop(s); sum(l) + number(k) + sum(r) },
    node(l, k, r) => { let a = sum(l); let b = sum(r); a + number(k) + b },
  }
}
proc main() -> i64 {
  let a = Array.new(Kind, 5, Kind.two(3, 4));
  let a = Array.set(Kind, 5, a, 2, Kind.one(100));
  let got = number(Array.get(Kind, 5, a, 1)) + number(Array.get(Kind, 5, a, 2));
  Array.drop(Kind, 5, a);
  io.print_i64(got);
  sum(grow(5))
}
"#;
    let (out, exit) = run_all(src);
    // grow(5): the numbers of nodes by n are 1, 1, 2, 3, 5 for n = 5, 4, 3, 2, 1.
    assert_eq!((out.as_str(), exit), ("112\n", 10 + 8 + 2 * 6 + 3 * 2 + 5));
}

#[test]
fn exports_get_what_the_host_builds() {
    // Nothing in the program builds a `Bool` or uses `check`, and its parameter has the type
    // that a function gives.
    let src = r#"
fn Answer() -> Type { Bool }
type Pair : Own { left(n: i64), right(s: Str) }
fn Held() -> Own { Pair }
export proc check(b: Answer()) -> i64 { match b { true => 10, false => 20 } }
export proc open(n: i64) -> Pair { if n < 5 { Pair.left(n) } else { Pair.right("text") } }
export proc close(p: Held()) -> i64 { match p { left(n) => n, right(s) => { let n = Str.len(s); Str.drop(s); 100 + n } } }
proc main() -> i64 { 0 }
"#;
    let p = lower(src);
    let s = wasm_session(&p, &[("main", vec![]), ("check", vec![1]), ("check", vec![0])]);
    assert_eq!(s.exits[1..], [vow_backend::Exit::Return(10), vow_backend::Exit::Return(20)]);
    assert!(has(&p, "close"));
}

#[test]
fn results_of_builtins_count_as_built() {
    // The program builds neither constructor of the results of these builtins.
    let src = r#"
proc main() -> i64 {
  let n = match env.args() { ok(l) => { text.drop_list(l); 1 }, error(code) => 100 };
  let missing = match fs.read("target/there-is-no-such-file") { ok(s) => { Str.drop(s); 5 }, error(code) => 30 };
  n + missing
}
"#;
    let env = check_files(&[
        "std/option.vow",
        "std/vec.vow",
        "std/text.vow",
        "std/io.vow",
        "std/path.vow",
        "std/winpath.vow",
        "std/fs.vow",
        "std/env.vow",
        src,
    ])
    .unwrap_or_else(|d| panic!("check failed: {d:#?}"));
    let p = vow_lower::lower(&env).unwrap_or_else(|d| panic!("lower failed: {d:#?}"));
    assert_eq!(native(&p).exit, vow_backend::Exit::Return(31));
}

#[test]
fn an_element_of_a_vector_that_is_always_empty() {
    // Nothing builds an `Effect`, but the program reads, takes out and replaces some if there are any.
    let src = r#"
type Effect : Own { send(url: Str), wait(n: i64) }
type Small { some(n: i64), other(a: i64, b: i64) }
proc run(v: vec.Vec(Effect)) -> i64 {
  let first = if 0 < vec.len(Effect, v) with h {
    match vec.at(Effect, v, 0, auto, h) { send(url) => Str.len(url), wait(n) => n }
  } else { 7 };
  loop (v: vec.Vec(Effect) = v) -> Unit {
    if 0 < vec.len(Effect, v) with h {
      match vec.pop(Effect, v, h) { taken(rest, e) => match e {
        send(url) => { Str.drop(url); continue(rest) },
        wait(n) => continue(rest),
      } }
    } else {
      ghost let nn = vec.len_nonneg(Effect, v);
      break(vec.free(Effect, v, auto))
    }
  };
  first
}
proc main() -> i64 {
  let small = vec.new(Small);
  let n = if 0 < vec.len(Small, small) with h {
    match vec.at(Small, small, 0, auto, h) { some(n) => n, other(a, b) => a + b }
  } else { 1 };
  vec.drop(Small, small);
  n + run(vec.new(Effect))
}
"#;
    assert_eq!(run_all_files(&["std/vec.vow", src]), (String::new(), 8));
}
