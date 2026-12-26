//! Tail calls between procs of a group are jumps (LANGUAGE.md 9.1, `src/jumps.rs`): the same results as with calls, on
//! every target, and no stack for the number of steps.

mod common;

use std::fmt::Write;

use common::*;
use vow_backend::{Exit, Options, Target};
use vow_ir::Program;
use vow_kernel::Env;

fn lowered(env: &Env, t: Target) -> Program {
    vow_lower::lower_for(env, t).unwrap_or_else(|d| panic!("{d:#?}"))
}

/// What `main` prints as WebAssembly and natively, optimised and not. It returns 0 and leaves no block.
fn compiled(env: &Env) -> String {
    let here = lowered(env, host());
    let out = native(&here);
    assert_eq!(out.exit, Exit::Return(0));
    assert_eq!(native_with(&here, &Options::default()), out, "optimised");
    assert_eq!(wasm(&lowered(env, Target::Wasm)), out, "WebAssembly");
    String::from_utf8(out.output).expect("text")
}

/// The same, and what the interpreter prints with the pass and without it.
fn same(src: &str) -> String {
    let env = check(src);
    let outcome = interp(&vow_lower::lower(&env).unwrap_or_else(|d| panic!("{d:#?}")));
    let plain = interp(&vow_lower::lower_with_recursion(&env).unwrap_or_else(|d| panic!("{d:#?}")));
    assert_eq!(outcome, plain, "without the pass\n{src}");
    let out = compiled(&env);
    assert_eq!(out.as_bytes(), plain.output, "{src}");
    out
}

/// The functions that are several.
fn joined(src: &str) -> Vec<String> {
    lowered(&check(src), host()).funcs.iter().filter(|f| f.name.contains('+')).map(|f| f.name.clone()).collect()
}

/// Ten million steps, each to another proc: with a stack frame for each it would need hundreds of megabytes.
#[test]
fn a_state_machine_runs_for_ever() {
    let src = r#"
type Shape { dot, wide(a: i64, b: f64) }
rec {
  proc even(n: i64) -> Bool { if n == 0 { true } else { odd(n - 1) } }
  proc odd(n: i64) -> Bool { if n == 0 { false } else { even(n - 1) } }
}
// Parameters of other types in another order, owned ones among them; one calls itself, one goes round a loop before.
rec {
  proc start(n: i64, s: Str) -> Str { if n <= 0 { s } else { middle(s, 1.5, n - 1, i64.rem(n, 2) == 0) } }
  proc middle(s: Str, x: f64, n: i64, b: Bool) -> Str {
    if n <= 0 { s } else if b { middle(s, x, n - 1, false) } else { last(if x <. 1.0 { Shape.dot } else { Shape.wide(n, x) }, s) }
  }
  proc last(k: Shape, s: Str) -> Str {
    match k {
      dot => s,
      wide(n, x) => loop (i: i64 = 0, n: i64 = n) -> Str {
        if i < 3 { continue(i + 1, n - 1) } else { let r = start(n, s); break(r) }
      },
    }
  }
}
// Without a result, and with the call as a statement.
rec {
  proc ping(n: i64) { if n == 0 { io.print_str("ping") } else { pong(n - 1); } }
  proc pong(n: i64) { if n == 0 { io.print_str("pong") } else { ping(n - 1); } }
}
// The call has a name, or is a statement.
proc named(n: i64) -> i64 { if n == 0 { 7 } else { let r = named(n - 1); r } }
rec {
  proc twice(n: i64) -> i64 { if n == 0 { 8 } else { let r = other(n - 1); let q = r; let t = q; t } }
  proc other(n: i64) -> i64 { let q = { let r = twice(n); r }; q }
}
proc counts(n: i64) { if n == 0 { io.print_str(" ") } else { counts(n - 1); } }
// A loop at the end that goes back to the proc itself.
proc rounds(n: i64, sum: i64) -> i64 {
  loop (i: i64 = 0, s: i64 = sum) -> i64 { if i < 2 { continue(i + 1, s + i) } else { break(if n == 0 { s } else { rounds(n - 1, s) }) } }
}
proc main() -> i64 {
  let e = even(10000001);
  io.print_str(if e { "even " } else { "odd " });
  let s = start(10000000, Str.clone("text "));
  io.print_str(s);
  Str.drop(s);
  ping(9999999);
  let n = rounds(5000000, 0);
  io.print_i64(n);
  counts(10000000);
  let n = named(10000000);
  io.print_i64(n);
  let n = twice(10000000);
  io.print_i64(n);
  0
}"#;
    assert_eq!(compiled(&check(src)), "odd text pong5000001\n 7\n8\n");
    assert_eq!(joined(src).len(), 5);
}

/// The arguments are evaluated in their order, before any parameter changes; what is not a tail call stays a call.
#[test]
fn arguments_change_places() {
    let out = same(
        r#"
rec {
  proc a(x: i64, y: i64, n: i64) -> i64 { if n <= 0 { x * 10 + y } else { b(n - 1, y, x) } }
  proc b(n: i64, x: i64, y: i64) -> i64 { if n <= 0 { x * 100 + y } else { let k = a(x, y, 0); a(y + k, x, n - 1) } }
}
rec {
  proc said(n: i64) -> i64 { io.print_i64(n); n + 1 }
  proc c(x: i64, y: i64, n: i64) -> i64 { if n <= 0 { x - y } else { d(said(x), said(y), n - 1, true) } }
  proc d(y: i64, x: i64, n: i64, b: Bool) -> i64 { let r = c(said(x), said(y), if b { n } else { 0 }); r }
}
proc main() -> i64 {
  io.print_i64({ let r = a(1, 2, 5); r });
  io.print_i64({ let r = b(4, 7, 8); r });
  io.print_i64({ let r = c(1, 2, 3); r });
  0
}"#,
    );
    assert!(out.starts_with("264\n942\n") && out.ends_with("6\n1\n"), "{out}");
}

/// What is freed before a jump and after a call, and views that go from one member to the next. No block is left on any target.
#[test]
fn owners_and_views_go_round() {
    let src = r#"
type Two : Own { two(a: Str, b: Str) }
proc free(p: Two) { let two(a, b) = p; Str.drop(a); Str.drop(b); }
rec {
  // Each round makes a new owner, lends a part of it onward, and frees it.
  proc start(n: i64, s: Str) -> i64 {
    if n <= 0 { let k = Str.len(s); Str.drop(s); k } else { hold(n, Two.two(s, Str.concat("p", "q"))) }
  }
  proc hold(n: i64, p: Two) -> i64 {
    let two(a, b) = p;
    if i64.rem(n, 3) == 0 { Str.drop(b); start(n - 1, a) } else { Str.drop(a); start(n - 1, b) }
  }
}
rec {
  // A call that lends a local one is no jump: the free comes after it.
  proc outer(n: i64, s: Str) -> i64 {
    let k = look(n, s);
    Str.drop(s);
    k
  }
  proc look(n: i64, ref s: Str) -> i64 {
    if n <= 0 { Str.len(s) } else { let t = Str.push(Str.clone(s), 120); outer(n - 1, t) }
  }
}
rec {
  // Views, new ones each time, over what the caller owns.
  proc left(ref s: Str, i: i64, j: i64) -> i64 {
    if 0 <= i && i < j && j <= Str.len(s) { right(s, i + 1, j) } else { i }
  }
  proc right(ref s: Str, i: i64, j: i64) -> i64 {
    if 0 <= i && i < j && j <= Str.len(s) { part(text.part(s, i, j), i, j, s) } else { i }
  }
  proc part(ref p: text.Part, i: i64, j: i64, ref s: Str) -> i64 {
    if text.part_len(p) in 1..100 { left(s, i, j - 1) } else { j }
  }
}
proc main() -> i64 {
  let n = start(100000, Str.concat("a", "b"));
  io.print_i64(n);
  let n = outer(200, Str.concat("a", "b"));
  io.print_i64(n);
  let s = Str.concat("abcdefgh", "ijkl");
  let n = left(s, 0, 12);
  io.print_i64(n);
  Str.drop(s);
  0
}
"#;
    let (out, code) = run_all_files(&["std/option.vow", "std/vec.vow", "std/text.vow", src]);
    assert_eq!((out.as_str(), code), ("2\n202\n6\n", 0));
}

/// Owned values that not every member has, one of a type whose first constructor contains the type itself.
#[test]
fn owned_values_that_only_some_have() {
    let src = r#"
type List : Own { cons(head: i64, tail: List), nil }
type Tree { node(l: i64, r: i64), leaf }
fn free(l: List) -> Unit { match l { cons(_, t) => free(t), nil => Unit.unit } }
rec {
  proc even(n: i64, l: List, t: Tree) -> i64 {
    if n == 0 { free(l); match t { node(a, b) => a + b, leaf => 0 } } else { odd(n - 1, Str.clone("x"), l, 1.5) }
  }
  proc odd(n: i64, s: Str, l: List, f: f64) -> i64 {
    free(l);
    Str.drop(s);
    if n == 0 { 0 } else { even(n - 1, List.cons(n, List.nil), Tree.node(n, 2)) }
  }
}
proc main() -> i64 {
  io.print_i64(even(3001, List.nil, Tree.leaf));
  io.print_i64(even(3000, List.nil, Tree.leaf));
  0
}"#;
    assert_eq!(same(src), "0\n3\n");
}

/// The loop of a member stays a loop: joined with the others, each round asked which of them runs and took 55 % longer.
#[test]
fn a_loop_in_a_group_stays_a_loop() {
    let src = r#"
rec {
  proc work(n: i64, s: i64) -> i64 {
    if n == 0 { s } else {
      loop (i: i64 = 0, s: i64 = s) -> i64 { if i < 10 { continue(i + 1, i64.xor(s * 31, i)) } else { break(rest(n - 1, s)) } }
    }
  }
  proc rest(n: i64, s: i64) -> i64 { if s == 7 { 0 } else { work(n, s + 1) } }
}
proc main() -> i64 { io.print_i64(work(100, 1)); 0 }"#;
    same(src);
    let program = lowered(&check(src), host());
    let rounds = program.funcs.iter().position(|f| f.name.ends_with(".rounds")).expect("the loop");
    assert_eq!(joined(src).len(), 1);
    // It calls itself and says what comes next. The one that several are calls it, and what has its old name.
    let calls = |f: &vow_ir::Func, to: usize| format!("{:?}", f.body).contains(&format!("FuncId({to})"));
    let from: Vec<&str> = program.funcs.iter().filter(|f| calls(f, rounds)).map(|f| f.name.as_str()).collect();
    assert_eq!(from.len(), 3, "{from:?}");
    assert!(from.iter().any(|f| f.contains('+')), "{from:?}");
}

/// Two loops that go on with each other: what has the old name of one runs its loop first, and may not go on with the old name of the
/// other, or each step would take stack.
#[test]
fn attack_two_loops_in_turn() {
    let src = r#"
type Pair { pair(a: i64, b: i64) }
rec {
  proc left(n: i64, p: Pair, up: Bool) -> i64 {
    if n <= 0 { match p { pair(a, b) => i64.xor(a, b) } }
    else if i64.rem(n, 3) != 0 { left(n - 1, match p { pair(a, b) => Pair.pair(b + n, a) }, !up) }
    else { right(match p { pair(a, b) => if up { a } else { b } }, n - 1) }
  }
  proc right(s: i64, n: i64) -> i64 {
    if n <= 0 { s } else if i64.rem(n, 5) != 0 { right(s * 3 + n, n - 1) } else { left(n - 1, Pair.pair(s, n), s < n) }
  }
}
proc main() -> i64 { io.print_i64(left(STEPS, Pair.pair(1, 2), true)); io.print_i64(right(5, STEPS)); io.print_i64(left(0, Pair.pair(8, 1), true)); 0 }"#;
    same(&src.replace("STEPS", "1000"));
    compiled(&check(&src.replace("STEPS", "9_000_001")));
    let program = lowered(&check(src.replace("STEPS", "1000").as_str()), host());
    let at = |name: &str| program.funcs.iter().position(|f| f.name == name).unwrap_or_else(|| panic!("{name}"));
    let [left, right, a, b, whole] = ["left", "right", "left.rounds", "right.rounds", "left+right"].map(at);
    let calls = |f: usize, to: usize| format!("{:?}", program.funcs[f].body).contains(&format!("FuncId({to})"));
    assert!(calls(left, a) && calls(left, whole) && calls(right, b) && calls(right, whole));
    assert!([left, right, a, b, whole].iter().all(|f| !calls(*f, left) && !calls(*f, right)), "a step takes stack");
}

/// The allocator's functions call each other last, a bounded number of times. They are as they were.
#[test]
fn a_program_without_groups_does_not_change() {
    let src = r#"
fn longer(s: Str) -> Str { Str.concat(s, "cd") }
proc main() -> i64 { let s = longer(Str.clone("ab")); io.print_str(s); Str.drop(s); 0 }"#;
    assert_eq!(same(src), "abcd");
    assert_eq!(joined(src), Vec::<String>::new());
}

struct Rng(u64);
impl Rng {
    fn below(&mut self, n: u64) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0 % n
    }
    fn pick<'a, T>(&mut self, of: &'a [T]) -> &'a T {
        &of[self.below(of.len() as u64) as usize]
    }
}

const TYPES: [&str; 5] = ["i64", "Bool", "f64", "P", "Unit"];

/// A value of the type, from the parameters `x0`, `x1`, .. with the types `ps`.
fn value(r: &mut Rng, ty: &str, ps: &[&str], deep: u32) -> String {
    let own: Vec<usize> = (0..ps.len()).filter(|i| ps[*i] == ty).collect();
    if !own.is_empty() && r.below(3) > 0 {
        return format!("x{}", r.pick(&own));
    }
    let number = |r: &mut Rng| if deep == 0 { r.below(50).to_string() } else { value(r, "i64", ps, deep - 1) };
    match ty {
        "i64" if deep > 0 => format!("({} {} {})", number(r), r.pick(&["+", "*", "-"]), number(r)),
        "i64" => r.below(50).to_string(),
        "Bool" => format!("({} < {})", number(r), number(r)),
        "f64" => format!("f64.from_i64(i64.rem({}, 1000))", number(r)),
        "P" => format!("P.p({}, ({} < 9), {})", number(r), number(r), number(r)),
        _ => "Unit.unit".into(),
    }
}

/// Groups of procs with parameters of any types, that end with calls of each other, in every place where one may stand.
#[test]
fn random_groups() {
    for case in 0..15u64 {
        let r = &mut Rng(0x9E37_79B9 + case * 7919);
        let mut src = String::from("type P { p(a: i64, b: Bool, c: i64) }\n");
        // The last ones have as many states as a real machine.
        let n = if case < 12 { 2 + r.below(5) as usize } else { 12 * (case as usize - 10) };
        let procs: Vec<Vec<&str>> = (0..n).map(|_| (0..r.below(6)).map(|_| *r.pick(&TYPES)).collect()).collect();
        let call = |r: &mut Rng, ps: &[&str], fuel: &str| {
            let g = r.below(n as u64) as usize;
            let args: String = procs[g].iter().map(|t| format!(", {}", value(r, t, ps, 1))).collect();
            format!("g{g}({fuel}{args})")
        };
        src += "rec {\n";
        for (i, ps) in procs.iter().enumerate() {
            let params: String = ps.iter().enumerate().map(|(i, t)| format!(", x{i}: {t}")).collect();
            let end = value(r, "i64", ps, 2);
            let _ = writeln!(src, "  proc g{i}(n: i64{params}) -> i64 {{\n    if n <= 0 {{ {end} }}");
            for k in 0..r.below(3) {
                let c = call(r, ps, "n - 1");
                let how = match r.below(4) {
                    0 => format!("let r = {c}; r"),
                    1 => format!("let r = {}; {c}", call(r, ps, "i64.div(n, 4)")),
                    2 => format!(
                        "loop (i: i64 = 0) -> i64 {{ if i < {} {{ continue(i + 1) }} else {{ let r = {c}; break(r) }} }}",
                        r.below(4)
                    ),
                    _ => c,
                };
                let _ = writeln!(src, "    else if i64.rem(n, {}) == {k} {{ {how} }}", k + 2);
            }
            let _ = writeln!(src, "    else {{ {} }}\n  }}", call(r, ps, "n - 1"));
        }
        src += "}\nproc main() -> i64 {\n";
        for steps in [0, 1, 7, 40] {
            let c = call(r, &[], &steps.to_string());
            let _ = writeln!(src, "  io.print_i64({{ let r = {c}; r }});");
        }
        src += "  0\n}\n";
        same(&src);
    }
}
