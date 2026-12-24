//! Recursion under a constructor is a loop (LANGUAGE.md 9.1, `src/holes.rs`): the same results as
//! with the recursion, on every target, and no stack for the depth.

mod common;

use common::*;
use vow_backend::{Exit, Interpreter, Options, Target};
use vow_ir::Program;
use vow_kernel::Env;

/// What `main` gives in the interpreter, as WebAssembly and natively, optimised and not. It
/// returns 0.
fn everywhere(env: &Env) -> Outcome {
    let lowered = |t| vow_lower::lower_for(env, t).unwrap_or_else(|d| panic!("{d:#?}"));
    let expected = interp(&vow_lower::lower(env).unwrap_or_else(|d| panic!("{d:#?}")));
    assert_eq!(expected.exit, Exit::Return(0));
    assert_eq!(wasm(&lowered(Target::Wasm)), expected, "WebAssembly");
    let here = lowered(host());
    assert_eq!(native(&here), expected, "native");
    assert_eq!(native_with(&here, &Options::default()), expected, "native, optimised");
    expected
}

/// The same with the pass and without it, and everywhere.
fn same(src: &str) -> Outcome {
    let env = check(src);
    let plain = interp(&vow_lower::lower_with_recursion(&env).unwrap_or_else(|d| panic!("{d:#?}")));
    assert_eq!(everywhere(&env), plain, "without the pass");
    plain
}

/// The functions that got a second version.
fn filled(p: &Program) -> Vec<&str> {
    p.funcs.iter().filter_map(|f| f.name.strip_suffix(".to")).collect()
}

fn lines(o: &Outcome) -> Vec<i64> {
    String::from_utf8(o.output.clone()).unwrap().lines().map(|l| l.parse().unwrap()).collect()
}

const LIST: &str = r#"
type L : Own { nil, cons(x: i64, rest: L) }
fn upto(n: i64, m: i64) -> L decreases m - n { if n < m && 0 <= n { L.cons(n, upto(n + 1, m)) } else { L.nil } }
fn sum(l: L, acc: i64) -> i64 { match l { nil => acc, cons(x, r) => sum(r, acc * 31 + x) } }
fn free(l: L) -> Unit { match l { nil => Unit.unit, cons(_, r) => free(r) } }
"#;

/// Far deeper than any stack: each of these was a stack overflow. The interpreter, which is slow, gets
/// shorter lists.
#[test]
fn deep_lists_need_no_stack() {
    let src = |n: i64| {
        format!(
            r#"{LIST}
fn add(l: L, k: i64) -> L {{ match l {{ nil => L.nil, cons(x, r) => L.cons(x + k, add(r, k)) }} }}
fn append(a: L, b: L) -> L {{ match a {{ nil => b, cons(x, r) => L.cons(x, append(r, b)) }} }}
fn copy(ref l: L) -> L {{ match l {{ nil => L.nil, cons(x, r) => L.cons(x, copy(r)) }} }}
// Keeps some, puts in others twice: the call is under no, one and two constructors.
fn some(l: L) -> L {{
  match l {{
    nil => L.nil,
    cons(x, r) => if i64.and(x, 3) == 0 {{ some(r) }} else if i64.and(x, 3) == 1 {{ L.cons(x, L.cons(-x, some(r))) }} else {{ L.cons(x, some(r)) }},
  }}
}}
// The way of every proc: the call has a name.
proc named(l: L) -> L {{
  match l {{
    nil => L.nil,
    cons(x, r) => {{ let r = named(r); let y = x * 3; if y < 100 {{ r }} else {{ L.cons(y, r) }} }},
  }}
}}
proc main() -> i64 {{
  let l = append(add(upto(0, {n}), 7), upto(3, 9));
  let c = named(some(copy(l)));
  io.print_i64(sum(l, 0));
  io.print_i64(sum(c, 0));
  0
}}"#
        )
    };
    // What a loop over the numbers gives.
    let expected = |n: i64| {
        let l: Vec<i64> = (0..n).map(|x| x + 7).chain(3..9).collect();
        let sum = |l: &[i64]| l.iter().fold(0i64, |a, x| a.wrapping_mul(31).wrapping_add(*x));
        let some = l.iter().flat_map(|&x| match x & 3 { 0 => vec![], 1 => vec![x, -x], _ => vec![x] });
        let named: Vec<i64> = some.map(|x| x * 3).filter(|y| *y >= 100).collect();
        [sum(&l), sum(&named)]
    };
    let short = lower(&src(20_000));
    assert_eq!(filled(&short).len(), 6, "{:?}", filled(&short));
    assert_eq!(lines(&interp(&short)), expected(20_000));
    let env = check(&src(1_000_000));
    assert_eq!(lines(&wasm(&vow_lower::lower_for(&env, Target::Wasm).unwrap())), expected(1_000_000));
    let here = vow_lower::lower_for(&env, host()).unwrap();
    for o in [native(&here), native_with(&here, &Options::default())] {
        assert_eq!(lines(&o), expected(1_000_000));
    }
}

/// The hole is where the value ends up: in the middle, in the last of two places, in a block that
/// holds a pair, under fields of every kind.
#[test]
fn every_place_of_a_hole() {
    let o = same(
        r#"
type Tree : Own { leaf, node(l: Tree, x: i64, r: Tree) }
fn build(n: i64) -> Tree decreases n {
  if n <= 1 { Tree.leaf } else { Tree.node(build(n - 1), n, build(n - 2)) }
}
fn insert(t: Tree, x: i64) -> Tree {
  match t {
    leaf => Tree.node(Tree.leaf, x, Tree.leaf),
    node(l, y, r) => if x < y { Tree.node(insert(l, x), y, r) } else { Tree.node(l, y, insert(r, x)) },
  }
}
fn walk(t: Tree, acc: i64) -> i64 { match t { leaf => acc * 7 + 1, node(l, x, r) => walk(r, walk(l, acc) * 31 + x) } }

// Tuples of the type itself, in one block, and fields that take no space, one byte and a float.
type Pair(A: Own, B: Own) : Own { pair(a: A, b: B) }
type Mixed : Own { end(k: i64), two(u: Unit, b: Bool, p: Pair(i64, Mixed), f: f64), one(p: Pair(Mixed, Bool), k: i64) }
fn mixed(n: i64) -> Mixed decreases n {
  if n <= 1 { Mixed.end(n) }
  else if i64.and(n, 1) == 0 { Mixed.two(Unit.unit, n < 9, Pair.pair(i64, Mixed, n, mixed(n - 1)), f64.from_i64(n)) }
  else { Mixed.one(Pair.pair(Mixed, Bool, mixed(n - 2), 5 < n), n * n) }
}
fn weigh(m: Mixed) -> i64 {
  match m {
    end(k) => k + 11,
    two(_, b, p, f) => match p { pair(n, m) => weigh(m) * 5 + n + f64.to_i64(f) + (if b { 1 } else { 2 }) },
    one(p, k) => match p { pair(m, b) => weigh(m) * 3 + k + (if b { 100 } else { 200 }) },
  }
}

// Text in the fields, and a proof that is not there.
type Names : Own { none, name(s: Str, ghost h: Eq(Bool, 0 <= Str.len(s), true), rest: Names) }
fn names(n: i64) -> Names decreases n {
  if n <= 0 { Names.none } else { let s = Str.from_i64(n); ghost let h = Str.len_nonneg(s); Names.name(s, h, names(n - 1)) }
}
fn letters(n: Names, acc: i64) -> i64 { match n { none => acc, name(s, _, r) => { let k = Str.len(s); let u = Str.drop(s); letters(r, acc + k) } } }

proc main() -> i64 {
  io.print_i64(walk(build(12), 0));
  let t = loop (i: i64 = 0, x: i64 = 1, t: Tree = Tree.leaf) -> Tree {
    if i < 500 { continue(i + 1, i64.and(x * 1103515245 + 12345, 1048575), insert(t, x)) } else { break(t) }
  };
  io.print_i64(walk(t, 0));
  io.print_i64(weigh(mixed(30)));
  io.print_i64(letters(names(120), 0));
  0
}"#,
    );
    assert_eq!(lines(&o).len(), 4);
}

/// What a proc prints comes in the order of the source, whichever way the call is written.
#[test]
fn effects_keep_their_order() {
    let src = format!(
        r#"{LIST}
proc say(n: i64) -> i64 {{ io.print_i64(n); n }}
proc before(n: i64) -> L {{ if n == 0 {{ say(0); L.nil }} else {{ L.cons(say(n), before(n - 1)) }} }}
// `say` comes after the call, so this one stays as it is.
proc after(n: i64) -> L {{ if n == 0 {{ L.nil }} else {{ let r = after(n - 1); L.cons(say(n), r) }} }}
// The first call is one like any other, the last one the hole.
proc twice(n: i64) -> L {{ if n <= 0 {{ L.nil }} else {{ free(twice(n - 2)); L.cons(say(n), twice(n - 1)) }} }}
proc main() -> i64 {{
  io.print_i64(sum(before(5), 0)); io.print_i64(sum(after(5), 0)); io.print_i64(sum(twice(4), 0));
  0
}}"#
    );
    let o = same(&src);
    let printed = lines(&o);
    assert_eq!(printed[..6], [5, 4, 3, 2, 1, 0]);
    assert_eq!(printed[7..12], [1, 2, 3, 4, 5]);
    let p = lower(&src);
    assert_eq!(filled(&p), ["before", "twice"]);
}

/// What stands after the call must not run before it when it is only allowed because the call has
/// returned: `never(0)` does not, and the division by 0 behind it is never reached.
#[test]
fn what_needs_the_call_stays_behind_it() {
    let src = r#"
type R(d: i64) : Own { end(ghost h: Eq(Bool, d == 0, false)), more(q: i64, rest: R(d)) }
fn fact(d: i64, ref r: R(d)) -> Eq(Bool, d == 0, false) { match r { end(h) => auto, more(_, r) => fact(d, r) } }
proc never(n: i64, d: i64) -> R(d) {
  if n == 0 {
    if d == 0 with h { io.print_i64(77); never(0, d) } else { R.end(d, h) }
  } else {
    let r = never(n - 1, d);
    ghost let h = fact(d, r);
    R.more(d, i64.div(100, d, h), r)
  }
}
fn total(d: i64, r: R(d)) -> i64 { match r { end(_) => 0, more(q, r) => q + total(d, r) } }
proc main() -> i64 { io.print_i64(total(5, never(3, 5))); 0 }
"#;
    assert_eq!(lines(&same(src)), [60]);
    // The division is not moved, so there is nothing to fill.
    assert!(filled(&lower(src)).is_empty());
    // By a number that is not 0 it is.
    let src = src.replace("i64.div(100, d, h)", "i64.div(100, 7)");
    assert_eq!(lines(&same(&src)), [42]);
    assert_eq!(filled(&lower(&src)), ["never"]);
}

/// Generic functions, functions as arguments, and a borrowed list.
#[test]
fn generic_functions_have_holes_too() {
    let src = r#"
type List(T: Own) : Own { nil, cons(head: T, tail: List(T)) }
fn map(ghost T: Own, ghost U: Own, l: List(T), f: (x: T) -> U) -> List(U) {
  match l { nil => List.nil(U), cons(x, r) => List.cons(U, f(x), map(T, U, r, f)) }
}
fn clone(ghost T: Own, ref l: List(T), one: (ref x: T) -> T) -> List(T) {
  match l { nil => List.nil(T), cons(x, r) => List.cons(T, one(x), clone(T, r, one)) }
}
proc each(ghost T: Own, l: List(T), run: proc(x: T) -> i64) -> List(i64) {
  match l { nil => List.nil(i64), cons(x, r) => List.cons(i64, run(x), each(T, r, run)) }
}
fn from(n: i64) -> List(i64) decreases n { if n <= 0 { List.nil(i64) } else { List.cons(i64, n, from(n - 1)) } }
fn sum(l: List(i64), acc: i64) -> i64 { match l { nil => acc, cons(x, r) => sum(r, acc * 3 + x) } }
fn len(s: Str) -> i64 { let n = Str.len(s); let u = Str.drop(s); n }
proc main() -> i64 {
  let k = 5;
  let texts = map(i64, Str, from(50), fn(x: i64) => Str.from_i64(x * k * 100));
  let again = clone(Str, texts, fn(ref s: Str) => Str.push(Str.clone(s), 'x', auto, auto));
  io.print_i64(sum(map(Str, i64, again, len), 0));
  let printed = each(Str, texts, proc(s: Str) => { io.print_str(s); io.print_str("\n"); len(s) });
  io.print_i64(sum(printed, 0));
  0
}
"#;
    same(src);
    assert_eq!(filled(&lower(src)).len(), 5, "{:?}", filled(&lower(src)));
}

/// Memory that runs out in the middle of a list ends the program as it always does, and a thread
/// that builds a list while others do the same sees only its own.
#[test]
fn no_memory_and_other_threads() {
    let src = format!(
        r#"{LIST}
proc sums(n: i64, from: i64) -> i64 {{ sum(upto(from, from + 1000), n) }}
proc rounds(n: i64, k: i64) -> i64 {{
  if n == 0 {{ k }} else {{
    par let a = sums(k, n), b = sums(n, 7), c = sums(k * 3, 2 * n);
    rounds(n - 1, a + b * 5 + c * 7)
  }}
}}
proc main() -> i64 {{ io.print_i64(rounds(30, 1)); 0 }}"#
    );
    same(&src);
    let endless = format!("{LIST}\nproc all(n: i64) -> L {{ L.cons(n, all(n + 1)) }}\nproc main() -> i64 {{ sum(all(0), 0) }}");
    let p = lower(&endless);
    let mut it = Interpreter::new(&p).unwrap();
    it.set_max_memory(4 << 20);
    assert_eq!(it.run_main().unwrap(), Exit::Abort(134));
}

/// A function that is near a limit of the backends is left as it is, and still compiles.
#[test]
fn limits_are_kept() {
    let params = |n: usize| (0..n).map(|i| format!("a{i}: i64")).collect::<Vec<_>>().join(", ");
    let args = |n: usize| (0..n).map(|i| format!("a{i}")).collect::<Vec<_>>().join(", ");
    for (n, holes) in [(998, 1), (999, 0)] {
        let src = format!(
            "{LIST}\nproc f(n: i64, {}) -> L {{ if n == 0 {{ L.nil }} else {{ L.cons(a7, f(n - 1, {})) }} }}\nproc main() -> i64 {{ sum(f(3, {}), 0) }}",
            params(n),
            args(n),
            vec!["1"; n].join(", ")
        );
        let p = lower(&src);
        assert_eq!(filled(&p).iter().filter(|f| **f == "f").count(), holes, "{n} more parameters");
        assert_eq!(interp(&p).exit, Exit::Return(31 * 31 + 31 + 1));
    }
}

/// No call of the function itself is left on the way that was recursive.
#[test]
fn the_call_is_a_tail_call() {
    let p = lower(&format!("{LIST}\nproc main() -> i64 {{ sum(upto(0, 10), 0) }}"));
    let calls = |name: &str| {
        let f = p.funcs.iter().find(|f| f.name == name).unwrap();
        let shown = format!("{:?}", f.body);
        p.funcs.iter().enumerate().filter(|(i, _)| shown.contains(&format!("func: FuncId({i})"))).map(|(_, f)| f.name.clone()).collect::<Vec<_>>()
    };
    assert!(!calls("upto").contains(&"upto".to_string()));
    assert!(calls("upto.to").contains(&"upto.to".to_string()));
}
