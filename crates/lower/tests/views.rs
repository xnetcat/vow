//! Functions that return a part of what they borrow, and variables that name one (LANGUAGE.md 7.5). What they do is
//! compared on every target, with the check that no block of the heap is left. What is refused stands in one table.

mod common;

use common::*;

const DECLS: &str = r#"
type Pair : Own { pair(a: Str, b: Str) }
type Two : Own { two(x: Str, y: Str) }
type Holds : Own { holds(x: Str) }
type Rest : Own { rest(x: Str, u: Unit) }
type List : Own { nil, cons(head: Str, tail: List) }
fn first(ref p: Pair) -> ref Str { p.a }
fn longer(ref a: Str, ref b: Str) -> ref Str { if Str.len(a) < Str.len(b) { b } else { a } }
fn free(p: Pair) -> Unit { let pair(a, b) = p; Str.drop(a); Str.drop(b) }
fn new() -> Pair { Pair.pair(Str.clone("a"), Str.clone("b")) }
fn length(ref s: Str) -> i64 { Str.len(s) }
"#;

const FILES: [&str; 8] = [
    "std/vec.vow",
    "std/option.vow",
    "std/text.vow",
    "std/table/key.vow",
    "std/table.vow",
    "std/map.vow",
    "std/intmap.vow",
    "std/ordmap.vow",
];

fn prints(main: &str, expected: &str) {
    let src = format!("{DECLS}{main}");
    let files: Vec<&str> = FILES.into_iter().chain([src.as_str()]).collect();
    let (out, _) = run_all_files(&files);
    assert_eq!(out.split_whitespace().collect::<String>(), expected.replace(' ', ""));
}

#[test]
fn every_form_of_a_view_reads_what_is_there() {
    prints(
        r##"
proc say(ref s: Str) -> Unit { io.print_str(s) }
fn either(ref p: Pair, left: Bool) -> ref Str { match p { pair(a, b) => if left { a } else { b } } }
fn or_default(ref o: option.Owned(Str)) -> ref Str { match o { none => "nothing", some(value) => value } }
fn swapped(ref p: Pair) -> ref Pair { Pair.pair(p.b, p.a) }
fn nth(ref l: List, n: i64) -> ref Str {
  match l { nil => "end", cons(head, tail) => if n <= 0 { head } else { nth(tail, n - 1) } }
}
fn list_free(l: List) -> Unit { match l { nil => Unit.unit, cons(head, tail) => { Str.drop(head); list_free(tail) } } }
proc last(ref v: vec.Vec(Str)) -> ref Str {
  let n = vec.len(v);
  loop (i: i64 = 0) -> Str { if 0 <= i && i < n { if n == i + 1 { break(v[i]) } else { continue(i + 1) } } else { break("none") } }
}
proc main() -> i64 {
  let p = Pair.pair(Str.clone("abc"), Str.clone("de"));
  say(first(p));
  let x = longer(p.b, p.a);
  let y = x;
  say(y);
  say(either(p, false));
  let q = swapped(p);
  say(q.a);
  say(first(swapped(q)));
  let l = List.cons(Str.clone("l0"), List.cons(Str.clone("l1"), List.nil));
  say(nth(l, 1));
  say(nth(l, 7));
  list_free(l);
  let v = vec.push(vec.push(vec.new(Str), Str.clone("one")), Str.clone("two"));
  say(last(v));
  vec.free_all(v, Str.drop);
  let none = vec.new(Str);
  say(last(none));
  vec.free_all(none, Str.drop);
  let o = option.Owned.some(Str.clone("some"));
  say(or_default(o));
  option.free(o, Str.drop);
  let g = fn(n: i64) => length(x) + n;
  io.print_i64(g(1));
  free(p);
  0
}
"##,
        "abc abc de de abc l1 end two none some 4",
    );
}

/// `left` and `right` are fields here and constructors there.
#[test]
fn a_field_with_the_name_of_a_constructor() {
    prints(
        r##"
type t.Way { left, right }
type t.Box : Own { box(left: t.Way, s: Str) }
type t.Two : Own { two(left: Str, right: t.Box) }
fn text_of(ref t: t.Two) -> ref Str { match t.right.left { left => t.left, right => t.right.s } }
fn turned(ref t: t.Two) -> ref t.Box { t.Box.box(match t.right.left { left => t.Way.right, right => t.Way.left }, t.left) }
proc main() -> i64 {
  let t = t.Two.two(Str.clone("l"), t.Box.box(t.Way.right, Str.clone("r")));
  io.print_str(text_of(t));
  let b = turned(t);
  io.print_str(b.s);
  io.print_i64(match b.left { left => 1, right => 2 });
  let two(l, r) = t;
  let box(w, s) = r;
  Str.drop(l);
  Str.drop(s);
  0
}
"##,
        "r l 1",
    );
}

/// New values as views: none of them needs a block, also not those of a type whose other constructors do. Given in one arm,
/// in a field, at the end of a loop, in its variable, and to a call at the end of a proc.
#[test]
fn a_new_value_is_a_view_where_it_needs_no_block() {
    prints(
        r##"
type Expr : Own { num(n: i64), text(s: Str), add(a: Expr, b: Expr) }
type Parsed : Own { ok(e: Expr, next: i64), none }
type Stmt(E: Own) : Own { skip, set(e: E, n: i64) }
type Code : Own { stop(n: i64), one(s: Stmt(Code)) }
fn sum(ref e: Expr) -> i64 { match e { num(n) => n, text(s) => Str.len(s), add(a, b) => sum(a) + sum(b) } }
fn gone(e: Expr) -> Unit { match e { num(n) => Unit.unit, text(s) => Str.drop(s), add(a, b) => { gone(a); gone(b) } } }
fn number(ref e: Expr, n: i64) -> ref Parsed { if n < 0 { Parsed.none } else { Parsed.ok(if n < 5 { Expr.num(n) } else { e }, n) } }
fn worth(ref p: Parsed) -> i64 { match p { ok(e, next) => sum(e) + next, none => -1 } }
fn code(ref e: Expr, n: i64) -> ref Stmt(Code) { if n < 0 { Stmt.skip() } else { Stmt.set(Code.stop(n), n) } }
fn steps(ref s: Stmt(Code)) -> i64 { match s { skip => 0, set(e, n) => match e { stop(k) => k + n, one(t) => 100 } } }
proc walk(ref e: Expr, n: i64) -> ref Expr { loop (ref x: Expr = e, i: i64 = 0) -> Expr { if i < n { continue(Expr.num(i + sum(x)), i + 1) } else { break(x) } } }
rec {
  proc even(ref e: Expr, n: i64, acc: i64) -> i64 { if n <= 0 { acc + sum(e) } else { odd(Expr.num(n), n - 1, acc + sum(e)) } }
  proc odd(ref e: Expr, n: i64, acc: i64) -> i64 { if n <= 0 { acc } else { even(e, n - 1, acc + 1) } }
}
proc main() -> i64 {
  let s = Str.clone("seven77");
  let e = Expr.add(Expr.text(s), Expr.num(1));
  let k = loop (i: i64 = 0, k: i64 = 0) -> i64 { if i < 1000 { continue(i + 1, k + worth(number(e, i - 1)) + steps(code(e, i - 1))) } else { break(k) } };
  io.print_i64(k);
  io.print_i64(sum(walk(e, 0)));
  io.print_i64(sum(walk(e, 5)));
  io.print_i64(even(e, 1000, 0));
  gone(e);
  0
}
"##,
        &format!("{} 8 18 {}", new_values_sum(), 8 + (1..=500).map(|i| 2 * i + 1).sum::<i64>()),
    );
}

/// The first number of the program above.
fn new_values_sum() -> i64 {
    let worth = |n: i64| if n < 0 { -1 } else { n + if n < 5 { n } else { 8 } };
    (-1..999).map(|n| worth(n) + if n < 0 { 0 } else { 2 * n }).sum()
}

/// A constant is a part of the program, and nothing else has to stay for it.
#[test]
fn a_constant_is_a_view() {
    prints(
        r##"
const NAMES: vec.Table(Str, _) = ["zero", "one"];
const NONE: Str = "none";
const P: Pair = Pair.pair("left", "right");
fn name(ref other: Str, i: i64) -> ref Str { if 0 <= i && i < vec.len(NAMES) { NAMES[i] } else { if i == 9 { NONE } else { other } } }
proc main() -> i64 {
  let s = Str.clone("other");
  io.print_str(name(s, 1));
  io.print_str(name(s, 9));
  let x = name(s, 5);
  io.print_str(x);
  Str.drop(s);
  let p = P;
  io.print_str(first(p));
  io.print_str(longer(p.b, NONE));
  0
}
"##,
        "one none other left right",
    );
}

#[test]
fn a_part_of_a_vector_or_a_text_is_no_copy() {
    prints(
        r##"
fn sum(ref p: vec.Part(i64), i: i64, acc: i64) -> i64 where 0 <= i decreases vec.part_len(p) - i {
  if i < vec.part_len(p) { sum(p, i + 1, acc + vec.part_at(p, i)) } else { acc }
}
proc say(ref p: text.Part) -> Unit { let s = text.copy(p); io.print_str(s); Str.drop(s) }
proc main() -> i64 {
  let v = vec.push(vec.push(vec.push(vec.new(Str), Str.clone("a")), Str.clone("bc")), Str.clone("def"));
  io.print_i64(vec.part_len(vec.whole(v)));
  if 3 <= vec.len(v) {
    let q = vec.part(v, 1, 3);
    if vec.part_len(q) == 2 { io.print_str(vec.part_at(q, 0)); io.print_str(vec.part_at(q, 1)) } else { Unit.unit }
  } else { Unit.unit };
  vec.free_all(v, Str.drop);
  let n = vec.push(vec.push(vec.push(vec.new(i64), 5), 6), 7);
  io.print_i64(sum(vec.whole(n), 0, 0));
  if 3 <= vec.len(n) { io.print_i64(sum(vec.part(n, 1, 3), 0, 0)); io.print_i64(sum(vec.part(n, 1, 1), 0, 0)) } else { Unit.unit };
  vec.drop(n);
  let s = Str.clone("hello world");
  let w = text.part(s, 6, 100);
  say(w);
  let o = text.part_of(w, 1, 3);
  say(o);
  say(text.part_of(o, 1, 9));
  io.print_i64(text.part_len(text.part(s, 5, 2)));
  io.print_i64(text.part_len(text.part(s, -5, 2)));
  io.print_i64(text.part_byte(o, 1));
  io.print_i64(text.part_byte(o, 2));
  io.print_i64(text.part_byte(o, -1));
  io.print_i64(text.part_len(text.whole(s)));
  Str.drop(s);
  0
}
"##,
        "3 bc def 18 13 0 world or r 0 2 114 -1 -1 11",
    );
}

#[test]
fn a_map_shows_a_value_without_a_copy() {
    prints(
        r##"
proc show(ref o: option.Owned(Str)) -> Unit { match o { none => io.print_str("-"), some(value) => io.print_str(value) } }
fn le(ref a: Str, ref b: Str) -> Bool { Str.len(a) <= Str.len(b) }
fn put(old: option.Owned(Str)) -> Str { option.free(old, Str.drop); Str.clone("value") }
proc main() -> i64 {
  let m = map.change(map.new(Str), "k", put);
  let k = Str.clone("k");
  let found = map.at(m, k);
  Str.drop(k);
  show(found);
  show(map.at(m, "z"));
  map.free(m, Str.drop);
  let i = intmap.change(intmap.new(Str), 4, put);
  show(intmap.at(i, 4));
  show(intmap.at(i, 5));
  intmap.free(i, Str.drop);
  match ordmap.insert(Str, Str, le, ordmap.new(Str, Str, le), Str.clone("k"), Str.clone("value")) {
    fresh(o) => {
      show(ordmap.at(Str, Str, le, o, "k"));
      show(ordmap.at(Str, Str, le, o, "kk"));
      ordmap.free(Str, Str, le, o, Str.drop, Str.drop);
    }
    replaced(o, key, old) => { Str.drop(key); Str.drop(old); ordmap.free(Str, Str, le, o, Str.drop, Str.drop) }
  };
  0
}
"##,
        "value - value - value -",
    );
}

/// A view that is a variable of a loop: the rest of a list, of a vector, of a text.
#[test]
fn a_loop_walks_along_a_view() {
    prints(
        r##"
proc count(ref l: List) -> i64 {
  loop (ref rest: List = l, n: i64 = 0) -> i64 {
    match rest { nil => break(n), cons(head, tail) => continue(tail, n + Str.len(head)) }
  }
}
proc nth(ref l: List, n: i64) -> ref Str {
  loop (ref rest: List = l, i: i64 = n) -> Str {
    match rest { nil => break("end"), cons(head, tail) => if i <= 0 { break(head) } else { continue(tail, i - 1) } }
  }
}
proc longest(ref v: vec.Vec(Str), ref other: Str) -> ref Str {
  for i in 0..vec.len(v) with ref best: Str = longer(other, if vec.len(v) > 0 { v[0] } else { "" }) { longer(best, v[i]) }
}
proc words(ref s: Str) -> i64 {
  loop (ref p: text.Part = text.whole(s), n: i64 = 0) -> i64 {
    if text.part_len(p) <= 0 { break(n) }
    else { continue(text.part_of(p, 1, text.part_len(p)), if text.part_byte(p, 0) == ' ' { n + 1 } else { n }) }
  }
}
proc swaps(ref p: Pair) -> Unit {
  loop (i: i64 = 0, ref q: Pair = p) -> Unit {
    if i < 3 { io.print_str(q.a); continue(i + 1, Pair.pair(q.b, q.a)) } else { break(Unit.unit) }
  }
}
fn list_free(l: List) -> Unit { match l { nil => Unit.unit, cons(head, tail) => { Str.drop(head); list_free(tail) } } }
proc main() -> i64 {
  let l = List.cons(Str.clone("abc"), List.cons(Str.clone("de"), List.nil));
  io.print_i64(count(l));
  io.print_str(nth(l, 1));
  io.print_str(nth(l, 5));
  list_free(l);
  let v = vec.push(vec.push(vec.new(Str), Str.clone("long")), Str.clone("longer"));
  let s = Str.clone("one two three");
  io.print_str(longest(v, "x"));
  io.print_str(longest(v, s));
  io.print_i64(words(s));
  vec.free_all(v, Str.drop);
  Str.drop(s);
  let p = new();
  swaps(p);
  free(p);
  let m = Str.clone("m");
  let n = loop (ref x: Str = m, i: i64 = 0, own: Str = Str.clone("mm")) -> i64 {
    if i < 3 { continue(longer(x, "const"), i + 1, Str.concat(own, x)) }
    else { let n = Str.len(own) + Str.len(x); Str.drop(own); break(n) }
  };
  Str.drop(m);
  io.print_i64(n);
  0
}
"##,
        "5 de end longer one two three 2 a b a 18",
    );
}

/// Each line is a program that would read memory that was freed, free it twice or never, or let a caller believe that
/// something else is borrowed.
#[test]
fn no_view_outlives_moves_with_or_aliases_what_it_shows() {
    let programs = [
        ("E2553", r#"fn f(ref a: Str, ref b: Str) -> ref(a) Str { b }"#),
        (
            "E2553",
            r#"fn g(ref a: Str, ref b: Str) -> ref Str { a }
fn f(ref a: Str, ref b: Str) -> ref(a) Str { g(a, b) }"#,
        ),
        ("E2553", r#"fn f(ref p: Pair, q: Pair) -> ref Str { q.a }"#),
        ("E2503", r#"fn f(ref p: Pair) -> ref Str { let q = new(); q.a }"#),
        ("E2503", r#"proc main() -> i64 { let x = loop (p: Pair = new()) -> Str { break(p.a) }; length(x) }"#),
        ("E2510", r#"proc main() -> i64 { let p = new(); let x = first(p); free(p); length(x) }"#),
        ("E2510", r#"proc main() -> i64 { let x = { let p = new(); let y = first(p); free(p); y }; length(x) }"#),
        (
            "E2510",
            r#"proc main() -> i64 { let p = new(); let q = new(); let x = if length(p.a) < 3 { p.a } else { q.a }; free(p); let n = length(x); free(q); n }"#,
        ),
        ("E2510", r#"proc main() -> i64 { let p = new(); let x = p.b; free(p); length(x) }"#),
        ("E2510", r#"fn f(ref p: Pair) -> ref Str { let q = new(); let x = q.a; free(q); x }"#),
        (
            "E2510",
            r#"proc main() -> i64 { let p = new(); let x = loop (i: i64 = 0) -> Str { if i < 3 { continue(i + 1) } else { break(p.a) } }; free(p); length(x) }"#,
        ),
        ("E2510", r#"proc main() -> i64 { let x = loop (p: Pair = new()) -> Str { let y = p.a; free(p); break(y) }; length(x) }"#),
        ("E2510", r#"proc main() -> i64 { let p = new(); let h = Holds.holds(first(p)); let y = h.x; free(p); length(y) }"#),
        (
            "E2505",
            r#"proc main() -> i64 { let p = new(); let x = first(p); let n = loop (s: Str = x) -> i64 { Str.drop(s); break(0) }; free(p); n }"#,
        ),
        // A variable of a loop is a part of the same in every round.
        (
            "E2553",
            r#"proc main() -> i64 { let p = new(); let n = loop (ref x: Str = "") -> i64 { if length(x) < 1 { continue(p.a) } else { break(0) } }; free(p); n }"#,
        ),
        (
            "E2510",
            r#"proc main() -> i64 { loop (ref x: Str = "", i: i64 = 0) -> i64 { let p = new(); let y = p.a; free(p); continue(y, i) } }"#,
        ),
        (
            "E2553",
            r#"proc f(ref a: Str, ref b: Str) -> ref(a) Str { loop (ref x: Str = a) -> Str { if length(x) < 1 { continue(b) } else { break(x) } } }"#,
        ),
        ("E2553", r#"proc f(ref a: Str, ref b: Str) -> ref(a) Str { loop (ref x: Str = b) -> Str { break(x) } }"#),
        ("E2507", r#"proc main() -> i64 { let p = new(); loop (ref x: Str = p.a, q: Pair = p) -> i64 { free(q); break(0) } }"#),
        ("E2501", r#"proc main() -> i64 { let p = new(); loop (q: Pair = p, ref x: Str = p.a) -> i64 { free(q); break(0) } }"#),
        ("E2505", r#"proc main() -> i64 { let p = new(); let n = loop (ref x: Str = p.a) -> i64 { Str.drop(x); break(0) }; free(p); n }"#),
        ("E2506", r#"proc main() -> i64 { loop (ref x: Str = Str.clone("a")) -> i64 { break(length(x)) } }"#),
        (
            "E2506",
            r#"proc main() -> i64 { loop (ref x: Str = "a") -> i64 { if length(x) < 3 { continue(Str.concat(Str.clone("a"), x)) } else { break(0) } } }"#,
        ),
        ("E2552", r#"proc f(ref a: Str) -> i64 { loop (ref l: List = List.cons(a, List.nil)) -> i64 { break(0) } }"#),
        ("E2510", r#"proc main() -> i64 { let p = new(); let x = loop (ref x: Str = p.a) -> Str { break(x) }; free(p); length(x) }"#),
        ("E2505", r#"proc main() -> i64 { let p = new(); let n = loop (ref x: Str = p.a) -> Str { break(x) }; Str.drop(n); free(p); 0 }"#),
        ("E2505", r#"proc main() -> i64 { let p = new(); let x = first(p); Str.drop(x); free(p); 0 }"#),
        ("E2505", r#"fn steal(ref p: Pair) -> Str { let x = first(p); x }"#),
        (
            "E2505",
            r#"proc main() -> i64 { let p = new(); let h = Holds.holds(first(p)); match h { holds(x) => Str.drop(x) }; free(p); 0 }"#,
        ),
        ("E2506", r#"proc main() -> i64 { let p = new(); let x = Two.two(p.a, Str.clone("q")); let n = length(x.x); free(p); n }"#),
        (
            "E2506",
            r#"proc main() -> i64 { let p = new(); let x = if length(p.a) < 3 { p.a } else { Str.clone("q") }; let n = length(x); free(p); n }"#,
        ),
        ("E2506", r#"fn f(ref p: Pair) -> ref Str { Str.clone("x") }"#),
        ("E2506", r#"proc main() -> i64 { let p = new(); let x = first(p); let q = Pair.pair(x, Str.clone("c")); free(p); 0 }"#),
        ("E2551", r#"fn f(ref p: Pair) -> ref i64 { 3 }"#),
        ("E2552", r#"proc main() -> i64 { let p = new(); let x = List.cons(p.a, List.nil); free(p); 0 }"#),
        ("E2507", r#"proc main() -> i64 { let p = new(); let y = Rest.rest(first(p), free(p)); length(y.x) }"#),
        (
            "E2507",
            r#"fn two(ref a: Str, n: Unit) -> i64 { Str.len(a) }
proc main() -> i64 { let p = new(); two(first(p), free(p)) }"#,
        ),
        (
            "E2509",
            r#"proc main() -> i64 { let p = new(); let x = first(p); let f = fn(n: i64) => { Str.drop(x); n }; let n = f(1); free(p); n }"#,
        ),
        ("E2520", r#"proc main() -> i64 { let p = new(); let x = first(p); let f = fn(n: i64) => length(x) + n; free(p); f(1) }"#),
        (
            "E2050",
            r#"proc f(ref p: Pair) -> ref Str { p.a }
proc main() -> i64 { let p = new(); spawn f(p); free(p); 0 }"#,
        ),
        (
            "E2050",
            r#"proc f(ref p: Pair) -> ref Str { p.a }
proc main() -> i64 { let p = new(); par let a = f(p), b = f(p); free(p); 0 }"#,
        ),
        ("E2050", r#"fn steal(ref p: Pair) -> Str { first(p) }"#),
        (
            "E2051",
            r#"fn app(f: (ref s: Pair) -> i64) -> i64 { 0 }
proc main() -> i64 { let g = first; 0 }"#,
        ),
    ];
    for (code, src) in programs {
        let main = if src.contains("proc main()") { "" } else { "\nproc main() -> i64 { 0 }" };
        let d = check_files(&[&format!("{DECLS}{src}{main}")]).err().unwrap_or_else(|| panic!("accepted: {src}"));
        assert_eq!(d.iter().map(|d| d.code).collect::<Vec<_>>(), [code], "{src}\n{d:#?}");
    }
}

/// `fn`s of a group give parts of what they borrow, from the one to the other.
#[test]
fn a_group_gives_views() {
    prints(
        r##"
rec {
  fn odds(ref l: List, ref last: Str, n: i64) -> ref Str decreases n {
    if n <= 0 { last } else { match l { nil => last, cons(head, tail) => evens(tail, head, n - 1) } }
  }
  fn evens(ref l: List, ref last: Str, n: i64) -> ref Str decreases n {
    if n <= 0 { last } else { match l { nil => last, cons(head, tail) => odds(tail, last, n - 1) } }
  }
}
fn gone(l: List) -> Unit { match l { nil => Unit.unit, cons(head, tail) => { Str.drop(head); gone(tail) } } }
proc main() -> i64 {
  let l = List.cons(Str.clone("a"), List.cons(Str.clone("b"), List.cons(Str.clone("c"), List.cons(Str.clone("d"), List.nil))));
  io.print_str(odds(l, "none", 9));
  io.print_str(odds(l, "none", 2));
  io.print_str(evens(l, "none", 1));
  gone(l);
  0
}
"##,
        "c a none",
    );
}
