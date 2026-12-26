//! `std/vec.vow`, places and field access (docs/LIBRARY.md and LANGUAGE.md 6.4 and 7.3), run on all
//! three targets with leak checks.

mod common;

use common::*;

const VEC: &str = "std/vec.vow";

fn run(src: &str) -> (String, i64) {
    run_all_files(&[VEC, src])
}

/// Procs that free vectors, and one that prints numbers.
const TOOLS: &str = r#"
proc free_strs(v: vec.Vec(Str)) -> Unit {
  loop (v: vec.Vec(Str) = v) -> Unit {
    if 0 < vec.len(Str, v) with h {
      match vec.pop(Str, v, h) { taken(rest, s) => { Str.drop(s); continue(rest) } }
    } else {
      ghost let nn = vec.len_nonneg(Str, v);
      break(vec.free(Str, v, auto))
    }
  }
}
proc show(ref v: vec.Vec(i64)) -> Unit {
  let n = vec.len(i64, v);
  loop (i: i64 = 0, ghost lo: Eq(Bool, 0 <= i, true) = auto) -> Unit {
    if i < n with h { io.print_i64(vec.at(i64, v, i, lo, h)); continue(i + 1, auto) } else { break(Unit.unit) }
  }
}
"#;

fn with_tools(src: &str) -> String {
    format!("{TOOLS}{src}")
}

#[test]
fn numbers() {
    let src = with_tools(
        r#"
proc main() -> i64 {
  let v = vec.new(i64);
  io.print_i64(vec.len(i64, v));
  let v = loop (i: i64 = 0, v: vec.Vec(i64) = v) -> vec.Vec(i64) {
    if i < 1000 { continue(i + 1, vec.push(i64, v, i * i)) } else { break(v) }
  };
  let n = vec.len(i64, v);
  io.print_i64(n);
  let sum = loop (i: i64 = 0, s: i64 = 0, ghost lo: Eq(Bool, 0 <= i, true) = auto) -> i64 {
    if i < n with h { continue(i + 1, s + vec.at(i64, v, i, lo, h), auto) } else { break(s) }
  };
  io.print_i64(sum);
  let v = loop (v: vec.Vec(i64) = v) -> vec.Vec(i64) {
    if 3 < vec.len(i64, v) with h {
      match vec.pop(i64, v, auto) { taken(rest, x) => continue(rest) }
    } else { break(v) }
  };
  let v = if 2 < vec.len(i64, v) with h {
    let v2 = vec.set(i64, v, 1, 7, auto, auto);
    ghost let same = vec.len_put(i64, v, 1, 7, auto, auto);
    v2
  } else { v };
  show(v);
  if 2 < vec.len(i64, v) with h {
    match vec.swap(i64, v, 2, 70, auto, h) {
      taken(v, old) => {
        io.print_i64(old);
        if 2 < vec.len(i64, v) with h {
          let v = vec.exchange(i64, v, 0, 2, auto, auto, auto, h);
          show(v);
          if 2 < vec.len(i64, v) with h {
            let v = vec.exchange(i64, v, 1, 1, auto, auto, auto, auto);
            show(v);
            vec.drop(i64, v)
          } else { vec.drop(i64, v) }
        } else { vec.drop(i64, v) }
      }
    }
  } else { vec.drop(i64, v) };
  0
}
"#,
    );
    let out = "0\n1000\n332833500\n0\n7\n4\n4\n70\n7\n0\n70\n7\n0\n";
    assert_eq!(run(&src), (out.into(), 0));
}

#[test]
fn elements_of_every_shape() {
    // Several words, one word, no word at all, and more than are copied one by one.
    let src = r#"
type Color { red, green, rgb(r: i64, g: i64, b: i64) }
type Wide { wide(a: i64, b: Color, c: Color, d: Bool, e: i64) }
fn weight(c: Color) -> i64 { match c { red => 1, green => 2, rgb(r, g, b) => r + g + b } }
fn total(w: Wide) -> i64 { ((w.a + weight(w.b)) + (weight(w.c) + w.e)) + (if w.d { 1000 } else { 0 }) }

proc round(ghost T: Own, a: T, b: T, c: T) -> vec.Vec(T) {
  let v = vec.push(T, vec.push(T, vec.push(T, vec.new(T), a), b), c);
  if 2 < vec.len(T, v) with h {
    let v = vec.exchange(T, v, 0, 2, auto, auto, auto, h);
    if 0 < vec.len(T, v) with h {
      match vec.pop(T, v, h) {
        taken(v, x) => {
          if 0 < vec.len(T, v) with h {
            match vec.swap(T, v, 0, x, auto, h) { taken(v, y) => vec.push(T, v, y) }
          } else { vec.push(T, v, x) }
        }
      }
    } else { v }
  } else { v }
}

// a b c -> c b a -> c b | a -> a b | c -> a b c
proc main() -> i64 {
  let v = round(Color, Color.red, Color.green, Color.rgb(1, 20, 300));
  if 2 < vec.len(Color, v) with h {
    io.print_i64(weight(vec.at(Color, v, 0, auto, auto)));
    io.print_i64(weight(vec.at(Color, v, 1, auto, auto)));
    let c = vec.at(Color, v, 2, auto, h);
    io.print_i64(weight(c) + weight(c))
  } else { Unit.unit };
  vec.drop(Color, v);

  let w = Wide.wide(1, Color.rgb(1, 1, 1), Color.green, true, 5);
  let v = round(Wide, w, Wide.wide(2, Color.red, Color.red, false, 6), Wide.wide(3, Color.red, Color.red, false, 7));
  if 2 < vec.len(Wide, v) with h {
    io.print_i64(total(vec.at(Wide, v, 0, auto, auto)));
    io.print_i64(total(vec.at(Wide, v, 1, auto, auto)));
    io.print_i64(vec.at(Wide, v, 2, auto, h).e);
    io.print_i64(weight(vec.at(Wide, v, 0, auto, auto).b))
  } else { Unit.unit };
  vec.drop(Wide, v);

  let v = round(Bool, true, false, false);
  if 0 < vec.len(Bool, v) with h {
    if vec.at(Bool, v, 0, auto, h) { io.print_i64(77) } else { io.print_i64(78) }
  } else { Unit.unit };
  vec.drop(Bool, v);

  let v = round(Unit, Unit.unit, Unit.unit, Unit.unit);
  let n = vec.len(Unit, v);
  if 0 < n with h {
    match vec.at(Unit, v, 0, auto, h) { unit => io.print_i64(n) }
  } else { Unit.unit };
  vec.drop(Unit, v);

  let v = round(Eq(i64, 1, 1), refl(i64, 1), refl(i64, 1), refl(i64, 1));
  io.print_i64(vec.len(Eq(i64, 1, 1), v));
  vec.drop(Eq(i64, 1, 1), v);
  0
}
"#;
    assert_eq!(run(src), ("1\n2\n642\n1011\n10\n7\n3\n77\n3\n3\n".into(), 0));
}

#[test]
fn vectors_of_vectors_of_strings() {
    let src = with_tools(
        r#"
proc free_all(v: vec.Vec(vec.Vec(Str))) -> Unit {
  loop (v: vec.Vec(vec.Vec(Str)) = v) -> Unit {
    if 0 < vec.len(vec.Vec(Str), v) with h {
      match vec.pop(vec.Vec(Str), v, h) { taken(rest, s) => { free_strs(s); continue(rest) } }
    } else {
      ghost let nn = vec.len_nonneg(vec.Vec(Str), v);
      break(vec.free(vec.Vec(Str), v, auto))
    }
  }
}
// Line `i` has `i` words.
proc triangle(n: i64) -> vec.Vec(vec.Vec(Str)) {
  loop (i: i64 = 0, all: vec.Vec(vec.Vec(Str)) = vec.new(vec.Vec(Str))) -> vec.Vec(vec.Vec(Str)) {
    if i < n {
      let line = loop (j: i64 = 0, l: vec.Vec(Str) = vec.with_capacity(Str, i)) -> vec.Vec(Str) {
        if j < i { continue(j + 1, vec.push(Str, l, "ab")) } else { break(l) }
      };
      continue(i + 1, vec.push(vec.Vec(Str), all, line))
    } else { break(all) }
  }
}
fn first_len(ref v: vec.Vec(Str)) -> i64 {
  if 0 < vec.len(Str, v) with h { Str.len(vec.at(Str, v, 0, auto, h)) } else { 0 }
}
proc count(ref all: vec.Vec(vec.Vec(Str))) -> i64 {
  let n = vec.len(vec.Vec(Str), all);
  loop (i: i64 = 0, sum: i64 = 0, ghost lo: Eq(Bool, 0 <= i, true) = auto) -> i64 {
    if i < n with h {
      let m = vec.len(Str, vec.at(vec.Vec(Str), all, i, lo, h));
      let more = loop (j: i64 = 0, s: i64 = first_len(vec.at(vec.Vec(Str), all, i, lo, h)), ghost jl: Eq(Bool, 0 <= j, true) = auto) -> i64 {
        if j < m with k {
          // A chain of places: the length of word `j` of line `i`.
          continue(j + 1, s + Str.len(vec.at(Str, vec.at(vec.Vec(Str), all, i, lo, h), j, jl, k)), auto)
        } else { break(s) }
      };
      continue(i + 1, sum + more, auto)
    } else { break(sum) }
  }
}
proc main() -> i64 {
  let t = triangle(20);
  io.print_i64(count(t));
  let t = if 5 < vec.len(vec.Vec(Str), t) with h {
    vec.exchange(vec.Vec(Str), t, 0, 5, auto, auto, auto, h)
  } else { t };
  io.print_i64(count(t));
  match (vec.Taken.taken(vec.Vec(Str), t, vec.new(Str))) {
    taken(t, extra) => { free_strs(extra); free_all(t) }
  };
  0
}
"#,
    );
    // 190 words of two bytes, and 2 more for each of the 19 lines with a first word.
    assert_eq!(run(&src), ("418\n418\n".into(), 0));
}

const TREE: &str = r#"
type Tree : Own { node(value: i64, kids: vec.Vec(Tree)) }

proc free(t: Tree) -> i64 {
  match t {
    node(value, kids) => loop (kids: vec.Vec(Tree) = kids, n: i64 = 1) -> i64 {
      if 0 < vec.len(Tree, kids) with h {
        match vec.pop(Tree, kids, h) {
          taken(rest, t) => { let m = free(t); continue(rest, n + m) }
        }
      } else {
        ghost let nn = vec.len_nonneg(Tree, kids);
        vec.free(Tree, kids, auto);
        break(n)
      }
    }
  }
}

proc sum(ref t: Tree) -> i64 {
  let n = vec.len(Tree, t.kids);
  loop (i: i64 = 0, s: i64 = t.value, ghost lo: Eq(Bool, 0 <= i, true) = auto) -> i64 {
    if i < n with h {
      let part = sum(vec.at(Tree, t.kids, i, lo, h));
      continue(i + 1, s + part, auto)
    } else { break(s) }
  }
}

proc grow(depth: i64, value: i64) -> Tree {
  loop (i: i64 = 0, kids: vec.Vec(Tree) = vec.new(Tree)) -> Tree {
    if i < depth { let k = grow(depth - 1, value + i); continue(i + 1, vec.push(Tree, kids, k)) }
    else { break(Tree.node(value, kids)) }
  }
}
"#;

#[test]
fn trees() {
    let src = format!(
        r#"{TREE}
proc main() -> i64 {{
  let t = grow(5, 1);
  io.print_i64(sum(t));
  io.print_i64(t.value);
  // Into the tree by a chain of places.
  if 4 < vec.len(Tree, t.kids) with h {{
    if 0 < vec.len(Tree, vec.at(Tree, t.kids, 4, auto, h).kids) with k {{
      io.print_i64(vec.at(Tree, vec.at(Tree, t.kids, 4, auto, h).kids, 0, auto, k).value);
      match vec.at(Tree, vec.at(Tree, t.kids, 4, auto, h).kids, 0, auto, k) {{
        node(value, kids) => {{ io.print_i64(vec.len(Tree, kids)); io.print_i64(value) }}
      }}
    }} else {{ Unit.unit }}
  }} else {{ Unit.unit }};
  io.print_i64(free(t));
  0
}}
"#
    );
    // 1 + 5 + 20 + 60 + 120 + 120 = 326 nodes.
    assert_eq!(run(&src), ("1876\n1\n5\n3\n5\n326\n".into(), 0));
}

#[test]
fn records_by_field_name() {
    let src = r#"
type Point { point(x: i64, y: i64) }
type Rect { rect(lo: Point, hi: Point, ghost ok: Eq(Bool, lo.x <= hi.x, true)) }
type Shape : Own { shape(name: Str, at: Rect, note: Str) }
type Holder : Own { holder(s: Shape, n: i64) }

fn width(r: Rect) -> i64 { r.hi.x - r.lo.x }
fn swap_xy(p: Point) -> Point { Point.point(p.y, p.x) }
proc name_twice(ref a: Str, ref b: Str) -> Unit { io.print_str(a); io.print_str(b) }
proc describe(ref h: Holder) -> i64 {
  name_twice(h.s.name, h.s.note);
  (width(h.s.at) * 100) + h.n
}
proc main() -> i64 {
  let r = Rect.rect(Point.point(3, 4), Point.point(10, 20), auto);
  let h = Holder.holder(Shape.shape("box\n", r, "a note\n"), 42);
  io.print_i64(describe(h));
  io.print_i64(h.s.at.hi.y);
  let p = h.s.at.hi;
  // The holder is taken apart; `p` is a copy.
  match h { holder(s, n) => match s { shape(name, at, note) => { Str.drop(note); io.print_str(name); Str.drop(name) } } };
  io.print_i64(swap_xy(p).x);
  0
}
"#;
    assert_eq!(run_all(src), ("box\na note\n742\n20\nbox\n20\n".into(), 0));
}

#[test]
fn arguments_are_evaluated_from_left_to_right() {
    let src = with_tools(
        r#"
proc say(n: i64) -> i64 { io.print_i64(n); n }
proc join(ref a: Str, n: i64, ref b: Str) -> Unit { io.print_str(a); io.print_i64(n); io.print_str(b) }
proc two(n: i64, ref v: vec.Vec(Str), ghost h: Eq(Bool, 1 < vec.len(Str, v), true)) -> Unit {
  join(vec.at(Str, v, 1, auto, h), say(n) + 1, vec.at(Str, v, 0, auto, auto));
  // The same element twice, and the whole beside its part.
  join(vec.at(Str, v, 1, auto, h), 5, vec.at(Str, v, 1, auto, h))
}
proc main() -> i64 {
  let v = vec.push(Str, vec.push(Str, vec.new(Str), "zero\n"), "one\n");
  if 1 < vec.len(Str, v) with h { two(8, v, h) } else { Unit.unit };
  free_strs(v);
  0
}
"#,
    );
    assert_eq!(run(&src), ("8\none\n9\nzero\none\n5\none\n".into(), 0));
}

#[test]
fn capacities() {
    let cap = |n: &str| {
        format!(
            "proc main() -> i64 {{ let v = vec.push(i64, vec.with_capacity(i64, {n}), 6); let n = vec.len(i64, v); vec.drop(i64, v); n }}"
        )
    };
    for n in ["0", "1", "100", "0 - 5", "0 - 9223372036854775807"] {
        assert_eq!(run(&cap(n)).1, 1, "{n}");
    }
    // `(cap * 8) + 16` is a small number for some of these.
    for n in ["9223372036854775807", "2305843009213693951", "2305843009213693952", "1152921504606846976", "4611686018427387904"] {
        let env = check_files(&[VEC, &cap(n)]).unwrap_or_else(|d| panic!("{d:#?}"));
        let p = vow_lower::lower(&env).unwrap();
        assert_eq!(interp_counted(&p).0.exit, vow_backend::Exit::Abort(134), "{n}");
        assert_eq!(wasm_session(&p, &[("main", vec![])]).exits, [vow_backend::Exit::Abort(134)], "{n}");
        let p = vow_lower::lower_for(&env, host()).unwrap();
        assert_eq!(native(&p).exit, vow_backend::Exit::Return(134), "{n}");
    }
}

#[test]
fn a_program_may_declare_the_names_itself() {
    // Without the import, `vec.Vec` and `vec.at` are names like any other: no builtin
    // code, and no place.
    let src = r#"
type vec.Vec(T: Type) { one(x: T) }
fn vec.at(ghost T: Type, v: vec.Vec(T), i: i64) -> T { match v { one(x) => x } }
fn vec.len(ghost T: Type, v: vec.Vec(T)) -> i64 { 1 }
proc main() -> i64 { let v = vec.Vec.one(i64, 5); io.print_i64(vec.at(i64, v, 9)); vec.len(i64, v) - 1 }
"#;
    assert_eq!(run_all(src), ("5\n".into(), 0));
}

/// The first `n` elements, a function that the proofs use, are also what a program gets.
#[test]
fn a_prefix_has_the_first_elements() {
    let src = r#"
proc show(v: vec.Vec(i64), n: i64, ghost lo: Eq(Bool, 0 <= n, true)) -> vec.Vec(i64) {
  if n <= vec.len(i64, v) with h {
    let p = vec.prefix(i64, v, n, lo, h);
    io.print_i64(vec.len(i64, p));
    let sum = loop (i: i64 = 0, s: i64 = 0, ghost lo: Eq(Bool, 0 <= i, true) = auto) -> i64 {
      if i < vec.len(i64, p) with h { continue(i + 1, s * 10 + vec.at(i64, p, i, lo, h), auto) } else { break(s) }
    };
    io.print_i64(sum);
    vec.drop(i64, p); v
  } else { v }
}
proc main() -> i64 {
  let v = vec.push(i64, vec.push(i64, vec.push(i64, vec.new(i64), 7), 8), 9);
  let v = show(v, 0, auto);
  let v = show(v, 2, auto);
  let v = show(v, 3, auto);
  vec.drop(i64, v); 0
}
"#;
    assert_eq!(run(src), ("0\n0\n2\n78\n3\n789\n".into(), 0));
}

/// Random operations on a vector of strings and one of numbers, compared with Rust.
#[test]
fn random_operations_agree_with_a_model() {
    let src = with_tools(
        r#"
proc step(v: vec.Vec(Str), op: i64, i: i64, ghost lo: Eq(Bool, 0 <= i, true)) -> vec.Vec(Str) {
  let n = vec.len(Str, v);
  if op == 0 { vec.push(Str, v, std.push_i64("", i)) } else {
    if i < n with h {
      if op == 1 {
        match vec.swap(Str, v, i, std.push_i64("", i * 10), lo, h) { taken(v, s) => { io.print_str(s); io.print_i64(0); Str.drop(s); v } }
      } else { if op == 2 {
        vec.exchange(Str, v, i, 0, lo, h, auto, auto)
      } else { if op == 3 {
        match vec.pop(Str, v, auto) { taken(v, s) => { io.print_str(s); io.print_i64(1); Str.drop(s); v } }
      } else {
        io.print_str(vec.at(Str, v, i, lo, h)); io.print_i64(2); v
      } } }
    } else { vec.push(Str, v, std.push_i64("", i)) }
  }
}
proc main() -> i64 {
  let v = loop (k: i64 = 0, x: i64 = 12345, v: vec.Vec(Str) = vec.new(Str)) -> vec.Vec(Str) {
    if k < 2000 {
      let x = i64.rem((x * 1103515245) + 12345, 2147483648, refl(Bool, false));
      let a = i64.shr_u(x, 8);
      let op = if a < 0 { 0 } else { i64.rem(a, 5, auto) };
      let i = i64.rem(i64.shr_u(a, 4), 64, auto);
      if 0 <= i with lo { let v = step(v, op, i, lo); continue(k + 1, x, v) } else { continue(k + 1, x, v) }
    } else { break(v) }
  };
  io.print_i64(vec.len(Str, v));
  free_strs(v);
  0
}
"#,
    );
    let mut model: Vec<String> = Vec::new();
    let mut out = String::new();
    let mut x: i64 = 12345;
    for _ in 0..2000 {
        x = (x * 1103515245 + 12345) % 2147483648;
        let a = x >> 8;
        let (op, i) = (a % 5, ((a >> 4) % 64) as usize);
        if op == 0 || i >= model.len() {
            model.push(i.to_string());
        } else if op == 1 {
            out += &format!("{}0\n", std::mem::replace(&mut model[i], (i * 10).to_string()));
        } else if op == 2 {
            model.swap(i, 0);
        } else if op == 3 {
            out += &format!("{}1\n", model.pop().unwrap());
        } else {
            out += &format!("{}2\n", model[i]);
        }
    }
    out += &format!("{}\n", model.len());
    assert_eq!(run(&src), (out, 0));
}

/// Vectors and strings that grow far beyond the small blocks, one after the other and in
/// turns: alone at the end of the heap, where they can grow in place, with others behind
/// them, and in branches that share the heap with other threads.
#[test]
fn what_grows_keeps_its_contents() {
    let src = with_tools(
        r#"
proc fill(n: i64, seed: i64) -> i64 {
  loop (i: i64 = 0, a: vec.Vec(i64) = vec.new(i64), b: vec.Vec(i64) = vec.new(i64), s: Str = "") -> i64 {
    if i < n {
      continue(i + 1, vec.push(i64, a, seed + i), if i < i64.shr_u(n, 1) { b } else { vec.push(i64, b, seed - i) }, Str.push(s, i64.and(i, 255)))
    } else {
      let wrong = loop (i: i64 = 0, wrong: i64 = 0) -> i64 {
        if 0 <= i && i < vec.len(i64, a) with h {
          let first = if vec.at(i64, a, i, auto, auto) == seed + i { 0 } else { 1 };
          let third = if i < Str.len(s) with k { if Str.byte(s, i, auto, k) == i64.and(i, 255) { 0 } else { 1 } } else { 1 };
          continue(i + 1, wrong + first + third)
        } else { break(wrong) }
      };
      let wrong = loop (i: i64 = 0, wrong: i64 = wrong) -> i64 {
        if 0 <= i && i < vec.len(i64, b) with h {
          continue(i + 1, if vec.at(i64, b, i, auto, auto) == seed - i - i64.shr_u(n, 1) { wrong } else { wrong + 1 })
        } else { break(wrong) }
      };
      let r = wrong * 1000000 + vec.len(i64, a) + vec.len(i64, b) + Str.len(s);
      vec.drop(i64, a); vec.drop(i64, b); Str.drop(s);
      break(r)
    }
  }
}
"#,
    );
    let alone = "proc main() -> i64 { io.print_i64(fill(5000, 7)); io.print_i64(fill(300, 1)); io.print_i64(fill(20000, 3)); 0 }";
    assert_eq!(run(&format!("{src}{alone}")), ("12500\n750\n50000\n".to_string(), 0));
    let threads = r#"
proc main() -> i64 {
  par let a = fill(5000, 7), b = fill(300, 1), c = fill(20000, 3);
  io.print_i64(a); io.print_i64(b); io.print_i64(c);
  0
}
"#;
    assert_eq!(run(&format!("{src}{threads}")), ("12500\n750\n50000\n".to_string(), 0));
}
