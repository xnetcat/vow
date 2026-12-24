//! `std/simd.vow` and `std/simd32.vow` in Vow programs: vectors in every kind of place on the interpreter, as
//! WebAssembly and as an executable; what the checker rejects; and what the lanes of comparisons and masks are.
//! (Every operation on every target, with random values: `crates/backend/tests/simd.rs`.)

mod common;
use common::*;

const FILES: [&str; 4] = ["std/option.vow", "std/vec.vow", "std/simd.vow", "std/simd32.vow"];

fn with(src: &str) -> Vec<&str> {
    FILES.iter().copied().chain([src]).collect()
}

/// Fields, constructors, lists on the heap, more arguments than registers, arrays, vectors of the library that
/// move their elements, options and closures.
const PLACES: &str = r#"
// Every byte of a vector, as a number that depends on where it stands.
fn sum16(v: simd.u8x16, k: i64, s: i64, ghost lo: Eq(Bool, 0 <= k, true)) -> i64 decreases 16 - k {
  if k < 16 { sum16(v, k + 1, s * 31 + simd.u8x16.lane(v, k)) } else { s }
}
fn sum32(v: simd32.u8x32) -> i64 { sum16(simd32.u8x32.lo(v), 0, 1) + 7 * sum16(simd32.u8x32.hi(v), 0, 2) }
fn count_up(v: simd.u8x16, k: i64, x: i64, ghost lo: Eq(Bool, 0 <= k, true)) -> simd.u8x16 decreases 16 - k {
  if k < 16 { count_up(simd.u8x16.with_lane(v, k, x + k), k + 1, x) } else { v }
}
fn made(x: i64) -> simd.u8x16 { count_up(simd.u8x16.splat(0), 0, x) }
fn made32(x: i64) -> simd32.u8x32 { simd32.u8x32.join(made(x), made(x + 100)) }

// Fields between others of different sizes, and constructors with different fields.
type Mixed { a(i: Bool, v: simd.u8x16, k: i64, w: simd32.u8x32, z: Bool), b(w: simd32.u8x32), c }
fn sum_mixed(m: Mixed) -> i64 {
  match m { a(i, v, k, w, z) => (if i { 1 } else { 0 }) + 2 * k + sum16(v, 0, 0) + sum32(w) + (if z { 5 } else { 0 }), b(w) => sum32(w), c => 3 }
}

// A list on the heap.
type List : Own { nil, cons(v: simd.u8x16, k: i64, w: simd32.u8x32, rest: List) }
fn list(n: i64) -> List decreases n { if 0 < n { List.cons(made(n), n, made32(n), list(n - 1)) } else { List.nil } }
fn sum_list(ref l: List) -> i64 { match l { nil => 0, cons(v, k, w, rest) => sum16(v, 0, k) + sum32(w) + sum_list(rest) } }
fn free_list(l: List) -> Unit { match l { nil => Unit.unit, cons(_, _, _, rest) => free_list(rest) } }

// More arguments than there are registers, of all kinds, and a result with two vectors.
type Two { two(v: simd32.u8x32, k: i64, w: simd.f64x2) }
proc mixed_up(
  a: simd.u8x16, b: i64, c: simd32.u8x32, d: f64, e: simd.f64x2, f: simd32.f64x4, g: simd.u8x16, h: simd.u8x16, i: simd32.u8x32,
  j: i64, k: simd.u8x16, l: simd.u8x16, m: f64, n: simd32.u8x32, o: simd.u8x16
) -> Two {
  let x = simd32.u8x32.xor(simd32.u8x32.add(c, i), simd32.u8x32.sub(n, simd32.u8x32.join(a, g)));
  let y = simd.u8x16.xor(simd.u8x16.max(h, k), simd.u8x16.min(l, o));
  let z = simd.f64x2.add(simd.f64x2.mul(e, simd32.f64x4.lo(f)), simd.f64x2.splat(f64.add(d, m)));
  Two.two(simd32.u8x32.xor(x, simd32.u8x32.join(y, y)), b + j, z)
}

proc print(s: i64) -> Unit { io.print_i64(s) }

proc main() -> i64 {
  print(sum16(made(3), 0, 0)); print(sum32(made32(250)));
  print(sum_mixed(Mixed.a(true, made(1), 9, made32(2), false)) + sum_mixed(Mixed.b(made32(4))) + sum_mixed(Mixed.c));
  let l = list(20);
  print(sum_list(l));
  free_list(l);
  let two(v, k, w) = mixed_up(
    made(1), 10, made32(2), 0.5, simd.f64x2.splat(1.25), simd32.f64x4.splat(3.0), made(3), made(4), made32(5), 20, made(6), made(7), 0.25,
    made32(8), made(9));
  print(sum32(v) + k + f64.to_i64(f64.mul(simd.f64x2.lane(w, 1), 100.0)));
  // In arrays and vectors of the library, which move their elements when they grow.
  let a = Array.new(simd32.u8x32, 5, made32(1));
  let a = Array.set(simd32.u8x32, 5, a, 3, made32(77));
  print(sum32(Array.get(simd32.u8x32, 5, a, 3)) + sum32(Array.get(simd32.u8x32, 5, a, 4)));
  Array.drop(simd32.u8x32, 5, a);
  let v = loop (i: i64 = 0, v: vec.Vec(Mixed) = vec.new(Mixed)) -> vec.Vec(Mixed) {
    if i < 50 { continue(i + 1, vec.push(Mixed, v, if i64.and(i, 1) == 0 { Mixed.a(false, made(i), i, made32(i + 1), true) } else { Mixed.b(made32(i)) })) } else { break(v) }
  };
  let s = loop (i: i64 = 0, s: i64 = 0) -> i64 {
    if 0 <= i && i < vec.len(Mixed, v) { continue(i + 1, s * 3 + sum_mixed(vec.at(Mixed, v, i))) } else { break(s) }
  };
  print(s);
  vec.drop(Mixed, v);
  // In an option, and in a closure that is called later.
  let o = if s == 0 { option.Option.none(simd.u8x16) } else { option.Option.some(simd.u8x16, made(12)) };
  let k = match o { some(x) => sum16(x, 0, 0), none => 0 };
  print(k);
  let key = made(200);
  let key32 = made32(33);
  let f = fn(x: simd.u8x16, y: i64) => simd32.u8x32.xor(simd32.u8x32.join(x, key), simd32.u8x32.add(key32, simd32.u8x32.splat(y)));
  print(sum32(f(made(1), 5)) - sum32(f(made(2), 6)));
  0
}
"#;

#[test]
fn vectors_in_every_kind_of_place() {
    let (out, code) = run_all_files(&with(PLACES));
    let lines: Vec<&str> = out.lines().collect();
    assert_eq!(code, 0);
    // Computed by the model below for the first two, and the same on every target for all.
    let sum = |v: &[i64], s: i64| v.iter().fold(s, |s: i64, x| s.wrapping_mul(31).wrapping_add(*x));
    let made = |x: i64| (0..16).map(|k| (x + k) & 255).collect::<Vec<i64>>();
    let sum32 = |x: i64| sum(&made(x), 1).wrapping_add(sum(&made(x + 100), 2).wrapping_mul(7));
    assert_eq!(lines[0], sum(&made(3), 0).to_string());
    assert_eq!(lines[1], sum32(250).to_string());
    let list = (1..=20).fold(0i64, |s, n| s.wrapping_add(sum(&made(n), n)).wrapping_add(sum32(n)));
    assert_eq!(lines[3], list.to_string());
    assert_eq!(lines[5], sum32(77).wrapping_add(sum32(1)).to_string());
    assert_eq!(lines[7], sum(&made(12), 0).to_string());
    assert_eq!(lines.len(), 9);
}

/// Bit `k` belongs to lane `k`, the bytes of a number stand with the lowest one first, a NaN is neither equal nor
/// less, and an index above 15 gives 0.
#[test]
fn the_order_of_lanes_and_what_a_nan_is() {
    let src = r#"
proc main() -> i64 {
  let v = simd.u8x16.with_lane(simd.u8x16.with_lane(simd.u8x16.splat(127), 0, 128), 13, 255);
  io.print_i64(simd.u8x16.bits(v));
  let w = simd32.u8x32.join(v, simd.u8x16.with_lane(simd.u8x16.splat(0), 15, 200));
  io.print_i64(simd32.u8x32.bits(w));
  let x = simd.i64x2.make(1, -2);
  io.print_i64(simd.i64x2.bits(x));
  let b = simd.i64x2.bytes(simd.i64x2.make(258, 3));
  io.print_i64(simd.u8x16.lane(b, 0) * 100 + simd.u8x16.lane(b, 1) * 10 + simd.u8x16.lane(b, 8));
  io.print_i64(simd.i16x8.lane(simd.i16x8.of_bytes(simd.u8x16.with_lane(simd.u8x16.splat(0), 3, 255)), 1));
  let nan = f64.div(0.0, 0.0);
  let n = simd.f64x2.with_lane(simd.f64x2.splat(nan), 1, 2.0);
  io.print_i64(simd.i64x2.bits(simd.f64x2.eq(n, n)));
  io.print_i64(simd.i64x2.bits(simd.f64x2.lt(n, simd.f64x2.splat(3.0))));
  io.print_i64(simd.i64x2.bits(simd.f64x2.le(simd.f64x2.splat(nan), n)));
  io.print_i64(simd.i64x2.bits(simd.i64x2.not(simd.f64x2.le(n, n))));
  let m = simd32.f32x8.eq(simd32.f32x8.with_lane(simd32.f32x8.splat(1.0), 5, nan), simd32.f32x8.splat(1.0));
  io.print_i64(simd32.i32x8.bits(m));
  let at = simd.u8x16.with_lane(simd.u8x16.with_lane(simd.u8x16.splat(16), 2, 13), 4, 255);
  let t = simd.u8x16.shuffle(v, at);
  io.print_i64(simd.u8x16.lane(t, 2) * 1000 + simd.u8x16.lane(t, 0) + simd.u8x16.lane(t, 4) + simd.u8x16.lane(t, 15));
  0
}
"#;
    let (out, code) = run_all_files(&with(src));
    let bits = 1 | 1 << 13;
    let want = [bits, bits | 1 << 31, 2, 213, -256, 2, 2, 0, 1, 255 - 32, 255_000];
    assert_eq!((out, code), (want.map(|x: i64| x.to_string() + "\n").concat(), 0));
}

/// Loads and stores at every place of arrays of every kind, up to the last one that fits: what is around it stays.
#[test]
fn the_first_and_the_last_place_of_an_array() {
    let src = r#"
fn sum_bytes(n: i64, ref a: Bytes(n), i: i64, s: i64, ghost lo: Eq(Bool, 0 <= i, true)) -> i64 decreases n - i {
  if i < n { sum_bytes(n, a, i + 1, s * 3 + Bytes.get(n, a, i)) } else { s }
}
fn sum_ints(n: i64, ref a: Array(i64, n), i: i64, s: i64, ghost lo: Eq(Bool, 0 <= i, true)) -> i64 decreases n - i {
  if i < n { sum_ints(n, a, i + 1, s * 3 + Array.get(i64, n, a, i)) } else { s }
}
// Doubles the bytes from `i` on, 32 at a time, then 16.
fn twice(n: i64, a: Bytes(n), i: i64, ghost lo: Eq(Bool, 0 <= i, true)) -> Bytes(n) decreases n - i {
  if i <= n - 32 {
    let v = simd32.u8x32.load(n, a, i);
    twice(n, simd32.u8x32.store(n, a, i, simd32.u8x32.add(v, v)), i + 32)
  } else if i <= n - 16 {
    let v = simd.u8x16.load(n, a, i);
    twice(n, simd.u8x16.store(n, a, i, simd.u8x16.add(v, v)), i + 16)
  } else { a }
}
fn add_one(n: i64, a: Array(i64, n), i: i64, ghost lo: Eq(Bool, 0 <= i, true)) -> Array(i64, n) decreases n - i {
  if i <= n - 4 {
    let v = simd32.i64x4.add(simd32.i64x4.load(n, a, i), simd32.i64x4.splat(1));
    add_one(n, simd32.i64x4.store(n, a, i, v), i + 4)
  } else if i <= n - 2 {
    let v = simd.i64x2.add(simd.i64x2.load(n, a, i), simd.i64x2.splat(1));
    add_one(n, simd.i64x2.store(n, a, i, v), i + 2)
  } else { a }
}
proc main() -> i64 {
  loop (n: i64 = 0) -> Unit {
    if n <= 100 {
      if 0 <= n {
        let a = twice(n, Bytes.new(n, 5), 0);
        io.print_i64(sum_bytes(n, a, 0, 0));
        Bytes.drop(n, a);
        let b = add_one(n, Array.new(i64, n, 7), 0);
        io.print_i64(sum_ints(n, b, 0, 0));
        Array.drop(i64, n, b)
      } else { Unit.unit };
      continue(n + 1)
    } else { break(Unit.unit) }
  };
  0
}
"#;
    let (out, _) = run_all_files(&with(src));
    let sum = |n: i64, whole: i64, a: i64, b: i64| {
        (0..n).fold(0i64, |s, i| s.wrapping_mul(3).wrapping_add(if i < n / whole * whole { a } else { b }))
    };
    let want: Vec<String> = (0..=100).flat_map(|n| [sum(n, 16, 10, 5), sum(n, 2, 8, 7)]).map(|x| x.to_string()).collect();
    assert_eq!(out.lines().collect::<Vec<_>>(), want);
}

/// Vectors go to another thread in a message and in what a `par let` uses.
#[test]
fn vectors_in_threads() {
    let src = r#"
fn low(v: simd32.i64x4) -> i64 { simd32.i64x4.lane(v, 0) + 10 * simd32.i64x4.lane(v, 3) }
proc work(v: simd32.i64x4, n: i64) -> simd32.i64x4 {
  loop (i: i64 = 0, v: simd32.i64x4 = v) -> simd32.i64x4 {
    if i < n { continue(i + 1, simd32.i64x4.add(v, simd32.i64x4.splat(i))) } else { break(v) }
  }
}
proc main() -> i64 {
  let start = simd32.i64x4.with_lane(simd32.i64x4.splat(3), 3, 4);
  par let a = work(start, 10), b = work(simd32.i64x4.add(start, start), 20);
  io.print_i64(low(a)); io.print_i64(low(b)); io.print_i64(low(start));
  0
}
"#;
    let p = lower_files(&with(src));
    let want = (48 + 490, 196 + 10 * 198, 43);
    let want = format!("{}\n{}\n{}\n", want.0, want.1, want.2);
    // On threads of the system, too.
    assert_eq!(run_all_files(&with(src)), (want.clone(), 0));
    let i = interp(&p);
    assert_eq!(String::from_utf8_lossy(&i.output), want);
    for (seed, (end, out, blocks, bytes)) in race_runs(&p, 6).into_iter().enumerate() {
        assert_eq!((end, out, blocks, bytes), (race::End::Returned(0), want.clone(), 0, 0), "order {seed} in WebAssembly");
    }
}

/// No access may leave its array, whatever the numbers are, and nothing is known about what an operation gives.
#[test]
fn programs_that_are_rejected() {
    const LO: &str = "ghost lo: Eq(Bool, 0 <= i, true)";
    let cases = [
        ("begins inside and ends outside", format!("fn f(ref s: Str, i: i64, {LO}, ghost hi: Eq(Bool, i < Str.len(s), true)) -> simd.u8x16 {{ simd.u8x16.load_str(s, i) }}"), "E2035"),
        ("only the lower half fits", format!("fn f(ref s: Str, i: i64, {LO}, ghost hi: Eq(Bool, i <= Str.len(s) - 16, true)) -> simd32.u8x32 {{ simd32.u8x32.load_str(s, i) }}"), "E2035"),
        // `i + 16` is negative for the largest numbers.
        ("goes round", format!("fn f(n: i64, ref a: Bytes(n), i: i64, {LO}) -> i64 {{ if i + 16 <= n {{ simd.u8x16.bits(simd.u8x16.load(n, a, i)) }} else {{ 0 }} }}"), "E2035"),
        ("in front of the array", "fn f(n: i64, ref a: Bytes(n), i: i64) -> i64 { if i <= n - 16 { simd.u8x16.bits(simd.u8x16.load(n, a, i)) } else { 0 } }".into(), "E2035"),
        ("bytes counted as elements", format!("fn f(n: i64, ref a: Array(i64, n), i: i64, {LO}) -> simd.i64x2 {{ if i <= n - 1 {{ simd.i64x2.load(n, a, i) }} else {{ simd.i64x2.splat(0) }} }}"), "E2035"),
        ("a store of one byte too many", format!("fn f(n: i64, a: Bytes(n), i: i64, {LO}) -> Bytes(n) {{ if i <= n - 15 {{ simd.u8x16.store(n, a, i, simd.u8x16.splat(0)) }} else {{ a }} }}"), "E2035"),
        ("the length of another array", format!("fn f(n: i64, m: i64, ref a: Bytes(n), i: i64, {LO}) -> i64 {{ if i <= m - 16 {{ simd.u8x16.bits(simd.u8x16.load(n, a, i)) }} else {{ 0 }} }}"), "E2035"),
        ("lane 16 of 16", "fn f(v: simd.u8x16) -> i64 { simd.u8x16.lane(v, 16) }".into(), "E2035"),
        ("lane -1", "fn f(v: simd.i32x4) -> i64 { simd.i32x4.lane(v, -1) }".into(), "E2035"),
        ("a lane that may be 8", format!("fn f(v: simd32.i32x8, i: i64, {LO}, ghost hi: Eq(Bool, i <= 8, true)) -> simd32.i32x8 {{ simd32.i32x8.with_lane(v, i, 0) }}"), "E2035"),
        ("lanes of two sizes", "fn f(v: simd.i32x4, w: simd.i16x8) -> simd.i32x4 { simd.i32x4.add(v, w) }".into(), "E2002"),
        ("a law that nobody states", "fn f() -> Eq(i64, simd.u8x16.lane(simd.u8x16.splat(3), 0), 3) { refl(i64, 3) }".into(), "E2002"),
    ];
    for (name, src, code) in &cases {
        let d = check_files(&with(src)).err().unwrap_or_else(|| panic!("{name}: accepted"));
        assert!(d.iter().any(|d| d.code == *code), "{name}: expected {code}, got {d:#?}");
    }
    check_files(&with(&format!("fn f(n: i64, ref a: Bytes(n), i: i64, {LO}) -> i64 {{ if i <= n - 16 {{ simd.u8x16.bits(simd.u8x16.load(n, a, i)) }} else {{ 0 }} }}")))
        .unwrap_or_else(|d| panic!("the right test is rejected: {d:#?}"));
}

fn lower_files(files: &[&str]) -> vow_ir::Program {
    let env = check_files(files).unwrap_or_else(|d| panic!("check failed: {d:#?}"));
    vow_lower::lower(&env).unwrap_or_else(|d| panic!("lower failed: {d:#?}"))
}
