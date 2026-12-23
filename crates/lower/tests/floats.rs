//! `f64` in every place a value can be: parameters, loop variables, arrays, data types,
//! type arguments, and across the host interface.

mod common;

use common::*;
use vow_backend::{Exit, Interpreter};

fn bits(xs: &[f64]) -> String {
    xs.iter().map(|x| format!("{}\n", x.to_bits() as i64)).collect()
}

/// A program with `items`, and `main` running `body` before it returns 0.
fn program(items: &str, body: &str) -> String {
    format!("proc show(x: f64) -> Unit {{ io.print_i64(f64.to_bits(x)) }}\n{items}\nproc main() -> i64 {{ {body} 0 }}")
}

#[test]
fn arrays_of_floats() {
    let src = program(
        r#"
proc fill(n: i64, ghost nonneg: Eq(Bool, 0 <= n, true)) -> Array(f64, n) {
  let a = Array.new(f64, n, -0.0, nonneg);
  loop (i: i64 = 0, ghost lo: Eq(Bool, 0 <= i, true) = refl(Bool, true), arr: Array(f64, n) = a) -> Array(f64, n) {
    if i < n with h {
      let old = Array.get(f64, n, arr, i, lo, h);
      show(old);
      continue(i + 1, auto, Array.set(f64, n, arr, i, f64.from_i64(i) /. 4.0, lo, h))
    } else { break(arr) }
  }
}
proc total(n: i64, ref a: Array(f64, n)) -> f64 {
  loop (i: i64 = 0, ghost lo: Eq(Bool, 0 <= i, true) = refl(Bool, true), s: f64 = 0.0) -> f64 {
    if i < n with h { continue(i + 1, auto, s +. Array.get(f64, n, a, i, lo, h)) } else { break(s) }
  }
}
"#,
        r#"
  let a = fill(9, refl(Bool, true));
  show(total(9, a));
  let b = Array.set(f64, 9, a, 4, f64.from_bits(9218868437227405313), refl(Bool, true), refl(Bool, true));
  show(Array.get(f64, 9, b, 4, refl(Bool, true), refl(Bool, true)));
  io.print_i64(Array.len(f64, 9, b));
  Array.drop(f64, 9, b);
  let nans = Array.new(f64, 2, f64.from_bits(-1), refl(Bool, true));
  show(Array.get(f64, 2, nans, 1, refl(Bool, true), refl(Bool, true)));
  Array.drop(f64, 2, nans);
"#,
    );
    let mut want = bits(&[-0.0; 9]);
    want += &bits(&[9.0]);
    let nan = "9221120237041090560\n";
    want += &format!("{nan}9\n{nan}");
    assert_eq!(run_all(&src), (want, 0));
}

#[test]
fn floats_in_data_types_and_type_arguments() {
    let src = program(
        r#"
type Point { at(x: f64, y: f64) }
type Shape { circle(c: Point, r: f64), count(n: i64), none }
type Pair(A: Type, B: Type) { mk(a: A, b: B) }

fn swap(ghost A: Type, ghost B: Type, p: Pair(A, B)) -> Pair(B, A) {
  match p { mk(a, b) => Pair.mk(B, A, b, a) }
}
fn area(s: Shape) -> f64 {
  match s {
    circle(c, r) => match c { at(x, y) => (x +. y) +. (r *. r) },
    count(n) => f64.from_i64(n),
    none => -1.0,
  }
}
proc pick(n: i64) -> Shape {
  if n == 0 { Shape.none } else { if n < 0 { Shape.count(n) } else { Shape.circle(Point.at(0.5, 0.25), f64.from_i64(n)) } }
}
"#,
        r#"
  show(area(pick(0)));
  show(area(pick(-7)));
  show(area(pick(3)));
  let p = swap(f64, i64, Pair.mk(f64, i64, 2.5, 7));
  io.print_i64(match p { mk(n, x) => n });
  show(match p { mk(n, x) => x });
"#,
    );
    assert_eq!(run_all(&src), (bits(&[-1.0, -7.0, 9.75]) + "7\n" + &bits(&[2.5]), 0));
}

/// Records and sums in an array, where a word may hold a float of one constructor and an
/// integer of another, and a float may be a NaN with any bits.
#[test]
fn arrays_of_records_with_floats() {
    let src = program(
        r#"
type Mixed { a(x: f64), b(n: i64), c(x: f64, y: f64), d }
type Cell { cell(w: f64, n: i64, m: Mixed) }

fn weight(m: Mixed) -> f64 {
  match m { a(x) => x, b(n) => f64.from_bits(n), c(x, y) => x *. y, d => 0.0 -. 0.0 }
}
fn make(i: i64) -> Mixed {
  if i == 0 { Mixed.a(-0.25) } else { if i == 1 { Mixed.b(-1) } else { if i == 2 { Mixed.c(-0.0, 3.0) } else { Mixed.d } } }
}
proc fill(a: Array(Cell, 4)) -> Array(Cell, 4) {
  loop (i: i64 = 0, ghost lo: Eq(Bool, 0 <= i, true) = refl(Bool, true), a: Array(Cell, 4) = a) -> Array(Cell, 4) {
    if i < 4 with hi {
      let w = weight(make(i));
      continue(i + 1, auto, Array.set(Cell, 4, a, i, Cell.cell(f64.neg(w), f64.to_bits(w), make(3 - i)), lo, hi))
    } else { break(a) }
  }
}
"#,
        r#"
  let a = fill(Array.new(Cell, 4, Cell.cell(1.0, 2, Mixed.d), refl(Bool, true)));
  loop (i: i64 = 0, ghost lo: Eq(Bool, 0 <= i, true) = refl(Bool, true)) -> Unit {
    if i < 4 with hi {
      match Array.get(Cell, 4, a, i, lo, hi) {
        cell(w, n, m) => { let u = show(w); let v = io.print_i64(n); let w = show(weight(m)); continue(i + 1, auto) },
      }
    } else { break(Unit.unit) }
  };
  Array.drop(Cell, 4, a);
"#,
    );
    let want = bits(&[0.25, -0.25, 0.0])
        + &bits(&[f64::NAN, f64::NAN, -0.0])
        + &bits(&[0.0, -0.0, f64::NAN])
        + &bits(&[-0.0, 0.0, -0.25]);
    assert_eq!(run_all(&src), (want, 0));
}

/// A proof about a float is erased, and a branch on one keeps its evidence.
#[test]
fn proofs_about_floats_are_erased() {
    let src = program(
        r#"
fn clamp(x: f64, ghost top: f64) -> f64 { if x <. 1.0 with h { x } else { 1.0 } }
proc root(x: f64, ghost h: Eq(Bool, 0.0 <=. x, true)) -> f64 { f64.sqrt(x) }
proc safe(x: f64) -> f64 { if 0.0 <=. x with h { root(x, h) } else { 0.0 } }
"#,
        "  show(clamp(0.5, 9.0)); show(clamp(f64.from_bits(-1), 9.0)); show(safe(2.25)); show(safe(-1.0)); show(safe(-0.0));\n",
    );
    assert_eq!(run_all(&src), (bits(&[0.5, 1.0, 1.5, 0.0, -0.0]), 0));
}

#[test]
fn floats_in_externs_and_exports() {
    let p = lower(
        r#"
extern proc host.f(x: f64, b: Bool, n: i64) -> f64 = "env" "f";
extern proc host.g(ref s: Str, x: f64) -> Unit = "env" "g";
export fn half(x: f64) -> f64 { x *. 0.5 }
export proc ask(x: f64) -> i64 { let s = "é"; host.g(s, x); Str.drop(s); f64.to_i64(host.f(x, x <. 0.0, 3)) }
proc main() -> i64 { 0 }
"#,
    );
    let mut it = Interpreter::new(&p).unwrap();
    it.set_host(|call| {
        let x = f64::from_bits(call.args[if call.name == "f" { 0 } else { 2 }] as u64);
        call.output.extend(format!("{} {x:?} {:?}\n", call.name, &call.args[1..2]).bytes());
        Ok(if call.name == "f" { (x * call.args[2] as f64).to_bits() as i64 } else { 0 })
    });
    let f = |x: f64| x.to_bits() as i64;
    assert_eq!(it.call_export("half", &[f(-3.0)]).unwrap(), Exit::Return(f(-1.5)));
    assert_eq!(it.call_export("ask", &[f(-2.5)]).unwrap(), Exit::Return(-7));
    assert_eq!(it.output(), b"g -2.5 [2]\nf -2.5 [1]\n");
    let wasm = vow_backend::emit_wasm(&p, &vow_backend::Options { optimize: true, bounds_checks: false }).unwrap();
    // The types of the interface: (f64, i64, i64) -> f64, (i64, i64, f64) -> () and (f64) -> f64.
    for ty in [&[0x60, 3, 0x7C, 0x7E, 0x7E, 1, 0x7C][..], &[0x60, 3, 0x7E, 0x7E, 0x7C, 0], &[0x60, 1, 0x7C, 1, 0x7C]] {
        assert!(wasm.windows(ty.len()).any(|w| w == ty), "{ty:x?}");
    }
}

#[test]
fn a_float_is_no_result_of_main_or_index() {
    rejects("proc main() -> f64 { 0.0 }", "E3002");
}
