# Floating point

`f64` is an IEEE 754 binary64 number, with rounding to nearest, ties to even. The examples
here are checked by `crates/cli/tests/guide.rs`.

## Writing it

A literal has a decimal point with digits on both sides, and an exponent or none: `1.0`,
`0.25`, `2.5e-3`, `6.02e+23`. It is the `f64` nearest to the number written. `1.`, `.5` and
`1e3` are errors (`E0007`), and so is a literal too large for an `f64` (`E0008`). A `-` before a
literal belongs to it, and `-0.0` is not `0.0`. To negate anything else write `f64.neg(x)`.

Nothing is overloaded: the operators on `f64` have a dot after them.

| Operator | Is | |
|---|---|---|
| `a +. b` `a -. b` `a *. b` `a /. b` | `f64.add` `f64.sub` `f64.mul` `f64.div` | `f64` |
| `a <. b` `a <=. b` `a ==. b` | `f64.lt` `f64.le` `f64.eq` | `Bool` |
| `a >. b` `a >=. b` | `f64.lt(b, a)` `f64.le(b, a)` | `Bool` |

They bind like `+` and `<`: one arithmetic operator in a chain, which groups to the left, and
parentheses for the rest, so `a *. x +. b` is written `(a *. x) +. b`. A comparison takes one such
chain on each side. There is no conversion from `1` to `1.0`; `f64.from_i64` and `f64.to_i64`
convert values.

```vow
import "std/float.vow";

proc mean(ref a: Array(f64, 4)) -> f64 {
  loop (i: i64 = 0, ghost lo: Eq(Bool, 0 <= i, true) = refl(Bool, true), sum: f64 = 0.0) -> f64 {
    if i < 4 with hi { continue(i + 1, auto, sum +. Array.get(f64, 4, a, i, auto, auto)) } else { break(sum /. 4.0) }
  }
}

proc main() -> i64 {
  let a = Array.new(f64, 4, 1.5, refl(Bool, true));
  let a = Array.set(f64, 4, a, 2, -2.5e-1, refl(Bool, true), refl(Bool, true));
  float.print(mean(a));
  Array.drop(f64, 4, a);
  float.print(1.0 /. 3.0);
  float.print(0.1 +. 0.2);
  std.print_line(float.to_fixed(2.0 /. 3.0, 4));
  0
}
// prints: 1.0625
// prints: 0.3333333333333333
// prints: 0.30000000000000004
// prints: 0.6667
```

`f64` is a type like `i64`: it can be a field, an array element (8 bytes), a loop variable, a
type argument, and a parameter or result of `extern proc` and `export proc`, where it is a Wasm
`f64` and in JavaScript a number (`"f64"` in `web/vow.js`). It is declared in
`std/builtins.vow`, so a program cannot declare an `f64` of its own.

```vow-error
// expect: E0007
fn half() -> f64 { .5 }
```

## What it computes

Every operation gives the IEEE 754 result, bit for bit the same on every target. Nothing is
fused, reordered or computed with more precision, and constants are folded only to the same
bits.

- `1.0 /. 0.0` is infinity and `0.0 /. 0.0` is NaN: division needs no proof.
- **All NaNs are one value.** `f64.to_bits` gives `0x7ff8000000000000` for every one, and nothing else
  can tell two apart. `f64.from_bits` of the bits of another NaN gives this one.
- `==.` compares numbers: NaN equals nothing, not even itself, and `0.0 ==. -0.0` is true.
  `a >. b` and `std.not(a <=. b)` differ when one is NaN.
- `f64.min` and `f64.max` give NaN if either argument is one, and `-0.0` is less than `0.0`.
- `f64.round` goes to the nearest integral value, ties to even: 2.5 gives 2.0. To round halves
  away from zero, use `f64.trunc(x +. (if x <. 0.0 { -0.5 } else { 0.5 }))` where that is exact.
- `f64.to_i64` cuts off the fraction. Outside `i64` it gives the nearest `i64`, and 0 for NaN.

## In proofs

A float is opaque: the kernel never computes an operation on floats, not even on literals,
`auto` knows nothing about them, and there are no axioms. What can be proved is what holds for any
function: equal arguments give equal results. Two literals are the same term exactly when they
have the same bits, so `0.1` and `1.0e-1` are and `0.0` and `-0.0` are not.

```vow
fn same_text() -> Eq(f64, 0.1, 1.0e-1) { refl(f64, 0.1) }

fn sum_of_equals(x: f64, y: f64, ghost p: Eq(f64, x, y)) -> Eq(f64, x +. 1.0, y +. 1.0) {
  std.cong(f64, f64, fn(t: f64) => t +. 1.0, x, y, p)
}
```

```vow-error
// expect: E2002
fn one_and_one() -> Eq(f64, 1.0 +. 1.0, 2.0) { refl(f64, 2.0) }
```

So a comparison says nothing about equality: `x ==. y` is not a proof of `Eq(f64, x, y)`, and
must not be, since `0.0 ==. -0.0`. When an index comes from a float, test it as an integer:

```vow
import "std/math.vow";

// Counts the point `(x, y)` in one of the eight directions from the origin.
proc count(t: Array(i64, 8), x: f64, y: f64) -> Array(i64, 8) {
  let i = f64.to_i64(f64.floor(math.atan2(y, x) *. (4.0 /. math.pi()))) + 4;
  if 0 <= i with lo {
    if i < 8 with hi {
      let n = Array.get(i64, 8, t, i, auto, auto);
      Array.set(i64, 8, t, i, n + 1, auto, auto)
    } else { t }
  } else { t }
}

proc main() -> i64 {
  let t = count(count(Array.new(i64, 8, 0, refl(Bool, true)), 1.0, 0.5), 3.0, 0.1);
  io.print_i64(Array.get(i64, 8, t, 4, refl(Bool, true), refl(Bool, true)));
  Array.drop(i64, 8, t);
  0
}
// prints: 2
```

The functions of `std/float.vow` and `std/math.vow` do not unfold in proofs, so a goal about
`math.atan2(y, x)` is about that call and not its body. (They are declared with `decreases 0`; do
the same for a long `fn` of your own when `auto` says that a normal form is too large,
`E2025`. The lemma `f.unfold` still gives the body.)

## `std/float.vow`: text

- `float.push(s, x)` appends the shortest digits that read back as `x`, the closest to `x` when
  several are as short; `float.to_str` and `float.print` are made from it. The text is a literal
  of the language: `1.0`, `-0.001`, `1.0e21`. An exponent is used from 1e16 up and below 1e-4.
  The other values are `inf`, `-inf` and `NaN`.
- `float.push_fixed(s, x, decimals)` appends the exact value rounded to that many decimals, ties
  to even: `float.to_fixed(0.125, 2)` is `0.12`. Any number of decimals is right to the last one.
- `float.parse(s)` gives the `f64` nearest to the number written, for text of any length, or
  `none`. It takes what the literals are, and also `12`, `.5`, `5.`, `+1e3`, `inf`, `infinity`
  and `nan` in any case. `float.parse_part` reads a part of a string.
- `float.nan()`, `float.inf()`, `float.is_nan(x)`, `float.is_finite(x)`, `float.is_negative(x)` (the sign
  bit, so true for `-0.0`).

Every index in them is proved to be in bounds. That the digits are right is tested against
another implementation on millions of values and on the hard cases, not proved.

```vow
import "std/float.vow";

proc show(text: Str) -> Unit {
  match float.parse(text) {
    none => std.print_line("not a number"),
    some(x) => std.print_line(float.push_fixed(Str.push(float.to_str(x), 32, refl(Bool, true), refl(Bool, true)), x, 2)),
  };
  Str.drop(text)
}

proc main() -> i64 {
  show("12");
  show("-1.005e2");
  show("9007199254740993");
  show("1.2.3");
  0
}
// prints: 12.0 12.00
// prints: -100.5 -100.50
// prints: 9007199254740992.0 9007199254740992.00
// prints: not a number
```

## `std/math.vow`: functions

`math.exp` `math.exp2` `math.log` `math.log2` `math.log10` `math.pow` `math.sin` `math.cos` `math.tan`
`math.asin` `math.acos` `math.atan` `math.atan2(y, x)` `math.sinh` `math.cosh` `math.tanh` `math.hypot`
`math.cbrt` `math.fmod`, and `math.pi()` and `math.e()`. The square root is `f64.sqrt`.

The results are within one unit in the last place of the exact ones. That is measured, not
proved: the top of the file has the largest error seen of each function, at most 0.76.
`math.fmod` and `f64.sqrt` are exact. Angles of any size are reduced exactly. Special arguments give what C99 says. The functions are written in Vow, so the
results are the same on every target, and may differ in the last bit from those of the C
library.

```vow
import "std/math.vow";

proc main() -> i64 {
  float.print(math.sin(1.0e22));
  float.print(math.pow(2.0, 0.5));
  float.print(math.atan2(1.0, -1.0) /. math.pi());
  float.print(math.log(-1.0));
  0
}
// prints: -0.8522008497671888
// prints: 1.4142135623730951
// prints: 0.75
// prints: NaN
```

## Reference

```text
type f64 : Type  // binary64 numbers; literals `1.0`, `2.5e-3`, `-0.0`
fn f64.add(a: f64, b: f64) -> f64  // `a +. b`
fn f64.sub(a: f64, b: f64) -> f64  // `a -. b`
fn f64.mul(a: f64, b: f64) -> f64  // `a *. b`
fn f64.div(a: f64, b: f64) -> f64  // `a /. b`; no proof needed
fn f64.eq(a: f64, b: f64) -> Bool  // `a ==. b`; false for NaN, true for 0.0 and -0.0
fn f64.lt(a: f64, b: f64) -> Bool  // `a <. b`; false for NaN
fn f64.le(a: f64, b: f64) -> Bool  // `a <=. b`; false for NaN
fn f64.min(a: f64, b: f64) -> f64  // NaN if either is; -0.0 is less than 0.0
fn f64.max(a: f64, b: f64) -> f64  // NaN if either is; -0.0 is less than 0.0
fn f64.neg(x: f64) -> f64  // the other sign
fn f64.abs(x: f64) -> f64  // the sign removed
fn f64.sqrt(x: f64) -> f64  // the square root, correctly rounded; NaN below 0
fn f64.floor(x: f64) -> f64  // integral value at or below
fn f64.ceil(x: f64) -> f64  // integral value at or above
fn f64.trunc(x: f64) -> f64  // integral value towards 0
fn f64.round(x: f64) -> f64  // nearest integral value, ties to even
fn f64.from_i64(n: i64) -> f64  // the nearest f64, ties to even
fn f64.to_i64(x: f64) -> i64  // towards 0; the nearest i64 when out of range; 0 for NaN
fn f64.from_bits(bits: i64) -> f64  // the value with these bits; every NaN becomes one
fn f64.to_bits(x: f64) -> i64  // the bits; 0x7ff8000000000000 for NaN
```

## How it is compiled

In the IR a float has the type `Ty::F64`, a constant is `Expr::F64(bits)`, and the operations are
the primitives whose names begin with `F`. The optimiser folds them with the same rounding, and
uses only rules that hold for every value: `x *. 1.0` is `x`, but `x +. 0.0` is not (for `-0.0`)
and neither is `x -. x` zero. In MIR floats are values of a class of their own. The x86-64
backend gives that class `xmm0`..`xmm15` and uses SSE2, which every x86-64 has; rounding to an
integral value is a few instructions, since SSE4.1 is not assumed. A float that is live across
a call to a function that is not inlined is kept in the frame. In the optimised Wasm and the plain
emitters a float is an `f64` local or a stack slot.

A NaN may have any bits in a register. They are made canonical where they can be seen: by
`f64.to_bits`, and when a NaN is passed to the host.
