# Floating point

`f64` is an IEEE 754 number of 64 bits. Its literals have digits on both sides of the point, and its operators end with a dot:

```vow
import "std/float.vow";

proc mean(ref a: Array(f64, 4)) -> f64 {
  loop (i: i64 = 0, sum: f64 = 0.0) -> f64 where 0 <= i {
    if i < 4 { continue(i + 1, sum +. a[i]) } else { break(sum /. 4.0) }
  }
}

proc main() {
  let a = Array.set(Array.new(4, 1.5), 2, -2.5e-1);
  float.print(mean(a));
  Array.drop(a);
  float.print(1.0 /. 3.0);
  float.print(0.1 +. 0.2);
  print_line(float.to_fixed(2.0 /. 3.0, 4));
}
// prints: 1.0625
// prints: 0.3333333333333333
// prints: 0.30000000000000004
// prints: 0.6667
```

## Writing it

| Operator | Is | Gives |
|---|---|---|
| `a +. b` `a -. b` `a *. b` `a /. b` | `f64.add` `f64.sub` `f64.mul` `f64.div` | `f64` |
| `a <. b` `a <=. b` `a ==. b` | `f64.lt` `f64.le` `f64.eq` | `Bool` |
| `a >. b` `a >=. b` | `f64.lt(b, a)` `f64.le(b, a)` | `Bool` |

They bind like `*`, `+` and `<`. A literal is `1.0`, `0.25`, `2.5e-3`; `1.`, `.5` and `1e3` are the error `E0007`, and one that is too large is `E0008`.
A `-` before a literal belongs to it; anything else is negated with `f64.neg(x)`. `f64.from_i64` and `f64.to_i64` convert: nothing does it by itself.

```vow-error
// expect: E0007
fn half() -> f64 { .5 }
```

An `f64` can be a field, an element of an array (8 bytes; [`f32`](#f32) takes 4), a type argument, and a parameter or result of `extern proc` and `export proc`, which
JavaScript sees as a number.

## What it computes

Every operation gives the result of IEEE 754, rounded to nearest with ties to even, with the same bits on every target. Nothing is fused or reordered.

- `1.0 /. 0.0` is infinity and `0.0 /. 0.0` is NaN, so a division needs no proof.
- `==.` compares numbers: NaN equals nothing, not even itself, and `0.0 ==. -0.0` is true. `a >. b` and `!(a <=. b)` differ when one is NaN.
- `f64.min` and `f64.max` give NaN if either argument is one, and take `-0.0` for less than `0.0`.
- `f64.round` goes to the nearest whole number, ties to even: 2.5 gives 2.0. There are `f64.floor`, `f64.ceil` and `f64.trunc`, too.
- `f64.to_i64` cuts the fraction off. Outside of `i64` it gives the nearest `i64`, and 0 for NaN.
- All NaNs are one value: `f64.to_bits` gives `0x7ff8000000000000` for each, whatever `f64.from_bits` made it from.

## Numbers as text

| | |
|---|---|
| `float.print(x)`, `float.to_str(x)`, `float.push(s, x)` | the shortest digits that read back as `x`: `1.0`, `-0.001`, `1.0e21`, `inf`, `NaN` |
| `float.to_fixed(x, 2)`, `float.push_fixed(s, x, 2)` | the exact value, rounded to that many decimals, ties to even: 0.125 gives `0.12` |
| `float.parse(s)` | `some` with the nearest `f64`, or `none`; takes literals, and `12`, `.5`, `5.`, `+1e3`, `inf` and `nan` |
| `float.parse_part` | the same for a part of a string |
| `float.nan()`, `float.inf()` | |
| `float.is_nan(x)`, `float.is_finite(x)`, `float.is_negative(x)` | the last looks at the sign, so it is true for `-0.0` |

```vow
import "std/float.vow";

proc show(ref text: Str) {
  match float.parse(text) {
    none => print_line("not a number"),
    some(x) => print_line($"{x} {float.to_fixed(x, 2)}"),
  }
}

proc main() {
  show("12");
  show("-1.005e2");
  show("9007199254740993");
  show("1.2.3");
}
// prints: 12.0 12.00
// prints: -100.5 -100.50
// prints: 9007199254740992.0 9007199254740992.00
// prints: not a number
```

That every index in these functions is right is proved. That the digits are right is tested, against another implementation on millions of
values and on the hard cases.

## `f32`

`f32` of `std/f32.vow` is an IEEE 754 number of 32 bits. It takes 4 bytes in an array, a vector and a recursive type.

```vow
import "std/f32.vow";
import "std/vec.vow";

type Point { point(x: f32, y: f32) } derive (show, eq)

fn length(p: Point) -> f32 { f32.sqrt(p.x *. p.x +. p.y *. p.y) }

proc main() {
  let v = vec.push(vec.push(vec.new(Point), Point.point(3.0, 4.0)), Point.point(0.1, 0.2));
  for p in v { print_line($"{p} {length(p)}"); };
  vec.drop(v);
  let third: f32 = f32.of(1.0 /. 3.0);
  print_line($"{third} {f32.to_f64(third)}");
}
// prints: point(3.0, 4.0) 5.0
// prints: point(0.1, 0.2) 0.22360681
// prints: 0.33333334 0.3333333432674408
```

The operators are those of `f64`, by the type of the first operand. A literal is an `f32` where one is expected, as in `x *. 0.5`. The two types do not mix (`E2002`).

| | |
|---|---|
| `f32.of(x)`, `f32.to_f64(a)` | the nearest `f32`, ties to even, infinite from 2^128 - 2^103 on; back, exactly |
| `f32.from_i64(n)`, `f32.to_i64(a)` | rounded once, also above 2^53; towards zero, as `f64.to_i64` |
| `f32.from_bits(n)`, `f32.to_bits(a)` | the 32 bits as a number from 0 to 2^32 - 1; those of a NaN are `0x7fc00000` |
| `f32.sqrt` `neg` `abs` `floor` `ceil` `trunc` `round` `min` `max` | as those of `f64` |
| `f32.cmp(a, b)`, `f32.nan()`, `f32.inf()`, `f32.is_nan`, `f32.is_finite`, `f32.is_negative` | the order for sorting and maps, with NaN as the largest; the others as in `std/float.vow` |
| `$"{a}"`, `f32.show(a)`, `f32.push(s, a)` | the shortest digits that read back as the same `f32` |
| `f32.parse(s)`, `f32.parse_part(s, i, end)` | the nearest `f32`, rounded once from the digits |

**Rounding.** `+.`, `-.`, `*.`, `/.` and `f32.sqrt` compute with 53 bits and round to 24. This is the number that one instruction for 32 bits gives, because
53 >= 2 * 24 + 2 (S. A. Figueroa, "When is double rounding innocuous?", 1995). It does not hold for `x *. y +. z` in one step, which there is no operation for, nor for the
functions of `std/math.vow`: `f32.of(math.sin(f32.to_f64(a)))` can be the neighbour of the nearest `f32`. A literal in a program is read as an `f64` and then
rounded, which can differ from the nearest `f32` when it has more than 16 digits. `f32.parse` does not have this.

**Time.** Loops over an `Array(f32, n)` become vector loops with 4 or 8 floats at once, like those over `F32s(n)` ([`VECTORS.md`](VECTORS.md)). Everywhere else
`+.`, `-.`, `*.`, `/.` and `f32.sqrt` are one instruction for 32 bits on x86-64 and ARM64, as `f32.min` and `f32.max` are on ARM64; x86-64 needs three and five for these two.
All take as long as those of `f64`. A parameter and a result of a function that stays
a function of its own, and a comparison, are converted to 64 bits. In WebAssembly each operation is one on 64 bits with a conversion on both sides.

`f32` is a data type of the library, `{ exact(value: f64, ghost rounded: Eq(f64, F32s.round(value), value)) }`, and nothing is trusted for it but `F32s.round`, which was there before.
In a variable it is an `f64`. A field takes 4 bytes because of the proof in it: any type with an `f64` and such a proof about it is stored in this way.
`x ==. y` compares numbers, and `==` is refused, as for `f64`.

A module of the library keeps its names: a program that declares an `f32` of its own is `E1003`.

## Functions

`std/math.vow` has `math.exp` `math.exp2` `math.log` `math.log2` `math.log10` `math.pow` `math.sin` `math.cos` `math.tan` `math.asin` `math.acos`
`math.atan` `math.atan2(y, x)` `math.sinh` `math.cosh` `math.tanh` `math.hypot` `math.cbrt` `math.fmod`, `math.pi()` and `math.e()`. The square
root is `f64.sqrt`.

```vow
import "std/math.vow";

proc main() {
  float.print(math.sin(1.0e22));
  float.print(math.pow(2.0, 0.5));
  float.print(math.atan2(1.0, -1.0) /. math.pi());
  float.print(math.log(-1.0));
}
// prints: -0.8522008497671888
// prints: 1.4142135623730951
// prints: 0.75
// prints: NaN
```

`math.fmod` and `f64.sqrt` are exact. The others are within one unit in the last place, measured, not proved; the top of the file has the
largest error seen of each, at most 0.76. They are written in Vow and give the same on every target, which may differ from the C library in the last
bit. Special arguments give what C99 says.

## In proofs

`auto` knows nothing about floats, and there are no axioms about them. What can be proved is what holds for any function: equal arguments give
equal results. `x ==. y` is no proof of `Eq(f64, x, y)`, since `0.0 ==. -0.0`.

```vow
fn sum_of_equals(x: f64, y: f64, ghost p: Eq(f64, x, y)) -> Eq(f64, x +. 1.0, y +. 1.0) {
  std.cong(fn(t: f64) => t +. 1.0, x, y, p)
}
```

```vow-error
// expect: E2002
fn one_and_one() -> Eq(f64, 1.0 +. 1.0, 2.0) { refl(f64, 2.0) }
```

An index that comes from a float is tested as a whole number:

```vow
import "std/math.vow";

// Counts the point `(x, y)` in one of the eight directions from the origin.
proc count(t: Array(i64, 8), x: f64, y: f64) -> Array(i64, 8) {
  let i = f64.to_i64(f64.floor(math.atan2(y, x) *. (4.0 /. math.pi()))) + 4;
  if 0 <= i && i < 8 { let n = t[i]; Array.set(t, i, n + 1) } else { t }
}

proc main() {
  let t = count(count(Array.new(8, 0), 1.0, 0.5), 3.0, 0.1);
  print_line(t[4]);
  Array.drop(t);
}
// prints: 2
```

The functions of `std/float.vow` and `std/math.vow` do not unfold in proofs: they are declared with `decreases 0`. Do the same with a long `fn` of
your own when `auto` says that a normal form is too large (`E2025`).

[What the compiler makes of floats](internals/floats.md) is for work on the compiler.
