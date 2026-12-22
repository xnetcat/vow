# Writing Vow: a guide for agents

Everything needed to write Vow version 1 without reading the specification
(`docs/LANGUAGE.md`). Every `vow` block below passes `vow check`; one with a `main` is also
built and run, and its `// prints:` lines are its exact output. Every `vow-error` block
fails with the code on its first line. `crates/cli/tests/guide.rs` checks all of them.

## The loop

```sh
vow check prog.vow --json             # parse and type-check; one JSON document on stdout
vow run prog.vow                      # check, build natively, run, exit with main's status
vow build prog.vow --target wasm -o prog.wasm      # or --target linux-x86_64; --no-opt
```

Exit status: 0 ok, 1 diagnostics, 2 usage or IO error. `vow run` exits with `main`'s
result modulo 256, 125 if the program does not check or build, 126 if it cannot start.
With `--json` read `diagnostics[i].code`, `.line`, `.col`, `.message`, `.notes`; `ok` is
the verdict, `axioms` names every `axiom` your files declare, and `laws` every law of the
standard library they use.

`axioms used: none` is what to aim for: an `axiom` of your own is an assumption nothing
checked, and one false axiom proves anything, including an index that is out of bounds.
`library laws used: ...` lists trusted facts about the builtins (`Array.get_set_same`,
`Bytes.get_hi`, ... in the Reference below); using them is the intended style.

Every declaration the kernel accepts is re-checked by an independent second checker
(`rechecked` counts them; `--no-recheck` turns it off). An `E26xx` error on a declaration
the kernel accepted means the two disagree: a compiler bug to report, except `E2690` and
`E2691`, which mean the second checker gave up (simplify or split the declaration).
Linear ownership is checked by the kernel's ownership checker only.
Write in small steps, check after each, put `?` where you do not know a term yet, and fix
the first diagnostic first: later ones are often its consequences.

## Syntax that trips everyone

- **No arithmetic precedence.** `a + b * c` is E0101: write `a + (b * c)`. A comparison
  takes arithmetic operands as they are: `c + amount <= limit` and `i + 1 < n` parse.
  Comparisons do not chain (`a < b < c` is E0102). `x < x + 1` is false for the largest
  `i64`.
- No implicit arguments: type arguments are passed (`Array.get(i64, n, a, i, lo, hi)`).
- `fn` is total and pure and may appear in types and proofs; `proc` may loop, print and
  recurse freely and is never unfolded. A `fn` may not call a `proc` or contain a `loop`
  (E1010, E2014). `main` is `proc main() -> i64`.
- Fields are read with `match`; there is no `.field` syntax. A `match` arm names the
  constructor bare (`mk(x, y) => ..`), an expression names it in full (`P.mk(1, 2)`).
- A `match` or `if` whose type is not known needs one: `let n: i64 = match p { .. };`.
- `f()` calls a zero-parameter function; a constructor with no fields has no `()`.
- `e;` in a block is `let _ = e;`. A block ends with an expression.
- Division has no operator: `i64.div(a, b, nz)`, `i64.rem(a, b, nz)`, with
  `nz : Eq(Bool, b == 0, false)`; for a literal `b`, `refl(Bool, false)`.

## Proofs

A fact is a `Bool` computation equated to `true` or `false`: `x < n` holds when you have
`h : Eq(Bool, x < n, true)`. Proofs are ordinary arguments, marked `ghost` (erased before
code generation, usable only in types and other proofs). Five ways to get one:

| You have | Write |
|---|---|
| a fact about literals, `0 <= 3` | `refl(Bool, true)` (the kernel computes it) |
| a runtime test | `if i < n with h { .. } else { .. }`: `h` is `.. true` / `.. false` |
| a stored proof | a ghost field, given back by `match` |
| linear arithmetic from facts in scope | `auto` |
| a lemma | `std.lt_le(a, b, h)`, `Array.len_nonneg(T, n, a)` etc. (see the Reference at the end) |

`auto` proves a fact (`Eq(Bool, c, true/false)` with `c` an `==`, `<`, `<=` test, or
`Eq(i64, a, b)`) from the facts among the variables in scope: ghost parameters, branch
conditions bound with `with`, fields bound by `match`, ghost loop variables. Its terms are
literals, `+`, `-`, and `*` by a literal. **Arithmetic wraps**, and `auto` reasons about
64-bit values exactly, so it proves `i + 1 <= n` from `i < n`, but not `0 <= i + 1` from
`0 <= i` alone (`i` could be the largest `i64`): an upper bound must be in scope. It knows
`i64.div` and `i64.rem` by a non-zero literal `d` exactly (truncating toward zero, as at
run time): for `q = i64.div(a, d, ..)` and `r = i64.rem(a, d, ..)`, `a == d * q + r`, `|r|
< |d|`, `0 <= r` when `0 <= a` and `r <= 0` when `a <= 0`. So from `0 <= lo` and `lo < hi`
it proves `lo <= mid` and `mid < hi` for the midpoint `mid = lo + i64.div(hi - lo, 2,
refl(Bool, false))` (`0 <= lo` matters: without it `hi - lo` could wrap). It knows masks
and shifts: `0 <= i64.and(x, m) <= m` for `0 <= m` (so `i64.and(h, cap - 1)` is an index
below `cap` when `0 < cap`); for a literal `k` in 1..63, `i64.shl(x, k)` is `2^k * x`,
`i64.shr_u(x, k)` lies in `0 .. 2^(64 - k) - 1` and is `x` divided by `2^k` when `0 <= x`.
It treats as unknown atoms division by anything but a literal, products of two unknowns,
and every function call; two atoms are equal only when they are identical once `let`s are
expanded (next section). On failure (E2035) it lists the goal and every fact it saw: the
fact you meant to supply is missing from that list. Fix by binding the condition (`if c
with h`), by matching out the ghost field that holds it, by adding a ghost precondition or
loop variable, or by testing at run time and handling the other branch.

A lemma's result bound with `ghost let h: Eq(..) = ..;` is a fact in scope too.

A function returning a proof cannot return a ghost variable as its result (E2012: a body
is checked as run time code). Return `auto`, or transport with `Eq.elim(.., h, refl(..))`.

```vow
type Pos { mk(value: i64, ghost ok: Eq(Bool, 0 < value, true)) }

fn Pos.from(x: i64) -> Pos {
  if 0 < x with h { Pos.mk(x, h) } else { Pos.mk(1, refl(Bool, true)) }
}

// The ghost field is in scope after the match, so `auto` sees `0 < v` and the divisor
// is proved non-zero with no runtime check.
fn Pos.div(a: i64, p: Pos) -> i64 {
  match p { mk(v, ok) => i64.div(a, v, auto) }
}

// A lemma: a total fn whose result is a proposition. `match` on the parameter rewrites
// the goal to mention `v`.
fn Pos.value(p: Pos) -> i64 { match p { mk(v, ok) => v } }
fn Pos.nonneg(p: Pos) -> Eq(Bool, 0 <= Pos.value(p), true) {
  match p { mk(v, ok) => auto }
}

proc main() -> i64 {
  io.print_i64(Pos.div(84, Pos.from(2)));
  0
}
// prints: 42
```

A hole is always error E2001; checking continues past it, so every hole is reported:

```vow-error
// expect: E2001
fn half(a: i64, b: i64) -> i64 {
  if b == 0 with h { 0 } else { i64.div(a, b, ?) }
}
```

```text
prog.vow:3:47: error[E2001]: hole
  = goal: Eq(Bool, b == 0, false)
  = a: i64
  = b: i64
  = ghost h: Eq(Bool, b == 0, false)
```

`goal` is the type of the term to write; the other notes are the variables in scope,
marked `ghost` or `ref`. Here `h` has the goal's type. Induction is a recursive `fn` on a
`match` field, returning an equation (`std.cong` lifts the hypothesis under `succ`):

```vow
type Nat { zero, succ(n: Nat) }

fn add(n: Nat, m: Nat) -> Nat {
  match n { zero => m, succ(k) => Nat.succ(add(k, m)) }
}

fn add_zero(n: Nat) -> Eq(Nat, add(n, Nat.zero), n) {
  match n {
    zero => refl(Nat, Nat.zero),
    succ(k) => std.cong(Nat, Nat, fn(x: Nat) => Nat.succ(x), add(k, Nat.zero), k, add_zero(k)),
  }
}
```

## `let` and `auto`

A `let` name is an abbreviation for its value: `auto` and the type checker expand it, so a
fact about the name is a fact about the expression and the reverse (diagnostics print the
expanded form). This holds for arithmetic, `fn` calls and builtins such as `Array.get`.

```vow
fn double(x: i64) -> i64 { x + x }

proc first(ref a: Array(i64, 3)) -> i64 {
  let v = Array.get(i64, 3, a, 0, refl(Bool, true), refl(Bool, true));
  if 0 <= v with h {
    // `h` is about `v`; the goal writes the read out.
    ghost let p: Eq(Bool, 0 <= Array.get(i64, 3, a, 0, refl(Bool, true), refl(Bool, true)), true) = auto;
    v
  } else {
    0
  }
}

fn next(x: i64) -> i64 {
  let y = double(x) + 1;
  if 0 <= double(x) + 1 with h {
    // `h` is about the expression; the goal uses the name.
    ghost let p: Eq(Bool, 0 <= y, true) = auto;
    y
  } else {
    0
  }
}

proc main() -> i64 {
  let a = Array.new(i64, 3, 5, refl(Bool, true));
  io.print_i64(first(a) + next(2));
  Array.drop(i64, 3, a);
  0
}
// prints: 10
```

What is *not* expanded: loop variables, parameters, `match` fields and the result of a
`proc` call are unknowns of their own. A `let` of an `if` or `match` expands to the whole
expression, which `auto` treats as one unknown (it learns nothing from the arms). Proof
arguments are part of an atom: `Array.get(.., i, lo, hi)` and `Array.get(.., i, lo2, hi2)`
are different atoms to `auto` even though they read the same element (`Array.get_irrel`
proves them equal). Two `auto` proofs of one proposition are equal, but an `auto` and a variable
`lo` are not. So refer to a read by its `let` name, or pass the same proofs.

## Ownership

`Str`, `Array(T, n)`, `Bytes(n)` and every `type D : Own { .. }` are **linear**: each value has one
owner and must be used up exactly once. The checker (errors E25xx) enforces, in what to do:

1. Consume every linear variable exactly once on every path: pass it to a parameter that
   is not `ref`, return it, store it in a constructor, `match` on it, bind it with `let`,
   or give it to `continue`/`break`. To free: `Str.drop(s)`, `Array.drop(T, n, a)`,
   `Bytes.drop(n, b)`; a linear data value is taken apart with `match`. There is no implicit drop (E2503).
2. To read without consuming, borrow: pass it to a `ref` parameter (`Str.len`,
   `Str.concat`'s second argument, `Array.get`, `io.print_str`, your own `ref` params).
3. A `ref` argument must be a variable: `io.print_str("hi")` is E2506; `let` it first.
4. Never touch a variable after consuming it (E2501 read, E2502 consumed again). Read
   what you need first, then consume; or use the value the consuming call returned.
5. Do not borrow and consume one variable in the same call: `Str.concat(s, s)` is E2507.
6. A borrowed (`ref`) variable can only be borrowed again or matched on: never return,
   store or `let`-bind it (E2505). Return a copy (`Str.clone(s)`) or take ownership.
7. Matching an owned value consumes it and gives owned fields; matching a borrowed value
   gives borrowed fields.
8. Every arm of an `if`/`match` must consume the same outer linear variables (E2504):
   drop in both branches, or after the branch.
9. A loop body may borrow an outer linear variable, never consume it (E2508): pass
   ownership in through a loop variable and out through `break`.
10. A lambda or partial application cannot hold a linear or borrowed value (E2509).

Each E25xx names the variable and, in its notes, the `LINE:COL` of the related place
(`first consumed here: 7:11`): fix the earlier place, not only the reported one. Ghost positions (types, proofs) may mention linear
values freely. Linear types cannot be type arguments: `Array(Str, n)` is E2002 (expected
`Type`, actual `Own`), and `ghost T: Own` parameters are rejected at build (E3016).

```vow-error
// expect: E2503
proc main() -> i64 {
  let s = Str.from_i64(42);
  io.print_str(s);
  0
}
```

```vow-error
// expect: E2501
proc main() -> i64 {
  let s = "abc";
  let t = s;
  let n = Str.len(s);
  Str.drop(t);
  n
}
```

## Strings

A literal `"..."` (escapes `\n \t \r \0 \\ \" \xHH`) is a new owned `Str` each time it
is evaluated. Builtins (`ref` = borrowed; everything else consumed):

| Call | Result |
|---|---|
| `Str.len(ref s)` | length in bytes |
| `Str.byte(ref s, i, lo, hi)` | byte `i` (0..255), needs `0 <= i` and `i < Str.len(s)` |
| `Str.push(s, b, lo, hi)` | `s` with byte `b` appended, needs `0 <= b`, `b < 256` |
| `Str.concat(a, ref b)` | `a` with a copy of `b` appended |
| `Str.eq(ref a, ref b)`, `Str.clone(ref s)` | byte equality; a copy |
| `Str.from_i64(n)`, `Str.drop(s)` | decimal text; frees |
| `io.print_str(ref s)` | writes the bytes, no newline |
| `std.push_i64(s, n)`, `std.push_newline(s)`, `std.print_line(s)` | append decimal; append `\n`; print with `\n` and free |

```vow
proc main() -> i64 {
  let a = std.push_i64("n=", 42);
  let bang = "!";
  let b = Str.concat(a, bang);
  Str.drop(bang);
  let n = Str.len(b);
  std.print_line(b);
  n
}
// prints: n=42!
```

## Arrays

`Array(T, n)` holds `n` values of a closed, non-linear type `T` (`i64`, `Bool`, `Unit`,
a non-linear data type), 8 bytes per word but one byte per `Bool`. The length `n` is in the type; the proofs are the bounds.

| Call | Obligation |
|---|---|
| `Array.new(T, n, fill, nonneg)` | `0 <= n` |
| `Array.get(T, n, ref a, i, lo, hi)` | `0 <= i`, `i < n` |
| `Array.set(T, n, a, i, v, lo, hi)` | `0 <= i`, `i < n`; consumes `a`, returns the updated array |
| `Array.len(T, n, ref a)`, `Array.drop(T, n, a)` | none |

For an array you are given, the library law `Array.len_nonneg(T, n, a)` proves `0 <= n`
(every array comes from `Array.new`, which demands it), so take no `0 <= n` parameter for
that; the check report then lists it, which is expected. To
make an array of a length that is not a literal, take
`ghost nonneg: Eq(Bool, 0 <= n, true)` as a parameter. The standard index loop carries `0 <= i` as a ghost loop variable and gets `i < n` from the test:

```vow
proc fill(n: i64, ghost nonneg: Eq(Bool, 0 <= n, true)) -> Array(i64, n) {
  loop (
    i: i64 = 0,
    ghost lo: Eq(Bool, 0 <= i, true) = refl(Bool, true),
    a: Array(i64, n) = Array.new(i64, n, 0, nonneg),
  ) -> Array(i64, n) {
    if i < n with h { continue(i + 1, auto, Array.set(i64, n, a, i, i * i, lo, h)) } else { break(a) }
  }
}

// Swaps a[i] and a[j]; the caller proves both indices in bounds.
proc swap(
  n: i64, a: Array(i64, n), i: i64, j: i64,
  ghost il: Eq(Bool, 0 <= i, true), ghost ih: Eq(Bool, i < n, true),
  ghost jl: Eq(Bool, 0 <= j, true), ghost jh: Eq(Bool, j < n, true),
) -> Array(i64, n) {
  let x = Array.get(i64, n, a, i, il, ih);
  let y = Array.get(i64, n, a, j, jl, jh);
  Array.set(i64, n, Array.set(i64, n, a, i, y, il, ih), j, x, jl, jh)
}

proc sum(n: i64, ref a: Array(i64, n)) -> i64 {
  loop (i: i64 = 0, ghost lo: Eq(Bool, 0 <= i, true) = refl(Bool, true), acc: i64 = 0) -> i64 {
    if i < n with h { continue(i + 1, auto, acc + Array.get(i64, n, a, i, lo, h)) } else { break(acc) }
  }
}

proc main() -> i64 {
  let a = swap(5, fill(5, refl(Bool, true)), 0, 4, auto, auto, auto, auto);
  io.print_i64(Array.get(i64, 5, a, 0, auto, auto));
  io.print_i64(sum(5, a));
  Array.drop(i64, 5, a);
  0
}
// prints: 16
// prints: 30
```

Binary search needs no run-time bounds check: with the invariant `0 <= lo <= hi <= n`,
`auto` proves that the midpoint lies in `lo..hi`. The result type carries what was found.

```vow
type Search(n: i64, a: Array(i64, n), key: i64) {
  found(i: i64, ghost lo: Eq(Bool, 0 <= i, true), ghost hi: Eq(Bool, i < n, true),
        ghost hit: Eq(Bool, Array.get(i64, n, a, i, lo, hi) == key, true)),
  missing,
}

proc search(n: i64, ref a: Array(i64, n), key: i64) -> Search(n, a, key) {
  loop (
    lo: i64 = 0,
    hi: i64 = n,
    ghost lo_ok: Eq(Bool, 0 <= lo, true) = refl(Bool, true),
    ghost order: Eq(Bool, lo <= hi, true) = Array.len_nonneg(i64, n, a),
    ghost hi_ok: Eq(Bool, hi <= n, true) = auto,
  ) -> Search(n, a, key) {
    if lo < hi with more {
      // From 0 <= lo < hi <= n: lo <= mid < hi, so 0 <= mid < n.
      let mid = lo + i64.div(hi - lo, 2, refl(Bool, false));
      let x = Array.get(i64, n, a, mid, auto, auto);
      if x == key with hit {
        break(Search.found(n, a, key, mid, auto, auto, hit))
      } else {
        if x < key { continue(mid + 1, hi, auto, auto, hi_ok) } else { continue(lo, mid, lo_ok, auto, auto) }
      }
    } else {
      break(Search.missing(n, a, key))
    }
  }
}

proc main() -> i64 {
  let a = Array.set(i64, 4, Array.new(i64, 4, 3, refl(Bool, true)), 3, 8, auto, auto);
  let at = match search(4, a, 8) { found(i, lo, hi, hit) => i, missing => -1 };
  io.print_i64(at);
  Array.drop(i64, 4, a);
  0
}
// prints: 3
```

`break(.., hit)` works although `hit` is about `x`: `x` is a `let` name, and the `auto`
proofs in its definition equal the ones in the constructor call. The laws of arrays
(`Array.get_set_same` and the others) are library laws: using one lists it in `laws`.

## Bytes

`Bytes(n)` is an array of `n` bytes, each an `i64` in 0..255 but one byte in memory, changed
in place: `Bytes.new(n, fill, nonneg, lo, hi)`, `Bytes.get(n, ref b, i, lo, hi)`,
`Bytes.set(n, b, i, v, lo, hi, vlo, vhi)`, `Bytes.len`, `Bytes.drop`. `Bytes.to_str(n, b)` and
`Str.to_bytes(s)` (of length `Str.len(s)`) convert without a copy. The laws `Bytes.get_lo`,
`Bytes.get_hi`, `Str.byte_lo` and `Str.byte_hi` put a byte in 0..255.

```vow
// Marks each byte of `s` in a table of 256: a byte is an index, by the laws.
proc marks(ref s: Str) -> Bytes(256) {
  let n = Str.len(s);
  loop (
    i: i64 = 0,
    ghost lo: Eq(Bool, 0 <= i, true) = refl(Bool, true),
    t: Bytes(256) = Bytes.new(256, 46, auto, auto, auto),
  ) -> Bytes(256) {
    if i < n with h {
      let b = Str.byte(s, i, lo, h);
      ghost let b_lo = Str.byte_lo(s, i, lo, h);
      ghost let b_hi = Str.byte_hi(s, i, lo, h);
      continue(i + 1, auto, Bytes.set(256, t, b, b, b_lo, b_hi, b_lo, b_hi))
    } else {
      break(t)
    }
  }
}

// The slot of a hash in a table whose size is a power of two: the mask is the bounds check.
fn slot(cap: i64, ref t: Bytes(cap), h: i64, ghost some: Eq(Bool, 0 < cap, true)) -> i64 {
  Bytes.get(cap, t, i64.and(i64.xor(h, i64.shr_u(h, 32)), cap - 1), auto, auto)
}

proc main() -> i64 {
  let s = "bytes";
  let t = marks(s);
  Str.drop(s);
  io.print_i64(slot(256, t, (7 * 4294967296) + 98, auto));
  Bytes.drop(256, t);
  let b = Bytes.set(3, Bytes.new(3, 45, auto, auto, auto), 1, 43, auto, auto, auto, auto);
  std.print_line(Bytes.to_str(3, b));
  0
}
// prints: 101
// prints: -+-
```

## Loops

`loop (x: A = init, ..) -> R { body }` runs `body` with the variables bound. Every tail
of the body (through `let`, `if`, `match`) is `continue(new values, in order)` or
`break(result)`. A loop appears only in a `proc`, as a statement, a `let` value or a
tail; it does not grow the stack. A `ghost` loop variable is an invariant: its initial
value proves it for the first iteration and each `continue` proves it for the next,
usually with `auto`. After the loop nothing is known about the variables except what
`break` packs into `R`, so put the conclusion in the result type.

Ownership through loops: a linear value enters as a loop variable's initial value, is
consumed and rebuilt each iteration, and leaves via `break`. Inner loops may consume the
outer loop's own variables (a nested loop's initial value), but not variables bound
outside the outer loop.

## Recursive linear data

A type that contains itself must be `: Own` to exist at run time (E3005 otherwise). A
consuming `match` frees one cell; a borrowing one reads it.

```vow
type List : Own { nil, cons(head: i64, tail: List) }

proc range(n: i64) -> List {
  loop (i: i64 = n, acc: List = List.nil) -> List {
    if i <= 0 { break(acc) } else { continue(i - 1, List.cons(i, acc)) }
  }
}

proc sum(ref l: List) -> i64 {
  match l { nil => 0, cons(h, t) => h + sum(t) }
}

proc free(l: List) -> Unit {
  loop (cur: List = l) -> Unit {
    match cur { nil => break(Unit.unit), cons(h, t) => continue(t) }
  }
}

proc main() -> i64 {
  let l = range(10);
  io.print_i64(sum(l));
  free(l);
  0
}
// prints: 55
```

Non-tail recursion (`sum` here, or a deep `fn`) uses the machine stack: millions of
levels end the program with `stack overflow: the recursion is too deep` (SIGSEGV, status
139). Use a loop for long structures.

## Specifications in result types

State what a function guarantees as ghost fields of its result type; the caller gets
them back by `match` and uses them to discharge its own obligations. Data type
parameters may be any values, including a linear array (only mentioned in proofs):

```vow
type Bounded(n: i64) {
  mk(i: i64, ghost lo: Eq(Bool, 0 <= i, true), ghost hi: Eq(Bool, i < n, true)),
}

// Clamps `x` into 0..n-1. The result type is the theorem.
fn clamp(n: i64, x: i64, ghost pos: Eq(Bool, 0 < n, true)) -> Bounded(n) {
  if x < 0 with neg {
    Bounded.mk(n, 0, refl(Bool, true), pos)
  } else {
    if x < n with fits { Bounded.mk(n, x, auto, fits) } else { Bounded.mk(n, n - 1, auto, auto) }
  }
}

type Found(n: i64, a: Array(i64, n), key: i64) {
  at(i: i64, ghost lo: Eq(Bool, 0 <= i, true), ghost hi: Eq(Bool, i < n, true),
     ghost hit: Eq(Bool, Array.get(i64, n, a, i, lo, hi) == key, true)),
}

// The caller indexes with the clamped value and no runtime bounds check.
proc main() -> i64 {
  let a = Array.new(i64, 4, 9, refl(Bool, true));
  let v = match clamp(4, 100, refl(Bool, true)) { mk(i, lo, hi) => Array.get(i64, 4, a, i, lo, hi) };
  Array.drop(i64, 4, a);
  io.print_i64(v);
  0
}
// prints: 9
```

## Total recursion with `decreases`

A `fn` that does not recurse on a `match` field needs a measure: an `i64` expression of
the parameters that the solver shows is `>= 0` and smaller at every recursive call, from
the facts in scope there (E2037 lists both goals and the facts). Such a function never
unfolds; the kernel adds the lemma `f.unfold(params) : Eq(R, f(params), body)`.

```vow
type Gcd(a: i64, b: i64) {
  mk(g: i64, ghost pos: Eq(Bool, 0 < g, true), ghost le_a: Eq(Bool, g <= a, true)),
}

// `a + b` could wrap, so both are bounded; then the measure goals follow by `auto`.
fn gcd(a: i64, b: i64, ghost ap: Eq(Bool, 0 < a, true), ghost bp: Eq(Bool, 0 < b, true),
       ghost am: Eq(Bool, a < 1000000000, true), ghost bm: Eq(Bool, b < 1000000000, true)) -> Gcd(a, b)
  decreases a + b {
  if a == b with same { Gcd.mk(a, b, a, ap, auto) } else {
    if a < b with less {
      match gcd(a, b - a, ap, auto, am, auto) { mk(g, pos, le) => Gcd.mk(a, b, g, pos, le) }
    } else {
      match gcd(a - b, b, auto, bp, auto, bm) { mk(g, pos, le) => Gcd.mk(a, b, g, pos, auto) }
    }
  }
}

proc main() -> i64 {
  match gcd(84, 36, auto, auto, auto, auto) { mk(g, pos, le) => i64.div(84, g, auto) }
}
```

## Imports, `extern`, `export`

`import "lib/geom.vow";` (before any declaration) loads another file, relative to the
importing file. All files share one flat namespace (prefix names: `Geom.area`); a file
sees its own names and those of files it imports directly or transitively (E1015
otherwise; its note names the file to import). Cycles are E4001, missing files E4002.
`vow check main.vow` checks the whole program; see `examples/ledger/`.

```vow
// Imported from the host as module "env", name "log". Parameters: i64, Bool, ref Str;
// result i64, Bool or Unit; no ghost parameters (E3014).
extern proc log(level: i64, ref msg: Str) -> Unit = "env" "log";

// Callable by the host. Parameters i64 or Bool; result i64, Bool or Unit; not named
// `memory` (E3015). Built even when main does not call it.
export proc greet(level: i64) -> Unit {
  let s = "hello";
  log(level, s);
  Str.drop(s)
}
```

A `ref Str` reaches the host as two values, the byte address in the exported `memory` and
the length. An `extern` reachable from `main` does not build for `linux-x86_64` (E3900).

## Diagnostics and what to change

| Code | You wrote | Change |
|---|---|---|
| E0101, E0102 | two different arithmetic operators, or two comparisons, in one chain | parenthesise the inner arithmetic (`a + (b * c)`); state two comparisons as two facts |
| E1001 | an unknown name | declare it earlier, or `import` its file; check the `Type.ctor` spelling |
| E1010, E2014, E2031 | a proc call or loop in a `fn`, type or ghost position | make the caller a `proc` |
| E2001 | a hole | read `goal`, write a term of that type |
| E2002 | type mismatch | compare `expected`/`actual`: often a missing argument, or `Type` vs `Own` |
| E2011 | recursion not structural | recurse on a `match` field, add `decreases m`, or use a `proc` |
| E2012 | a ghost variable at run time | use it only in proofs; return `auto` instead of a hypothesis |
| E2021 | unknown type of a `match`/`if` | annotate the `let`, or add `returns` |
| E2022 | goal cannot be generalised | `match s as z returns T { .. }` |
| E2034 | `auto` where the goal is not a fact | `auto` only proves `Eq(Bool, test, b)` or `Eq(i64, a, b)` |
| E2035 | `auto` failed | the listed facts lack one: bind a test with `with`, match out a ghost field, add a precondition or ghost loop variable; bound values so `+` cannot wrap |
| E2037 | the measure may not decrease | same as E2035, at the recursive call |
| E2501, E2502 | used or consumed after consuming | reorder: borrow first, then consume; use the returned value |
| E2503 | never consumed | drop it, return it, or pass it on |
| E2504 | consumed in one branch only | consume it in every branch |
| E2505 | consumed a `ref` | return `Str.clone`, or take the parameter by value |
| E2506 | `ref` argument not a variable | `let` it first |
| E2507 | borrowed and consumed in one call | clone, or split into two calls |
| E2508 | loop body consumed an outer value | make it a loop variable; `break` it out |
| E3005 | recursive data that is not linear at run time | declare it `: Own` |
| E3008 | an axiom at run time | axioms are proofs; use them only in ghost positions |
| E3009, E3016 | an open type argument, or `ghost T: Own`, at run time | instantiate at a closed, non-linear type |

## Worked example: count matches, with a proved bound

Goal: count the elements equal to `x` and prove the count is between 0 and `n`. Start
with the specification and holes:

```vow-error
// expect: E2001
type Count(n: i64) {
  mk(c: i64, ghost lo: Eq(Bool, 0 <= c, true), ghost hi: Eq(Bool, c <= n, true)),
}

proc count(n: i64, ref a: Array(i64, n), x: i64, ghost nonneg: Eq(Bool, 0 <= n, true)) -> Count(n) {
  loop (i: i64 = 0, c: i64 = 0) -> Count(n) {
    if i < n with more {
      let v = Array.get(i64, n, a, i, ?, more);
      if v == x { continue(i + 1, c + 1) } else { continue(i + 1, c) }
    } else {
      break(Count.mk(n, c, ?, ?))
    }
  }
}
```

The first hole's goal is `Eq(Bool, 0 <= i, true)`, and its context has `more` but nothing
about `i` from below: loop variables are unknown on each iteration. Writing `auto` there
fails with E2035 listing only `nonneg` and `more`. The cure is an invariant per fact the
body needs: `0 <= i` for the read; `c <= i` and `i <= n` so that at the exit (where
`more` says `i < n` is false) `c <= n` follows; `0 <= c`. Each `continue` re-proves them:

```vow
type Count(n: i64) {
  mk(c: i64, ghost lo: Eq(Bool, 0 <= c, true), ghost hi: Eq(Bool, c <= n, true)),
}

proc count(n: i64, ref a: Array(i64, n), x: i64, ghost nonneg: Eq(Bool, 0 <= n, true)) -> Count(n) {
  loop (
    i: i64 = 0,
    c: i64 = 0,
    ghost i_lo: Eq(Bool, 0 <= i, true) = refl(Bool, true),
    ghost i_hi: Eq(Bool, i <= n, true) = nonneg,
    ghost c_lo: Eq(Bool, 0 <= c, true) = refl(Bool, true),
    ghost c_hi: Eq(Bool, c <= i, true) = refl(Bool, true),
  ) -> Count(n) {
    if i < n with more {
      let v = Array.get(i64, n, a, i, i_lo, more);
      if v == x { continue(i + 1, c + 1, auto, auto, auto, auto) } else { continue(i + 1, c, auto, auto, c_lo, auto) }
    } else {
      break(Count.mk(n, c, c_lo, auto))
    }
  }
}

proc main() -> i64 {
  let a = Array.set(i64, 5, Array.new(i64, 5, 7, refl(Bool, true)), 2, 1, refl(Bool, true), refl(Bool, true));
  let r = count(5, a, 7, refl(Bool, true));
  Array.drop(i64, 5, a);
  match r { mk(c, lo, hi) => { io.print_i64(c); c } }
}
// prints: 4
```

`i + 1` cannot wrap because `i < n`, so `auto` proves `i + 1 <= n` and `c + 1 <= i + 1`.
The caller now knows `0 <= c <= 5` without running anything.

## Reference: every operator, builtin and form

### Operators

Only these, and only on `i64`: `+` `-` `*` (wrapping), unary `-`, and the comparisons
`==` `<` `<=` `>` `>=` (signed, giving `Bool`; `a > b` is `b < a`).
Grouping: one arithmetic operator per chain (`a + b + c`; else parenthesise), and one
comparison may join two such chains (`a - b < c + d`); comparisons never chain.

| Does not exist | Write instead |
|---|---|
| `a != b` | `std.not(a == b)`, or `if a == b { .. } else { .. }` with the branches swapped |
| `!a` | `std.not(a)` |
| `a && b`, `a \|\| b` | `std.and(a, b)`, `std.or(a, b)` (both sides run); to short-circuit, or to give `auto` a fact per test, nest `if`s with `with` |
| `a / b`, `a % b` | `i64.div(a, b, nz)`, `i64.rem(a, b, nz)` |
| `==` on `Bool` or `Str` | `match`/`if`; `Str.eq(a, b)` |
| `a & b`, `a \| b`, `a ^ b`, `~a` | `i64.and(a, b)`, `i64.or(a, b)`, `i64.xor(a, b)`, `i64.xor(a, -1)` |
| `a << b`, `a >> b` | `i64.shl(a, b)`; `i64.shr_u(a, b)` (fills with zeros) or `i64.shr_s(a, b)` (with the sign) |
| `+=`, unary `+`, `.field` | nothing: there is no assignment; read fields with `match` |

### Core types and builtins

`i64`; `Bool` with `true`, `false` (internally `Bool.true`, `Bool.false`); `Unit` with
`Unit.unit`; `Type`, `Type(n)`; `Own`, the sort of linear types.

```text
fn i64.add(a: i64, b: i64) -> i64  // `a + b`, wrapping
fn i64.sub(a: i64, b: i64) -> i64  // `a - b`, wrapping
fn i64.mul(a: i64, b: i64) -> i64  // `a * b`, wrapping
fn i64.and(a: i64, b: i64) -> i64  // bitwise and
fn i64.or(a: i64, b: i64) -> i64  // bitwise or
fn i64.xor(a: i64, b: i64) -> i64  // bitwise exclusive or
fn i64.shl(a: i64, b: i64) -> i64  // `a` shifted left by `b` modulo 64 (every shift's count is)
fn i64.shr_u(a: i64, b: i64) -> i64  // shifted right, filled with zeros
fn i64.shr_s(a: i64, b: i64) -> i64  // shifted right, filled with the sign: division by 2^b rounding down
fn i64.eq(a: i64, b: i64) -> Bool  // `a == b`
fn i64.lt(a: i64, b: i64) -> Bool  // `a < b`
fn i64.le(a: i64, b: i64) -> Bool  // `a <= b`
fn i64.div(a: i64, b: i64, ghost nz: Eq(Bool, i64.eq(b, 0), false)) -> i64  // quotient, toward zero
fn i64.rem(a: i64, b: i64, ghost nz: Eq(Bool, i64.eq(b, 0), false)) -> i64  // remainder, sign of `a`
proc io.print_i64(x: i64) -> Unit  // writes decimal and a newline
Eq(A, a, b)  // the proposition that `a` equals `b`, both of type `A`
refl(A, a)  // proof of `Eq(A, a, a)`
Eq.elim(A, a, b, P, h, d)  // from `h: Eq(A, a, b)` and `d: P(a, refl(A, a))`, gives `P(b, h)`
```

```vow
proc main() -> i64 {
  let q = i64.div(-7, 2, refl(Bool, false));
  let r = i64.rem(-7, 2, refl(Bool, false));
  io.print_i64(q);
  io.print_i64(r);
  io.print_i64(i64.add(1, i64.mul(2, i64.sub(10, 7))));
  if std.and(i64.eq(q, -3), std.or(i64.lt(r, q), i64.le(r, q))) { io.print_i64(0) } else { io.print_i64(-q) };
  if std.not(2 >= 3) { io.print_i64(1) } else { io.print_i64(2) };
  0
}
// prints: -3
// prints: -1
// prints: 7
// prints: 3
// prints: 1
```

### Arrays, bytes, strings and their laws (`std/builtins.vow`)

`ref` is borrowed, `ghost` erased; anything else is consumed if linear.

```text
type Array(T: Type, n: i64) : Own  // linear; `n` values of `T`
fn Array.new(ghost T: Type, n: i64, fill: T, ghost nonneg: Eq(Bool, 0 <= n, true)) -> Array(T, n)  // `n` copies of `fill`
fn Array.len(ghost T: Type, ghost n: i64, ref a: Array(T, n)) -> i64  // the length, at run time
fn Array.get(ghost T: Type, ghost n: i64, ref a: Array(T, n), i: i64, ghost lo: Eq(Bool, 0 <= i, true), ghost hi: Eq(Bool, i < n, true)) -> T  // element `i`
fn Array.set(ghost T: Type, ghost n: i64, a: Array(T, n), i: i64, v: T, ghost lo: Eq(Bool, 0 <= i, true), ghost hi: Eq(Bool, i < n, true)) -> Array(T, n)  // consumes `a`; element `i` replaced
fn Array.drop(ghost T: Type, ghost n: i64, a: Array(T, n)) -> Unit  // frees the array
axiom Array.len_is: (ghost T: Type) -> (ghost n: i64) -> (ghost a: Array(T, n)) -> Eq(i64, Array.len(T, n, a), n)  // law: the run-time length is `n`
axiom Array.len_nonneg: (ghost T: Type) -> (ghost n: i64) -> (ghost a: Array(T, n)) -> Eq(Bool, 0 <= n, true)  // law: every array has `0 <= n`
axiom Array.get_irrel: (ghost T: Type) -> (ghost n: i64) -> (ghost a: Array(T, n)) -> (ghost i: i64) -> (ghost lo1: Eq(Bool, 0 <= i, true)) -> (ghost hi1: Eq(Bool, i < n, true)) -> (ghost lo2: Eq(Bool, 0 <= i, true)) -> (ghost hi2: Eq(Bool, i < n, true)) -> Eq(T, Array.get(T, n, a, i, lo1, hi1), Array.get(T, n, a, i, lo2, hi2))  // law: a read does not depend on the bound proofs
axiom Array.get_new: (ghost T: Type) -> (ghost n: i64) -> (ghost fill: T) -> (ghost nonneg: Eq(Bool, 0 <= n, true)) -> (ghost i: i64) -> (ghost lo: Eq(Bool, 0 <= i, true)) -> (ghost hi: Eq(Bool, i < n, true)) -> Eq(T, Array.get(T, n, Array.new(T, n, fill, nonneg), i, lo, hi), fill)  // law: a new array holds `fill` everywhere
axiom Array.get_set_same: (ghost T: Type) -> (ghost n: i64) -> (ghost a: Array(T, n)) -> (ghost i: i64) -> (ghost v: T) -> (ghost lo: Eq(Bool, 0 <= i, true)) -> (ghost hi: Eq(Bool, i < n, true)) -> (ghost lo2: Eq(Bool, 0 <= i, true)) -> (ghost hi2: Eq(Bool, i < n, true)) -> Eq(T, Array.get(T, n, Array.set(T, n, a, i, v, lo, hi), i, lo2, hi2), v)  // law: read back what was written
axiom Array.get_set_other: (ghost T: Type) -> (ghost n: i64) -> (ghost a: Array(T, n)) -> (ghost i: i64) -> (ghost v: T) -> (ghost lo: Eq(Bool, 0 <= i, true)) -> (ghost hi: Eq(Bool, i < n, true)) -> (ghost j: i64) -> (ghost lo2: Eq(Bool, 0 <= j, true)) -> (ghost hi2: Eq(Bool, j < n, true)) -> (ghost ne: Eq(Bool, i == j, false)) -> Eq(T, Array.get(T, n, Array.set(T, n, a, i, v, lo, hi), j, lo2, hi2), Array.get(T, n, a, j, lo2, hi2))  // law: other indices are unchanged
type Bytes(n: i64) : Own  // linear; `n` bytes, one byte of memory each
fn Bytes.new(n: i64, fill: i64, ghost nonneg: Eq(Bool, 0 <= n, true), ghost lo: Eq(Bool, 0 <= fill, true), ghost hi: Eq(Bool, fill < 256, true)) -> Bytes(n)  // `n` bytes `fill`
fn Bytes.len(ghost n: i64, ref b: Bytes(n)) -> i64  // the length, at run time
fn Bytes.get(ghost n: i64, ref b: Bytes(n), i: i64, ghost lo: Eq(Bool, 0 <= i, true), ghost hi: Eq(Bool, i < n, true)) -> i64  // byte `i`, as 0..255
fn Bytes.set(ghost n: i64, b: Bytes(n), i: i64, v: i64, ghost lo: Eq(Bool, 0 <= i, true), ghost hi: Eq(Bool, i < n, true), ghost vlo: Eq(Bool, 0 <= v, true), ghost vhi: Eq(Bool, v < 256, true)) -> Bytes(n)  // consumes `b`; byte `i` replaced
fn Bytes.drop(ghost n: i64, b: Bytes(n)) -> Unit  // frees the buffer
fn Bytes.to_str(ghost n: i64, b: Bytes(n)) -> Str  // the string with the bytes of `b`; no copy
axiom Bytes.len_is: (ghost n: i64) -> (ghost b: Bytes(n)) -> Eq(i64, Bytes.len(n, b), n)  // law: the run-time length is `n`
axiom Bytes.len_nonneg: (ghost n: i64) -> (ghost b: Bytes(n)) -> Eq(Bool, 0 <= n, true)  // law: every buffer has `0 <= n`
axiom Bytes.get_lo: (ghost n: i64) -> (ghost b: Bytes(n)) -> (ghost i: i64) -> (ghost lo: Eq(Bool, 0 <= i, true)) -> (ghost hi: Eq(Bool, i < n, true)) -> Eq(Bool, 0 <= Bytes.get(n, b, i, lo, hi), true)  // law: a byte is at least 0
axiom Bytes.get_hi: (ghost n: i64) -> (ghost b: Bytes(n)) -> (ghost i: i64) -> (ghost lo: Eq(Bool, 0 <= i, true)) -> (ghost hi: Eq(Bool, i < n, true)) -> Eq(Bool, Bytes.get(n, b, i, lo, hi) < 256, true)  // law: a byte is below 256
axiom Bytes.get_irrel: (ghost n: i64) -> (ghost b: Bytes(n)) -> (ghost i: i64) -> (ghost lo1: Eq(Bool, 0 <= i, true)) -> (ghost hi1: Eq(Bool, i < n, true)) -> (ghost lo2: Eq(Bool, 0 <= i, true)) -> (ghost hi2: Eq(Bool, i < n, true)) -> Eq(i64, Bytes.get(n, b, i, lo1, hi1), Bytes.get(n, b, i, lo2, hi2))  // law: a read does not depend on the bound proofs
axiom Bytes.get_new: (ghost n: i64) -> (ghost fill: i64) -> (ghost nonneg: Eq(Bool, 0 <= n, true)) -> (ghost flo: Eq(Bool, 0 <= fill, true)) -> (ghost fhi: Eq(Bool, fill < 256, true)) -> (ghost i: i64) -> (ghost lo: Eq(Bool, 0 <= i, true)) -> (ghost hi: Eq(Bool, i < n, true)) -> Eq(i64, Bytes.get(n, Bytes.new(n, fill, nonneg, flo, fhi), i, lo, hi), fill)  // law: a new buffer holds `fill` everywhere
axiom Bytes.get_set_same: (ghost n: i64) -> (ghost b: Bytes(n)) -> (ghost i: i64) -> (ghost v: i64) -> (ghost lo: Eq(Bool, 0 <= i, true)) -> (ghost hi: Eq(Bool, i < n, true)) -> (ghost vlo: Eq(Bool, 0 <= v, true)) -> (ghost vhi: Eq(Bool, v < 256, true)) -> (ghost lo2: Eq(Bool, 0 <= i, true)) -> (ghost hi2: Eq(Bool, i < n, true)) -> Eq(i64, Bytes.get(n, Bytes.set(n, b, i, v, lo, hi, vlo, vhi), i, lo2, hi2), v)  // law: read back what was written
axiom Bytes.get_set_other: (ghost n: i64) -> (ghost b: Bytes(n)) -> (ghost i: i64) -> (ghost v: i64) -> (ghost lo: Eq(Bool, 0 <= i, true)) -> (ghost hi: Eq(Bool, i < n, true)) -> (ghost vlo: Eq(Bool, 0 <= v, true)) -> (ghost vhi: Eq(Bool, v < 256, true)) -> (ghost j: i64) -> (ghost lo2: Eq(Bool, 0 <= j, true)) -> (ghost hi2: Eq(Bool, j < n, true)) -> (ghost ne: Eq(Bool, i == j, false)) -> Eq(i64, Bytes.get(n, Bytes.set(n, b, i, v, lo, hi, vlo, vhi), j, lo2, hi2), Bytes.get(n, b, j, lo2, hi2))  // law: other indices are unchanged
axiom Bytes.to_str_len: (ghost n: i64) -> (ghost b: Bytes(n)) -> Eq(i64, Str.len(Bytes.to_str(n, b)), n)  // law: the string has `n` bytes
axiom Bytes.to_str_byte: (ghost n: i64) -> (ghost b: Bytes(n)) -> (ghost i: i64) -> (ghost lo: Eq(Bool, 0 <= i, true)) -> (ghost hi: Eq(Bool, i < n, true)) -> (ghost lo2: Eq(Bool, 0 <= i, true)) -> (ghost hi2: Eq(Bool, i < Str.len(Bytes.to_str(n, b)), true)) -> Eq(i64, Str.byte(Bytes.to_str(n, b), i, lo2, hi2), Bytes.get(n, b, i, lo, hi))  // law: which are those of the buffer
type Str : Own  // linear string of bytes
fn Str.len(ref s: Str) -> i64  // length in bytes
fn Str.byte(ref s: Str, i: i64, ghost lo: Eq(Bool, 0 <= i, true), ghost hi: Eq(Bool, i < Str.len(s), true)) -> i64  // byte `i`, as 0..255
fn Str.push(s: Str, b: i64, ghost lo: Eq(Bool, 0 <= b, true), ghost hi: Eq(Bool, b < 256, true)) -> Str  // appends byte `b`
fn Str.concat(a: Str, ref b: Str) -> Str  // appends a copy of `b` to `a`
fn Str.eq(ref a: Str, ref b: Str) -> Bool  // byte equality
fn Str.clone(ref s: Str) -> Str  // a copy
fn Str.from_i64(n: i64) -> Str  // decimal text of `n`
fn Str.drop(s: Str) -> Unit  // frees the string
fn Str.to_bytes(s: Str) -> Bytes(Str.len(s))  // the buffer with the bytes of `s`; no copy
proc io.print_str(ref s: Str) -> Unit  // writes the bytes, no newline
axiom Str.len_nonneg: (ghost s: Str) -> Eq(Bool, 0 <= Str.len(s), true)  // law: a length is never negative
axiom Str.byte_lo: (ghost s: Str) -> (ghost i: i64) -> (ghost lo: Eq(Bool, 0 <= i, true)) -> (ghost hi: Eq(Bool, i < Str.len(s), true)) -> Eq(Bool, 0 <= Str.byte(s, i, lo, hi), true)  // law: a byte is at least 0
axiom Str.byte_hi: (ghost s: Str) -> (ghost i: i64) -> (ghost lo: Eq(Bool, 0 <= i, true)) -> (ghost hi: Eq(Bool, i < Str.len(s), true)) -> Eq(Bool, Str.byte(s, i, lo, hi) < 256, true)  // law: a byte is below 256
axiom Str.to_bytes_get: (ghost s: Str) -> (ghost i: i64) -> (ghost lo: Eq(Bool, 0 <= i, true)) -> (ghost hi: Eq(Bool, i < Str.len(s), true)) -> (ghost lo2: Eq(Bool, 0 <= i, true)) -> (ghost hi2: Eq(Bool, i < Str.len(s), true)) -> Eq(i64, Bytes.get(Str.len(s), Str.to_bytes(s), i, lo2, hi2), Str.byte(s, i, lo, hi))  // law: the buffer has the bytes of `s`
```

### The standard library (`std/std.vow`)

Built in: `std.*` needs no `import`, has no axioms, and the `std` prefix is reserved.

```text
type std.Empty  // the type with no values
fn std.absurd(ghost A: Type, e: std.Empty) -> A  // from an impossible value, anything
fn std.sym(ghost A: Type, ghost a: A, ghost b: A, ghost h: Eq(A, a, b)) -> Eq(A, b, a)  // symmetry of `Eq`
fn std.trans(ghost A: Type, ghost a: A, ghost b: A, ghost c: A, ghost h1: Eq(A, a, b), ghost h2: Eq(A, b, c)) -> Eq(A, a, c)  // transitivity of `Eq`
fn std.cong(ghost A: Type, ghost B: Type, ghost f: A -> B, ghost a: A, ghost b: A, ghost h: Eq(A, a, b)) -> Eq(B, f(a), f(b))  // apply `f` to both sides
fn std.subst(ghost A: Type, ghost P: A -> Type, ghost a: A, ghost b: A, ghost h: Eq(A, a, b), x: P(a)) -> P(b)  // turns `x : P(a)` into `P(b)`; runs at run time
fn std.not(b: Bool) -> Bool  // boolean not
fn std.and(a: Bool, b: Bool) -> Bool  // boolean and (both arguments evaluated)
fn std.or(a: Bool, b: Bool) -> Bool  // boolean or (both arguments evaluated)
fn std.le_refl(ghost a: i64) -> Eq(Bool, a <= a, true)  // `a <= a`
fn std.lt_trans(ghost a: i64, ghost b: i64, ghost c: i64, ghost h1: Eq(Bool, a < b, true), ghost h2: Eq(Bool, b < c, true)) -> Eq(Bool, a < c, true)  // transitivity of `<`
fn std.le_trans(ghost a: i64, ghost b: i64, ghost c: i64, ghost h1: Eq(Bool, a <= b, true), ghost h2: Eq(Bool, b <= c, true)) -> Eq(Bool, a <= c, true)  // transitivity of `<=`
fn std.lt_le(ghost a: i64, ghost b: i64, ghost h: Eq(Bool, a < b, true)) -> Eq(Bool, a <= b, true)  // `a < b` gives `a <= b`
fn std.not_lt(ghost a: i64, ghost b: i64, ghost h: Eq(Bool, a < b, false)) -> Eq(Bool, b <= a, true)  // not `a < b` gives `b <= a`
fn std.not_le(ghost a: i64, ghost b: i64, ghost h: Eq(Bool, a <= b, false)) -> Eq(Bool, b < a, true)  // not `a <= b` gives `b < a`
fn std.eq_true(ghost a: i64, ghost b: i64, ghost h: Eq(Bool, a == b, true)) -> Eq(i64, a, b)  // a true `==` test gives `Eq(i64, a, b)`
fn std.min(a: i64, b: i64) -> i64  // the smaller
fn std.max(a: i64, b: i64) -> i64  // the larger
fn std.abs(a: i64) -> i64  // the magnitude (`MIN` for `MIN`)
fn std.min_le_left(a: i64, b: i64) -> Eq(Bool, std.min(a, b) <= a, true)  // `min(a, b) <= a`
fn std.min_le_right(a: i64, b: i64) -> Eq(Bool, std.min(a, b) <= b, true)  // `min(a, b) <= b`
fn std.le_min(c: i64, a: i64, b: i64, ghost ha: Eq(Bool, c <= a, true), ghost hb: Eq(Bool, c <= b, true)) -> Eq(Bool, c <= std.min(a, b), true)  // below both, so below `min(a, b)`
fn std.le_max_left(a: i64, b: i64) -> Eq(Bool, a <= std.max(a, b), true)  // `a <= max(a, b)`
fn std.le_max_right(a: i64, b: i64) -> Eq(Bool, b <= std.max(a, b), true)  // `b <= max(a, b)`
fn std.abs_nonneg(a: i64, ghost h: Eq(Bool, a == -9223372036854775808, false)) -> Eq(Bool, 0 <= std.abs(a), true)  // not negative, but for `MIN`
fn std.push_i64(s: Str, n: i64) -> Str  // appends the decimal text of `n`
fn std.push_newline(s: Str) -> Str  // appends a newline
proc std.print_line(s: Str) -> Unit  // prints `s` and a newline, frees `s`
```

### Declarations and expressions

`x?` optional, `x*` repeated, `,*` comma-separated (trailing comma allowed).

```text
file     := import* decl*                         import := "import" STRING ";"
decl     := "type" NAME ("(" param,* ")")? (":" ("Type" ("(" INT ")")? | "Own"))? "{" ctor,* "}"
          | "export"? ("fn" | "proc") NAME "(" param,* ")" "->" expr ("decreases" expr)? block
          | "extern" "proc" NAME "(" param,* ")" "->" expr "=" STRING STRING ";"
          | "axiom" NAME ":" expr ";"
ctor     := NAME ("(" param,+ ")")?              param := ("ghost" | "ref")? NAME ":" expr
expr     := INT | STRING | "true" | "false" | NAME | expr "(" expr,* ")" | "(" expr ")"
          | expr OP expr | "-" expr | "?" | "auto" | "Type" ("(" INT ")")? | "Own"
          | block | match | if | loop | "continue" "(" expr,* ")" | "break" "(" expr ")"
          | "fn" "(" param,+ ")" "=>" expr                              // lambda
          | "(" "ghost"? NAME ":" expr ")" "->" expr | expr "->" expr   // function types
block    := "{" stmt* expr "}"
stmt     := "ghost"? "let" NAME (":" expr)? "=" expr ";" | expr ";"
match    := "match" expr ("as" NAME)? ("with" NAME)? ("returns" expr)? "{" arm,* "}"
arm      := (CTOR | "true" | "false") ("(" NAME,+ ")")? "=>" expr
if       := "if" expr ("with" NAME)? block "else" (block | if)        // `else` is required
loop     := "loop" "(" ("ghost"? NAME ":" expr "=" expr),* ")" "->" expr block
```

`NAME` may be dotted for globals (`P.mk`); `_` is a binder that cannot be used. Patterns
do not nest and there is no wildcard arm. `decreases` is for `fn` only. Integer literals
may use `_` (`1_000_000`); comments are `//`. `ref` is only for parameters of `fn`, `proc`
and `extern`. Lambdas and partial application are for
types and proofs: a closure at run time does not build (E3004 and other E3xxx).
There are no statements other than these, no `while`/`for`, `return`, `struct` or mutation.
