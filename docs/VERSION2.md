# Version 2: design contract

What version 2 adds, how each part must behave, and which decisions are fixed. It is
written for the people and agents building it. When a part is finished, its rules move to
`LANGUAGE.md` and `AGENT_GUIDE.md`, and this file keeps only what is still open.

## Principles that every part keeps

1. **No new trust without a reason.** Surface conveniences are elaborated by the parser or
   the kernel into the core terms that exist, so the second checker and lowering do not
   change. A new core term, a new law (axiom) in `std/` or a new solver rule needs a written
   justification next to it and tests that attack it.
2. **Nothing unproved at run time.** Indices, divisors and ranges are proved, not checked.
   What only the outside world decides (a read may fail, a file may be short) is a value the
   program must match on.
3. **Effects are `proc`s.** A `fn` stays pure and total. Anything whose result can differ
   between two runs is a `proc`, so it can never appear in a type.
4. **The same program means the same thing on every target**, optimised or not. The reference
   interpreter defines it. Every new IR operation comes with its interpreter case, both
   native emitters, Wasm, the validator, and random differential tests.
5. **Explicit, one way to write it.** No overloading, no implicit conversions, no hidden
   control flow, no hidden allocation.
6. **Cost is measured.** A part that touches code generation runs `bench/run.py --quick`
   before and after, and says what changed.

## Standard library modules (done)

`std/builtins.vow` and `std/std.vow` are always loaded. Everything else is a module:
`import "std/fs.vow";` loads `std/fs.vow` from inside the compiler (`STD_MODULES` in
`crates/cli/src/lib.rs`). A module `NAME.vow` declares only `NAME` and `NAME.*`, may contain
`builtin` declarations, and imports only other modules. Its axioms count as library laws.

## A. Floating point

- `f64` is a builtin type of sort `Type(0)`: IEEE 754 binary64, round to nearest even.
  Literals are written with a decimal point and digits on both sides, with an optional
  exponent: `1.0`, `2.5e-3`. There is no conversion from an integer literal.
- Operators have their own spelling, since nothing is overloaded: `+.` `-.` `*.` `/.` and
  `<.` `<=.` `>.` `>=.` `==.`; unary minus on a float literal is part of the literal, and
  `f64.neg(x)` negates. The named forms are `f64.add`, `f64.sub`, `f64.mul`, `f64.div`,
  `f64.lt`, `f64.le`, `f64.eq`. Also `f64.sqrt`, `f64.abs`, `f64.floor`, `f64.ceil`,
  `f64.trunc`, `f64.round` (to nearest, ties to even), `f64.min`, `f64.max` (as Wasm:
  NaN if either is), `f64.from_i64` (rounds), `f64.to_i64` (truncates; saturates out of
  range; NaN gives 0), `f64.to_bits`, `f64.from_bits`. Division needs no proof.
- **NaN.** All NaNs are one value. `f64.to_bits` gives `0x7ff8000000000000` for every NaN,
  and nothing else can tell two NaNs apart, so results do not depend on the target.
- **In the kernel** the operations never reduce, not even on literals, and `auto` knows
  nothing about them: a float is opaque to proofs. Two literals are definitionally equal
  exactly when their (canonical) bits are. `f64.eq` gives no `Eq(f64, ..)`: `0.0 ==. -0.0` is
  true and they are different values.
- `Array(f64, n)` stores 8 bytes an element. `f64` may be a parameter or result of `extern`
  and `export`, as a Wasm `f64`.
- Printing and parsing are written in Vow: `std/float.vow` has the shortest decimal that
  reads back as the same value, a fixed number of decimals, and an exact parser.
  `std/math.vow` has `exp`, `log`, `pow`, `sin`, `cos`, `tan`, `atan`, `atan2` and their like,
  with a stated error bound.
- IR: `Ty::F64`, `Expr::F64(bits)` and primitives named `F*`. The optimising x86-64 backend
  keeps floats in SSE2 registers through the register allocator; a float in a loop must
  not travel through memory or general registers.

## B. Input and output

- **IR.** One operation, `Sys { op, args }`, where `op` comes from one table (name, Linux
  number, which arguments are addresses, how many bytes behind each address may be read or
  written). The result is an `i64`: the value, or minus the Linux error number. Natively it is
  the system call. In Wasm it is one import, `vow.sys`, with the Linux numbers, which
  `web/vow.js` implements in Node over `node:fs` and in a browser with what makes sense
  there (standard output, the clock, random bytes) and `-ENOSYS` for the rest. The interpreter
  runs it against an in-memory world that tests can set up.
- **Builtins** are one typed `proc` per operation; there is no general system call, since that
  could break memory safety. Every address comes from a `Bytes` or `Str` the caller owns or
  borrows, every length is proved to fit, and a call that writes to a buffer consumes it and
  returns it with the count, together with the proof that the count fits.
- **Handles are linear.** An open file, socket or listener is a value of sort `Own` that must be
  closed exactly once. Closing twice, using after closing and forgetting to close do not
  compile.
- **Errors are values.** Operations return a data type with an `ok` and an `error(code)`
  constructor. `std/io.vow` names the common codes and gives their text. Short reads and
  writes, `EINTR` and `SIGPIPE` are handled in the library, not left to the program.
- Modules: `std/io.vow` (standard input and output, buffered readers and writers, whole
  input, line by line), `std/fs.vow` (read and write whole files, open, append, metadata,
  directories, rename, remove), `std/env.vow` (arguments and environment variables),
  `std/time.vow` (wall clock, monotonic clock, sleep), `std/random.vow` (system random bytes,
  and a seeded generator that is a pure `fn`), `std/net.vow` (TCP listen, accept, connect,
  read, write, shutdown, timeouts; UDP; IPv4 and IPv6; names looked up through
  `/etc/hosts` and DNS), `std/text.vow` (searching, splitting, trimming, parsing integers).
- Later parts: `std/http.vow` (server and client, HTTP/1.1), `std/json.vow`. TLS is out of
  scope: put a proxy in front.
- `vow run FILE -- ARG...` passes arguments. `print` output is buffered when it goes to a file
  or pipe, and always flushed at exit and before the program can block or fail.

## C. Types that scale to real programs

- **`Type(0)` below `Own`.** Where a parameter is declared `ghost T: Own`, an argument of sort
  `Type(0)` is accepted. Code generic over `Own` uses each value exactly once, which is
  always allowed for a value that may be copied. Nothing else is cumulative. This makes one
  `Vec` serve `i64` and `Str`.
- **Linear type parameters at run time.** `E3016` goes away: a function or type with
  `T: Own` is instantiated per type argument like any other, for non-recursive and
  recursive linear types.
- **Containers of linear values.** `std/vec.vow`: `vec.Vec(T: Own) : Own`, a growable array with
  `new`, `len`, `push`, `pop`, `swap` (put one value in, get the old one out), `at`
  (borrow, below), `truncate`-like operations only through a function that disposes of an
  element, and `free`, which demands a proof that the length is 0. Lengths are exposed
  through `vec.len`, a pure function that proofs can mention, with laws like those of `Array`.
- **Borrowing an element.** A `ref` argument may be a *place*: a variable, or a builtin
  marked as a projection applied to a place, such as `vec.at(T, v, i, lo, hi)`. The whole
  chain is borrowed from its root variable for that call. A `match` on a place borrows it.
  A projection cannot appear anywhere else at run time, so no reference can outlive a call.
- **Functions as arguments.** A parameter of function type that is not `ghost` may be used at
  run time when every call passes a named function or a lambda. Lowering makes one
  instance per function, and passes what a lambda captures as extra arguments. There are no
  function pointers, no closures on the heap and no indirect calls. A lambda captures only
  values that may be copied. A function value cannot be returned or stored at run time.
  A `proc` may take a parameter of a type written `proc(x: A) -> B`, for callbacks with effects.
- **Field access.** `x.f` where `x` is a local variable (a path that names a visible global
  still means the global) and its type has one constructor with a field `f`. It is
  elaborated to a `match`, also in types and proofs, so ghost fields (invariants) can be named.
  On a linear or borrowed `x` it borrows, and only fields that may be copied can be read
  at run time.
- `std/map.vow` (hash map with `Str` or `i64` keys and any `Own` value), `std/list.vow`,
  `std/sort.vow` (sorting with a comparison function; the result is proved to be a
  permutation and ordered where the comparison is), `std/box.vow`.

## D. Packages and tools

- A package is a directory with `vow.pkg`: a small declarative file (name, version, the
  dependencies and where each comes from: a relative path, or a git address with a commit).
  `vow.lock` records the commit and a SHA-256 of the contents of every dependency, direct
  or not. A build never uses the network and stops when contents do not match the lock.
- `import "pkg:NAME/file.vow";` refers to a file of dependency `NAME`. Every global that
  package `NAME` declares is called `NAME` or `NAME.*`, which is checked, not renamed. A file may
  import only from its package's direct dependencies. Two versions of one package in a
  program are an error that names both paths to it.
- `vow add`, `vow fetch` (the only commands that use the network, through `git`), `vow new`.
- `vow test FILE...`: every `proc test.NAME() -> Bool` of the files is built and run natively,
  each in its own process with a time limit; text or `--json`. `vow fmt`: one canonical layout,
  comments kept, meaning unchanged (checked by comparing the parsed trees), idempotent.

## E. The Wasm optimiser

- `--target wasm` goes through the same middle end as x86-64: the SSA graph of `mir.rs` and the
  passes of `mopt.rs`, then a new emitter that rebuilds structured control flow from the
  dominator tree, keeps values in locals and on the operand stack, and shares locals
  between values that are not live together.
- Target differences are options of the passes, not copies of them: Wasm has no
  high-half multiplication, no flags, no complex addressing, but has `i64.rem_s`, `br_table`
  and `select`.
- The module interface does not change. `--no-opt` keeps the plain emitter.
- The goal is to be level with C compiled to Wasm by clang -O2, and ahead of JavaScript in
  every benchmark. Report time with and without the start of the engine.

## F. Threads (after A to C)

- `par let x = f(..), y = g(..);` runs calls at the same time and waits for all of them.
  Its meaning is exactly that of the same `let`s in order, and it may be compiled that way
  (Wasm does). Core terms represent it as those `let`s with a mark, so the kernel's rules do
  not change.
- The ownership checker makes races impossible: a later call may not mention an earlier
  result, and a variable that one call borrows may not be consumed by another. Borrowed
  data is only read, and everything else has one owner.
- Only the order of effects of different branches is unspecified.
- Natively: a pool with one worker per processor, started at the first `par`; a branch that no
  worker has taken is run by the caller, so splitting too finely costs little. Each worker
  has its own free lists; blocks may be freed by another thread. A program without `par`
  has none of this code.
- `spawn f(..);` starts a call whose arguments are all owned and whose result is `Unit`, with no
  join: a server's connection handler. `std/chan.vow`: channels of `Own` values.

## G. Vector instructions (after A)

- Loops are vectorised by the compiler. There is no aliasing to rule out (every array has one
  owner) and no bounds check in the way, so the usual obstacles are gone. Reductions,
  element-wise maps, conditional updates and strided loads in inner loops are the targets.
  Results are bit for bit those of the scalar loop: float reductions are not reordered.
- Narrow storage: `I32s(n)`, `I16s(n)` and `F32s(n)`, shaped like `Bytes(n)`: a value is an `i64`
  (or `f64`) with a proof that it fits, and its laws give the range back.
- SSE2 always; AVX2 chosen at run time by the program. Wasm uses `simd128`, on by default.

## H. User interfaces and the web (after B and C)

- One program, both sides: `std/html.vow` builds a tree of elements as an ordinary linear
  value. The same `view` function renders to text on a server and to a live page in a browser.
- The browser side is `init`, `update`, `view` over a linear state: `web/vow-ui.js` keeps the
  state handle, sends events as messages, and applies the difference between two views.
  `export` gains linear parameters and results (passed as one handle) and strings from the host.
- Effects such as HTTP requests are values returned by `update`, whose results come back as
  messages.

## I. Writing it with less text (after C)

- Precedence: `*` over `+` and `-`, over comparisons, over `&&`, over `||`; `!` for `not`.
  `&&` and `||` are `if`s, and a hypothesis from `if a && b with h` gives `auto` both facts.
- `let C(x, y) = e;` for a type with one constructor; `_` as an arm for all remaining
  constructors; nested patterns; integer literal patterns with a `_` arm.
- `auto` normalises polynomials modulo 2^64, so equalities between products of unknowns are
  proved, and reasons with a proved bound of each factor.

## Diagnostic codes

Reserved so that parts built at the same time do not collide: A `E0007`-`E0009`,
`E2040`-`E2049`, `E2640`-`E2649`, `E3020`-`E3024`; B `E3025`-`E3029`, `E4050`-`E4059`; C
`E1016`-`E1029`, `E2050`-`E2079`, `E2510`-`E2529`, `E2650`-`E2679`, `E3030`-`E3049`; D
`E4010`-`E4049`; F `E2530`-`E2539`, `E3050`-`E3054`; H `E3055`-`E3069`; I `E0110`-`E0129`,
`E2080`-`E2098`.
