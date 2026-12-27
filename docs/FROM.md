# Coming from another language

How the things you know are written in Vow, and which are missing. Each table can be read alone. This program has most of what is in them:

```vow
import "std/vec.vow";
import "std/text.vow";

// A type with one form, and functions that the compiler writes for it.
type Item : Own { item(name: Str, price: i64) } derive (free)

// Errors are forms of the result. `?` passes `none` on.
type Price { ok(cents: i64), none, negative }

fn read_price(ref s: Str) -> Price {
  let n = text.parse_i64(s)?;
  if n < 0 { Price.negative } else { Price.ok(n) }
}

// `ref` borrows. The body of a loop gives the value after `with` for the next round.
proc total(ref items: vec.Vec(Item)) -> i64 {
  for x in items with sum: i64 = 0 { sum + x.price }
}

proc main() {
  let items = vec.push(vec.new(Item), Item.item("tea", 350));
  let items = match read_price("120") {
    ok(n) => vec.push(items, Item.item("salt", n)),
    _ => items,
  };
  vec.each(items, proc(i, ref x) => print_line($"{i}. {x.name}"));
  print_line(total(items));
  vec.free_all(items, Item.free);
}
// prints: 0. tea
// prints: 1. salt
// prints: 470
```

## Rust

| | In Rust | In Vow |
|---|---|---|
| Borrow | `fn f(s: &str)`, `f(&s)` | `fn f(ref s: Str)`, `f(s)`; there are no lifetimes: `-> ref Str` or `-> ref(s) Str` says of which arguments the result is a part |
| Change in place | `v.push(x);` with `&mut` | `let v = vec.push(v, x);`: the function takes the value and gives it back |
| Free | `Drop`, at the end of the scope | `Str.drop(s)`, `vec.free_all(v, Item.free)`; the compiler finds what you forget |
| Index | `v[i]`, which panics | `v[i]`, which needs a proof of `0 <= i && i < vec.len(v)`; there is no test at run time |
| Loop | `while i < n { i += 1; }` | `loop (i: i64 = 0) -> Unit where 0 <= i { if i < n { continue(i + 1) } else { break(Unit.unit) } }` |
| For each | `for x in &v { .. }`, `for i in 0..n { .. }` | `for x in v { .. }`, `for i in 0..n { .. }`; in a `fn` `vec.fold(v, 0, fn(sum, ref x) => ..)` |
| Update | `P { x: 1, ..p }` | `p with { x = 1 }` |
| Constant | `const N: i64 = 5;`, `static PRIMES: [i64; 3] = [2, 3, 5];` | `const N: i64 = 5;`, `const PRIMES: vec.Table(i64, _) = [2, 3, 5];`, whose length is counted |
| Number in a range | `struct Month(u8)` with a private field and `new` | `type Month = i64 where 1 <= self && self <= 12` |
| Enum | `enum Shape { Dot, Circle(i64) }` | `type Shape { dot, circle(r: i64) }`; in an expression `Shape.circle(3)`, in a pattern `circle(r)` |
| Errors | `Result<T, E>`, `?`, `From` | a type with `ok` or `some`, and `?`; the result type needs forms with the same names, and nothing is converted |
| Early return | `let Some(n) = x else { return 0 };` | `let some(n) = x else { none => 0 };` |
| Trait | `trait Rank { fn le(&self, o: &Self) -> bool; }`, `impl Rank for Seat`, `T: Rank` | `interface Rank(T: Own) { fn le(ref a: T, ref b: T) -> Bool; law ..; }`, `instance Rank(Seat) { .. }`, `where T: Rank`; its laws are proved |
| Derive | `#[derive(Clone, PartialEq, Debug)]` | `derive (clone, eq, show)` after the type; also `free`, `cmp`, `hash`, `json`, `gen`, `cli` and [your own](DERIVE.md) |
| Format | `format!("{a}: {}", n + 1)` | `$"{a}: {n + 1}"` |
| Threads | `thread::scope`, `mpsc`, `Arc<Mutex<T>>` | `par let a = f(), b = g();`, `std/chan.vow`, `shared.Cell` |
| Closure in a field | `Box<dyn Fn(A) -> B>` | `fun.Proc(A, B)` in `std/fun.vow` |
| Property tests | `proptest! { fn f(n in ..) { .. } }` | `proc test.f(n: i64) -> Bool { .. }` |
| Commands | `cargo test`, `cargo fmt`, `cargo add` | `vow test`, `vow fmt`, `vow add` |

Missing: assignment and `let mut`, methods, iterators (`for` reads any type with `len` and `at`), `dyn Trait`, macros, `async`, `unsafe`, operators on other integers than `i64`, a package registry (a
dependency is a directory or a git commit). A sum that does not fit ends the program in every build, unless `vow.pkg` says `overflow prove` or `overflow wrap`. Memory leaks only through a channel or a stored function that contains itself.

## Python

| | In Python | In Vow |
|---|---|---|
| Function | `def add(a, b): return a + b` | `fn add(a: i64, b: i64) -> i64 { a + b }`; the last expression is the result |
| Variable | `n += 1` | `let n = n + 1;`, or a variable of a `loop` |
| Loop | `for x in xs:`, `for i in range(n):` | `for x in xs { .. }`, `for i in 0..n { .. }`; with a value from round to round `for x in xs with sum: i64 = 0 { sum + x }` |
| Number | `7 // 2`, `7 % 2`, `0.5 * x` | `i64.div(7, 2)`, `i64.rem(7, 2)`, `0.5 *. x`; an `i64` has 64 bits, `std/bigint.vow` has more |
| Text | `f"{name}: {n}"`, `a == b`, `s[0]` | `$"{name}: {n}"`, `a == b`, `s[0]`, which is a byte as a number |
| List | `[1, 2]`, `xs.append(3)`, `xs[-1]` | `vec.push(vec.push(vec.new(i64), 1), 2)`, `vec.push(xs, 3)`, `xs[vec.len(xs) - 1]` inside of an `if` that says there is one |
| Dictionary | `d[k] = v`, `d.get(k, 0)` | `let d = map.set(d, k, v);`, `map.get(d, k, 0)`; keys are texts, or numbers with `std/intmap.vow` |
| Nothing | `None` | a form of the type, such as `option.Option.none()` |
| Errors | `raise`, `try` | forms of the result type; `?` passes them on |
| Class | `@dataclass class P: x: int` | `type P { p(x: i64) }`, then `a.x`; `derive (free, clone, eq, show, json)` writes the usual functions |
| File | `with open(p) as f:` | `fs.read(p)` gives a text or an error; an open file that is not closed is an error of the compiler |
| Arguments, JSON | `argparse`, `json.loads(s)` | `std/args.vow`, `json.read(s, T.from_json)`, which checks the form |
| Threads | `ThreadPoolExecutor(4).map(f, xs)` | `task.all(n, 4, proc(i) => ..)`; threads use all processors |
| Tests | `pytest`, `hypothesis`, `mock.patch` | `vow test`, tests with parameters, `provide` ([Tests](TESTING.md#time-files-and-chance)) |
| Tools | `pip`, `black`, `mypy` | `vow add`, `vow fmt`, `vow check` |

Missing: classes, exceptions, comprehensions, generators, default values of arguments (`f(a, count = 3)` names one, and it stays at its place), an interactive prompt (the
[playground](https://xnetcat.github.io/vow/play/) comes closest), calls of Python, and anything like NumPy. C is called with `extern "C"` ([FFI](FFI.md)). Memory is freed by you; the compiler finds what you forget.

## TypeScript

| | In TypeScript | In Vow |
|---|---|---|
| Function | `const add = (a: number, b: number) => a + b` | `fn add(a: i64, b: i64) -> i64 { a + b }` |
| Number | `number` | `i64` for whole numbers, `f64` with operators of its own: `1.5 +. 2.0` |
| Text | `` `${name}: ${n}` ``, `s.length` | `$"{name}: {n}"`, `Str.len(s)` in bytes; the text is usually UTF-8 |
| Variable | `count += 1` | `let count = count + 1;`, or a variable of a `loop` |
| Constant | `const LIMIT = 10`, `const DAYS = ["Mon", "Tue"]` | `const LIMIT: i64 = 10;`, `const DAYS: vec.Table(Str, _) = ["Mon", "Tue"];` outside of functions |
| Object | `{ x: 1, y: 2 }`, `p.x` | `type Point { point(x: i64, y: i64) }`, `Point.point(1, 2)`, `p.x` |
| Union | `{ kind: "circle", r } \| { kind: "dot" }` | `type Shape { circle(r: i64), dot }`; `match` needs an arm for each |
| Missing | `undefined`, `xs[10]` | a form of the type; `xs[10]` is not accepted until 10 is known to be in range |
| Errors | `throw`, `try` | forms of the result type; `?` passes them on |
| Request | `await fetch(url)` | `http.fetch(url, http.limits())` waits; in a page `ui.fetch` brings the answer as a message |
| At once | `Promise.all([f(), g()])` | `par let a = f(), b = g();` |
| Component | `useReducer`, JSX | `init`, `update` and `view` ([A page](WEB.md)) |
| JSON | `JSON.parse(s) as T` | `derive (json)` and `json.read(s, T.from_json)`, which checks the form |
| Tests | `vitest`, `fast-check`, `vi.mock` | `vow test`, tests with parameters, `provide` |
| Tools | `npm`, `prettier`, `tsc` | `vow add`, `vow fmt`, `vow check` |

Missing: assignment, classes, exceptions, `return`, `any` and casts, npm packages. A page can call JavaScript declared with `extern proc`. Memory is freed by you; the
compiler finds what you forget.

## Go

| | In Go | In Vow |
|---|---|---|
| Thread | `go f(x)` | `spawn f(x);`, or `par let` when you wait for the results |
| Channel | `ch <- x`, `x, ok := <-ch`, `close(ch)` | `chan.put(tx, x)`, `match chan.recv(rx) { got(x) => .., closed => .. }`, `chan.close(tx)`; each end has one owner |
| Lock | `mu.Lock()`, `defer mu.Unlock()` | `shared.use(cell, x, proc(s, x) => ..)`; the value can only be reached through the cell |
| Group, context | `errgroup`, `context.WithTimeout` | `task.all_ok`, `task.new_for(ns)` |
| Errors | `v, err := f(); if err != nil { return err }` | `let v = f()?;` |
| Clean up | `defer f.Close()` | `io.close(f)` on every way out; the compiler finds the one you forget |
| Struct | `type P struct { X int }` | `type P { p(x: i64) }` |
| Interface | `type Clock interface { Now() time.Time }` | `service Clock { now() -> i64 = real_now }`, `needs Clock`, `provide`; for a function over many types `interface` |
| Slice, map | `append(s, x)`, `m[k]` | `vec.push(s, x)`, `map.get(m, k, 0)` |
| Loop | `for i := 0; i < n; i++` | `for i in 0..n { .. }`, or a `loop` with `i` as its variable |
| Server | `http.ListenAndServe` | `http.serve(listener, threads, http.limits(), answer)` |
| Parts of HTTP | `http.ServeContent`, `http.Cookie`, `mime/multipart` | `std/content.vow`, `std/cookie.vow`, `std/multipart.vow` |
| Tests | `go test -race`, `-fuzz` | a data race does not compile; tests with parameters |
| Tools | `go mod`, `gofmt` | `vow.pkg` with a commit for each dependency, `vow fmt` |

Missing: a garbage collector, methods, reflection, `select` over several channels, operators on other integers than `i64`. C is called with `extern "C"`. Threads are those of the system: thousands of them, not a
hundred thousand.

## C

| | In C | In Vow |
|---|---|---|
| Memory | `malloc`, `free` | `Array.new(n, 0)`, `Array.drop(a)`; freeing twice, too late or never does not compile |
| Index | `a[i]` | `a[i]`, which needs a proof that `i` is in range; there is no test at run time |
| Table | `static const int t[] = {2, 3, 5};` | `const T: vec.Table(i64, _) = [2, 3, 5];` |
| Pointer to read | `const T *p` | a `ref` parameter, which cannot be kept |
| Pointer to write | `T *p` | the function takes the value and gives it back; an array is changed in place |
| Struct, tagged union | `struct`, `enum` with `union` | `type Shape { dot, circle(r: i64) }` |
| `NULL` | `if (!p)` | a form of the type |
| Text | `char *` that ends with 0 | `Str`, which knows its length and may hold any byte |
| Narrow arrays | `uint8_t b[n]`, `int32_t w[n]` | `Bytes(n)`, `I32s(n)` |
| Overflow | undefined when signed | ends the program; `+%`, `-%`, `*%` wrap around |
| Errors | `errno`, `strerror` | the result has the code, `io.message(code)` the words |
| Threads | `pthread_create` | `par let`, `spawn`; a data race does not compile |
| Vectors | `_mm256_add_epi32` | `std/simd.vow`, `std/simd32.vow`; the same on each processor |
| Bits | `x >> 3`, `x & 7` | `i64.shr_u(x, 3)`, `i64.and(x, 7)` |
| Build | `make`, `#include` | `vow build main.vow`, `import` |

A program calls the C library and others with `extern "C"`, and `vow build --emit` makes a library for C ([FFI](FFI.md)).

Missing: inline assembly, pointer arithmetic, arithmetic on other integers than `i64` (`u64` has functions), calls of C on Windows. The compiler finds what valgrind and
the sanitizers find, except an overflow that only makes a number wrong ([Safety](../bench/safety/README.md)).

## Blood

Blood is close to Vow in many ways: ownership without lifetimes, services that a test can replace, property tests, a compiler with a guide in it. The largest difference
is that Vow proves an index and a divisor where Blood traps at run time.

| | In Blood | In Vow |
|---|---|---|
| Borrow, give away | `f(x)`, `f(move x)` | `f(x)` for both; the parameter says `ref` or not |
| Change in place | `fn f(mut v: Vec<u64>)`, `f(mut v)` | `let v = f(v);` |
| Free | by itself; `linear` types by hand | by hand; the compiler finds what you forget |
| Variable | `n = n + 1` | `let n = n + 1;` |
| Loop | `loop (i: u64 = 0) { if i > n { break i } continue(i + 1) }` | `loop (i: i64 = 0) -> i64 { if i > n { break(i) } else { continue(i + 1) } }` |
| Overflow | traps, unless `@overflow(wrap)` | ends the program, unless proved to fit; `+%`, `-%`, `*%` wrap around |
| Refined type | `type Percent = u64 where self <= 100`, which traps | `type Percent { percent(n: i64) where 0 <= n && n <= 100 }`, which is proved |
| Errors | `fails { E }`, `fail`, `catch`, `??` | forms of the result type, `?`, `option.or(x, other)` |
| Services | `needs { std.sys.Clock }`, `provide { std.sys.Clock.Fixed }` | `needs time.Clock`, `provide time.Clock = fake.clock(c) { .. }` |
| Text | `"$name: ${p.n}"` | `$"{name}: {p.n}"` |
| Derive | `@derive(Eq, Show)`, `@derive(std.Json)`, `@derive(cli.Command)` | `derive (eq, show, json, cli)` after the type; `@rename("x")`, `@omit_empty`, `@default(5)` and others behind a field; [your own](DERIVE.md) in a file that is imported |
| Tasks | `scope`, `fork`, `all`, `race`, `with_timeout` | `par let`, `task.all`, `task.race`, `task.new_for(ns)` |
| Tests | `test "name" (seed: u64, mut random: std.Tape) { assert .. }` | `proc test.name(n: i64) -> Bool { .. }`; the values are made from the types |
| Names | `namespace shop.cart`, no imports | `import "cart.vow";`, names such as `cart.total` |

Missing: assignment, methods, operators on other integers than `i64`, `defer`, and on Windows, windows and calls of C. SQL is in the library ([Databases](DATABASES.md)). The [benchmarks](../bench/RESULTS.md) compare Vow with C and Rust,
not with Blood.
