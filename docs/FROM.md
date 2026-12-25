# Coming from another language

What you know, what it is here, and what there is not. Each table can be read alone.

## Python

Vow is further away from Python than its short programs look: every value has a type, nothing changes after it is made, and you free memory yourself, with
the compiler watching.

| In Python | In Vow |
|---|---|
| `int`, as large as you like | `i64`, up to about nine quintillion; then it goes round. `std/bigint.vow` has numbers of any size |
| `float` | `f64`, with operators of its own: `1.5 +. 2.0` |
| `str`, `f"{name}: {n}"` | `Str`, `$"{name}: {n}"`. A `Str` is a row of bytes, and `s[0]` is a number |
| `count += 1` | `let count = count + 1;`, or a variable of a `loop` |
| `list` | `vec.Vec(T)`; all elements have the same type |
| `dict`, `set` | `map.Map(V)` and `set.Set` for text as keys, `std/intmap.vow` and `std/intset.vow` for numbers |
| `for x in xs`, `for i in range(n)` | `for x in xs { .. }`, `for i in 0..n { .. }`, with a value from round to round: `for x in xs with sum: i64 = 0 { sum + x }` |
| `xs[10]`, an `IndexError` | not accepted until 10 is known to be in the list. There is no `xs[-1]` |
| `None` | a type with a form for "nothing", such as `option.Option` |
| `raise`, `try` | the result says what went wrong; `?` passes it on |
| `with open(p) as f` | a file that is not closed on some way through the program is an error |
| `@dataclass` | `type`, and behind it `derive (free, clone, eq, show, json)` |
| `isinstance(x, Circle)` | `match` |
| `threading`, `multiprocessing` | `par let` and `spawn`, which use all processors |
| `pytest`, `hypothesis` | `vow test`; a test with a parameter gets 200 values |
| `mock.patch`, `freezegun` | `needs` and `provide` ([Tests](TESTING.md#time-files-and-chance)) |
| `pip`, `venv`, `black`, `mypy` | `vow add`, `vow fmt`; each package has its own dependencies, and types are always checked |

There are no classes, no exceptions, no comprehensions, no generators, no arguments with a name or a default, and nothing like NumPy or pandas. There is no
interactive prompt; the [playground](https://xnetcat.github.io/vow/play/) comes closest. A program cannot call Python or C.

## TypeScript

The largest difference is not the types. Nothing changes after it is made, and memory is freed by you, with the compiler watching.

| In TypeScript | In Vow |
|---|---|
| `number` | `i64` for whole numbers, `f64` for others, with operators of its own: `1.5 +. 2.0` |
| `string`, `` `${name}: ${n}` `` | `Str`, `$"{name}: {n}"`. A `Str` is a row of bytes, usually UTF-8, and its length is in bytes |
| `count += 1` | `let count = count + 1;`, or a variable of a `loop` |
| `{ x: number, y: number }` | `type Point { point(x: i64, y: i64) }`, then `p.x` |
| `{ kind: "circle", .. } \| { kind: "dot" }` | `type Shape { circle(r: i64), dot }`, and `match` has to have an answer for each |
| `xs[10]`, which may be `undefined` | not accepted until 10 is known to be in range |
| `null`, `undefined` | a type with a form for "nothing", such as `option.Option` |
| `throw`, `try` | the result says what went wrong; `?` passes it on |
| `await fetch(url)` | in a program `http.fetch` waits; in a page `ui.fetch` brings the answer as a message |
| `Promise.all([f(), g()])` | `par let a = f(), b = g();` |
| a component with state | `init`, `update` and `view` ([A page](WEB.md)) |
| `JSON.parse(s) as T` | `derive (json)`, which looks whether the text really has that form |
| `vitest`, `fast-check`, `vi.mock` | `vow test`; tests with parameters; `needs` and `provide` |
| `npm`, `prettier` | `vow add`, `vow fmt` |

There is no `any` and no cast. There are no classes, no exceptions, no `return` in the middle, and no npm packages. A page can call a JavaScript
function that is declared with `extern proc`.

## Rust

Vow has ownership, `match` and no garbage collector, and it looks a little like Rust. Do not trust the look: there is no assignment, and the
compiler asks for proofs where Rust tests when the program runs.

| In Rust | In Vow |
|---|---|
| `v[i]` stops the program when `i` is too large | it is not accepted until `i` is known to be in range; then there is no test |
| `&T` | a `ref` parameter. It can only be read, and not kept or returned, so there are no lifetimes |
| `&mut T` | the function takes the value and gives it back: `let v = vec.push(v, x);` |
| `Drop` | you free it yourself, and forgetting it is an error: `Str.drop(s)`, `vec.free_all(..)` |
| a leak by `mem::forget` or a cycle of `Rc` | possible only with a channel or a stored function that contains itself |
| `for x in &v`, `for i in 0..n` | `for x in v { .. }`, `for i in 0..n { .. }`; `auto` knows `0 <= i` and `i < n` in it |
| `let mut`, `while` | `loop` with variables that get new values by `continue(..)` |
| `P { x: 1, ..p }` | `p with { x = 1 }` |
| `struct Month(u8)` with a private field and `new` | `type Month = i64 where 1 <= self && self <= 12` |
| `Option`, `Result`, `?` | types like these, also of your own, and `?`. It converts nothing: both types name the failure in the same way |
| `#[derive(Clone, PartialEq, Debug)]` | `derive (clone, eq, show)` after the type; also `free`, `cmp`, `hash`, `json`, `gen` |
| a closure in a field | `fun.Proc` in `std/fun.vow`. Lambdas can be passed to a function without it |
| `thread::scope`, `mpsc`, `Arc<Mutex<T>>` | `par let`, `std/chan.vow`, `shared.Cell` |
| `proptest`; a trait for the sake of a mock | tests with parameters; `needs` and `provide` |
| overflow stops a debug build | overflow goes round, always |
| `std::simd` | `std/simd.vow`, `std/simd32.vow` |
| `cargo`, `rustfmt` | `vow build`, `vow test`, `vow add`, `vow fmt` |

There are no traits and no methods, no integers but `i64`, no macros, no `async`, no `unsafe`, no way to call C from native code, and
no registry of packages: a dependency is a directory or a commit in a git repository.

## Go

Threads and errors will feel familiar. What is new is that the compiler does not let you ignore an error, share a value, or forget to close a file.

| In Go | In Vow |
|---|---|
| `go f(x)` | `spawn f(x);`, or `par let` when you wait for the results |
| channels | `std/chan.vow`: the ends are values with one owner each |
| `sync.Mutex` | `shared.Cell`: the value can only be reached through it |
| `go test -race` | not needed: a program with a data race is not accepted |
| `v, err := f()` | one result that is either a value or an error, taken apart by `match` |
| `if err != nil { return err }` | `?` |
| `defer f.Close()` | a file that is not closed on some way through the code is an error |
| `nil` | a type with a form for "nothing" |
| `s[i]` stops the program | it is not accepted until `i` is known to be in range |
| slices, maps | `vec.Vec(T)`; `map.Map(V)` for text as keys, `std/intmap.vow` for numbers |
| an interface, so that a test can use a fake | `service`, `needs` and `provide` |
| `net/http` | `std/http.vow`: HTTP/1.1, with TLS 1.3 |
| `go test`, `go test -fuzz` | `vow test`, and tests with parameters |
| `go mod`, `gofmt` | `vow.pkg` with a commit for each dependency, `vow fmt` |
| a static executable | on Linux, too |

There are no interfaces and no methods, no garbage collector, no `select` over several channels, no reflection, and no integers but `i64`. Threads are
threads of the system, not goroutines: a hundred thousand of them are too many.

## C

You keep the control over memory, and lose the ways to get it wrong.

| In C | In Vow |
|---|---|
| `malloc`, `free` | a value has one owner and is freed once. Freeing it twice, using it afterwards or forgetting it is an error |
| `a[i]` out of range | not accepted; there is no test in the finished program either |
| a pointer to look at something | a `ref` parameter, which cannot be kept |
| a pointer to change something | the function takes the value and gives it back; an array is changed in place |
| `struct`, `union` with a tag | a `type` with one form or several |
| `NULL` | a type with a form for "nothing" |
| `char *` that ends with 0 | `Str`, which knows its length and may contain any byte |
| `uint8_t b[n]`, `int32_t b[n]` | `Bytes(n)`, `I32s(n)` |
| signed overflow is undefined | it goes round |
| `errno` | the result has the code; `io.message(code)` has the words |
| `pthread_create`, a data race | `par let`, `spawn`; a data race is not accepted |
| `_mm_cmpeq_epi8` and the like | `std/simd.vow`: vectors with names, the same on each processor |
| valgrind, the sanitizers | the compiler finds these mistakes, except an overflow of numbers ([Safety](../bench/safety/README.md)) |
| `#include`, `make` | `import`; `vow build` finds the files itself |

There is no way to call a C library from native code, no inline assembly, no integers but `i64` in calculations, no pointer arithmetic, and
no Windows. How fast it is compared to C: [Benchmarks](../bench/RESULTS.md).
