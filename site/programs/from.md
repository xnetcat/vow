# Coming from another language

What you know, what it is here, and what there is not. Each table can be read alone.

## Rust

Vow has ownership, `match` and no garbage collector, and it looks a little like Rust. Do not trust the look: there is no assignment, and the
compiler asks for proofs where Rust tests at run time.

| In Rust | In Vow |
|---|---|
| `v[i]` stops the program when `i` is too large | it is not accepted until `i` is known to be in range; then there is no test |
| `&T` | a `ref` parameter. It can only be read, and not kept or returned, so there are no lifetimes |
| `&mut T` | the function takes the value and gives it back: `let v = vec.push(T, v, x);` |
| `Drop` | you free it yourself, and forgetting it is an error: `Str.drop(s)`, `vec.free_all(..)` |
| `let mut`, `while`, `for` | `loop` with variables that get new values by `continue(..)` |
| `Option`, `Result`, `?` | types like these, and `let some(n) = e else { none => .. };` |
| `#[derive(Clone, PartialEq, Debug)]` | `derive (clone, eq, show)` after the type; also `free`, `cmp`, `hash`, `json` |
| a closure in a field | `fun.Proc` in `std/fun.vow`. Lambdas can be passed down without it |
| `thread::scope`, `mpsc`, `Arc<Mutex<T>>` | `par let`, `std/chan.vow`, `shared.Cell` |
| overflow stops a debug build | overflow wraps around, always |
| `cargo`, `rustfmt` | `vow build`, `vow test`, `vow add`, `vow fmt` |

There are no traits and no methods, no integers but `i64`, no macros, no `async`, no `unsafe`, no way to call C from native code, and
no registry of packages: a dependency is a directory or a commit in a git repository.

## TypeScript

The largest difference is not the types. Nothing changes after it is made, and memory is freed by you, with the compiler watching.

| In TypeScript | In Vow |
|---|---|
| `number` | `i64` for whole numbers, `f64` for others, with operators of its own: `1.5 +. 2.0` |
| `string` | `Str`: bytes, usually UTF-8. Its length is in bytes |
| `{ x: number, y: number }` | `type Point { point(x: i64, y: i64) }`, then `p.x` |
| `{ kind: "circle", .. } \| { kind: "dot" }` | `type Shape { circle(r: i64), dot }`, and `match` has to have an answer for each |
| `null`, `undefined` | a type with a form for "nothing", such as `option.Option` |
| `throw`, `try` | the result says what went wrong, and you look at it before you use it |
| `count += 1` | `let count = count + 1;`, or a variable of a `loop` |
| the garbage collector | each value has one owner; one that is forgotten or used twice is an error |
| `await fetch(url)` | in a program `http.fetch` waits; in a page `ui.fetch` brings the answer as a message |
| a component with state | `init`, `update` and `view` ([Pages](../../docs/WEB.md)) |
| `JSON.parse(s) as T` | `derive (json)`, which looks whether the text really has that form |
| `npm`, `vitest`, `prettier` | `vow add`, `vow test`, `vow fmt` |

There is no `any` and no cast, there are no classes, no exceptions, no early `return`, and no npm packages. A page can call a JavaScript
function that is declared with `extern proc`.

## Go

Threads and errors will feel familiar. What is new is that the compiler does not let you ignore an error, share a value, or forget to close a file.

| In Go | In Vow |
|---|---|
| `go f(x)` | `spawn f(x);`, or `par let` when you wait for the results |
| channels | `std/chan.vow`: the ends are values with one owner each |
| `sync.Mutex` | `shared.Cell`: the value can only be reached through it |
| `go test -race` | not needed: a program with a data race is not accepted |
| `v, err := f()` | one result that is either a value or an error, taken apart by `match` |
| `defer f.Close()` | a file that is not closed on some way through the code is an error |
| `nil` | a type with a form for "nothing" |
| `s[i]` panics | it is not accepted until `i` is known to be in range |
| slices, maps | `vec.Vec(T)`, `map.Map(V)` |
| `net/http` | `std/http.vow`: HTTP/1.1 with TLS 1.3 |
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
| signed overflow is undefined | it wraps around |
| `errno` | the result has the code; `io.message(code)` has the words |
| `pthread_create`, a data race | `par let`, `spawn`; a data race is not accepted |
| `#include`, `make` | `import`; `vow build` finds the files itself |

There is no way to call a C library from native code, no inline assembly, no integers but `i64` in calculations, no pointer arithmetic, and
no Windows. How fast it is compared to C: [Benchmarks](../../bench/RESULTS.md).
