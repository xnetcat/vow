# Vow language reference

Vow is a programming language written by AI agents. Every program is checked by a small
dependent type theory before it is compiled, and proofs are ordinary terms of that theory.
The compiler emits WebAssembly modules and executables for Linux, macOS and Windows on x86-64 and ARM64 and for FreeBSD on x86-64
directly, with no external toolchain. There is no garbage collector.

This document is the contract between the parser, the checkers and the backends. To learn to
write programs, read [`AGENT_GUIDE.md`](AGENT_GUIDE.md) first. Longer material on one area has its
own document:

| Document | What it has |
|---|---|
| [`LIBRARY.md`](LIBRARY.md) | containers and sorting, text and packed data, numbers and dates, programs |
| [`IO.md`](IO.md) | files, streams, time, random numbers, the network, HTTP |
| [`DATABASES.md`](DATABASES.md) | SQL, SQLite, PostgreSQL, checked queries, Redis, a store of keys and values |
| [`FLOATS.md`](FLOATS.md) | `f64`, its text and its functions |
| [`THREADS.md`](THREADS.md) | `par let`, `spawn`, channels, `std/shared.vow`, `std/par.vow`, servers, stopping and groups (`std/task.vow`), and why they are sound; tests in every order of the threads |
| [`VECTORS.md`](VECTORS.md) | which loops become vector loops, arrays of narrow numbers |
| [`WEB.md`](WEB.md) | pages in the browser, JSON, the server's part |
| [`FFI.md`](FFI.md) | calling C: libraries of the system, structs, handles, calls back, Objective-C; libraries for C, Rust, Python and Swift |
| [`UI.md`](UI.md) | interfaces from controls, and tests of them |
| [`TERMINAL.md`](TERMINAL.md) | starting programs, questions of a script, programs that fill the terminal |
| [`internals/`](internals/) | how threads share the runtime, the vector pass, the Wasm emitter, speed of the library, functions behind type variables |

The declarations of the builtins and `std/std.vow` are listed at the [end](#reference-every-operator-builtin-and-form).

Contents: [1 design rules](#1-design-rules), [2 lexical structure](#2-lexical-structure),
[3 grammar](#3-grammar), [4 modules and packages](#4-modules-and-packages),
[5 types](#5-types), [6 terms and typing](#6-terms-and-typing),
[7 ownership](#7-ownership), [8 proofs](#8-proofs),
[9 runtime and targets](#9-runtime-and-targets), [10 tools](#10-tools),
[11 diagnostics](#11-diagnostics), [12 what the language does not have](#12-what-the-language-does-not-have).

## 1. Design rules

1. **What is not written follows from what is.** There are no
   implicit conversions, no macros and no unification. The type of a `let` is that of its value.
   A call may leave out proofs, which `auto` finds (3.6), and first arguments that the types of the
   others say (3.7). Whether it does is counted, and each is read off one type: there is no search,
   and nothing depends on what else a program declares. The function of an operator is that of the type of its first operand (5.14).
2. **One meaning for each text.** A short form (3.7) stands for one longer text and is the same core
   term. `vow fmt` has one layout, `vow expand` writes the long text.
3. **Proofs are data.** A precondition is an argument whose type is a proposition. A
   postcondition is a field of the result. `ghost` marks what exists only at check time.
4. **Two kinds of function.** `fn` is total and pure and may be used in types and proofs.
   `proc` may loop forever and do input and output, and exists only at run time.
5. **Nothing unproved at run time.** Indices, divisors and ranges are proved, not checked. What
   only the outside world decides is a value the program must match on.
6. **The same program means the same on every target**, optimised or not, while its stack and
   memory last (9.5). The reference interpreter (`crates/backend`) defines it.
7. **Errors are for machines.** Every diagnostic has a stable code, a source span, and the
   expected and actual types in normal form. A hole `?` prints its goal and context.

## 2. Lexical structure

- Source files are UTF-8, without a byte order mark. Comments run from `//` to the end of the line.
- A line ends with a line feed, or with a carriage return and a line feed. A carriage return alone is `E0001`: many editors show it as
  the end of a line. So are the characters that an editor or a terminal does not show, but that change what it shows, in comments and strings too:
  every control character but a tab, U+2028, U+2029, U+202a to U+202e and U+2066 to U+2069. A string writes them as an escape, `\r`, `\x1b` or `\u{202e}`.
- Identifiers: `[A-Za-z_][A-Za-z0-9_]*`. `_` alone is a binder that can never be referenced.
- Integer literals: decimal digits, or hexadecimal ones after `0x`, optionally with `_` between
  digits: `1_000_000`, `0xff`. Range that of `i64`, so the largest is `0x7fff_ffff_ffff_ffff`.
- Byte literals `'a'`, `'\n'`: the number of one byte. A character of more than one byte, `'é'` or
  `'\u{e9}'`, is `E0116`.
- Float literals have digits on both sides of the point and an optional exponent: `1.0`,
  `2.5e-3`. `1.`, `.5` and `1e3` are errors.
- String literals `"..."` are on one line. `r"..."` and `r#"..."#`, with as many `#` on both sides as the text
  needs, are one without escapes. `"""` starts a string of several lines, which are those after it: the closing `"""`
  stands on a line of its own, and what is before it on that line is taken off the front of each other one (`E0120`). The line feed before the
  closing quotes is not a part of the string. `r"""` is the same without escapes. The escapes are `\n \t \r \0 \\ \"`, `\xHH` (two hex
  digits, one byte) and `\u{H..}` (one to six hex digits), which stands for the character with that
  number. No character has a number above `10ffff` or from `d800` to `dfff` (`E0006`). A character
  stands for its UTF-8 bytes.
- A text with values, `$"..{e}.."`, is on one line, too (3.7). In it `{{` and `}}` are braces.
- Keywords: `type fn proc axiom builtin extern export import ghost ref let match with as returns
  if else loop continue break auto decreases true false Type Own`. `par` and `spawn` are words
  with a meaning only where 3.2 puts them, so are `for` and `in`, `derive` is one only after a type and `where` only after
  what its conditions belong to (3.1).
- Punctuation: `( ) [ ] { } , ; : . -> => = == != < <= > >= + - * +% -% *% ! && || ? ` and the float operators
  `+. -. *. /. ==. !=. <. <=. >. >=.`, and `..` `..=` in a range. `@` starts an option of a type (3.1).

## 3. Grammar

`x?` is optional, `x*` repeated, `x,*` a comma-separated list with an optional trailing comma.

### 3.1 Files and declarations

```text
file     := import* (decl | group)*
import   := "import" STRING ";"
decl     := type_decl | fn_decl | const_decl | service_decl | interface_decl | instance_decl | axiom_decl
              | extern_decl | builtin_decl | bench_decl
group    := "rec" "{" (("export"? "proc" ..)+ | ("export"? "fn" ..)+) "}"          each member as in fn_decl
type_decl    := "type" path params? (":" sort)? "{" ctor,* "}" option* derive?
              | "type" path params? (":" sort)? "=" expr "where" condition ";"? option* derive?      a refinement, 5.11
derive       := "derive" "(" path,+ ")"
option       := "@" path ("(" expr,* ")")?                    for a word of `derive`, 5.8; also behind the type of a param of a ctor
ctor         := IDENT ("(" param,+ ")")? option* ("where" condition)?
sort         := "Type" ("(" INT ")")? | "Own"
fn_decl      := ("export" | "compile")? "fn" path "(" param,* ")" "->" lent? expr where? ("decreases" expr)? block
              | "export"? "proc" path "(" param,* ")" ("->" lent? expr)? where? ("needs" need,+)? ends? block
ends         := "ends" ("by" expr)? | "forever"      whether a proc ends, 5.12
const_decl   := "const" path ":" expr "=" expr ";"      the value of a constant, in which "[" expr,* "]" is a list, 3.7
service_decl := "service" path params? "{" op,* "}"
op           := IDENT "(" param,* ")" ("->" expr)? ("where" condition)? ("=" path)?
interface_decl := "interface" path "(" param ")" bounds? "{" member* "}"
member       := ("fn" | "law") IDENT "(" param,+ ")" "->" expr where? (block | ";")
instance_decl := "instance" path "(" path params? ","? ")" bounds? "{" given* "}"
given        := ("fn" | "law") IDENT "(" IDENT,+ ")" ("decreases" expr)? block
bounds       := "where" (IDENT ":" path),+      in the `where` of a `fn` or `proc` too, 5.14
need         := path ("(" expr,+ ")")?
axiom_decl   := "axiom" path ":" expr ";"
extern_decl  := "extern" "proc" path "(" param,* ")" ("->" expr)? "=" STRING STRING ";"
              | "extern" "\"C\"" "proc" path "(" param,* ")" ("->" expr)? where? "=" STRING STRING ";"
              | "extern" "\"C\"" "type" path ("{" ctor "}" | ";")
builtin_decl := "builtin" ("fn" | "proc") path "(" param,* ")" ("->" lent? expr)? where? ";"
              | "builtin" "type" path params? ":" sort ";"
lent         := "ref" ("(" IDENT,+ ")")?                 the result is a part of these parameters, 7.5
bench_decl   := "bench" STRING block
where        := "where" condition,+
condition    := (IDENT ":")? expr
params       := "(" param,+ ")"
param        := ("ghost" | "ref")? IDENT ":" expr ("by" PATH)?     -- `by` in a `fn`, `proc` or `type`: 5.14
path         := IDENT ("." IDENT)*
```

Only a `proc` may leave out its result type, and `decreases` is allowed on a `fn` only. `ref` is allowed on a parameter of a `fn`, `proc`, `extern`
or `builtin`, of a lambda and of a function type, and on a loop variable (7.5), not on a constructor field.
`builtin` declarations are accepted only in the standard library (`E1012`). `rec`, `derive`, `where`, `service`, `interface`, `instance`, `law`, `const`, `needs`, `bench`,
`compile`, `ends`, `by` and `forever` are words with a meaning only where the grammar has them; elsewhere they are names. A group is described in 5.9, a service in 5.10, `where` in 3.7,
`ends` in 5.12, an interface in 5.14, `bench` in chapter 10.

### 3.2 Expressions

```text
expr     := "(" param,+ ")" "->" expr              // dependent function type
          | "proc" "(" param,+ ")" ("->" expr)? ("where" condition)?
          | "proc" "(" binder,+ ")" "=>" expr
          | binary ("->" expr)?                    // operators (3.3); plain function type
unary    := ("-" | "!") unary | postfix
postfix  := primary ( "(" arg,* ")" | "." IDENT | "[" expr "]" | "with" "{" (IDENT "=" expr),+ "}"
          | "?" )*                                 // this "?" without a space before it
arg      := (IDENT "=")? expr                      // with the name of its parameter (3.7)
primary  := INT | FLOAT | BYTE | STRING | TEXT | "true" | "false" | path | "Type" ("(" INT ")")?
          | "Own" | "?" | "auto" | "(" expr ")" | block | match | if | loop | for | lambda | provide
          | "continue" "(" arg,* ")" | "break" "(" expr? ")"
lambda   := "fn" "(" binder,+ ")" "=>" expr
binder   := ("ghost" | "ref")? IDENT (":" expr)?
block    := "{" stmt* expr? "}"
stmt     := "ghost"? "let" IDENT (":" expr)? "=" expr ";"
          | "let" IDENT "(" pattern,* ")" "=" expr ("else" "{" arm,* "}")? ";"
          | "par" "let" IDENT (":" expr)? "=" expr ("," IDENT (":" expr)? "=" expr)+ ";"
          | "spawn" expr ";"
          | expr ";"
match    := "match" "ref"? expr ("as" IDENT)? ("with" IDENT)? ("returns" expr)? "{" arm,* "}"
arm      := pattern "=>" expr
if       := "if" expr ("with" IDENT)? block ("else" (block | if))?
provide  := "provide" (need "{" given,* "}" | need "=" path ("(" expr,* ")")?),+ block
given    := IDENT "(" IDENT,* ")" "=>" expr
loop     := "loop" "(" loop_var,* ")" "->" expr where? ("ends" "by" expr | "forever")? block
for      := "for" IDENT "in" (sum (".." | "..=") sum | sum) ("with" IDENT ":" expr "=" expr)? where? block    // 6.6
loop_var := "ref"? IDENT ":" expr "=" expr | "ghost" IDENT ":" expr ("=" expr)?
```

A `(` starts a dependent function type exactly when it is followed by `ghost IDENT :`,
`ref IDENT :` or `IDENT :`. An `if`, `match`, `loop`, `for`, `provide` or block that is a statement needs no `;`, and
an arm that ends with `}` no `,`. What stands behind the `}` still belongs to the statement if it can: in `if a { f } else { g } (x);` the `(` calls the value,
and `- 1` behind a block subtracts. Write the `;` where that is not meant. `provide` is a word with a meaning only before a name (5.10). A `?` directly behind an
expression belongs to it (6.9); any other is a hole (6.8). `TEXT` is a text with values (3.7). The types of all binders of a
lambda may be left out where a function type is expected (3.7).

### 3.3 Operators

From the loosest to the tightest:

| Operators | Meaning |
|---|---|
| `a \|\| b` | `match a { true => true, false => b }`: `b` runs only when `a` is false |
| `a && b` | `match a { true => b, false => false }`: `b` runs only when `a` is true |
| `==` `!=` `<` `<=` `>` `>=`, and `==.` `!=.` `<.` `<=.` `>.` `>=.` for `f64`; `in` | one comparison between two sums, or a sum in a range or a string (3.7) |
| `+` `-`, `+%` `-%`, `+.` `-.` | |
| `*`, `*%`, `*.` `/.` | |
| `!a`, `-a` | |

- Each arm of `&&` and `||` binds the equation of its match, so `auto` in `b` knows that `a` is
  true, or false. `a && b && c` groups to the right, sums and products to the left. `!a` is a
  match with the constants `false` and `true`.
- Comparisons do not chain or mix: `a < b < c` is `E0102` and `a == b < c` is `E0101`.
- The `i64` operators are the builtins: `a +% b` is `i64.add(a, b)`, `a -% b` is `i64.sub`,
  `a *% b` is `i64.mul`, and `a + b`, `a - b`, `a * b` are the same functions with a proof or a test that the result fits (5.13). `==` `<` `<=` are `i64.eq` `i64.lt` `i64.le`, `a > b` is `i64.lt(b, a)`,
  `a >= b` is `i64.le(b, a)`, `-a` is `0 - a` or a negative literal. `a != b` is
  `!(a == b)`. For values of other types `==` is their function for it (3.7), and `+` `-` `*` `<` `<=` `>` `>=` are those of
  their instances (5.14). Division has no operator: it needs a proof (`i64.div`, `i64.rem`).
- The `f64` operators are `f64.add` and so on ([`FLOATS.md`](FLOATS.md)). Mixing operators
  of `i64` and `f64` is a type error. `E0101` is also what two operators without
  an order give.
- `if c with h` for a `c` made with these operators is one `if`, and `h` a proof of
  `Eq(Bool, c, true)` or `Eq(Bool, c, false)`.

### 3.4 Patterns

```text
pattern := "_" | IDENT | IDENT "(" pattern,* ")" | "true" | "false" | "-"? INT | BYTE | STRING
```

- The first arm that matches is taken. In an arm, a name alone is a constructor; inside another
  pattern, a name is a variable and a constructor without fields is written `nil()`. A pattern
  names a constructor without its type (`E0110`).
- `_` as the last arm stands for all constructors without an arm. It is an error when it would
  lose a field that must be used (`E2081`), and when there is no constructor left (`E2080`).
- `other => ..` as the last arm, with a name that is new and that the arm uses, does the same and gives the
  whole value that name. So it can stand for constructors with owned fields. A name of a constructor of the type is
  `E1102` there, if each arm before it is a constructor with variables. Beside a nested pattern it is the value: `match s { server(0, p) => p, server => server.port }`. An arm whose body does not mention the name is one for a constructor, so a misspelled one is found.
- A nested pattern is translated into matches one inside the other. Text that would be needed
  twice is checked twice, up to a limit (`E0115`, `E2082`). An arm that nothing reaches is `E0112`.
  An arm `_` or `other` is checked once for each constructor that it stands for. Matches inside such arms multiply: eight in each
  other, each with three constructors left, are 6,561 copies of the innermost body and too many (`E2082`). A function for the body
  of an arm ends that.
- A constant is not a pattern: its name there would be a new variable, which every value matches, so it is `E0128`. Write the value, or
  `if x == NOT_FOUND`. A constructor with the name of a constant can be an arm.
- A match on numbers or strings ends with `_` (`E0113`). An arm for a number binds nothing, but
  `auto` knows in it that the value is that number, and in the later arms that it is not; for
  strings the test is `Str.eq`. `as`, `with` and `returns` are only for a match without nested
  patterns, numbers and strings (`E0114`).
- A pattern may leave out the last fields of a constructor when they are ghost and each is a
  proof: its type is a condition (3.7), an equation `Eq(A, a, b)`, a function whose result is a proof, or a data
  type with one constructor whose fields are all proofs. The kernel gives such a field the name
  `_`: `auto` still uses it when it is a fact (3.6). A ghost number says more than that something
  holds, and keeps its place in the pattern.
- A variable of a pattern that is not used and has the name of a constructor without fields of
  that type is `E2083`: `cons(x, nil)` would match every list. Only patterns in the program count: a field `left: Way`
  may be read and replaced when `Way` has a constructor `left`.
- `let C(x, y) = e;` is for a type with one constructor. With more,
  `let C(x, y) = e else { arms };` has an arm for each other constructor (one without fields is
  written `let ok() = e else ..`). Such an arm is the value of the whole block, like a `return`
  out of it: it consumes what the rest of the block would have consumed.

```vow
type Shape { dot, line(a: i64, b: i64), circle(r: i64) }

fn size(s: Shape) -> i64 {
  match s {
    line(0, y) => y,
    circle(r) => r,
    _ => 0,
  }
}

fn word(ref w: Str) -> i64 { match w { "one" => 1, "two" => 2, _ => 0 } }

fn length(s: Shape) -> i64 {
  let line(a, b) = s else { dot => 0, circle(r) => r + r };
  b - a
}

// prints: 7
// prints: 2
// prints: 6
proc main() {
  print_line(size(Shape.line(0, 7)));
  print_line(word("two"));
  print_line(length(Shape.circle(3)));
}
```

### 3.5 Names

- A single identifier refers to the innermost local binder of that name, otherwise to a global.
- A dotted path `a.b` can be a global with that name, or the field `b` of `a` (6.4). A function, a type, a constructor or a law with the
  name `a.b` comes first, so `vec.len(v)` is a call beside a variable `vec`, too. A constant `a.b` comes last: a variable or a
  constant `a` hides it, and `a.b` is its field. So a new constant never changes what a function that has such a variable means. Two constants `a.b`
  and `a.b.c` exclude each other (`E1003`).
- Constructors are referred to as `TypeName.ctor` in expressions and by their bare name in
  patterns. `true` and `false` are the constructors of `Bool`; they are written bare.
- A `fn` or `proc` with no parameters is called as `f()`; a bare `f` is an error. A constructor
  with no fields is written without parentheses.
- Declarations are checked in order. A `fn` or `proc` may refer to itself, and the members of a group (5.9) to
  each other in their bodies; everything else refers to what is declared before it. So `ring.len` is the field of the parameter `ring`
  before the declaration of a function `ring.len` and in its signature, and that function in its body and behind it. In the
  fields of a type `T`, `T.c` is the field `c` of a field `T` also if the type has a constructor `c`.

### 3.6 Special forms and sugar

These are parsed as calls and must be fully applied:

| Form | Meaning |
|---|---|
| `Eq(A, a, b)` | the proposition that `a` and `b` of type `A` are equal |
| `refl(A, a)` | the proof of `Eq(A, a, a)` |
| `Eq.elim(A, a, b, P, h, d)` | equality elimination (5.4) |

- `e;` in a block is `let _ = e;`. A block that ends with a statement has the value `Unit.unit`,
  and `if` without `else` has `else {}`.
- **Proc calls inside expressions** are moved into a fresh `let` placed immediately before the
  enclosing sequence point, in left-to-right order. Sequence points are a block statement, a
  block's final expression, a `match` arm body and a `proc` body. So `fib(n - 1) + fib(n - 2)`
  means `let t0 = fib(n - 1); let t1 = fib(n - 2); t0 + t1`. A block, `match` or `if` that
  contains a proc call and is itself nested in an expression is moved as a whole, so
  `f({ p(); 1 }, q())` runs `p` before `q`. Nothing moves out of a `match` arm or an `if` branch.
  A `loop` is treated the same way. A proc call may not appear in a `ghost let`, a type, a
  lambda written with `fn`, the body of a `fn`, or an argument of `Eq`, `refl` or the first five
  of `Eq.elim` (`E1010`).
- **Facts left out.** The *facts* of a declaration are its last parameters that are ghost and
  whose types are conditions (3.7), or written `Eq(Bool, ..)` or `Eq(i64, ..)`, where these names
  mean the builtins. A call of a `fn`, `proc`, `extern`, `axiom` or constructor with `n` parameters, `k` of them
  facts, whose only argument list has at least `n - k` arguments, is the call with all `n`; each
  missing one is `auto`. The same holds for `continue` and the variables of its loop, and a ghost
  loop variable without `= e` starts as `auto`. This is decided from the declaration and the
  number of arguments, before types: such a call is never a function that waits for its proofs,
  which is written `fn(ghost p: ..) => f(a, p)`. A call with a second argument list, and a call of
  a local variable, leave nothing out.

```vow
type Slice(n: i64) { slice(from: i64, len: i64) where ok: 0 <= from && 0 <= len && len <= n - from }

// `s.ok` is known, because `s.from` and `s.len` are read. The bounds proofs are left out.
fn last(n: i64, ref a: Array(i64, n), s: Slice(n)) -> i64 {
  if s.len == 0 { -1 } else { a[s.from + s.len - 1] }
}

// prints: 7
proc main() {
  let a = Array.set(Array.new(4, 0), 2, 7);
  print_line(last(a, Slice.slice(1, 2)));
  Array.drop(a);
}
```

- A variable bound by a `let` whose value contains a proc call or a loop is opaque; every other
  `let` is *transparent*: the checkers expand it.

### 3.7 Short forms

Each of these stands for a longer text and is the same core term, with the same hash. The parser
or the kernel completes it before anything is checked, so the ownership checker, the second checker
and the backends see no difference. `vow expand FILE` prints the declarations of a file in full,
`vow fmt --light FILE` writes it short (10). Both ways of writing stay valid.

```vow
type Month { month(value: i64) where 1 <= value && value <= 12 }

fn book(ghost n: i64, seats: Array(i64, n), at: i64) -> Array(i64, n) where 0 <= at, at < n {
  Array.set(seats, at, 1)
}

// The same, in full.
fn book_in_full(
  ghost n: i64, seats: Array(i64, n), at: i64
) -> Array(i64, n) where lo: 0 <= at, hi: at < n {
  Array.set(i64, n, seats, at, 1, lo, hi)
}

// prints: seat 12: 1, seat 13: 0
proc main() {
  let seats = book(Array.new(40, 0), 12);
  print_line($"seat 12: {seats[12]}, seat 13: {seats[13]}");
  Array.drop(seats);
}
```

**Conditions.** Where a type is expected, an expression `e` that is written as a condition is the
proposition `Eq(Bool, e, true)`: `ghost ok: 0 <= at`, `fn f_nonneg(x: i64) -> 0 <= f(x)`. A
condition is a comparison, `&&`, `||`, `!`, `true` or `false`, a call of a function that is declared
with the result `Bool`, or a variable declared as a `Bool`; none of these could be a type. Any other
expression is the type it always was. People see a proposition in this form, too, and
`Eq(Bool, e, false)` as `not e`: in diagnostics and in what an editor shows. `--json` always has the
type in full.

**`where`.** Conditions after the result type of a `fn` or `proc`, of an operation of a service (5.10) and
of a proc type, and after the fields of a constructor, are ghost parameters or fields, the last ones; after the result type of a
`loop` they are ghost variables of the loop, whose first proof is `auto`. `where lo: 0 <= at` gives
one the name `lo`. One without a name is called `_`: `auto` uses it, and nothing else in the program
can mention it, so `x._` is `E1002`. A constructor, an operation and a proc type have one condition, which `&&` can
join from several, because a comma goes on with the next constructor, operation or parameter (`E1072`); the
others have a list. What stands there has to be a condition or an equation (`E1071`). `decreases`
and `needs` come after `where`. An `extern proc` has none: the host does not know what was proved.

**First arguments.** A call may leave out all of the first arguments that follow from the others, or
none of them. Of a declaration with `n` parameters, let `k` be the number of its facts (3.6). Its
first `m` parameters *follow* when each is shown by the type of a parameter after the `m`-th that is no fact, or, if it is
ghost, by the result type. A type shows the variable that it is, what is shown by an argument of a data type or a builtin
type, by the type or a side of an `Eq`, and by a parameter or the result of a function type: `n` in `Array(T, n)`, but not in
`Array(T, 2 * n)`, `i < n` or `f(n)` with a `fn f`. A `fn` that is another name for a type which shows all its parameters, such as
`fn map.Map(V: Own) -> Own { table.Table(Str, V) }`, shows them, too. `m` is the largest such number, and every parameter that is a type is
among the first `m`; if there is none, `m` is 0. The parameters of a type count as ghost ones of its constructors, and the
type itself leaves nothing out. This is read from the text of the declaration; what `needs`
adds (5.10) does not count. A call with one argument list of `g` arguments

- is the call in full, or without some facts (3.6), when `n - k <= g`,
- leaves out the first `m`, too, when `n - m - k <= g <= n - m`,
- is what it is without this rule otherwise: a function that waits for the rest, or an error.

The first line wins where both fit, so who gives the proofs of a call gives all its arguments. A
call whose first argument is a type, for a parameter that is a type, is never short. For any other
function with arguments that follow, one that waits for the rest is written `fn(b) => size(3, b)`.
`Option.none()`, with brackets, is a short call; `Option.none` alone is a function. A call of a local
variable, and one with a second argument list, leave nothing out.

The kernel then reads each argument off *one* type: that of the first given argument whose parameter
mentions it, or, when there is none, the type that the call is expected to have. An expected type with a refinement in it (5.11)
comes before the arguments: `Array.new(3, 100)` is an `Array(Month, 3)` where one is expected. This is plain
matching, with nothing tried and taken back, and the call is checked with what was found like any
other. `E2070` says what does not follow, and how the call is written in full. It also refuses two
arguments that would be right but hide something: one that is owned, which the call would take
without a word, and one that exists at run time and whose value calls a function. With
`size(n: i64, b: Box(n))` and `make(n: i64) -> Box(n)`, the call `size(make(slow(k)))` would compute
`slow(k)` twice. Fields, arithmetic, variables and functions are fine: `ordmap.get(m, k, 0)` takes the comparison off the type of `m`.

A lambda that is passed to a function may leave out the types of its parameters when the arguments
before it say them, `vec.fold(v, 0, fn(sum, ref x) => sum + x)`; `ghost` and `ref` stay (`E2071`).

**Names of arguments.** `draw(x = 3, y = 4)` is `draw(3, 4)`. A name says which parameter an argument is for, and is compared with the
declaration: any other name than that of the parameter at this place is `E0126`, which says the right one. It moves no argument and
leaves none out, so a call reads the same for who does not know the declaration, and the arguments are computed as they
are written. Each argument of the first list may have one, those with a name and those without in any order: types, facts and fields of a constructor, too, and in a
`continue` the variables of the loop. A parameter without a name, `_`, has none, nor has one of a function that is a value (5.5).

There are no default values. A default would be a value of the call that is not written there, a change of it would change calls without a word, and a
call with fewer arguments already means that these follow from the others or are proved. A record of them does it: `Options.new() with { width = 80 }`.
An argument that the *type* of the parameter decides is no such choice, and a call can leave it to the instance (5.14, `by`): `sort.vec(v)`.

**Constants.** `const LIMIT: i64 = 4 * 1024;` declares a value with a name, which is used without `()`. The value is made of
literals, operators, the numeric functions of `i64`, constructors and other constants (`E0127`), so it is known when the program is compiled, and `auto`
knows it, too: `i < LIMIT` is `i < 4096`. `==` compares numbers, truth values and texts there, and no other type (`E1105`). A list is the value of a table:

```vow
import "std/vec.vow";

type Planet : Own { planet(name: Str, moons: i64) }

const PRIMES: vec.Table(i64, _) = [2, 3, 5, 7, 11];
const PLANETS: vec.Table(Planet, 3) = [
  Planet.planet("Earth", 1), Planet.planet("Mars", 2), Planet.planet("Venus", 0)
];

fn nth(i: i64) -> i64 where i in 0..5 { PRIMES[i] }

proc main() {
  for p in PLANETS { print_line($"{p.name} has {p.moons}"); }
  print_line(nth(4) + vec.len(PRIMES));
}
// prints: Earth has 1
// prints: Mars has 2
// prints: Venus has 0
// prints: 16
```

`vec.Table(T, n)` is a refinement (5.11) of `vec.Vec(T)`: every function that borrows a vector takes one, and its type says the length,
so `auto` proves the bounds of an index. For `_` the compiler counts the elements; a number that is not theirs is `E0127`. Elements are
values of any type that a constructor, a literal or a list can make. A list may also stand in a constructor, and be an `Array(T, n)`:

```vow
import "std/vec.vow";

type State : Own { state(name: Str, next: vec.Vec(i64)) }

const STATES: vec.Table(State, _) = [State.state("start", [1, 2]), State.state("middle", [2]), State.state("end", [])];
const ROWS: vec.Table(vec.Vec(i64), _) = [[1], [2, 3], []];
const GRID: vec.Table(vec.Table(i64, _), _) = [[1, 2, 3], [4, 5, 6]];
const DAYS: Array(i64, _) = [31, 28, 31, 30];

fn cell(row: i64, column: i64) -> i64 where row in 0..2, column in 0..3 { GRID[row][column] }

proc main() {
  for s in STATES { print_line($"{s.name}: {vec.len(s.next)}"); }
  print_line(cell(1, 2) + DAYS[1]);
}
// prints: start: 2
// prints: middle: 1
// prints: end: 0
// prints: 34
```

Lists of different lengths in a list are `vec.Vec(T)`, and their lengths have to be tested before an index. As `vec.Table(T, _)` they all have the same length,
and `auto` knows it. A `_` in the type of the elements is the number of elements of the first list that is written for that type. An
element that is written in another way does not count: the first `_` is 3 in `const G: vec.Table(vec.Vec(vec.Table(i64, _)), _) = [[], [vec.table_3(1, 2, 3), [4, 5, 6]]];`, because of
`[4, 5, 6]`. If no list is written for the type, the length has to be: `vec.Table(vec.Table(i64, 3), _)`. A list in parentheses is a list.
An `Array` has at least one element. A list stands only in the value of a constant. One constant can have about 400,000
numbers of the type `i64`, 250,000 of a type with a condition such as `u8`, or 100,000 rows of three; with more the checkers give up (`E2038`). In a field whose type is a
parameter or another name for the type of an array, an array is written `vec.table_array([1, 2])`.

*Constants belong to the program.* A constant whose type is linear, such as a table, a `Str` or a `Planet`, has no owner, so it can only be
lent: it is a view (7.5) that is a part of nothing else, and where a value is needed it is `E2050`. `vec.clone` and `Str.clone` make a copy that a function owns. Such a constant is a part of the program file
(9.3). The equations of a constant with a list in it do not unfold by themselves, because a long one would slow every proof about it down; `ghost let _ = PRIMES.unfold();`
gives the one that says what is in it (8.1).

**Elements.** `a[i]` is `Array.get(T, n, a, i)`, `vec.at(T, v, i)`, `Str.byte(s, i)`, `Bytes.get`,
`I32s.get`, `I16s.get`, `F32s.get`, `vec.part_at` or `text.part_at`, by the type of `a` (`E2072` for others). The facts are left out, so `auto`
has to prove them. An element of a linear type is lent, as `vec.at` lends it (7.3). For a type `D` of a program `a[i]` is `D.at(a, i)`, if the file of `D` or this one has
`fn D.at(a: D, i: i64) -> E where 0 <= i, i < ..`; `a` can be `ref`, and the parameters of `D` stand before it as `ghost`. An element of a linear type
is lent by `-> ref E` (7.5). There is no form that
writes an element. For a part of a vector or of a text there are `vec.part` and `text.part` (7.5).

**Texts with values.** `$"row {row}: {name}"` is a `Str` that the program owns. The value `{e}` is
an expression whose type has a text: `Str`, `i64`, `Bool`, `f64` with `import "std/float.vow";`, and
every type `D` with a function `D.show(ref x: D) -> Str`, such as the one `derive (show)` writes. It
must be in the file of `D` or of the text, so that what a text says depends on nothing else in a program
(`E2073`); that of an `f64` is always the one of the library. The values are computed from left to right and are only lent; a `Str` that a value makes is freed. A `?` in
one (6.9) leaves the function before anything of the text is made.
Everything is appended to one string: `$"a{n}b"` is `Str.concat(std.push_i64("a", n), "b")`. `{{` and `}}`
are a brace, and a `}` alone is `E1070`. In a `".."` without the `$` braces are ordinary bytes.

**`==` for other types.** `a == b` and `a != b` compare two `Bool`s, two `Str`s (`Str.eq`), or two values of a type `D` with a
function `D.eq(a: D, b: D) -> Bool` in the file of `D` or in this one, such as `derive (eq)` writes. Both are only lent. `E1100` for a type without
one, and for `f64` and `f32`, which have `==.`. Where there is no `D.eq`, an instance of `std.Equal` (5.14) gives it, and one of `std.Show` a text for `$".."`. Of a refinement (5.11) it compares the values, whether or not there is a `D.eq` for it. In a condition for a proof the comparison of `i64`s is the one that `auto` calculates with.

**Ranges and sets of bytes.** `x in 0..n` is `0 <= x && x < n`, `x in 1..=12` is `1 <= x && x <= 12`, and `b in "+-*/"` is
`b == '+' || b == '-' || ..`, for a string in ASCII. `x` is computed once and `n` only when `0 <= x` holds, as with `&&`. A range or a string without a number in it is `E0121`.

**New fields.** `p with { x = 1, y = p.x }` is `p` with these values in its fields `x` and `y`: a call of the constructor with `p.f`
for each other field `f`, and `auto` for a proof about a field that changes. The type needs one constructor (`E1103`). `p` is computed once and before
the new values, and these in the order in which they are written. The new values see the old `p`. If `p` is
owned it is taken apart, and what a new value consumes of it, such as `v.items` in `v with { items = vec.push(v.items, 1) }`, may
have an owner in it; an owned field that gets a new value and is used nowhere is an error like any owned value that is lost.

**`match ref`.** A `match` on an owned variable takes it apart. `match ref v { .. }` only looks: the arms see the fields as `ref`
variables, as with a borrowed `v` (7.3), and `v` stays whole. A new value cannot be lent like that, because nothing would free it (`E1101`).

```vow
import "std/vec.vow";

type Kind { digit, sign, word } derive (eq, show)
type Token : Own { number(value: i64), name(text: Str), end } derive (free)
type Lexer : Own { lexer(tokens: vec.Vec(Token), line: i64, column: i64) }

fn kind(b: i64) -> Kind {
  if b in '0'..='9' { Kind.digit } else if b in "+-*/" { Kind.sign } else { Kind.word }
}

fn push(l: Lexer, t: Token) -> Lexer where l.column in 0..1000 {
  let wide = match ref t {
    name(text) => Str.len(text) > 1,
    _ => false,
  };
  l with { tokens = vec.push(l.tokens, t), column = if wide { 0 } else { l.column + 1 } }
}

fn or_end(t: Token) -> Token {
  match t {
    name(text) => {
      Str.drop(text);
      Token.end
    },
    other => other,
  }
}

// prints: digit sign true
// prints: 1 token, column 8
proc main() {
  print_line($"{kind('7')} {kind('*')} {kind('x') == Kind.word}");
  let l = push(Lexer.lexer(vec.new(), 1, 7), or_end(Token.number(3)));
  print_line($"{vec.len(l.tokens)} token, column {l.column}");
  match l { lexer(tokens, _, _) => vec.free_all(tokens, Token.free) }
}
```

**`print`.** Where nothing is declared with these names, `print(x)` and `print_line(x)` write the
text of the value `x` to the standard output, the second with a line feed, and free what they made
for it. A literal is written as it is.

**Procs without a result.** `proc f(x: i64) { .. }` has the result type `Unit`, and so has a proc
type, an operation of a service, an `extern` and a `builtin` without `->`. `proc main() { .. }` is the one exception: it is
`proc main() -> i64` and ends with the status 0.

### 3.8 Limits

Expressions may nest at most 256 deep in the source and a declaration's core term at most 4000
deep; beyond that is error `E0103`. What follows a `?` in its block is nested in it, so a function
has at most about 250 of them one after another. The parts of a chain of `&&` or `||` and those of a
list behind `where` are not nested in each other: there can be some thousands, as far as the depth of the core term goes. Universe levels are at most `u32::MAX - 1`. The kernel
spends at most a fixed number of evaluation and conversion steps on one declaration
(20,000,000, and a nesting depth of 100,000); a declaration that needs more is rejected with
`E2038`, never accepted. A `fn` without parameters is computed once in each declaration that uses it, however often it is used there. Each of these declarations
pays all the steps and levels that computing the value takes, also when the checker still has it from an earlier one, so the order of the
declarations does not decide what is accepted. Large values, such as a schema of `std/query.vow`, belong into such a `fn`. This
holds for values of constructors, numbers and strings, up to 400,000 parts for all of them in a declaration; others are computed
at each use. All that the checker keeps for later declarations has at most 400,000 parts together, and there the types in a value count,
too: each cell of a list can have a type of its own.
A partial call copies the arguments that it was given before, and each one behind the eighth is a step.

In `let y = P.p(x, x); let z = P.p(y, y);` the type of `z` has that of `x` four times, and each such `let` doubles it when it is written out. Both checkers keep such a type once, however
often it stands in a declaration, if it is a data type applied to numbers, names, variables (up to 64 different ones) and other types of this kind. Every use pays the steps of the type as it is
written out. A type with something else in it, such as `N(m +% 1)` or a function type, is written out each time. A type that would be longer than 1,000,000 parts when written out is `E2025`, and so is a
declaration for which the kernel has to write more than 1,000,000 parts in all, where a type that is kept counts once.

What a computation makes is limited by the steps alone. A declaration that uses up all 20,000,000 can take about 1 GB: with `fn e1(x: i64) -> i64 { e0(x) +% e0(x) }` and so on up to `e22`, a proof about `e22(x)` does.

The second checker has 40,000,000 steps for a declaration (`E2691`), and its steps nest at most 200,000 deep (`E2690`). The message says what to do: split the declaration, or state in between what a
part of it computes to. `E2691` also says that the solver has a proof that the second checker cannot follow, because it has too many steps or too large numbers: state a step of it in front of it.

## 4. Modules and packages

### 4.1 Imports

`import "dir/file.vow";` makes the declarations of another file visible. The path is relative to
the directory of the importing file and must end in `.vow`. All declarations share one flat
namespace, so a name may be declared only once across all loaded files. A file may refer to the
standard library, its own declarations and those of the files it imports directly or
transitively (`E1015` otherwise, with a note naming the file to import). Each file is loaded once
however often it is imported; it is identified by its canonical path (symbolic links and `..`
resolved). An import cycle, an unreadable file and a path that is not a `.vow` file are `E4xxx`
errors. An absolute path is `E4004`. A relative path may use `..` and may leave the root file's
directory. A link in the place of a file, also of the root, may lead only to a file whose name ends in `.vow`, too. A program has at most 10,000 files (`E4006`), each a regular file of at most 16 MiB.
The file given on the command line is the root and must contain `main`; it can also be a pipe.

No program declares a name that a file of the standard library declares, whether or not it imports that module (`E1003`). Only exact names are taken:
`fn heap.len` is an error, and `fn heap.weight` is none, because `std/heap.vow` has no `heap.weight`. A file with exactly the text of a module of the
library may have its names; of an edited copy at `std/heap.vow` the error says that `vow` has to be built with it first.
The words of `extern "C"`, such as `c.int` ([FFI](FFI.md)), are taken in the same way: there they are types of C, whatever a program declares.

### 4.2 The standard library

`std/builtins.vow` and `std/std.vow` are always loaded, and `std/operators.vow` for a file that names one of its interfaces, such as `std.Ord` (5.14). Every
other module is imported by name:
`import "std/fs.vow";` loads a file that is part of the compiler (a file in a directory `std` of
your own is `./std/fs.vow`; an unknown module is `E4002`). Every name a module `NAME.vow`
declares is `NAME` or starts with `NAME.`, and the prefix `std` is reserved (`E1011`). The same holds for `DIR/NAME.vow`,
which may also declare `DIR.*` when it is a part of the module `DIR.vow`, as `sqlite/page.vow` is. No two modules have
one name, so any of them can be imported beside each other. A module
may contain `builtin` declarations; its axioms count as library laws.

The modules: `option`, `text`, `vec`, `list`, `box`, `map`, `intmap`, `table`, `sort`, `eq`, `deque`, `heap`, `set`, `intset`,
`ordmap`, `arena`, `encoding`, `url`, `regex`, `search`, `csv`, `gzip`, `deflate`, `inflate`, `lz`, `zstd`, `lz4`, `snappy`, `brotli`, `xz`, `stream`, `checksum`, `blake3`, `tar`, `zip`, `archive`, `image`, `png`, `jpeg`, `gif`, `bigint`, `u8`, `u16`, `u32`, `u64`, `i8`, `i16`, `i32`, `i128`, `usize`, `decimal`, `calendar`, `args`, `log`, `path`, `uuid`, `semver`, `md`, `toml`, `diff`
([`LIBRARY.md`](LIBRARY.md)), `zone`, `dates`, `cron`, `unicode`, `yaml`, `pack`, `msgpack`, `cbor`, `protobuf`, `xml`, `jwt`, `rational`, `matrix`, `stats`, `fft`, `graph`, `lru`, `trie`, `bloom`, `fuzzy`, `rrule`, `grammar`, `jsonrpc`
([`DATA.md`](DATA.md)), `io`, `fs`, `env`, `time`, `random`, `net`, `http`
([`IO.md`](IO.md)), `client`, `content`, `cookie`, `multipart`, `sse`, `websocket`, `http2`, `hpack`, `watch` ([`HTTP.md`](HTTP.md)), `mcp` ([`MCP.md`](MCP.md)), `fun` (5.7), `hash` (5.8), `said` (8.1), `fake`, `fake_http` (fakes of the services, [`LIBRARY.md`](LIBRARY.md)), `gen`, `bench` (10), `model` ([`LIBRARY.md`](LIBRARY.md) 7), `tls` and those in the directory `crypto` ([`TLS.md`](TLS.md)), `float`, `f32`, `math` ([`FLOATS.md`](FLOATS.md)), `simd`, `simd32` ([`VECTORS.md`](VECTORS.md)), `chan`, `shared`, `arc`, `par`, `task`, `order`
([`THREADS.md`](THREADS.md)), `work`, `html`, `ui`, `json`, `site` ([`WEB.md`](WEB.md)), `derive`, `cli`, `row`, `api`, `soa` ([`DERIVE.md`](DERIVE.md)), `sums` ([`VECTORS.md`](VECTORS.md)), `sql`, `query`, `sqlite`, `postgres`, `redis`, `kv`, `disk`, `peer`
([`DATABASES.md`](DATABASES.md)), those in the directory `ui` ([`UI.md`](UI.md)), and `process`, `prompt`, `term`, `tui` with its directory, `pty`, `vt`, `cells` ([`TERMINAL.md`](TERMINAL.md)). `brotli_words`, `mdtables`, `unitables`, `zones`,
`zstd_pack` and `zstd_unpack` are parts of others.

### 4.3 Packages

A package is a directory with a `vow.pkg`. A file belongs to the package whose directory is the
nearest one above it with a `vow.pkg`; a file with none is in no package. `vow.pkg` is line
based: words separated by spaces or tabs, strings in double quotes without escapes, `//`
comments. What nobody sees is an error in both, as in a source file (2). In this order, with the `dep` lines sorted by name:

```text
package NAME
version MAJOR.MINOR.PATCH
allow KIND..
overflow prove|trap|wrap
ffi
link NAME macos "FILE" linux "FILE"
dep NAME path "RELATIVE/DIRECTORY"
dep NAME git "URL" rev COMMIT allow KIND.. ffi
```

The `allow` line, and the `allow` at the end of any `dep` line, may be missing (4.4). So may `overflow`, which says what
`+`, `-` and `*` do in the files of this package (5.13). `ffi` allows the package, or a dependency, to call
C, and a `link` line says which file a library is on a system ([`FFI.md`](FFI.md)); both may be missing.

`NAME` is `[a-z][a-z0-9_]*`, at most 64 characters, and not a keyword, `std`, `test`, `main`, a
standard library module or a first segment of a standard library name. `COMMIT` is the full 40
hex digit hash. `URL` is `https://`, `ssh://` or `file:///`, without password, token, query or
fragment.

`import "pkg:NAME/dir/file.vow";` names a file of the direct dependency `NAME` of the importing
file's package (`E4024` otherwise). The part after `NAME/` has no `.` or `..`. A relative import
of a file in a package must stay in that package (`E4026`), whether through `..`, a symbolic link
or a nested package. The same goes for its `vow.pkg` and `vow.lock`: one that is a link to a file outside of the directory of the
package is not read (`E4015`, `E4018`). Every name declared in an imported file of package `P` is `P` or starts
with `P.` (`E4027`); in the program's own package, imported files may also declare `main` and
`test.*`. The root file is not restricted. Packages may not contain `builtin` declarations
(`E1012`). A dependency's `axiom`s are assumptions like the program's own: `vow check` lists them
with the package they come from (and its `extern proc`s), and `build`, `run` and `test` add bounds
checks. A program has one version of each package: the same name from two places is `E4016`,
with both routes.

**The lock and the cache.** `vow.lock`, written by `vow fetch` and `vow add`, lists every
dependency, direct or not: its source, version and dependencies, and for a git dependency the
SHA-256 of its contents. A build needs no lock for a package without dependencies. Otherwise a
lock that does not match the manifests is `E4018`. A build never uses the network: it reads git
dependencies from the cache `$VOW_PKG_DIR` (default `$XDG_CACHE_HOME/vow/pkg`, else
`~/.cache/vow/pkg`), hashes them every time (`E4021`, which lists the files), and compiles exactly
the bytes it hashed. The hash alone does not decide: `vow fetch` keeps the commit and its trees, as git has them, for
each address, and a build proves from the 40 digits in `vow.pkg` that the files are those of this commit. Contents that the commit does not
have are `E4021`, and a commit that this address never gave on this computer is `E4020`, whatever else is in the cache. Path dependencies are read as they are and are not hashed.

**What is hashed:** every regular file below the package directory except anything named `.git`
or `.vow-cache` and subdirectories with their own `vow.pkg`. A symbolic link or special file is
refused. Submodules are not fetched. The input is `vow-package-1\n`, the number of files, then for
each file in ascending byte order of its `/`-separated relative path: path length, path, content
length, content (numbers are 8 bytes, little endian).

`vow fetch` runs the system `git` without a shell, into a bare repository that is never checked
out (no hooks, filters or line-ending conversion). A git package's repository root is the
package; its dependencies must be git packages, and one fetched from a remote may not depend on
a `file:` address. What one fetch brings is limited to 1 GiB on the disk and half an hour, for
each process of `git` to 256 MiB of memory for one object, and on Linux and Windows to 4 GiB for all; a server that sends nothing for three minutes is given up. A package has at most 20,000 files and 64 MiB (`E4029`),
and no two paths that differ only in their capitals, which are one on Windows and macOS. Git's own configuration (credential helpers, proxies, `insteadOf`) applies.

### 4.4 What a program reaches

A proc can reach the system it runs on only through procs of the library, an `extern proc`, `par let` and `spawn`, and
`vow effects FILE` says which of these kinds a program reaches:

| Kind | |
|---|---|
| `read-files` | reads files or directories, or what the system says about them |
| `write-files` | makes, changes or removes files or directories |
| `network` | opens or accepts connections |
| `environment`, `arguments` | reads environment variables, the arguments of the program |
| `clock`, `wait` | reads a clock; sleeps (`time.sleep` does both) |
| `random` | asks the system for random numbers |
| `threads` | `par let`, `spawn` |
| `input`, `output` | opens the standard input; prints, or opens the standard output or error |
| `host` | calls an `extern proc`, which can do anything |
| `programs` | starts, signals or ends programs, this one too; those that it starts can do anything |
| `window` | has a window (`--window`), which connects to any address for `ui.fetch`, reads and writes files, uses the clipboard and starts other programs, such as the browser for a link |

A proc reaches what every proc reaches that its text mentions: called, given to
another proc or stored, also in a branch that is never taken. So the answer can say too much, but never too little. A proc that
comes in as an argument counts where it is mentioned, not where it is called. A file or connection counts where it is opened, not
where it is used; `fs.open_with` with flags that are not a number in the call counts as reading and writing. The secret of the maps (`std/table/key.vow`),
which each process draws when it starts, does not count.

**Limits.** With a line `allow KIND..` in `vow.pkg`, `vow check`, `build` and `run` refuse a program of this package that
reaches any other kind (`E5050`, with the shortest way there). `allow none` allows nothing, and `files` stands for `read-files write-files`.
What counts is `main` and every `export`, with all that they reach in the library and in dependencies; in a file with neither, every
proc whose name belongs to the package. An `allow` at the end of a `dep` line limits what the declarations of that dependency reach
in the same way, for this program; what the program gives to them, such as a proc that prints, is the program's own, and so is `window`: `vow effects --window FILE` shows it. The `allow` in the `vow.pkg` of a dependency holds, too, so
each can only make it less. A file in no package has no limits, and `vow test` does not look at them: a test may reach more than the program.

```text
package shop
version 0.1.0
allow network clock output
dep json path "../json" allow none
```

## 5. Types

### 5.1 Universes and sorts

`Type` is `Type(0)`. `Type(n) : Type(n + 1)`. There is no cumulativity and no universe
polymorphism. A function type `(x: A) -> B` with `A : Type(i)` and `B : Type(j)` has type
`Type(max(i, j))`. `Eq(A, a, b)` has the type of `A`'s universe.

`Own` is the sort of **linear** types, beside `Type(0)`: `Own : Type(1)`. A type `A` is linear when
`A : Own`; values of such a type are owned (section 7). Wherever a universe level is computed, `Own`
counts as level 0: a function type whose domain or codomain is linear lives in `Type(max)`, and
`Eq(A, a, b)` with `A : Own` has type `Type(0)`.

### 5.2 Builtins

| Name | Type |
|---|---|
| `i64` | `Type` |
| `Bool` | `Type`, with constructors `true` and `false` |
| `Unit` | `Type`, with constructor `unit` |
| `i64.add`, `i64.sub`, `i64.mul` | `(a: i64) -> (b: i64) -> i64`, wrapping |
| `i64.add_fits`, `i64.sub_fits`, `i64.mul_fits` | `(a: i64) -> (b: i64) -> Bool`: whether the exact result is an `i64` |
| `i64.add_exact`, `i64.sub_exact`, `i64.mul_exact` | `(a, b, ghost fits: Eq(Bool, i64.add_fits(a, b), true)) -> i64`: equal to `i64.add(a, b)`, and exact |
| `i64.add_or_stop`, `i64.sub_or_stop`, `i64.mul_or_stop` | `(a: i64) -> (b: i64) -> i64`: equal to `i64.add(a, b)`; a program ends that computes one which is not exact |
| `i64.add_must_fit`, `i64.sub_must_fit`, `i64.mul_must_fit` | procs `(a: i64, b: i64) -> Eq(Bool, i64.add_fits(a, b), true)`: the program ends if the result is not exact (5.13) |
| `i64.and`, `i64.or`, `i64.xor` | on each of the 64 bits |
| `i64.shl`, `i64.shr_u`, `i64.shr_s` | `a` shifted by `b` bits |
| `i64.eq`, `i64.lt`, `i64.le` | `-> Bool`, signed |
| `i64.div`, `i64.rem` | `(a, b, ghost nz: Eq(Bool, i64.eq(b, 0), false)) -> i64` |
| `i64.mul_high` | `(a: i64) -> (b: i64) -> i64`: the high half of the product, both taken without sign |
| `i64.ctz` | `(a: i64) -> i64`: how many zeros are below the lowest bit that is set, 64 for 0 |
| `io.print_i64` | `proc (x: i64) -> Unit`, prints decimal and a newline |

Division truncates toward zero. `i64.div(MIN, -1)` is `MIN` and `i64.rem(MIN, -1)` is `0`. The bit
operations act on the two's complement representation. `i64.shl` shifts left and fills with
zeros, which is wrapping multiplication by a power of two. `i64.shr_u` shifts right and fills with
zeros (logical); `i64.shr_s` fills with copies of the sign bit (arithmetic), which is division by
a power of two rounding down. Every shift is defined for every count: the count is taken modulo
64. The bit operations have no operators. The kernel computes these `i64` functions on literals, all but
`i64.mul_high`, of which it knows nothing: `auto` proves no more about it than that equal
arguments give equal results. Nor does `auto` know more about `i64.ctz`, but three laws say what it is:
`i64.ctz_range`, `i64.ctz_bit` and `i64.ctz_is`. The kernel computes `Str.len` of a string literal, the number of its bytes, too:
`Str.len("é")` is 2. And `Str.byte` of a literal at a position in it: a function that goes through a text by
structural recursion (6.5) computes on a literal, so `refl` proves what it finds there. `std/query.vow` checks the text of a query like this.

### 5.3 Data types

`type D(params) : sort { c1(fields), ... }` declares an inductive type. The sort is `Type(n)`
(default `Type(0)`) or `Own`.

- `D : (params) -> sort`. A constructor is `D.c : (ghost params) -> (fields) -> D(params)`: the
  type's parameters are ghost arguments of each constructor, so a value is written
  `Pair.mk(i64, Bool, 1, true)`, or `Pair.mk(1, true)` when they follow from the fields (3.7).
- A field's type may depend on the parameters and on earlier fields. A field may be `ghost`; a
  condition after `where` is one (3.7).
- Every field of a type in `Type(n)` lives in `Type(k)` with `k <= n` and is not linear
  (`E2028`). The fields of a type in `Own` are in `Type(0)` or `Own`.
- **Positivity.** In its own declaration, `D` may appear only applied to exactly its own parameters in order, and only
  - as the whole type of a field,
  - as the element type of a `vec.Vec` or an `arc.Arc`,
  - as an argument for a parameter that another data type *carries*, as in `kids: list.List(D)`,

  and nested in any of these ways (`vec.Vec(list.List(D))`). Any other occurrence is `E2010`, also one that is not
  written: with `x: D`, the field `n: { let y = x; i64 }` has the type `D` of `y` in it. A linear type may
  contain itself; such values exist at run time.
- **Carried parameters.** A data type carries a parameter `T: Type` or `T: Own` that its fields use only to contain
  values: every field mentions `T` only in the ways of the rule above (as the whole type of the field, as an element, as
  an argument of a type that carries it, or in the type itself with its own parameters), and no later parameter has `T` in
  its type. So `type List(T: Own) : Own { nil, cons(head: T, tail: List(T)) }` carries `T`. A type does not when it has a
  function over `T`, a proof about a value of `T` (`ghost h: Eq(T, x, x)`) or about a container of them
  (`Eq(i64, vec.len(T, v), n)`), or a `fn` applied to `T`. This is worked out from the declaration; there is nothing to
  write. In the library `list.List`, `option.Option` and `option.Owned` carry their parameters;
  `table.Table` and the maps, which have proofs about what is in them, do not.
- **Handles.** What stands in the arguments of `chan.Sender`, `chan.Receiver`, `fun.Proc` and
  `fun.Once` does not count as an occurrence, so `type Msg : Own { ask(reply: chan.Sender(Msg)) }` and
  `type State : Own { state(next: fun.Once(i64, State)) }` are types. This holds for these four builtins
  alone; 5.7 says why. A `fn` that computes one is an occurrence like any other.
- **Types that contain each other** are written with a parameter for the one that comes later:

  ```vow
  import "std/vec.vow";

  type Stmt(E: Own) : Own { set(name: Str, e: E), print(e: E), while_(test: E, body: E) }
  type Expr : Own { num(n: i64), add(a: Expr, b: Expr), block(all: vec.Vec(Stmt(Expr)), last: Expr) }
  ```

- A type with no constructors is the empty type.

**Why these occurrences are sound.** Read a type as the set of its values. For `D` to be the least set that is closed under its
constructors, the set of each field must grow with `D`; for recursion on a value to end, all that the value contains of `D` must have
been there before it. The set of a field that follows the rule is made of `D`, of sets that do not depend on it, of tuples, choices,
finite sequences (`vec.Vec`), of single values (`arc.Arc`, which is its value in the logic), and of least sets of the same kind (a data type in a parameter it carries). Each of these grows with
its parts, and a value of it has finitely many of them. So `D` is the union of its finite stages, and what a `match` takes
out of a value, through however many types, is of an earlier stage than the value. An occurrence to the left of an arrow does
not grow, one to its right may have endlessly many parts, and in an equation or below a `fn` nothing is known; those are refused.

### 5.4 Equality

- `Eq(A, a, b) : Type(n)` when `A : Type(n)`, `a : A`, `b : A`.
- `refl(A, a) : Eq(A, a, a)`.
- `Eq.elim(A, a, b, P, h, d) : P(b, h)` when `P : (y: A) -> Eq(A, a, y) -> Type(k)` or
  `P : (y: A) -> Eq(A, a, y) -> Own` (the result may be a linear type, which is how an array's
  length is rewritten along an equation), `h : Eq(A, a, b)` and `d : P(a, refl(A, a))`. It reduces
  to `d` when `h` is a `refl`.

Two terms are definitionally equal when their normal forms agree, with eta for functions. Two
`auto` proofs of one proposition are equal; an `auto` and another proof are not. Where a term proves the equation that is wanted but for the proofs in its calls,
as `f.unfold(1, 0)` may (6.5), the kernel writes `{ ghost let u = f.unfold(1, 0); auto }` in its place, and `auto` proves the one equation from the other.

### 5.5 Function types and functions as arguments

A parameter that is not `ghost` may have a function type. What is passed may be a `fn`, a `proc`
or a lambda; there are no function pointers. Functions that are kept are in 5.7.

```vow
import "std/vec.vow";

// A function type may name several parameters at once, and mark them.
fn count_if(ghost T: Own, ref v: vec.Vec(T), keep: (ref x: T) -> Bool, i: i64, n: i64) -> i64 where lo: 0 <= i decreases vec.len(v) - i {
  if i < vec.len(v) with h {
    let more = if keep(vec.at(T, v, i, lo, h)) { n + 1 } else { n };
    count_if(T, v, keep, i + 1, more, auto)
  } else { n }
}

proc each(ghost T: Own, ref v: vec.Vec(T), run: proc(i: i64, ref x: T)) {
  let n = vec.len(v);
  loop (i: i64 = 0) -> Unit where lo: 0 <= i {
    if i < n with h {
      run(i, vec.at(T, v, i, lo, h));
      continue(i + 1, auto)
    } else { break(Unit.unit) }
  }
}

fn drop_str(s: Str) -> Unit { Str.drop(s) }

// prints: 0
// prints: one
// prints: 1
// prints: three
// prints: 1
proc main() {
  let v = vec.push(vec.push(vec.new(Str), "one\n"), "three\n");
  let limit = 4;
  let long = count_if(Str, v, fn(ref s) => limit < Str.len(s), 0, 0, auto);
  each(v, proc(i, ref s) => { io.print_i64(i); io.print_str(s) });
  io.print_i64(long);
  vec.free_all(v, drop_str);
}
```

**Function types.** `(x: A, ghost h: P, ref y: B) -> C` is short for one arrow after the other.
`ref` is allowed on a parameter of linear type, there and on the parameter of a lambda, and says
that a call borrows it. Two function types have to agree on `ghost` and on `ref`. The one
exception: where the type of the parameter may be copied, as after `T` became `i64`, `ref` may be
written but says nothing: such an argument is any value, and a function without `ref` may be
passed where one with it is expected, and the other way round. In ghost code `ref` never matters.

**Procs as arguments.** `proc(x: A) -> B` is the type of a function that has effects when it is
called: a *proc type*. It has at least one parameter. What may be passed for it: a `proc`, a
`fn`, a parameter of the same type, or `proc(x: A) => e` (or `fn(x: A) => e`), whose body is
checked like the body of a proc.

1. A variable of a proc type may be called only where a proc may be called (6.5), with all its
   arguments, and may be mentioned only in the body of a proc. In ghost code and in the body of a
   `fn` it is an error to mention it (`E2013`, `E2014`), as for the name of a proc.
2. A `let` whose value uses one is opaque, as with every other proc call.

**What a lambda may use.** The variables around it that may be copied, function parameters among
them, and ghost ones in its ghost parts. A linear or borrowed one it may *borrow* where it is an
argument of a call or the value of a `let`, and never consume (`E2509`), for the function can be
called any number of times. What is called may only call such a function: where it may keep it, as `fun.new` and
`spawn` do, `vow check` refuses the argument (`E2521`). 7.2, rule 9, has the details.

```vow
proc twice(f: proc(n: i64) -> i64) -> i64 { let a = f(1); a + f(2) }

proc main() -> i64 {
  let s = Str.clone("abc");
  let n = twice(proc(n) => n * Str.len(s));  // `s` is lent until `twice` returns
  Str.drop(s);
  n
}
```

**At run time.** A function is only ever passed on and called. `let f = fn(..) => ..;` is allowed.
What is to be stored or returned is a `fun.Proc` (5.7). With a function itself, returning one, storing it in a constructor, an array or a vector, changing one from round to
round of a loop, choosing one with `match` or `if`, and giving only some of the arguments of a
call are `E3003` or `E3004`: write a lambda that does the choosing or gives the rest. A function
argument is compiled away: lowering makes one instance of the called function for each function
passed, in which its calls go straight to it. What the lambda holds is passed along in extra
parameters. Two lambdas that are the same up to the values they hold share an instance, so a
recursive function that passes its function argument on compiles to one loop; one that passes an
ever larger function on needs endless instances (`E3013`).

**In core terms** `proc(x: A) -> B` is the function type `(x: A) -> proc(B)`, where `proc` is a
constant, a type with one parameter and nothing else: no constructor, no function and no law
takes it apart. The checkers know two rules about it, each in the body of a proc and at run time
only: a lambda is checked against `(x: A) -> proc(B)` by checking its body, as the body of a
proc, against `B`; a call of a variable with all arguments, whose type is then `proc(B)`, has the
type `B` where a proc may be called, and is an error anywhere else. A `fn` or `proc` that is passed
is elaborated to the lambda that calls it.

**Why it is sound.** Read `proc(B)` as a type with one element that says nothing about `B`. Then
no function of a proc type can prove anything, whatever its body does, and none of the two rules
is used in a term that the logic looks at: not in types, proofs and ghost arguments, where such a
variable cannot be mentioned, and not through a `let`, which is opaque. The body of a `fn` cannot
contain an effect either, neither directly nor through a parameter, so a `fn` still always ends; a
`fn` passed as an argument is a total function like any other, and a recursive `fn` that passes
itself on must give all arguments and show that they get smaller, also in a lambda (`E2011`,
`E2037`). Ownership: the types say for each call what is consumed and what is borrowed, and a
function value holds nothing that is linear, so calling it twice, or never, is fine. Erased
results: a call of a function variable may have effects, so it is made even when its result is a
proof.

### 5.6 Declarations without bodies, strings, arrays and floats

- `builtin type N(params) : sort;` introduces an opaque type constructor. `builtin fn` and
  `builtin proc` introduce opaque operations. They never reduce, but for `Str.len` of a literal (5.2). Their signatures are trusted: the
  compiler implements them (9.3). They are not listed as axioms.
- `extern proc p(params) -> R = "module" "name";` introduces an opaque procedure implemented by the
  host (9.4). A program cannot declare an `extern fn`.
- `extern "C" proc p(params) -> R where .. = "library" "function";` calls a function of C, and `extern "C" type T;` is a pointer from C.
  Their signatures are assumed, and `vow check` lists them ([`FFI.md`](FFI.md)).
- `export` marks a `fn` or `proc` as callable by the host (9.4).
- `axiom name: T;` assumes an inhabitant of `T`. Axioms are listed in the check report.
- **Arrays, byte buffers and strings** are declared in `std/builtins.vow`: `Array(T, n)`,
  `Bytes(n)`, `Str`, the narrow arrays `I32s(n)`, `I16s(n)`, `F32s(n)` ([`VECTORS.md`](VECTORS.md)),
  with laws about them: what a read gives after `new` and after `set`, that a length is never
  negative, that a byte is in `0..255` (`Bytes.get_lo`, `Str.byte_hi`, ...), and that the conversions
  between buffers and strings keep every byte. The laws are theorems. They are proved from 13 axioms:
  six say for all five kinds of memory what `new`, a read and a write do and that arrays with the same
  elements are equal (`std.mem.load_store`, `std.mem.ext`, ...), seven say which bytes the string
  functions give (`Str.at_push`, `Str.eq_is`, ...). `vow check` lists the axioms of the library a
  program uses as *library laws*, apart from the axioms its own files declare. A test
  (`crates/syntax/tests/laws.rs`) evaluates every axiom in a model.
- **Strings.** A string literal is a term of type `Str`. Two literals are definitionally equal
  exactly when their bytes are equal. Evaluating a literal at run time creates a new string that
  the program owns. A literal (or an `if`, `match` or block that ends in literals only) that is
  passed to a `ref` parameter of type `Str` has no owner: it is data of the program, nothing is
  allocated or freed, and `E2505` keeps a function from returning what it borrowed. A string only
  grows. To change bytes in place, turn it into a byte buffer and back: `Str.to_bytes(s)` and
  `Bytes.to_str(n, b)` consume their argument and copy nothing.
- **Floats.** `f64` is a builtin type of sort `Type`. A float is opaque to proofs: the kernel never
  computes an operation on floats and `auto` knows nothing about them ([`FLOATS.md`](FLOATS.md)).

### 5.7 Functions that are stored

`import "std/fun.vow";` brings two linear types for functions that are values: fields, elements of a
vector, results, messages.

| Name | |
|---|---|
| `fun.Proc(A, R)` | a function with effects from an `A` to an `R`, for any `A: Own` and `R: Own` |
| `fun.new(Env, A, R, env, call, free) -> fun.Proc(A, R)` | one that owns `env` and runs `call: proc(ref e: Env, a: A) -> R` |
| `fun.call(A, R, ref f, a) -> R` | calls it, any number of times |
| `fun.drop(A, R, f)` | gives it back: `env` goes to `free: proc(e: Env) -> Unit` |
| `fun.Once(A, R)` | the same for one call at most |
| `fun.once(Env, A, R, env, run, free) -> fun.Once(A, R)` | `run: proc(e: Env, a: A) -> R` owns `env` |
| `fun.run(A, R, f, a) -> R` | calls it, which uses it up |
| `fun.drop_once(A, R, f)` | gives back one that was not called |

```vow
import "std/fun.vow";

fn nothing(e: Unit) -> Unit { e }

// Two functions of one type that hold different things.
proc adder(k: i64) -> fun.Proc(i64, i64) {
  fun.new(Unit.unit, proc(ref e: Unit, a: i64) => a + k, nothing)
}
proc finder(s: Str) -> fun.Proc(i64, i64) {
  fun.new(s, proc(ref s: Str, a: i64) => a + Str.len(s), Str.drop)
}

proc use(f: fun.Proc(i64, i64)) {
  print_line(fun.call(f, 1) + fun.call(f, 2));
  fun.drop(f)
}

// prints: 23
// prints: 11
proc main() {
  use(if 1 < 2 { adder(10) } else { finder("") });
  use(finder("four"));
}
```

`examples/handlers.vow` has a table of handlers, middleware and an event emitter, `examples/machine.vow` a
state machine whose states are functions.

1. **What it holds.** `env` is any value; a stored function owns it, and its type is not part of the type
   of the function. `call`, `run` and `free` are functions as in 5.5: they may also use variables around
   them that may be copied, and a linear or borrowed one is `E2509`, or `E2521` at the call from which the function came
   through others: it would outlive what it uses. Give what is linear as `env`.
2. **Ownership.** A stored function is linear: it is called through a borrow, and given back once. So `env` is
   freed once, by `free`, or used up once by `run`. A call of a `fun.Proc` borrows `env`, so two threads may
   call one at the same time.
3. **One argument.** Several are one value of a data type; `Unit` stands for none.
4. **At run time** a stored function is one word: a number when it holds nothing, else a block with the
   number of the place that made it, `env` and the variables. A call chooses by that number among the
   places in the program that make a function of these types, in as many comparisons as the logarithm of
   their count. There is no jump to an address from memory. If there is one place, nothing is compared, and the
   call costs what a direct one does. Two calls find the same places when `A` and `R` have the same run-time
   form, so `fun.Proc(Below(3), i64)` and `fun.Proc(Below(n), i64)` meet; that a place is among them which
   the types rule out costs a comparison and nothing else.
5. A program that would need endless many such functions is `E3013`, as for functions that are passed.
6. Pure functions, `(x: A) -> R`, cannot be stored: a call of a stored function is always a proc call.

**Why it is sound.** *For the logic* there is nothing to know about a stored function. The two types are
constants, the six operations are procs, and no law speaks of them. A proc call is no term (6.5): in a type, a
proof, a ghost argument or the body of a `fn` a stored function can be mentioned but not called, taken apart
(`E2016`) or compared. What a call returns is known by its type and nothing else.

*For memory* the block is made and freed by rule 2, `call` gets borrows of what is in it, which it can neither
keep nor give away (7.2), and the variables around the lambda may be copied, so they own nothing.

*That a type may contain itself through one* is the rule under 5.3. An inductive type is the least set that is
closed under its constructors, and that set exists when the types of the fields grow with the set. Positivity makes
sure of it. A handle need not grow: read `chan.Sender(A)` and `fun.Proc(A, R)` as one fixed, countable set, of the
numbers of channels and of places in memory, *whatever `A` and `R` are*. Every rule of the logic is true under
this reading, because none looks at a value of these types, so a `D` in the arguments leaves the set of the field as it
is, and the least set exists. What would break it, and why nothing does:

- *A function that gives a `D` for a handle*, such as `fun.call` in the logic. With `type Bad : Own { mk(f: fun.Proc(Bad, Empty)) }`
  it would prove `Empty` as in Russell's paradox. `fun.call` is a proc, and a proc cannot be mentioned there. At run
  time it gives a program that does not end, which a recursive proc does as well.
- *A handle seen as a set of its arguments*: from `Eq(Own, chan.Sender(A), chan.Sender(B))` no rule gets
  `Eq(Own, A, B)`; under the reading above the first is always true. The reverse, a difference between two
  of them, cannot be proved either: no `match` goes over types.
- *Recursion*: a `fn` may recurse on what a `match` takes out of its argument. Nothing takes a `D` out of a handle.
- *Laws*: a `builtin fn` or an axiom about these types could say one of these things. The library has none, and a
  test keeps it so (`crates/syntax/tests/laws.rs`). An axiom of the program is an assumption of the program.
- *Universes*: the types go from `Own` to `Own`, and a countable set is in the lowest universe.

A type of the program that has the name of one of these builtins is not one: both checkers ask how the name was
declared.

The price is that ownership no longer runs downward only. A stored function or a channel can now own itself: a
message with the receiver of a channel can be sent into this channel, and when no other end is left, nobody can
receive it. What is in there is never freed. That is a leak, which is safe, and it takes a type that contains
itself through a handle.

### 5.8 Functions that are written for you

`derive (words)` after a type writes functions for it, each a declaration that could have been written by hand:

```vow
import "std/vec.vow";
import "std/hash.vow";
import "std/json.vow";

type Point { point(x: i64, y: i64) } derive (eq, cmp, hash, show, json)

type Shape : Own {
  dot(at: Point),
  path(name: Str, points: vec.Vec(Point), closed: Bool),
} derive (free, clone, eq, show, json)

// prints: path("a", [point(1, 2)], true)
// prints: {"path":{"name":"a","points":[{"x":1,"y":2}],"closed":true}}
// prints: .path.points[0].y: a whole number is expected
proc main() -> i64 {
  let a = Shape.path("a", vec.push(vec.new(Point), Point.point(1, 2)), true);
  let b = Shape.clone(a);
  print_line(Shape.show(b));
  print_line(json.write(b, Shape.to_json));
  match json.read("{\"path\": {\"name\": \"\", \"points\": [{\"x\": 1, \"y\": \"2\"}]}}", Shape.from_json) {
    ok(c) => Shape.free(c),
    error(why) => std.print_line(why),
  };
  let same = Shape.eq(a, b);
  Shape.free(a);
  Shape.free(b);
  if same { 0 } else { 1 }
}
```

| Word | Functions of a type `T` |
|---|---|
| `free` | `T.free(x) -> Unit` frees all that a value owns |
| `clone` | `T.clone(ref x) -> T`, a copy that shares nothing |
| `eq` | `T.eq(ref a, ref b) -> Bool`; for some types also the lemma `T.eq_true` (4 below) |
| `cmp` | `T.cmp(ref a, ref b) -> i64`: -1, 0 or 1, by the constructors in their order and then by the fields in theirs |
| `hash` | `T.hash(ref x) -> i64`, the same for values that are equal; it needs `std/hash.vow` and is another one in every process |
| `show` | `T.show(ref x) -> Str`, the value as the language writes it, without type arguments |
| `json` | `T.to_json(ref x) -> json.Value` and `T.from_json(ref v: json.Value) -> json.As(T)`; it needs `std/json.vow` |
| `schema` | `T.schema() -> json.Value`, the JSON Schema of what `T.to_json` writes, with the comments of the fields and the bounds that `where` gives them ([`MCP.md`](MCP.md)); it needs `std/json.vow` |
| `gen` | `T.gen(ref t: gen.Tape) -> gen.Of(T)`, a proc that makes a value for a test (chapter 10, `vow test`); it needs `std/gen.vow` |

`ref` is there when `T` is linear. `vow expand FILE` prints what is written for the types of a file. It is checked by
both checkers like the rest of the program, so nothing about `derive` has to be trusted.

Any other word is a function that the program imports. `derive (cli)` with `import "std/cli.vow";` calls `cli.derive`, and `derive (shop.table)`, with a dot, `shop.table`
itself. It runs while the file is read, gets the type as data and gives the text of the functions. [`DERIVE.md`](DERIVE.md) says how to write one, and items 9 and 10 below what it may do.

1. **By name.** Nothing is looked up: a field of a type `D` calls `D.eq`, whoever wrote it, and the error `E1041` names the
   field and the function when there is none. For the types of the library it is the function that the module
   has, such as `vec.eq`, `map.clone`, `Str.drop` or `decimal.compare` (by value, so 1.50 is equal to 1.5). A field of a function type cannot be compared, hashed or shown (`E1042`).
2. **Type parameters become arguments**, one function for each, after the values:
   `type Pair(A: Own, B: Own) : Own { .. } derive (eq)` gives
   `Pair.eq(A, B, ref a, ref b, eq_A: (ref a: A, ref b: A) -> Bool, eq_B: ..)`. `free` and `clone` have none for a parameter
   of sort `Type`, and `from_json` has `from_A` and, for one of sort `Own`, `free_A`; so has `gen`, with `gen_A`. A parameter that is a value
   is a `ghost` one, but `gen` takes it, and so does `from_json` when it has to test a condition that mentions it: `Less.from_json(n, v)` for `type Less(n: i64) = i64 where self < n`.
3. **`fn` or `proc`.** The functions are `fn`s. `T.to_json`, `T.from_json` and `T.gen` are procs, and so is a function that calls one,
   or one for a type that contains itself inside another type (`kids: vec.Vec(Tree)`). For a type with parameters there is
   also `T.eq_with` and so on, a proc that takes procs.
4. **`eq` and `Eq`.** `T.eq_true(a, b, ghost h: Eq(Bool, T.eq(a, b), true)) -> Eq(T, a, b)` is derived where it is
   provable: for a type without parameters whose fields are `i64`, `Bool`, `Unit`, `T` itself and types that have such a lemma,
   up to twelve constructors. It cannot hold for `f64`, where `-0.0` is equal to `0.0` (and a NaN to a NaN, so that every value is
   equal to itself), and strings and other linear types have no equation to prove.
5. **Ghost fields** are kept by `clone` and are not part of what the others see. A proof about a field that is copied, such as a
   string, says nothing about the copy (there is no law that `Str.clone(s)` is equal to `s`), so `clone` of such a type is
   a type error: write that one by hand, with a test. `from_json` has to make the proof: a field
   `ghost h: Eq(Bool, e, true)` is tested, and a value for which `e` is false is an error of the text; so is the condition `Eq(i64, a, b)` of a refinement. Any other equation is left
   to `auto`, and a ghost field that is none is `E1043`. `gen` tests such a field, and one of the type `Eq(i64, a, b)`, in the same way, and
   makes the value again when the test fails. If that is mostly so, write `T.gen` by hand and make only values that pass.
6. **The stack.** When the last field of a constructor is of the type itself, `free`, `clone`, `eq`, `cmp`, `hash` and `show` are
   loops along it, so a list of millions is no problem. A tree uses the stack for its
   depth. So does JSON, whose text may be 256 levels deep.
7. **JSON.** A type with one constructor is an object with its fields. With several, a constructor without fields is its name, a string, and
   another one an object with one member, `{"circle": {"r": 1.0}}`. `option.Option` and `option.Owned` are the value or `null`, so
   an option of an option does not come back as it was. A `u64` or `i128` is a text with its digits, `"18446744073709551615"`, because many readers round a large number; one without quotes is read, too, if it is an `i64`. Members that the type does not have are ignored; one that is missing is
   an error, unless it is an option or has a `@default`. An `f32` is written with its own shortest digits, `0.1`, and read as the nearest `f64`, which is rounded. The error says where, as in the program above.
8. **Options.** `@name` or `@name(arguments)` behind the type of a field, behind a constructor before its `where`, or behind the whole type tells the words of the clause
   something. `json` reads `@rename("userId")` for the name of a field or a constructor in the text, `@omit_empty` for a field that is left out
   when it is an empty text, `vec.Vec` or option, and is empty when it is missing, and `@default(e)` for the value of a field that is missing. `@json.rename("x")` is for
   `json` alone. `schema` describes the text of `json`, so it follows what `json` reads: a field with `@omit_empty` or `@default` is not required. An option that no word reads there is `E1089`.
9. **A word of the program** is a `fn` or `proc` with the type `(ref d: derive.Data) -> derive.Made`, from another file (`E1085`). It runs in the interpreter, where all of a program have 100 million steps together, with
   64 MiB (`E1086`), and cannot reach the system (`E1087`). So the answer for a type is always the same. When it refuses a type, that is `E1088` at the part
   that does not fit.
10. **What such a word makes** has names that start with `T.`, and is no `axiom`, `extern`, `export`, `builtin` or `import` (`E1090`). It sees what its own file sees and what the file of the type sees.
   Where a field or a constructor has the name of a function of its file, or of something that an option of the type means, that is `E1091`. An error in the text is reported at the word, with the line of the text.

### 5.9 Functions that call each other

`rec { .. }` holds procs of which each may call all of them, whatever their order, or `fn`s that may (below):

```vow
rec {
  proc even(n: i64) -> Bool { if n == 0 { true } else { odd(n - 1) } }
  proc odd(n: i64) -> Bool { if n == 0 { false } else { even(n - 1) } }
}
proc main() -> i64 { let b = even(10); if b { 0 } else { 1 } }
```

1. The members are all procs or all `fn`s, exported or not (`E1044`). After the group they are functions like others; there is no name for the group.
2. The signatures are checked first, one after another, with only what is declared before the group. A signature cannot mention a member.
   Then each body is checked with all signatures. If one member has an error, none is declared.
3. The rules for calls of a proc hold inside of the group as they do outside: no call in a type, a proof, a `fn` or a ghost
   argument (`E1010`), and nothing is known about a result besides its type.
4. Members may have type parameters. At run time each gets the instances that it is called at; members that call each other at ever larger
   types are `E3013`.
5. A call in tail position to a member is a jump and takes no stack (9.1), so a state machine that has to run for ever can be one proc for
   each state.

It is written as a group, and not found out from the calls, so that the order of the declarations keeps its meaning: what is not
in a group depends on what stands before it, in the file, in the cache and for the reader. An error in a signature is
an error of this group and not of whichever proc happened to be looked at first.

**`fn`s.** Each member needs a measure (`E2540`), of its own and over its own parameters:

```vow
rec {
  fn even(n: i64) -> Bool decreases n { if n <= 0 { true } else { odd(n - 1) } }
  fn odd(n: i64) -> Bool decreases n { if n <= 0 { false } else { even(n - 1) } }
}
fn four() -> Eq(Bool, even(4), true) { auto }
```

1. Where the body of `f` calls the member `g`, itself or another from which calls lead back to `f`, the measure of `g` at the arguments has to
   be at least 0 and smaller than that of `f` (`E2037`). When `g` is called with the same number as `f`, let the measures differ: `2 * n + 1` and `2 * n`, with a bound such as
   `n < 1000000` in a `where`, because `2 * n` wraps around when `n` is large.
   This holds for every such call, in a proof and in a type, too, and there `g` may only occur as a call with all arguments (`E2036`). A member
   from which no way leads back to `f` is for `f` like any other function, as for procs that end (5.12). A call that nobody wrote counts, too:
   `x == y` is one of `A.eq` (3.7), and `?` one of what frees a value (6.9).
2. The measures are checked with the signatures and mention no member. In the bodies no member unfolds and none has a lemma. After the
   group each is a function with `decreases` like others, with the lemma `f.unfold` (6.5).
3. There is no structural recursion through several `fn`s. For types that contain each other (5.3) say how deep a call may go: `d` gets smaller at each
   step, and what lies deeper is not looked at. The caller gives a `d` that is enough.

   ```vow
   type Stmt(E: Type(0)) { print(e: E), while_(test: E, body: E) }
   type Expr { num(n: i64), add(a: Expr, b: Expr), after(first: Stmt(Expr), last: Expr) }

   rec {
     fn numbers(e: Expr, d: i64) -> i64 decreases d {
       if d <= 0 {
         0
       } else {
         match e {
           num(_) => 1,
           add(a, b) => numbers(a, d - 1) + numbers(b, d - 1),
           after(first, last) => numbers_of(first, d - 1) + numbers(last, d - 1),
         }
       }
     }
     fn numbers_of(s: Stmt(Expr), d: i64) -> i64 decreases d {
       if d <= 0 {
         0
       } else {
         match s {
           print(e) => numbers(e, d - 1),
           while_(test, body) => numbers(test, d - 1) + numbers(body, d - 1),
         }
       }
     }
   }
   fn both() -> numbers(Expr.after(Stmt.print(Expr.num(7)), Expr.num(8)), 9) == 2 { auto }
   ```

   The size of the value is no such measure by itself: `1 + size(l) + size(r)` wraps around when it is large, so `size(l)` need not be less than that.

It is sound for the reason of one function with a measure. An endless run of calls through the members would at last stay on one circle of
them, and there the measures would be an endless row of smaller and smaller numbers that are never below 0. So each call ends, whichever member it goes to, and what the signature says of
its result holds by induction on the measure. The lemmas come last because one of them says what a body computes, which is a claim about a
body that was not checked while the group was.

**Why it is sound for procs.** A proc claims: *if* the call returns, the result has this type. Assume that of every member, and check the
bodies: each is shown to return a value of its type in as many steps as it takes, from the same claim for calls that take fewer
steps. By induction on the number of steps the claim holds for all. This is the argument for a proc that calls itself, with the signatures of several, and
it needs three things. The *claims must not depend on the members*, which is why signatures are checked without them. The claim must
be *used only by what runs*: a proof that calls a member would take the result without waiting for it, and
`rec { proc a() -> std.Empty { b() } proc b() -> std.Empty { a() } }`, which is accepted, would prove anything. No proc call is a
term (6.5), so there is none. And *no member may count as checked before all are*, for the kernel, for the second checker and in the
cache, where the group is one entry and what calls a member depends on all of them.

### 5.10 Services

What a proc does to the world outside, reading a clock or a file, can stand in its signature and be given by its
caller. A `service` lists operations; `needs` says that a proc uses it; `provide` says for a block what carries it out.

```vow
import "std/shared.vow";
import "std/time.vow";

// After `=` the proc that really does it. An operation need not have one.
service Clock { now() -> i64 = time.now, sleep(ns: i64) -> io.Done = time.sleep }

// How long `n` pauses take.
proc pauses(n: i64) -> i64 needs Clock {
  let start = Clock.now();
  loop (i: i64 = 0) -> Unit { if i < n { Clock.sleep(1000000000); continue(i + 1) } else { break(Unit.unit) } };
  Clock.now() - start
}

proc move(ref at: shared.Cell(i64), ns: i64) -> i64 {
  shared.use(at, ns, proc(t, ns) => shared.Did.did(t + ns, t + ns))
}

// Takes no time: this clock moves when somebody sleeps.
proc test.pauses() -> Bool {
  let at = shared.new(0);
  let spent = provide Clock { now() => move(at, 0), sleep(ns) => { move(at, ns); io.Done.ok } } { pauses(3600) };
  shared.drop(at, proc(t) => Unit.unit);
  spent == 3600000000000
}

// `main` gets the real operations.
proc main() -> i64 needs Clock { if pauses(0) < 0 { 1 } else { 0 } }
```

1. **`service S { op(x: A) -> R = p, .. }`** declares `S` and its operations. Parameters may be `ghost`, `ref` and mentioned by later
   types, as in a proc; `op(x: A) where c` has the condition `c` as its last parameter and gives a `Unit` (3.7). `S(T: Own)` has parameters, which each `needs` and `provide` gives: `needs Store(Str)`. A type
   after `=` that does not fit is an error here.
2. **`needs S, T(A)`** after the result type of a proc and its conditions. In its body `S.op(..)` is a call like that of any proc, with all its
   arguments but those that are left out (3.6, 3.7), and `S.op` alone a function of proc type (5.5). Services in a `fn` are `E1055`.
3. **A call of a proc that needs `S`** passes on what the caller has: what the nearest `provide S` around the call gives, or else what its own
   `needs S` got. Without either it is `E1050`, which names the calls down to the operation. A proc with `needs` can only be called
   (`E1056`): where a function is wanted, a lambda that calls it takes the service from around it. So a need cannot get lost.
4. **`provide S { op(x) => e, .. } { body }`** is an expression with the value of `body`. It gives every operation once, with names for its
   parameters (`E1053`); the types are those of the service. A condition of the operation holds in `e` with or without a name. An operation `e` sees what is around the `provide`, and may use
   the same service from there. It may borrow what is around it, for as long as `body` runs (7.2, rule 9), which is how a fake keeps state.
5. **`provide S = m(a, b) { body }`** gives `m.op(a, b, x, ..)` for each `op(x, ..)`, for operations that somebody has written already. The
   standard library has them for tests (`std/fake.vow`). An `a` that calls something runs once, before `body`. Several services are given at once with commas between them; none of these sees another.
6. **Where nobody calls.** `main`, an `export`ed proc and a test without parameters (`proc test.NAME() -> Bool`) may need only services whose every operation
   has a real one (`E1054`), and get those. No other proc can call one of them that `needs` something (`E1056`).
7. **Names.** The real operations are procs with the names `S.op`, and `S` is taken too. Outside of `needs` and `provide` `S` means nothing (`E1051`).

A service is a way to write parameters. `needs S` adds one of proc type for each operation, and `provide` names lambdas; the
parser's output has nothing else, so no rule of the checkers is about services, and `vow expand` lists the parameters. At run time function
arguments are compiled away (5.5): a program that uses real operations through services has the same machine code as one that calls the procs.

### 5.11 Refinement types

`type Month = i64 where 1 <= self && self <= 12` is a type of the numbers for which the condition is true. `self` is the value.

```vow
import "std/option.vow";
import "std/vec.vow";

type Month = i64 where self in 1..=12
type Below(n: i64) = i64 where self in 0..n
type Full : Own = vec.Vec(i64) where 0 < vec.len(self)

fn next(m: Month) -> Month { if m == 12 { 1 } else { m + 1 } }
fn at(ref v: vec.Vec(i64), i: Below(vec.len(v))) -> i64 { v[i] }
fn first(ref v: Full) -> i64 { at(v, 0) }

// prints: 1
// prints: 13 is no month
// prints: 7
proc main() {
  print_line(next(12));
  match Month.check(13) {
    some(m) => print_line(m),
    none => print_line("13 is no month"),
  }
  let v: Full = vec.push(vec.new(i64), 7);
  print_line(first(v));
  vec.drop(v);
}
```

- It is the data type `Month { of(self: i64) where 1 <= self && self <= 12 }`, with a parameter list and a sort like any other. The
  type before `where` can be a number, a data type, an owned type (then the sort is `Own`) or another refinement.
- Where a `Month` is expected, an `i64` for which `auto` (8.1) proves the condition goes in as it is; it stands for
  `Month.of(e)`. `E1104` says what is not known, and for which value it is false. Where an `i64` is expected, and before `==`,
  `x.f`, `a[i]`, `match` and in a text with values, a `Month` is its number; it stands for `m.self`. So `==` and a text never
  call a `Month.eq` or `Month.show`: these are called by their names. The condition of a `Month` is a fact for `auto` wherever its value is read. This
  looks at the types of the two values and goes no further: a `vec.Vec(Month)` is no `vec.Vec(i64)`, and a `(m: Month) -> i64` no
  `(n: i64) -> i64`.
- A call that leaves out a type takes it from the type that is expected: `Array.new(3, 1)` for an `Array(Month, 3)` makes `Month`s, also as an
  argument of another call. Without an expected type it makes numbers.
- `m + 1` is an `i64`. A `let x = m + 1` is one, too; `let x: Month = ..` is not.
- `Month.check(x)` tests the condition when the program runs and gives an `option.Option(Month)`, or for an owned type an
  `option.Owned(Full)`, which frees a value that does not pass. The type has it when `std/option.vow` is imported before it, the condition can be
  computed and an owned value of the type before `where` can be freed.
- `derive` works as for other types (5.8). The text and the JSON of a `Month` are those of its number, and reading JSON tests the condition.
- In a variable a value of the type is the same as one without the condition, and going from one to the other computes nothing. In memory a number may take fewer
  bytes for its condition ([9.3](#93-representation)).

### 5.12 Procs that end

A `proc` that says `ends` does a finite number of steps, and both checkers prove it. `ends`, `ends by MEASURE` or `forever` stands in front of the body:

```vow
import "std/chan.vow";

type Tree : Own { leaf, node(left: Tree, value: i64, right: Tree) }

proc total(t: Tree) -> i64 ends {
  match t {
    leaf => 0,
    node(l, value, r) => {
      let a = total(l);
      let b = total(r);
      a + value + b
    },
  }
}

proc half(n: i64) -> i64 where 0 <= n ends {
  loop (lo: i64 = 0, hi: i64 = n) -> i64 where 0 <= lo, lo <= hi ends by hi - lo {
    if lo < hi - 1 { continue(lo + 1, hi - 1) } else { break(lo) }
  }
}

proc hanoi(n: i64, move: proc(disk: i64)) ends by n {
  if 0 < n {
    hanoi(n - 1, move);
    move(n);
    hanoi(n - 1, move)
  }
}

proc serve(ref asked: chan.Receiver(i64)) forever {
  loop () -> Unit forever {
    match chan.recv(asked) {
      got(n) => {
        hanoi(n, proc(disk) => { print(disk) });
        continue()
      },
      closed => break(Unit.unit),
    }
  }
}

proc main() -> i64 ends { half(9) - 4 + total(Tree.leaf) }
```

**What `ends` says.** If the procs that are passed to it end, the proc does a finite number of steps. Waiting for something outside of the
thread is no step: a proc that reads from a socket or a channel ends as soon as it gets what it waits for, and may wait for ever.

1. **Calls.** It calls only procs that end, also in its lambdas; else `E2702`, with the place and the reason. A proc that is an argument may be
   called: who passes it names it, and is asked there. `fun.call`, `fun.run`, `fun.drop` and `fun.drop_once` run a function that was
   stored, of which nobody knows whether it ends: such a function could take itself out of the store again. A function from outside of the program, of C or of the
   host (`extern proc`), has no known end either: it may keep a proc and call it later, or call an `export` again from inside of the call. The `builtin` procs of the library count as ends.
2. **Recursion.** A proc that calls itself takes an argument apart, as a `fn` does (6.5), or says `ends by m`. `m` is an `i64` and ghost, in the scope of
   the parameters. `auto` proves at each call that it gets smaller and stays at least 0 (`E2037`). In a group (5.9) this holds for the calls on a circle, which
   can come back to the caller: both procs need a measure, and that of the one that is called is less than that of the caller. A call of a member from which no way
   leads back is as one of any other proc. In both cases the member that is called has to say, or to be known, that it ends.
3. **Loops.** A loop ends if in every round
   - one of its `i64` variables gets smaller, or larger; the kernel tries each. `i + 1` alone is not larger, since it wraps: what is around the
     `continue` has to say that `i` is less than something, as in `if i < n { .. continue(i + 1) }`. Under `overflow trap` (5.13) the sum is tested in
     front of its statement, so there `continue(i + 1)` is enough, and a loop that counts its rounds ends: at the latest when the number has no room left.
     Behind an argument that may end the program, such as `text.push_word(s, 0)`, it is not: write `let next = i + 1;` in front of the `continue`;
   - or one of its variables is a data value and the next round gets a field of it, as in a walk along a list, also one that is lent (7.5);
   - or the measure after `ends by` gets smaller (`E2703`). It is in the scope of the body. It need not stay above 0: no `i64` gets smaller for ever.

   `for` always ends.
4. **`forever`** on a proc says that it may go on for ever, but only by rounds of loops that say `forever`, its own or those of a proc that it calls.
   All else in it ends. So a round of such a loop does a finite number of steps, unless it gets to another `forever` loop, which may go on in it.
   That is what a server claims. An `ends` proc cannot call it.
5. A proc that says nothing is accepted whatever it does. The kernel writes down for it what it finds, `ends` or `forever`, so it can be called
   where that is asked for. `vow check --ends` (chapter 10) lists which procs end and what is in the way in the others.
6. A `fn` always ends and does not say so (`E2704`). A loop says why it ends (`E2705` for `ends` alone).

`ends` changes nothing in the code that runs. With a measure for which there is a bound, the stack of a proc that calls itself has one, too (9.1). A call that
comes last takes no stack (9.1), so procs of a group that call each other only so need none for it, whether they end or not.

**Why it is sound.** By induction over the declarations: what a body names was declared before and ends, or is in its group. There the circles of calls have an order: what a circle calls
outside of itself comes before it, and each member's claim is shown for its own body. An
`i64` cannot get smaller for ever, and a data value has finitely many parts. So there are finitely many rounds, and finitely many calls inside of each
other. A proc that is passed has a type made of smaller ones, so passing them around makes no circle. A store can make one, and rule 1 is about that. A
proc in a field of a data value is not looked at, since no program that has such a value is built (`E3003`).

### 5.13 Sums that do not fit

An `i64` has 64 bits, so not every sum of two is one. What `a + b`, `a - b`, `a * b` and `-a` do then is said once for a package, by the
line `overflow` in its `vow.pkg`:

| | A result that `auto` proves to fit | Any other |
|---|---|---|
| `overflow trap` | computed | computed and tested. If it does not fit, the program ends with status 134 and says where: ``main.vow:3:11: the sum does not fit into an `i64` `` |
| `overflow prove` | computed | `E1150`: the program is not accepted |
| `overflow wrap` | computed | computed modulo 2^64 |

Without the line, and for a file in no package, it is `trap`. A line holds for the files of its own package; a dependency has its own. A result that never fits,
as in `9223372036854775807 + 1`, is `E1150` under `trap`, too.

```vow
import "std/option.vow";

fn middle(lo: i64, hi: i64) -> i64 where 0 <= lo, lo <= hi { lo + i64.div(hi - lo, 2) }
fn mixed(h: i64, x: i64) -> i64 { (h +% x) *% 6364136223846793005 }

// prints: 7
// prints: 1936993793492482197
// prints: too large
// prints: 9223372036854775807
proc main() {
  print_line(middle(5, 9));
  print_line(mixed(1, 8));
  match option.try_add(9223372036854775807, 1) {
    some(x) => print_line(x),
    none => print_line("too large"),
  }
  print_line(std.sat_add(9223372036854775807, 1));
}
```

- `middle` is proved from its conditions, so it has no test under any of the three.
- `a +% b`, `a -% b` and `a *% b` wrap around everywhere, for `i64`, `u64` and `i128`. They are for hashes, checksums, ciphers and random numbers. For any other type with an instance
  they are its `+`, `-` and `*` (5.14).
- `option.try_add(a, b)`, `option.try_sub` and `option.try_mul` of `std/option.vow` give an `option.Option(i64)`, `none` if the result does not fit.
  `std.sat_add`, `std.sat_sub` and `std.sat_mul` give the nearest number that does. `i64.add_fits(a, b)` and so on tell whether it does, and
  `auto` knows what they mean: behind `if i64.add_fits(a, b)` the sum is proved.
- For a proof all of these are the same number. `a + b == a +% b` holds by definition.
- In a `proc`, `auto` knows behind `a + b` that it fitted, since the program would have ended there. So `s[a + 1]` needs no `if i64.add_fits(a, 1)`
  behind `let c = a + 1`, and `i + 1` in a loop `where 0 <= i` proves the `0 <= i` of the next round. It is known in the rest of the statement and in all that comes behind
  it, not in front of the sum, not behind an `if`, `match`, `&&` or `||` that may have left the sum out, not from a lambda, another branch of a `par let` or the round before, and
  not where the sum wraps around. Nor is a sum known that is not computed, such as the one in `one(a + b)` when the result of `one` is an `Eq`, or one behind a call in the same statement that may
  end the program: in `f(a) +% a * b` that is any `f` with a test of its own, one that calls itself and one that asks for memory. Operands are known like this that are numbers,
  variables, fields and calls of `fn`s which only read, up to 8 sums in one statement, unless they compute to something large. Whether one sum fits because of those before it is
  asked about the last 8.
- In a `fn` nothing is known behind a sum. A proof may call it, and there nothing runs that could end: from `fn f(a: i64, b: i64) -> i64.add_fits(a, b) { let c = a + b; auto }`
  it would follow that every sum fits. The operators of `u64` and `i128` are functions of the library, and nothing is known behind them either.
- What the compiler writes for such a sum is `let h = i64.add_must_fit(a, b); i64.add_exact(a, b, h)`: a builtin proc that ends the program or gives the proof that the sum fits. A
  program can call it, too. There are also `i64.sub_must_fit` and `i64.mul_must_fit`.
- In a type, a condition, a `ghost` argument and a function that returns an `Eq`, nothing is computed when the program runs, and `+`, `-`, `*` wrap
  around. So `where i + 1 < n` says something about the sum that wraps; `where i < n - 1`, with a bound for `n`, may be what is meant.
- A condition means the same where a program tests it: `T.check`, `from_json`, `gen`, a test with parameters and a `derive` of your own compute it with
  `+%`, `-%` and `*%`. So no value from outside ends the program there, and what they accept is what a proof accepts. That can be more than was meant.
  `type Stay { stay(start: i64, nights: i64) where 0 < nights && start + nights <= 365 }` has the value `stay(9223372036854775807, 1)`: its sum wraps and is
  negative. Bound each number first: `where start in 0..366 && nights in 1..366 && start + nights <= 365`. A function that a condition calls is one like all others,
  and a sum in it that does not fit ends the program. So does a condition with a `+` of a type of your own (5.14), if its `add` can.
- `vow lint` looks for sums in conditions that wrap (`condition-may-wrap`), and with `--rule may-wrap` for those in a program that have a test.
- A program ends in the same way on every target, WASI included. In a page the error has the text (`VowAbort`). A component (`--target component`) stops
  with a trap and gives no reason.
- Under `trap` only a proof that is quick to find saves the test. Under `prove` all of `auto` (8.1) is asked.

**`u64` and `i128`** (`std/u64.vow`, `std/i128.vow`) are types of the library with the same operators. A sum, difference or product that does not fit into the type of the operands ends
the program with status 134, also with `overflow prove`: ``std/u64.vow:197:34: the sum does not fit into a `u64` ``. The place is the line of the library, not that of the program. With `overflow wrap` it wraps around.

```vow
import "std/i128.vow";
import "std/u64.vow";

fn half(x: u64) -> u64 { u64.of_bits(i64.shr_u(x.bits, 1)) }
fn mean(a: u64, b: u64) -> u64 { if a < b { a + half(b - a) } else { b + half(a - b) } }

// prints: 18446744073709551614
// prints: false
// prints: 85070591730234615847396907784232501249
// prints: too large
proc main() {
  let most = u64.max();
  print_line(mean(most, most - 2));
  print_line(most == 5 || most in 1..=12);
  print_line(i128.of(9223372036854775807) * i128.of(9223372036854775807));
  print_line(match u64.try_add(most, 1) { some(x) => u64.show(x), none => "too large" });
}
```

- A number is a `u64` or an `i128` where one is expected: `fn f() -> u64 { 5 }`, `x + 1`, and in a comparison on both sides, `x == 5` and `5 < x`. In `1 + x` the first
  operand is an `i64`, so this is `E2002`. `-1` is no `u64` (`E2002`). A larger one than 9223372036854775807 is `u64.of_bits(-1)`, `i128.of_words(high, low)` or `u64.parse(s)`.
  In a comparison the side that begins with a number has the type of the other one: `(if c { 0 } else { 5 }) > x`. A pattern can be a number, too: `match x { 5 => .., _ => .. }`.
  The arm of the first constructor says the type of a `match` (6.3). For an `option.Option(u64)` that is `none`, so `let n = match o { some(v) => v, none => 0 };` is `E2002`: write `let n: u64 = ..` or `none => u64.of(0)`.
- `a +% b`, `a -% b` and `a *% b` wrap around modulo 2^64 or 2^128. They are `u64.add_wraps(a, b)`, `sub_wraps` and `mul_wraps`. `u64.try_add(a, b)` and so on give `none` for a result that does not fit.
- For a proof `a + b` and `a +% b` are the same by definition, as for `i64`, so `a <= a + b` is not provable. `u64.sum_is(a, b)` says so, with `difference_is` and `product_is`, and all three for `i128`.
- `u64.div_wide(high, low, d)` is the quotient of the 128 bits `high * 2^64 + low` by `d`, for `high` below `d` (`where u64.lt(high, d)`). x86-64 has one instruction for it. `i128.mul_div(a, b, d)` is `a * b / d` for every `d` that is not 0, as an `option.Option(i64)`: the product may need 128 bits, and it is `none` if the quotient does.
- A condition in a type means the result that wraps around, and `T.check`, `from_json`, `gen`, a command line and a test with parameters compute that one. `type Below = u64 where self + 10 <= 100` has the
  values 0 to 90 and the ten largest, 18446744073709551606 to 18446744073709551615, whose sums are 0 to 9. `where self <= 90` has only the first. For an `i128`, `self - 1` of the least number is the largest one.
- There is no `-x` for them, and no operator of them in a `const` (`E1105`).
- Which of two tests that both fail ends the program is not said when nothing can be seen between them. In particular a test that stands after a
  recursive call under a constructor comes before that call (9.1).

### 5.14 Interfaces and instances

An `interface` says what a type has to have: functions, and laws about them. An `instance` gives it for one type. A
function asks for it with `where`.

```vow
interface Rank(T: Own) {
  fn le(ref a: T, ref b: T) -> Bool;
  law le_trans(a: T, b: T, c: T) -> le(a, c) where le(a, b), le(b, c);
  law le_total(a: T, b: T) -> le(a, b) || le(b, a);
  law le_refl(a: T) -> le(a, a) { le_total(a, a); auto }
}

type Seat { at(row: i64, col: i64) }

instance Rank(i64) { fn le(a, b) { a <= b } }
instance Rank(Seat) { fn le(a, b) { a.row < b.row || a.row == b.row && a.col <= b.col } }

fn least(ghost T: Type, a: T, b: T) -> T where T: Rank { if Rank.le(a, b) { a } else { b } }
fn least_le(ghost T: Type, a: T, b: T) -> Rank.le(least(a, b), b) where T: Rank {
  Rank.le_refl(b);
  Rank.le_total(a, b);
  auto
}

// prints: 3 0
proc main() { print_line($"{least(4, 3)} {least(Seat.at(1, 2), Seat.at(0, 5)).row}") }
```

1. **`interface I(T: Own) where T: J { .. }`** is about one type `T`. `T: Own` allows every type, `T: Type` only those whose values may be
   copied. A member is a `fn`, which runs, or a `law`, which is a proof and is gone when the program runs. Each ends with `;`, or with a body
   that instances get if they do not write their own. A member uses those before it by their short names, and those of the `J` as `J.f`; the
   name of one that comes later is an error (`E1120`), whatever has that name outside. An `auto` in a member, in its type or in a body that is given
   here, uses the last 32 laws before it, the members that it names, and what all of these name. A law further up has to be named. A law
   says a condition or an equation, `Eq(T, a, b)`, alone or as the result of a function type; its own conditions stand after `where`. Each member has a parameter, because the values tell which instance is meant.
2. **`instance I(D) { fn f(a, b) { .. } law l(a) { .. } }`** has every `fn` without a body, and only names for the parameters: their types are those of the
   interface. A law that is not written is left to `auto` (8.1). What does not prove its law is an error like that of any other proof, with the law and the instance
   in a note. `decreases e` may stand before a body. For a type with parameters: `instance I(Pair(A: Own, B: Own)) where A: I, B: I { .. }`, always for
   all types that `Pair` makes.
   A member may call itself for a part of a value. It and the members before it in the interface have their short names here, too, and mean those of this type: in
   `law irrefl(p) { refl(p); auto }` the `refl` is `Pair.Rank.refl`, whatever else has that name.
3. **`where T: I, U: J`** stands with the conditions of a `fn` or `proc`, behind the parameters; `T` is a parameter with the type `Own` or `Type`.
   Inside, `I.f(a, b)` is the function for the type of its arguments. The laws are lemmas: `auto` uses them, and `I.l(a)` calls one.
   An interface with only a head, `interface Key(T: Own) where T: Rank, T: Hash {}`, asks for several at once.
4. **One instance.** `D` is the name of a type. There is at most one `instance I(D)` in a program (`E1125`), and it stands in the file of `I` or
   in the file of `D` (`E1124`). So who sees both sees the instance too, no import changes which one it is, and a second order for a type
   is a type of its own or an argument (6). The name of the type decides: `I.f` for a `Pair(i64, Str)` is `Pair.I.f`, with what this asks for `i64` and `Str`.
   Nothing is searched or tried and given up. A refinement type (5.11) is a type of its own for the interfaces of a program, but not for those of
   the library below; another name of a type is none anywhere.
   When the arguments of a call have two types with an instance each, as a `Month` and an `i64` can, the call says which it means:
   `least(Month, m, 2)`. The order of the arguments never decides (`E1127`). The two types can also be inside of arguments: in the result of a
   function, in a call such as `id(2)`, in a constructor.
5. **Functions as arguments.** `where T: Rank` stands for parameters right behind `T`, one for each member, and an instance for a function for each,
   with the names `T.Rank.le` and `Seat.Rank.le`. Both checkers check every law of every instance like any other function. What makes a function the
   one of an instance is a record in its declaration, which only `instance` writes: a `fn Seat.Rank.le` is none. Both checkers refuse the
   record on a function that has not the type which the interface says for that type. `vow expand` lists the parameters and
   what each call takes. When the program runs nothing is looked up or passed (9.2): `least` for `i64` is the same machine code as a function
   with `<=` in it.
   A law of a type with parameters that asks for laws itself is passed in short: the function, the parameters of its type, `_` and the
   names of the members it rests on. It stands for the call with all arguments, which each checker writes out and checks once for each type.
   Two of them are the same proof when the function and the parameters are the same.
   A function of an instance, and a default, has parameters only for the members that it uses, itself or through a law that it uses. So a condition
   `where A: Rank` that a member does not use is not asked of its callers.
   The work for a type in a type grows with the depth. Where each member uses one function for each part of a value, 24 levels are no problem, with
   eight functions and eight laws neither. A member that uses two functions for the same part, which use two each again, doubles the work at each level:
   then about 12 levels are checked. Beyond that `E2038` names the interface, the type and the depth. A type of its own around an inner one, with its own
   instance, starts from the beginning.
6. **By hand.** A call that gives all arguments, those for the members too, takes another order: `least(i64, ge, trans, total, refl, a, b)`. Its laws are
   checked in the same way. The function of another instance cannot stand there: it is for its own type and member only (`E1128`, `E2661`). A
   function of an instance is called without members, `Pair.Rank.le(p, q)`. Without
   `where` a function takes its operations as before, as named parameters (5.5): that is better where a second order is common.
7. **Left to the instance.** `le: (ref a: T, ref b: T) -> Bool by std.Ord.le` in the parameters of a `fn`, `proc` or `type` takes an argument like any other, and a call
   without it means `fn(ref a, ref b) => std.Ord.le(a, b)`. So `sort.vec(v)` sorts by the order of the type, `sort.vec(v, fn(a, b) => b <= a)` by another one, and
   `ordmap.Map(Str, i64)` is the type of a map in the order of `Str`. After `by` stands a function of an interface, or a `fn` whose arguments all follow from its result, which the call
   means then: `order: sort.Preorder(T, le) by sort.type_order` gives a law the laws of the order.
   - A call leaves out all parameters with `by` or none. What it says already goes first: with `g` arguments it means what 3.7 says when that fits, and a fact with a `by` that is left out so
     takes its function, too. Otherwise, for `n` parameters, `k` facts without a `by`, the first `m` that follow and `d` with a `by`, it leaves those out when `n - d - k <= g <= n - d` and `m` is 0 or the first argument is a type, as in `sort.vec(Str, v)`. When the first
     argument is no type, it leaves out the first `m`, too, and `d` are the ones behind these. A type that has only parameters with `by` is written `Marker()`; `Marker` alone is the function
     that waits for them.
   - `T` is found where the member has it in the type of a parameter or of its result: `c: (ref v: vec.Vec(T)) -> Bool by All.all` takes that of `Bool` for a `vec.Vec(Bool)`. When the arguments are of two types with an
     instance each, such as a refinement and its base, the call is `E1127` as with `where T: Rank`.
   - A parameter with `by` among the first `m` comes from the arguments of the call where they show it, so `ordmap.right_new()` takes the instance and a law about `m` the order of `m`. What the call is
     expected to give decides it only for a `ghost` one. `ordmap.new()` where a map in another order is expected is an error (`E2002`), and never takes that order without a word.
   - What stands there is checked like an argument that the program writes. A type without the instance is `E1128`. The parameter is no condition: `fn all(ghost T: Own, v: vec.Vec(T))` needs
     `where T: std.Ord` to call `sort.vec(v)`. `vow expand` writes it out, but leaves the call as it is where a variable hides the function.
   - It is no default value (3.7): only the type of the parameter decides it, and there is one instance for a type. After `by` anything else is `E1122`, and so is an interface whose file is not imported. The files that call such a function do not need to
     import the module of the interface; a file that calls one of the library `by` an interface of the operators has their module. The file is searched for such calls before it is
     read, so one with a type of another file in small letters in front, `sort.vec(app.id, v)`, is not seen, and is `E1121` if nothing else needs the module: write `sort.vec(v)`, or `import "std/operators.vow";`.

```vow
import "std/ordmap.vow";
import "std/sort.vow";
import "std/vec.vow";

type Card { of(suit: i64, number: i64) } derive (cmp)
instance std.Ord(Card) by derive

fn count(cards: ordmap.Map(Card, i64), c: Card) -> ordmap.Map(Card, i64) {
  ordmap.set(cards, c, ordmap.get(cards, c, 0) + 1)
}

// prints: 1 9
// prints: 2 3
// prints: 2 9
// prints: 1 of 9
// prints: 2 of 3
proc main() {
  let v = vec.push(vec.push(vec.push(vec.new(Card), Card.of(2, 9)), Card.of(1, 9)), Card.of(2, 3));
  let v = sort.vec(v);
  for c in v { print_line($"{c.suit} {c.number}"); }
  vec.drop(v);
  let m = count(count(count(ordmap.new(), Card.of(2, 3)), Card.of(1, 9)), Card.of(2, 3));
  ordmap.each(m, proc(c, n) => print_line($"{n} of {c.number}"));
  ordmap.free(m, fn(c) => Unit.unit, fn(n) => Unit.unit);
}
```

**The interfaces of the library** are what operators call when the first operand is not a number. They are in `std/operators.vow`. A file that names one of
them has that module without an import, so a program that needs none of them does not check their laws:

| Interface | Functions and laws | Used by |
|---|---|---|
| `std.Ord(T: Own)` | `le`, total and transitive | `a <= b`, `a >= b`; `a < b` is `!(b <= a)` |
| `std.Equal(T: Own)` | `eq`, reflexive, symmetric and transitive | `a == b`, `a != b`, for a type without `D.eq` |
| `std.Add`, `std.Sub`, `std.Mul` | `add`, `sub`, `mul`, without laws | `a + b`, `a - b`, `a * b` |
| `std.Show` | `show`, to `Str` | `$"{a}"`, for a type without `D.show` |

`i64`, `u64` and `i128` have all of them, `Bool` and `Str` have `std.Ord`, `std.Equal` and `std.Show`. `f64` has none: with a NaN `<=.` is not total. The type of the first operand says which
operator it is, however the operand is written. An operator for numbers stays the builtin. For `Str` and `Bool` `a <= b` is `std.le_str(a, b)` and `std.le_bool(a, b)`, in every program; their instances have the same functions. With `where T: std.Ord` a function can write `a <= b` for a `T`; both operands are lent.
The value of a `const` can have the operators of numbers, `Str` and `Bool`; one that calls the function of an instance is `E1105`.
`u8` to `usize` and the other widths made of `i64` (5.13) have the instances of `i64`. `std.min_of(a, b)` and `std.max_of(a, b)` are for every type that is copied and has `std.Ord`; `std.min` and `std.max` are for `i64`,
and `auto` knows them.
What a sum that does not fit does (5.13) is for the file in which the sum stands. For `u64` and `i128` `a +% b` is `u64.add_wraps(a, b)` or `i128.add_wraps(a, b)`, and so is
`a + b` in a package with `overflow wrap`. An interface does not say what wraps around, so for any other type `a + b` and `a +% b` both call `std.Add.add`, in every package. The instance
of `i64` is in the library, like those of `u64` and `i128`: it computes the sum or ends the program, also when a function with `where T: std.Add` is called from a package with `overflow wrap` or `overflow prove`.

**Refinements** have these operators from the type of their values, and never others: for `type P = V where ..` `p <= q` compares the two `V`s, and so does a function with `where T: std.Ord`
that is called for `P`. The laws of `V` hold for fewer values, too. An `instance std.Ord(P)` would be a second meaning, so it is an error (`E1123`) that names the type to write it for. The
same holds for a refinement of `i64`, and `p[i]` is `V.at`. A type with another order is a type around `V`: `type Down { of(v: V) }`.

**`by derive`.** `instance std.Ord(D) by derive` compares the constructors in their order and then the fields from the first to the last, each by its own
`std.Ord`. `instance std.Equal(D) by derive` takes the `D.eq` of `derive (eq)`. The laws are proved from those of the fields. `D` cannot contain itself or have more than 24
constructors, unless none has a field that is compared, and the squares of the numbers of fields of its constructors are at most 2,500 in sum: 50 fields of one constructor, or 10 of each of 24. An order needs that there is no `D.le` yet (`E1129`).
A field can be a refinement, also one that the `where` of the constructor names, or a type such as `Box(P)` of one, if `Box` has the instance. An
instance for a type that has a `D.eq` can also call it, `fn eq(a, b) { D.eq(a, b) }`, and prove the laws by hand; any other function is an error (`E1126`). For an interface of a program `by derive` takes the functions `D.f` that the type has.

```vow
type Name : Own { of(last: Str, first: Str, age: i64) }
instance std.Ord(Name) by derive

fn later(ghost T: Type, a: T, b: T) -> T where T: std.Ord { if a < b { b } else { a } }

// prints: true 9
proc main() {
  let a = Name.of("Byron", "Ada", 36);
  let b = Name.of("Byron", "Anne", 78);
  print_line($"{a < b} {later(4, 9)}");
  match a { of(s, t, _) => { Str.drop(s); Str.drop(t); } }
  match b { of(s, t, _) => { Str.drop(s); Str.drop(t); } }
}
```

`interface`, `instance`, `law` and `by` are words only at these places. `E1128` says that a type has no instance, and where to write it.

### 5.15 A function that runs as another

The function that is easy to prove something about is often not the one that is fast. `compile` before a lemma that says that two functions are
equal makes programs run the second one:

```vow
fn sum(n: i64) -> i64 decreases n { if n <= 0 { 0 } else { sum(n - 1) + n } }

fn sum.onto(n: i64, acc: i64) -> i64 decreases n { if n <= 0 { acc } else { sum.onto(n - 1, acc + n) } }
fn sum.onto_is(n: i64, acc: i64) -> Eq(i64, sum.onto(n, acc), sum(n) + acc) { auto }

fn sum.fast(n: i64) -> i64 { sum.onto(n, 0) }
compile fn sum.fast_is(n: i64) -> Eq(i64, sum(n), sum.fast(n)) { auto }

// prints: 50000005000000
proc main() { print_line(sum(10_000_000)); }
```

Without `compile` this program would need a place on the stack for each of the ten million calls. With it `main` calls `sum.fast`.

- The statement has to be `Eq(T, f(a, b), g(a, b))`, where `a, b` are all parameters of the lemma in their order. The lemma has no condition of its own: it has to hold for
  every call of `f`. `f` and `g` are `fn`s with a body and have the same type, with `ghost` and `ref` at the same places. A condition that `f` has as a `ghost` parameter
  is one of `g` and of the lemma, too, and so is what `f` asks of a type with `where T: std.Ord`. If `g` is right only for types without a function (7.2, rule 9), `f` has to be, too, because callers are asked for what `f` needs. So it is with the functions that `g` keeps: `f` has to keep them, too. `T` is the type of the results as it is declared, also if it is a refinement. Anything else is `E2720`.
- The lemma is checked like every other. A proof that is missing or wrong is the error that it always is, and then there is no program.
- Proofs, types and `ghost` values keep seeing `f`. Nothing gets easier or harder to prove by it.
- It holds for the whole program, in every file, also where `f` is given to a function or is an `export`. The lemma can stand in any file of the
  package that declares `f`, and holds in a program that imports that file.
- Nobody replaces a function of somebody else: `f` has to be declared in the same package as the lemma. The library is a package of its own, and the files of a
  program without a `vow.pkg` belong together. Anything else is `E3071`. Who wants a faster function than one of the library calls their own.
- One `f` can have one such lemma. A second one is `E3070`. If `g` has one, too, the last function in the row is called.
- `g` must not call `f` while it runs, itself or through others: that call would be one of `g` again. This is `E3070`. The types, proofs and `ghost` values of
  `g`, such as the invariant of a loop, may name `f`.
- `vow check` lists the functions of the program and its packages that are replaced, each with the one that runs and the lemma (10). `vow check --json` has
  those of the library, too.
- If no sum of `f` can end the program, then none of `g` may, or it is `E3072`: write `+%` in `g`, or prove that its sums fit. A sum, difference or product can end the
  program if it has a test when it runs (5.13), in the function or in one that it calls. Both functions are taken as they are written, also if a function that they call is
  replaced. What a function does that is given to them as an argument does not count. An instance
  that they hand on to a generic function counts with all of its functions. `a + b` of two `u64` or `i128` has such a test, too, and `a +% b` has none.
- For a proof `+` is the sum that wraps around (5.13). So `g` has to give the same number also where a sum does not fit. If sums of both can end the program, it stops
  where a sum of `g` does not fit, not where one of `f` would. A formula such as `n * (n + 1) / 2` is not equal to `sum(n)` for a large `n`, and the compiler says so.

## 6. Terms and typing

### 6.1 Core terms

The parser resolves names to de Bruijn indices and produces core terms (`crates/core/src/term.rs`).
The kernel checks core terms and returns them with every optional annotation filled in; the second
checker checks that result.

```text
t ::= Var(i) | Global(name) | Type(n) | Own
    | Pi(m, x, A, B) | Lam(m, x, A, t) | App(t, u)
    | Let(m, x, A?, t, u)
    | Int(n) | Float(bits) | Str(bytes)
    | Eq(A, a, b) | Refl(A, a) | EqElim(A, a, b, P, h, d)
    | Match(scrut, eq?, motive?, arms) | Auto | Hole
    | Loop(vars, R, body) | Continue(args) | Break(t)
vars ::= (m, x, A, init)*
m ::= ghost | many | linear | ref
```

Calls are curried: `f(a, b)` is `App(App(f, a), b)`. The parser produces `ghost`, `ref` and `many`
only. The kernel replaces `many` with `linear` on every binder whose type is linear (7.1), and
fills in the multiplicity of every `match` arm binder. A declaration may also be an `extern` or
`builtin` function (a signature without a body) or a `builtin` type; a function may be marked
`export` and carry a `decreases` measure.

### 6.2 Modes

The kernel is bidirectional: it either infers a type or checks against one. It tracks a mode,
**runtime** or **ghost**. A binder is `ghost` or not; ghost binders are erased before code
generation. In runtime mode a ghost variable may not be used; in ghost mode any may.

- Checked in ghost mode: every type, the argument of a ghost parameter, the value of a `ghost
  let`, the motive of a `match`, the `A a b P h` parts of the special forms, and the whole of a
  `refl`.
- A term in ghost mode may not mention a `proc`. A `fn` body may not mention a `proc`.
- Every other position is checked in the current mode. In particular the base `d` of `Eq.elim` is,
  so in a function body a ghost hypothesis cannot be returned as `d`; it can be used as the proof
  `h` of an `Eq.elim` whose base is a `refl`.

### 6.3 Match

`match s as z with h returns T { c(x1, .., xk) => body, ... }`. Patterns (3.4) are translated to
this form, which has exactly one arm per constructor, in any order, each binding every field.

- `s` must have a data type `D(args)` after normalisation.
- Field binders take the multiplicity of the field. With `with h`, the arm also binds
  `ghost h : Eq(D(args), s, D.c(args, x1, .., xk))` after the fields. A match on a variable binds
  this equation without a name when the program gives none, for `auto` (8.2); so does one on a call, on `v[i]` and on a
  `Bool`. The exception is `match x { c(a, b) => a }`, which is the place `x.a` (7.3).
- **Result type.** With `returns T`, the motive is `T` with `z` bound to the scrutinee (`as z` is
  optional and only meaningful with `returns`); arm `c` is checked against
  `T[z := D.c(args, x1, .., xk)]` and the match has type `T[z := s]`. Without `returns`, the match
  must be checked against a known type `G`:
  - if `s` is a variable that is not a `let` binding, the motive is `G` with that variable
    abstracted, so arm `c` is checked against `G[s := D.c(args, x1, .., xk)]`. The kernel
    type-checks this motive and reports an error when `G` cannot be generalised because other
    hypotheses mention `s` (`E2022`);
  - otherwise, including when `G` does not mention `s`, every arm is checked against `G`.
- Without `returns` and without a known type, as in `let x = if c { 1 } else { 2 };`, the type of
  the first arm in the data type's constructor order is inferred and every other arm is checked
  against it. That type may not mention the arm's own binders.
- A match whose type cannot be determined in one of these ways, such as a match with no arms and
  no known type, needs `returns` (`E2021`).
- In runtime mode the scrutinee is checked in runtime mode. The motive is always ghost.
- Reduction: a match on a constructor application reduces to the arm with the fields substituted
  and `h` replaced by `refl`.

`if c { a } else { b }` is `match c { true => a, false => b }`, and `if c with h` passes `with h` on.

### 6.4 Field access

`x.f` names the field `f` of `x`. The type of `x` must be a data type with exactly one
constructor (`E2052`), and `f` one of its fields (`E2053`, which lists the fields). It is written
like a path; 3.5 says when a path is a field. The same can follow another field
or a call: `x.f.g`, `vec.at(T, v, i).name`.

```vow
type Bounded { bounded(v: i64) where lo: 0 <= v }

type Line : Own { line(text: Str, width: Bounded) }

fn next(b: Bounded) -> Bounded {
  ghost let lo = b.lo;
  if b.v < 100 with small { Bounded.bounded(b.v + 1, auto) } else { b }
}

fn size(ref l: Line) -> i64 { next(l.width).v }

// prints: x
proc main() -> i64 {
  let l = Line.line("x\n", Bounded.bounded(8, auto));
  io.print_str(l.text);
  let n = size(l);
  match l { line(text, _) => Str.drop(text) };
  n - 9
}
```

- It is short for a `match` with one arm that returns the field, and is elaborated to that, so it
  computes, and two ways to write the same field are equal by computation.
- Its type is the declared type of the field, where an earlier field `g` is replaced by `x.g`:
  `b.lo` proves `Eq(Bool, 0 <= b.v, true)`.
- A ghost field can be read in types, proofs and ghost arguments, not at run time (`E2012`).
- On a borrowed or linear `x` it borrows (7.3): a copyable field is read, a linear one stays
  where it is.

### 6.5 Functions and recursion

- `fn f(params) -> R { body }` is total. If `body` mentions `f`, either the kernel finds one
  parameter on which every recursive call is *structurally* smaller (the argument in that position
  is a variable bound by a `match` arm on that parameter, or on a variable that is itself
  smaller), or the function has a measure. Otherwise the declaration is rejected (`E2011`).
  Recursive calls must be fully applied.
- A recursive `fn` without a measure unfolds during normalisation only when its structural
  argument is a constructor application. A non-recursive `fn` unfolds when fully applied.
- `fn f(params) -> R decreases m { body }` is total by well-founded recursion. `m` has type `i64`
  and is in scope of the parameters. At every recursive call `auto` must prove, from the facts in
  scope at the call, both `m' < m` and `0 <= m'`, where `m'` is the measure with the call's
  arguments; otherwise the declaration is rejected (`E2037`, with both goals and the facts). Such a
  function never unfolds. The kernel declares beside it the lemma
  `f.unfold : (params) -> Eq(R, f(params), body)`, with every parameter ghost.
- There is no measure for a type that contains itself through a vector (`node(kids: vec.Vec(T))`): a `fn`
  that counts the nodes would have to end for the same reason. A walk over such a value is a `proc`;
  `derive (free, clone, ..)` writes one, with `vec.drain` and the like.
- `proc p(params) -> R { body }` may recurse freely, unless it says that it ends (5.12), and is never unfolded. Procs of one group may call each
  other, and so may `fn`s with measures (5.9).
- **Proc call placement** (core terms, after 3.6): a saturated proc call may appear only as the
  value of a non-ghost `let` or in tail position, where tail position is the body of a proc, and
  from there the body of a `let` and the arms of a `match`. Its arguments must not contain proc
  calls.

### 6.6 Loops

`loop (x1: A1 = e1, ..., xn: An = en) -> R { body }`

- A loop may appear only in a `proc`, in runtime mode, in the positions where a proc call may
  appear. A variable bound by `let` to a loop is opaque.
- `ei` is checked against `Ai` with the earlier variables replaced by the earlier initial values.
  A `ghost` loop variable and its values are checked in ghost mode; it is how a loop invariant is
  carried. The values of a `ref` loop variable are views (7.5).
- `R` may not mention the loop variables. The loop has type `R`.
- The **tail positions** of `body` are the body itself and, from a tail position, the body of a
  `let` and the arms of a `match`. Every tail position that is not a `let` or a `match` must be
  `continue(a1, ..., an)`, with `ai` checked against `Ai` with the earlier variables replaced by the
  earlier arguments, or `break(e)`, with `e` checked against `R`. `continue` and `break` may not
  appear anywhere else and refer to the innermost enclosing loop.
- At run time `continue` starts the next iteration with new values and `break` ends the loop with
  its value. A loop does not grow the stack.
- `break(e)` may consume linear variables from outside of the loop when no round that goes on does: the kernel then
  makes them variables of the loop, with the proofs about them, which each `continue` passes on.

`for i in a..b { body }` runs `body` for `i` = `a`, `a + 1` .. up to `b - 1`, and with `a..=b` up to `b`. It is the loop

```text
loop (i: i64 = a) -> Unit where a <= i {
  if i < b { body; continue(i + 1) } else { break(Unit.unit) }
}
```

so in `body` `auto` knows `a <= i` and `i < b`. `a` and `b` are computed once, before the loop. Names in them, in
`e` below and around the `for` mean what they do there, also when `body` or the `for` itself has another variable with the same name: in `for n in 0..n` the second `n` is the outer one.

- `for i in a..b with s: T = e { body }` also passes a value from one round to the next: `s` is `e` at first and then the value
  of `body`. The whole has the last `s` as its value. `where` adds conditions that hold at the start of every round; `i` and `s` may stand in them, and `i` is `b` at the end.
- `for x in v { body }` goes through the elements of an `Array`, `vec.Vec`, `Str`, `Bytes`, `I32s`, `I16s`, `F32s`, `vec.Part` or `text.Part`, or of a type `D` with `D.at` (3.7) and
  `fn D.len(a: D) -> i64`: those from 0 to `D.len(v)`, which has to give the conditions of `D.at`. An element that may be copied is, one of a linear type is
  another name for `v[i]` (7.3), so `body` can look at it and not consume it. A `D.at` that makes a new value of a linear type in each call has nothing to lend (`E1101`): write it with `-> ref E` (7.5), or count with `for i in 0..n`. `v` has to be a variable or a part of one (`E0125`).
- `continue()` goes on with the next number and `continue(s)` with this value, `break()` and `break(s)` end the loop (`E0124` for more values).
  They stand in tail positions, as in a `loop`.

```vow
import "std/vec.vow";

// prints: 012
// prints: 14
// prints: abcd
proc main() {
  for i in 0..3 { print(i) }
  print_line("");
  let v = for i in 0..4 with v: vec.Vec(i64) = vec.new() { vec.push(v, i) };
  print_line(
    for x in v with sum: i64 = 0 { if sum in 0..100 && x in 0..10 { sum + x * x } else { sum } }
  );
  let words = vec.push(vec.push(vec.new(Str), Str.clone("ab")), Str.clone("cd"));
  for w in words { print(w) }
  print_line("");
  vec.free_all(words, Str.drop);
  vec.drop(v);
}
```

### 6.7 Types that mention computed values

A type may mention values: after `let m2 = map.set(i64, m, k, 1);` the type of
`map.find(i64, m2, k)` is `table.Place(Str, i64, Str.eq, m2, k)`. A `let` is transparent, so this
is equal to the type in which `m2` is replaced by what the update computes to. Written out in
full, the type of the tenth version of a map contains ten bodies of `map.set`, one in the other.

**What the kernel records.** Where the elaborator writes down a type it computed (a `let` without
a type, the scrutinee of a `match`, a motive), it writes a short form of the normal form: a value
that a variable in scope was defined as is written as that variable, and a `match` that is the
stuck body of a `fn` as the call. Types and functions are always written out. *Why it is right.*
The variable and the call evaluate to the very same value, so the short form is equal to the
normal form by definition. Nothing is decided by looking at it as text: it is evaluated again
wherever it is used.

**The solver.** `auto` first reads its goal and the facts in scope in a short form, in which sums
and comparisons are in the open and everything else may be named. When that does not prove the
goal, the normal forms decide. *Why it is right.* The two forms of a fact are equal by definition,
and the solver treats what it cannot read as an unknown. The same text is the same value, so one
unknown never stands for two values. Two unknowns may be equal without the solver knowing; that
can only make a proof fail, and then the normal forms are tried.

Between these two forms the kernel tries a third: the short one, in which a call is opened when it came through at least one `match` on its way to the one that nothing
decides. With `derive (eq)` on nested types `L3.eq(a, b)` is opened to the four calls of `L2.eq` that it makes, and these stay calls where their arguments are variables.
The normal form has the body of the `eq` of every type below, twice at each level.

The second checker tries four forms, one after the other: the terms as they stand, where only the
variables that `let` defined are replaced, and only where they are operands; the computed form, in
which a call that stops at a `match` stays a call; the opened form; and the normal form. The second one is what the
kernel reads first, and it is needed: written out, one call that nothing decides becomes a tree of
`if`s. The obligations of `decreases` are proved in the same way. The forms are never mixed in one
attempt.

Of a fact the solver reads the sums, the comparisons and the `if`s. Every other part of it is an unknown, and it only matters which of them are the same. So in a form that is computed a checker
writes no more than the former, and gives each other part a number, which two parts share if and only if they would be written the same way, but for the proofs in them. A value behind
twenty changes of a vector, each of which reads the one before twice, would be a tree of a million parts; it has twenty numbers. In the kernel a value keeps its number by its address, and in the second checker a
variable keeps it for as long as its type and value and those before it stay. Both forget all of them after the declaration, or when there are more than some hundred thousand.

**Types that are not proved again.** A type can contain a proof that was found by `auto` in
another place. With

```vow
type Nat { nat(v: i64) where lo: 0 <= v }
type P(n: Nat) { p(x: i64) }
fn next(a: i64) -> Nat where 0 <= a, a < 100 {
  Nat.nat(a + 1, auto)
}
fn wrap(n: Nat) -> P(n) { P.p(n.v) }
```

`P(next(a, h, k))` computes to `P(Nat.nat(a + 1, auto))`, where the facts `h` and `k` that this
`auto` used are arguments of the call and need not be facts in scope. So a type that is equal to
one that is known to be a type is not checked again: the second checker compares the recorded type
of a scrutinee, a `let` or a constant motive with the type it finds or expects and uses that, and
rejects the declaration if they differ; lowering computes the types it reads from accepted
declarations and does not check them again. *Why it is right.* A type found by the rules, or
expected by them, is well formed already. The recorded one is used only to compare it, and two
types that are equal by definition have the same values.

### 6.8 Holes

`?` is always an error, `E2001`. The diagnostic lists the goal type and every variable in scope
that the program can name, with its type and multiplicity; what is proved there without a name is
a `fact: ..`. Checking continues past a hole so that one run reports them all.

### 6.9 Passing a failure on

`e?`, with the `?` directly behind `e`, is the value of `e` when that is a success. Otherwise the function ends there: what it owns is freed, and
its result is the failure.

```vow
import "std/vec.vow";

type Read : Own { ok(text: Str), error(code: i64) }
type Size { ok(n: i64), error(code: i64) }

proc read(n: i64) -> Read { if n < 3 { Read.ok(Str.from_i64(n)) } else { Read.error(n) } }

proc both(n: i64) -> Size {
  let first = read(n)?;
  let second = read(n + 1)?;     // when this fails, `first` is freed
  let size = Str.len(first) + Str.len(second);
  Str.drop(first);
  Str.drop(second);
  Size.ok(size)
}

// What the second `?` means:
//   let ok(second) = read(n + 1) else { error(code) => { Str.drop(first); Size.error(code) } };

proc main() -> i64 { match both(2) { ok(n) => n, error(code) => 10 + code } }
```

1. **What `e` is.** A value of a data type with one constructor `ok` or `some`, which has at most one field that is not ghost, and at least one
   other constructor (`E2060`). `e?` is that field, or `Unit.unit` when there is none: `write(h, s)?;`.
2. **What the function gives.** Its result type has, for every other constructor of the type of `e`, one with the same name and the same fields: as
   many, of the same types, and ghost in the same places (`E2061`, which shows both types and the `let .. else` to write). It may have more
   constructors, and its own success may be another one or none. Nothing is converted.
3. **Which function.** The innermost one: a lambda and an operation in a `provide` are functions of their own. Its result type
   must be known, which that of a lambda in a `let` without a type is not (`E2064`).
4. **In which order.** `e?` is moved like a proc call (3.6), also in a `fn`: what stands before it in the sequence point has run, and nothing after it
   runs unless `e` is a success. `f(p(), q()?, r())` runs `p` and `q`, and `r` only then; the result of `p` is freed when `q` fails.
   In `par let x = f()?, y = g()?;` both calls end first (7.4); then the first failure in the order of the text is the result.
5. **Where.** Only the rest of the function may follow, for that is what is left out: a `let`, a statement or the final expression of its body, or of an
   arm, branch or block that ends the body. Anywhere else it is `E1058`: in a branch whose value is used after it, in the right operand of
   `&&` and `||`, in a type or a proof, in a `spawn`. In a loop a failure is the value of the loop, by `break`. So the loop must be the end of the body, or
   have a `?` itself: `let all = loop (..) -> Texts { let t = read(i)?; .. }?;`.
6. **What is freed.** Every owned variable that is alive there (7.2), the last one first, and what earlier parts of the same expression made. The function
   that does it is the one that `derive (free)` calls (5.8): `Str.drop`, `T.free`, `vec.free_all` with what frees the elements. The value of a type that
   itself fits rule 1 needs none: what it holds is freed, the first field first. `T.free_with` is called, and `vec.drain`, only where what frees an element is a proc. A `T.free` counts if it stands before this function, in this file or in one that it imports; one in another file counts only if that file was checked first. If there is none, or only a proc and this is a `fn`, it is `E2062`, which names the variable. An `io.Handle`
   has none, because closing a file can fail, and neither has a type parameter. A type that must not get lost simply has no `T.free`.
   A failure with an owned field cannot be taken out of a value that is only borrowed (`E2063`).

`e?` is a way to write a `match`. The arms are written out before anything is checked, and then every checker sees them like those of a
program, so a value that was freed twice or not at all would be refused. In a proof about a `fn` it unfolds as that `match`. `vow expand` prints for each
`?` what it does with a failure, and so do `vow query` and an editor at the `?`.

## 7. Ownership

### 7.1 Linear types

- A non-ghost binder whose type is linear is a **linear binder**: a parameter, a `let`, a
  constructor field, a `match` arm binder or a loop variable. A parameter or loop variable marked `ref` must have a
  linear type and is a **borrowed binder**.
- In ghost mode linearity does not exist: a linear or borrowed variable may be mentioned any
  number of times in types, ghost arguments and proofs, where it denotes its value.
- Whether a type is linear is decided by its **normal form**. A type parameter declared
  `Type(n)` ranges over `Type(n)`, so a linear type is never a valid argument for it
  (`Array(Str, 1)` is `E2002`).
- **`Type(0)` where `Own` is asked for.** In an application `f(a)` whose parameter has type `Own`,
  the argument `a` may have type `Own` or `Type(0)`. This is the only place where one sort is
  accepted for another. It applies to the argument itself, never inside a function type, and not
  to the sides of an equation, the arms of a `match` or a `let`. So code generic over `T: Own`
  uses each value exactly once, which is always allowed for a value that may be copied, and one
  `vec.Vec` serves `i64` and `Str`.

```vow
type Box(T: Own) : Own { box(x: T) }

fn id(ghost T: Own, x: T) -> T { x }

fn unbox(ghost T: Own, b: Box(T)) -> T {
  match b { box(x) => x }
}

// prints: hi
proc main() -> i64 {
  let s = unbox(id(Box.box("hi\n")));
  io.print_str(s);
  Str.drop(s);
  let n = unbox(Box.box(40));
  (n + n) - 80
}
```

In `id(i64, 5)` the result has type `i64`, and the variable it is bound to may be copied. The
binder of a `match` arm gets its multiplicity from the type of the field in this instance: in
`match b { box(x) => .. }` with `b: Box(i64)`, `x` may be copied; with `b: Box(Str)` it is linear,
or borrowed when `b` is. A data type keeps its own sort: `Box(i64)` is linear, because `Box(T)` is
declared `: Own`. A parameter `ref x: T` of a function over `T: Own` takes a variable of any `T`;
when `T` may be copied the value is passed as usual.

**Why it is sound.** In the model `Own` and `Type(0)` are the same universe of sets. `Own` adds only
a discipline on how values are used, checked by the ownership rules on elaborated
multiplicities. So the logic does not change, and three things hold for memory: the rule only
replaces a parameter `T: Own` by a type of sort `Type(0)`, never the other way round, so no linear
type is ever taken for a copyable one; a binder marked linear although its type may be copied is
harmless, because a body checked for `T: Own` uses the value exactly once; and lowering compiles
the elaborated body once per type argument, and the body was accepted for every `T: Own`, so it
never copies or drops a `T`.

| Place | Kernel | Second checker |
|---|---|---|
| Binder with a written type | the sort of the type; `Own` gives linear | the sort; many on a type of sort `Own` is `E2618`, linear on `Type(0)` is accepted |
| `let` without a type | the inferred type | the recorded type, as above (or 6.7) |
| `match` arm binder | the normal form of the field's type in this instance | the same, computed on its own; any other multiplicity is `E2618` |
| Constructor field, data type sort | the declaration only (`E2028`) | the declaration only (`E2624`) |
| `Eq(A, a, b)`, universe levels | `Own` counts as level 0 | the same |
| `Eq.elim` | the motive ends in `Type(k)` or `Own`. A proof of `Eq(Own, i64, T)` turns an `i64` into a `T`: closed proofs are reflexivity, so at run time `T` is `i64` | the same |

The second checker accepts `Type(0)` for `Own` wherever it checks a term against `Own`, not only
in arguments, since it sees normal forms, in which an argument may have been substituted
anywhere. This adds no more than the rule itself.

### 7.2 The rules

These apply to the runtime positions of every `fn` and `proc` body, after elaboration. Ghost
positions are ignored. Evaluation order is left to right.

1. A linear variable must be **consumed exactly once** on every path through its scope. It is
   consumed by appearing as: an argument for a linear parameter or constructor field; the value of
   a `let`; the scrutinee of a `match`; the initial value of a loop variable; an argument of
   `continue`; the value of `break`; the base of an `Eq.elim`; or the result of the enclosing body,
   block or arm.
2. It is **borrowed** by appearing as an argument for a `ref` parameter, or as the scrutinee of a
   `match` when the variable is itself borrowed. Borrowing does not consume.
3. After a variable is consumed it may not be used again, neither consumed nor borrowed.
4. In one call, a variable passed as a `ref` argument may not be consumed anywhere in the other
   arguments of that call.
5. A borrowed variable can only be borrowed again, matched on or named by a `let`. It is never
   consumed, so it cannot be returned or stored, except where a view is wanted (7.5).
6. Matching on a linear variable consumes it and binds its linear fields as linear binders.
   Matching on a borrowed variable binds its linear fields as borrowed binders.
7. All arms of a `match` must consume the same set of linear variables from outside the match.
8. A loop body may borrow, but not consume, a linear variable declared outside the loop.
   Ownership enters a loop through a loop variable's initial value and leaves through `break`. (A variable that
   only a `break` consumes becomes such a loop variable before this is checked, 6.6.)
9. A function value never consumes a variable from outside, and a partial application holds no
   linear or borrowed argument (`E2509`). A lambda may *borrow* linear and borrowed variables from
   outside in two positions, which show how long it is there:
   - As an argument, for a parameter that may be copied, of a call with all its arguments of a `fn`
     or `proc` with a body or of a function variable. What it borrows counts as borrowed by that
     call, like a `ref` argument (rule 4).
   - As the value of a `let`. Its name then *holds* what the lambda borrows, and may only be
     called with all its arguments, be an argument as above, be named again by a `let`, or be used
     in another lambda in one of these positions; the new name or lambda holds the same.
     Anything else is `E2509`. Each use is a borrow of all that it holds, so none of that may have
     been consumed before (`E2520`).

   A lambda inside another borrows from outside of both only if both stand in such a position.
   As with `ref` arguments, a branch of a `par let` may borrow in this way what no other branch
   consumes (`E2532`), and what `spawn` starts may not borrow at all (`E2533`).

   A call that is given a function that borrows may not give it back. So the type of its result, as it is at this call,
   may have no function in it that exists at run time, neither as itself, nor in a field, nor in an argument of a type: `same(f)` with
   `fn same(ghost T: Type, x: T) -> T { x }` and such an `f` is `E2509`.

   The function that is called may not keep the one it is given either, in a `fun.Proc`, for a thread that it starts, in a channel or a
   vector (`E2521`). Its type does not show this, and nothing has to be written for it: the checker finds for each declaration which of its parameters it keeps, also where it
   only hands them on, and every call of it is checked against that. The message says where the function is kept, or, if that is in another file, by which declaration. What only calls its function takes every lambda: `vec.fold`, `http.serve`, `task.start`.
   - A function that is given to others keeps what it is given there: with `proc hand(f: F, k: proc(f: F) -> i64) -> i64 { k(f) }` the call `hand(lambda, keep)` is refused and `hand(lambda, calls)` is not.
   - What stands in a data value, in a vector or in the variable of a loop may not be a function that borrows or that keeps its arguments, for who reads it does not see which it is.
   - A parameter that is a function can be called with one that borrows and one that keeps in the same call: with `proc with_tx(f: F, body: proc(exec: F, later: proc(f: F) -> i64) -> i64) -> i64 { body(f, keep) }`
     a `body` that calls `later(exec)` is refused, and one that calls `exec` and gives something else to `later` is not. Only for a parameter of a lambda, and for a function
     that was read or that a call gave, such a call is always refused: nobody can be asked what it does with the two.
   - A declaration that nothing calls is checked, too.
   - A `compile fn g = f` is refused if `g` keeps a function that `f` only calls (`E2720`).

   A call whose result is a function takes no linear or borrowed argument either: the result might
   keep it (`E2509`). In a generic call the result is what the type given for `T` says. A result counts as a function
   if its type may still become a function type, as `if b { (a: i64) -> i64 } else { i64 }` with an unknown `b`, or if
   it is that of a proc that returns one. Nor may a lambda that borrows and has a name give one: with `let g: proc(n: i64) -> (m: i64) -> i64 = ..` the result of
   `g(1)` is `g`, waiting for `m`.

   In generic code the result may be a `T`, and the code does not see that this is a function type, or a type with a function in it. There the call
   is accepted, and the declaration is right only for a `T` without a function: where it is called with another one is `E2509`. This is so for a `T`
   that is the result, or a part of the type of the result, of

   - a call that is given a function which borrows: no function may be in the type given for `T`;
   - a call that is given something linear or borrowed, of a function that is not known, as the parameter `k: (a: Str) -> T`, or of `fun.call`,
     `fun.run` or an axiom: the type given for `T` may be no function type.

   If a caller gives its own `T`, the same holds for that one. A generic function that makes no such call takes every type, and so does
   every one that is only used in proofs. Two things are refused in the generic code itself: such a call whose result has a type that is no
   parameter of the declaration (one that a lambda takes, that was read from a field, or the variable of a loop), and the name of such a
   declaration as an argument for a function that takes all types.

   `k` below could give back the lambda, which borrows `s`, and `use` would call it after `s` was freed:

   ```vow-error
   // expect: E2509
   fn keep(ghost T: Type, k: (f: (n: i64) -> i64) -> T, use: (x: T) -> i64) -> i64 {
     let s = Str.from_i64(1);
     let r = k(fn(n) => Str.len(s) + n);
     Str.drop(s);
     use(r)
   }
   fn bad() -> i64 { keep((n: i64) -> i64, fn(f) => f, fn(f) => f(1)) }
   proc main() -> i64 { 0 }
   ```

   Let the function that is given call the other one, and return what comes out:

   ```vow
   fn keep(ghost T: Type, k: (f: (n: i64) -> i64) -> T, use: (x: T) -> i64) -> i64 {
     let s = Str.from_i64(1);
     let r = k(fn(n) => Str.len(s) + n);
     Str.drop(s);
     use(r)
   }
   fn good() -> i64 { keep(i64, fn(f) => f(1), fn(x) => x) }
   proc main() -> i64 { good() - 2 }
   ```

   The second kind of call, where what `f` gives could be a function that waits for more and holds `a`:

   ```vow-error
   // expect: E2509
   fn twice(ghost U: Type, a: Str, f: (a: Str) -> U, k: (u: U) -> i64) -> i64 { k(f(a)) }
   fn bad(s: Str) -> i64 { twice((ref b: Str) -> Str, s, Str.concat, fn(g) => 0) }
   proc main() -> i64 { 0 }
   ```

   Or write the code once more for the function type, where it is checked with what it knows. `vec.fold` is such a generic function, since it borrows the vector: what
   it collects is no function, whatever the vector holds. It may be a data type with a function in it. No program is built from one that collects
   either (`E3003`, `E3004`). [`internals/hidden.md`](internals/hidden.md) has the exact rule and why it is enough.

   A function without a name (a block, the result of another call, a field of a data value) takes no borrowed
   argument, since nothing would say who frees it (`E2509`); a linear one it consumes. Such calls are
   checked because proofs use them. No program is built from them (`E3003`, `E3004`).

   ```vow-error
   // expect: E2509
   fn joiner(n: i64) -> (a: Str, ref b: Str) -> Str { Str.concat }
   fn bad(s: Str) -> i64 { let g = joiner(1)(s); 0 }
   proc main() -> i64 { 0 }
   ```
10. A linear variable that is not consumed on some path is an error. There is no implicit drop:
    free a builtin value with its `drop` function and take a data value apart with `match`.

Violations are `E25xx` errors. Each names the variable, where it was consumed and where it was
used again or left unconsumed. The second checker checks the same rules on its own, by other means
(`crates/recheck/src/own.rs`), and refuses with `E41xx` what breaks one. `crates/cli/tests/mutants.rs`
changes functions of the library, the examples and the benchmarks at random, wants both to give the same
verdict on each, and runs what both accept in the reference interpreter, which watches the heap.

Three things follow from the rules and are easy to overlook:

- A path that reaches a `match` without arms does not exist. Nothing has to be consumed on it, and what stands after
  it is not looked at.
- What runs inside an argument runs once, when the call is made: `i64.add({ let n = Str.len(s); Str.drop(s); n })`
  is a function that holds a number.
- A copyable projection as a `ref` argument (a generic `ref x: T` with `T` = `i64`) borrows its root for the
  whole call, like any place.

### 7.3 Places

A *place* names a part of a value that something else owns:

```text
P ::= x                      a variable
    | f(.. P ..)             a call of a function that returns a part of an argument (7.5), such as vec.at
    | P.f                    a field (6.4)
    | K                      a constant (3.7), which has no owner
```

- A `ref` argument may be any place, or a literal (5.6). The callee borrows the part it names.
- Where the type may be copied (a generic `ref x: T` with `T` = `i64`), it may be any expression. Nothing has to be
  freed after the call, so the kernel binds the value before it: `f(i64, a + 1)` is `let x = a + 1; f(i64, x)`. A value
  of linear type needs an owner that frees it: `Str.len(Str.clone(s))` is `E2506`.
- A `match` on a place other than an owned variable borrows it: the arms see the linear fields as
  `ref` variables, and nothing is consumed. A `match` on an owned variable takes it apart.
- A projection or a field whose type may be copied can be read anywhere, as a value. One of
  linear type can stand only where a view is asked for (`E2050`, `E2505`): it cannot be passed to a
  parameter that owns, or be the result of a function that gives something new.
- In a type or a proof there are no such limits: there `vec.at` is an ordinary function.

The **root** of a place is its variable. A place in a constant has none, so nothing can consume it.

1. The root is borrowed for the whole call the place is an argument of, or for the evaluation of
   what is matched on. Another argument of the same call may borrow the same root again, but may
   not consume it, wherever it stands: `f(vec.at(T, v, i), v)` is `E2507`.
2. A linear field bound by a borrowing `match` is a `ref` variable. It is *part of* the variable
   that owns the root (or of nothing, when the root itself is a `ref` parameter). When that owner
   is consumed, its parts may not be used any more (`E2510`). The owner may be consumed in an arm
   when the parts are not used after that.
3. A copyable value read from a place is a copy, and stays valid.

```vow-error
// expect: E2503
import "std/vec.vow";
type P : Own { p(name: Str) }
fn drop_p(x: P) -> Unit { match x { p(name) => Str.drop(name) } }
proc bad(x: P) -> i64 {
  Str.len(x.name)
}
proc main() -> i64 { 0 }
```

**Why it is sound.** A reference lives as long as the call or the arm it was made for, or is a view with a name (7.5). While a call runs, its root has not
been consumed, by rule 1 (consuming is the only way to free or to change a linear value), and the
callee cannot consume it either. In an arm the parts are used only while their owner is intact, by
rule 2. The rule is checked for each path on its own, and `crates/linear/tests/random.rs` compares
the checker with a reference that enumerates paths. A loop body cannot consume a variable declared
outside, so an owner cannot disappear between two rounds.

**Order of evaluation.** Arguments are evaluated from left to right. For a place this means: its
index and the other arguments of a projection are evaluated when its turn comes, and the element
is loaded then. An element of several words is loaded into several registers; this is not a copy
in the sense of the language, because a borrowed value is only read.

The calls of procs in a statement run in the order of the text, each once. What is computed without them, a sum or a call of a `fn`, comes when it is used, so
it can come behind a proc that stands further right. That can be seen only when it ends the program (5.13): `two(big + 1, say(3))` runs `say`, and then ends at the
sum. It never comes before a proc that stands further left. `let a = big + 1; two(a, say(3))` ends before `say`.

A value that a call reads and also consumes is read first: `put(v, i, f(v[i]))` is `let x = f(v[i]); put(v, i, x)`, and so is
`pair(v, vec.len(v))`. This happens when an argument consumes an owned variable that a later one reads; an argument contains no proc calls, so the
order makes no difference to what is computed. Two arguments that each read what the other consumes stay an error, and so does one that consumes what another lends (rule 1).
In `a && b` and `a || b`, a `b` that consumes an owned variable has to run in any case, or the variable would be left over. So both
sides are computed when `b` calls no proc and has no loop, and `b` cannot rely on `a` for a proof there.

**In core terms** a projection is an ordinary call, and a field an ordinary `match`. A `match` that
borrows is marked `borrow` in the elaborated term. The kernel sets the mark. The ownership checker
requires it when what is matched on is a place other than an owned variable, or an owned
variable whose field is read; allows it on an owned variable, which is `match ref`; and refuses it on any other value
that is not a block or a new value of a data type. It gives the arms' variables the multiplicity `ref`. The second
checker derives the multiplicities on its own and requires the mark to agree with them (`E2651`).
The mark has no meaning for reduction.

### 7.4 Parallel calls and threads

`par let x = f(a), y = g(b);` means what `let x = f(a); let y = g(b);` means, and may run the calls
at the same time; proc calls inside the arguments come before all of them, and a block, an `if`, a `match`, a loop or a `with { .. }` in which there is one does so as a whole.
So do the `p` of a `p with { .. }` (3.7) and, up to the last one with an `e?`, its new values. Any other sum or call of a `fn` in an argument belongs to its
branch: `par let x = f(1), y = g(big + 1);` runs `f` and ends at the sum, one before the other or both at once. `spawn f(a);` starts a `proc` returning `Unit` in a thread of its own. The
rules (a branch does not use an earlier result, what one borrows no other consumes, what is
spawned owns its arguments) make data races impossible; [`THREADS.md`](THREADS.md) states them and
argues why they are sound. In core terms `par let` is the nested `let`s with a mark and `spawn` a
`let` with a mark. The marks mean nothing to reduction or equality; a branch of a `par let` is checked
without the results of the branches before it.

### 7.5 Views

A function may return a part of what it borrows. The arrow says so, and callers know from it what stays borrowed:

```vow
import "std/vec.vow";
type Pair : Own { pair(a: Str, b: Str) }

fn longer(ref p: Pair) -> ref Str { if Str.len(p.a) < Str.len(p.b) { p.b } else { p.a } }

// The result is a part of `names`, not of `other`.
fn at_or(ref names: vec.Vec(Str), i: i64, ref other: Str) -> ref(names) Str {
  if 0 <= i && i < vec.len(names) { names[i] } else { "" }
}

proc main() -> i64 {
  let p = Pair.pair(Str.clone("one"), Str.clone("three"));
  let x = longer(p); // `x` names the text in `p`; nothing is copied
  let n = Str.len(x);
  let pair(a, b) = p; // `p` is taken apart, so `x` may not be used after this
  Str.drop(a);
  Str.drop(b);
  n
}
```

The rule, in full:

1. The result of a function `-> ref(a, b) T` is a *view*: a part of what `a` and `b` borrow. `-> ref T` names all `ref` parameters.
2. A view is a variable, a field of a view, a call of a function `-> ref T`, a constant or a string literal; a constructor, all of whose fields of
   linear type are views; and a block, an `if`, a `match` or a loop whose ends are all views.
3. Its *anchors* are the variables that it is a part of: for a variable the variable itself, or its anchors if it is a view with a
   name; for a call the anchors of the arguments that the arrow names; for the other forms those of all their parts.
4. `let x = view` gives a view a name. `x` is borrowed, and it may not be used after one of its anchors was consumed (`E2510`). So does
   `ref x: T = view` in a loop; `continue` gives it a view that has no anchor which the first one had not (`E2553`).
5. The body of a function `-> ref(a, b) T` is a view with no other anchors than `a` and `b` (`E2553`). The same holds for every block:
   no anchor is a variable of the block itself (`E2503`, `E2553`).
6. A view stands as a `ref` argument, as what a `match` looks at, as the value of a `let` or of a `ref` loop variable, as a part of
   another view and as the result of a function `-> ref T`, and nowhere else (`E2505`, `E2050`).

With a loop variable that is a view, a loop walks along what is there:

```vow
import "std/text.vow";

// How many lines of `s` are longer than `n` bytes. No line is copied.
proc long_lines(ref s: Str, n: i64) -> i64 {
  loop (ref rest: text.Part = text.whole(s), found: i64 = 0) -> i64 {
    if text.part_len(rest) == 0 {
      break(found)
    } else {
      let line = text.part_before(rest, '\n');
      continue(text.part_after(rest, '\n'), if n < text.part_len(line) { found + 1 } else { found })
    }
  }
}
```

What this leaves out, and why:

- A view is not a new kind of type. A `T` whose values may be copied needs no view, since the function gives the value (`E2551`).
- `vec.Part(T)` and `text.Part` are views of a run of elements or bytes, made with a constructor (2): a vector and two bounds, proved to be
  inside of it. A type of your own works the same way. Only a constructor with a field whose type names the type itself makes no
  view: that field is a block on the heap, which nobody would free (`E2552`). So with `type Expr : Own { num(n: i64), add(a: Expr, b: Expr) }`
  `Expr.num(1)` can be a view, `Expr.add(x, y)` cannot. Ghost fields do not count.
- A new value inside a view would have no owner: `if b { p.a } else { Str.from_i64(1) }` is `E2506`.
- A view cannot be changed. To change a part, take it out, change it and put it back (`vec.swap`, `x with { f = e }`).
- A function `-> ref T` is called by its name and with all its arguments (`E2051`); a function type has no such arrow.
  A branch of a `par let` borrows views and gives none (`E2050`), and a thread borrows nothing (`E2533`).
- In types and proofs the arrow means nothing: `longer(p)` is the text.

**Why it is sound.** By induction on the form, what a view shows is stored in its anchors, is static data, or is held in registers that
show such parts: a constructor allocates only for a field that has its own type inside, and such a one is no view. An anchor that is owned is consumed at
most once, and no use of the view comes after that (4). An anchor that is a `ref` parameter is owned by a caller, who keeps it
as long as the call and, by the signature, as long as its result (3). A loop cannot consume what is outside of it, so the
anchors of its `ref` variables are there in every round (4). No anchor leaves its scope (5). A view is never
consumed (6), so nothing is freed twice. `crates/linear/tests/random.rs` compares the checker with a reference that
enumerates paths, on 60,000 random terms; the second checker has the rule in `crates/recheck/src/own.rs`, as sets of anchors for each variable.

## 8. Proofs

### 8.1 Arithmetic automation: `auto`

`auto` is a proof found by the arithmetic solver (`crates/arith`). The first checker believes the solver. The second one asks it for a
**certificate**, a list of steps such as "2 times this fact plus that one", and accepts the proof only when its own reader follows each step to a contradiction. It
must be checked against a known goal. The goal and every hypothesis in scope are put in normal
form. A **fact** is an equation or comparison of `i64` terms (`Eq(Bool, c, true)`,
`Eq(Bool, c, false)` with `c` made of `i64.eq`, `i64.lt`, `i64.le`, `&&`, `||` and `!`, or
`Eq(i64, a, b)`), and an equation of `Bool`s. A goal whose two sides are definitionally equal is
accepted and elaborated to `refl` without the solver (so every true fact about literals: `0 <= 4`).
What the solver does not prove, laws (8.2) and then a search (8.3) may. A goal that is not proved is
`E2035` when it is a fact, which lists the goal, the facts and, when it finds one, a counterexample,
and `E2034` when it is an equation of another type, or something else.

A condition may have its own message. Beside `f` stands a function `f.says` with the same parameters, whose value is a `said.Text` (`std/said.vow`). When a call of `f` is the
goal, is not proved, and `f.says` can be computed for its arguments, that text is the message of `E2035`:

```vow-error
// expect: E2035
import "std/said.vow";

fn even(n: i64) -> Bool decreases n { if 1 < n { even(n - 2) } else { n == 0 } }

fn even.says(n: i64) -> said.Text { said.Text.number(n, said.Text.text(" is odd", said.Text.end)) }

fn half(n: i64) -> i64 where even(n) { i64.div(n, 2) }

fn three() -> i64 { half(7) }              // 7 is odd
```

`said.Text.quote` puts a part of a `Str` argument into the text, and `said.Text.at` points at that part in the literal of the program. The message is never part of a proof: a wrong `f.says`
makes a wrong message and proves nothing.

`auto` is accepted when the solver proves that the goal follows from the facts among the
hypotheses for every assignment of 64-bit values to the unknowns, under the wrapping semantics of
5.2. The solver is sound and incomplete. It is first given the hypotheses nearest the goal, then
more, up to all that share an unknown with it, directly or through others. The rest can prove it
only by contradicting each other, which is asked last. Each attempt uses a subset of the real
hypotheses, so whatever it proves follows from the full set. A branch condition is a hypothesis in the branch (`if c with h`
names it; `auto` uses it anyway).

| It decides over | |
|---|---|
| Sums and products | every rearrangement, modulo 2^64: `g * (a + b) == g * a + g * b`; and what is a sum of multiples of the equations in scope |
| Bounds of a product | from proved bounds of its factors. It never assumes that a product does not wrap |
| `i64.add_fits` and so on | whether the exact sum, difference or product of two such terms is an `i64`: as a goal, and as a fact in a branch |
| `i64.div`, `i64.rem` | by a literal, and by a divisor that is shown to be positive. For `q`, `r` of `a` by `d`: `a == d * q + r`, `\|r\| < \|d\|`, the sign of `r` that of `a` |
| `if` between numbers | `min`, `max`, `abs`, saturation, tables of values: the cases that matter, also of several `if`s at once |
| `and`, `or`, `xor` | masks, bounds, and `or` of numbers without common bits as a sum |
| Shifts by a literal | as multiplication and division by a power of two |
| Anything else | is an unknown, the same one where the same is written after computing. Which proof a call is given does not matter: `Array.get(i64, n, a, i)` with either bounds proofs is one unknown |

```vow
// A cell of a table is in the table. The bound on the size excludes that `h * w` wraps.
fn cell(h: i64, w: i64, r: i64, c: i64,
) -> 0 <= r * w + c && r * w + c < h * w where 0 <= h && h <= 1000000 && 0 <= w && w <= 1000000, 0 <= r && r < h, 0 <= c && c < w { auto }

fn slot(hash: i64, size: i64) -> 0 <= i64.rem(i64.and(hash, 9223372036854775807), size) where 0 < size { auto }

fn nibbles(b: i64) -> Eq(i64, i64.or(i64.shl(i64.shr_u(b, 4), 4), i64.and(b, 15)), b) where 0 <= b && b < 256 { auto }
```

The solver does not know anything about division by a number that may be negative, or find a case split for products of
three unknowns. Its work is counted in
steps, so it always ends, within a fraction of a second; when it stops for that reason the
diagnostic says so, and a `ghost let` with a step in between helps. Facts that do not matter may
be in scope: they only cost steps. That the proof does not matter is sound because `Eq(Bool, a, b)`
has at most one value (`sort.same_proof` in `std/sort.vow` for `b = true`). The rules and their
arguments are at the top of `crates/arith/src/lib.rs`; its tests compare it with an exhaustive check
on narrow widths and with random values on 64 bits. The steps of a certificate are listed at the top of `crates/recheck/src/certificate.rs`. That file and those
beside it share no code with the solver.

### 8.2 Laws and fields

When the facts in scope do not prove a goal, `auto` looks at its unknowns and those of the facts:

- For `f(a, ..)` it uses `f_nonneg`, `f_lo`, `f_hi` and `f_is`, when `f_nonneg(a, ..)` has a type
  that is a fact; for a variable of type `D(n, ..)`, `D.len_nonneg(n, .., x)`. A law must be
  declared before the goal, in the file of the goal or in that of `f` or `D`: what is accepted in a
  file depends on nothing else in a program.
- For a function of a call, `f(.., g(b, ..))` with the call, or a variable that a `let` bound to it, as the last argument, it
  uses `f_h(b, ..)`, where `h` is the last part of the name of `g`: `Str.len_push` for `Str.len(Str.push(s, c))`. When there
  is a law `f_h_is`, it uses that instead: `vec.len_push_is` for `vec.len(T, vec.push(T, v, x))`, which says what the length is
  in every case, so that a chain of pushes has a known length. Facts that such a law needs beyond the arguments of `g` have
  to follow from those in scope. So one says about a function of one's own, `size_insert`, how large an `insert` makes a tree.
- For a field `x.f`, or a function that returns one, it uses every field of `x` that is a fact.
- For a term that mentions a variable `x`, when `Eq(D, x, b)` is in scope and `D` is not `i64` or
  `Bool`, it uses that the term is equal to the same one with `b` for `x`, by `Eq.elim`. So in the arm
  `c(a, b)` of `match x`, for an `x` that exists at run time or a ghost, it knows that `x.a` is `a`, and
  what a function makes of `x`, as far as that computes.

Each is checked like a term of the program and added to it: `auto` becomes
`{ ghost let _ = Str.len_nonneg(s); auto }`. So nobody has to trust this. At most 32 are used for
one goal, and at most 16 equations; a message shows the 8 nearest to the goal. A law that needs a proof itself (`Str.byte_lo` needs that the index is in bounds) may use
laws for it. Other lemmas are brought into scope with `ghost let _ = lemma(..);`.

```vow
fn clamp(x: i64, n: i64) -> i64 { if x < 0 || n <= 0 { 0 } else if x < n { x } else { n - 1 } }
fn half(n: i64) -> i64 decreases n { if n <= 1 { 0 } else { half(n - 2) + 1 } }

// By induction on `n` (8.3).
fn half_lo(n: i64) -> 0 <= half(n) && (n < 0 || half(n) <= n) { auto }

// `clamp` computes, so nothing has to be said about it; `half` is recursive and has a law.
fn pick(n: i64, ref a: Array(i64, n), x: i64) -> i64 {
  if n <= 0 { 0 } else { a[clamp(half(x), n)] }
}
```

### 8.3 Equations, cases and induction

When neither the facts nor the laws prove a goal that is an equation of any type, `auto` searches for a proof:

- **Equations.** What is equal can stand for each other in any call, constructor and field, and also in the bounds proofs that
  come with an index. Equal constructors have equal fields; different ones prove everything. An `i` and a `j` that the solver
  proves equal give equal `v[i]` and `v[j]`.
- **Unfolding.** A call computes when it is known what its `match` or `if` looks at, also for a function with `decreases`.
- **Cases.** An open `if` or `match` in the goal is looked at in each of its cases.
- **Lemmas.** Of every function `f` in the goal or the facts, the lemmas `f_..` whose result is an equation are used, where a law
  may be declared (8.2). Their arguments are found by comparing a call in the result of the lemma with those that are there, or one in its
  conditions when the result has none, and their conditions have to follow. Of several that say the same, one is used. So `a == b` gives `Eq(T, a, b)` by the `T.eq_true` of `derive (eq)` (5.8). A parameter or a field of the type `(ghost k: i64) -> p(k)` is used like a lemma. For two values of a type
  `D`, or of `m.D`, the lemma `D.ext` or `m.ext` that says when they are equal is: `vec.ext` for vectors.
- **Induction.** The body of a lemma may use the lemma for something smaller: a part of the argument that a function in its
  result recurses on, or arguments for which the measure of such a function decreases.

```vow
type Nat { zero, succ(n: Nat) }
type Steps { done, step(at: i64, rest: Steps) }

fn add(a: Nat, b: Nat) -> Nat { match a { zero => b, succ(k) => Nat.succ(add(k, b)) } }
fn add_zero(a: Nat) -> Eq(Nat, add(a, Nat.zero), a) { auto }
fn add_succ(a: Nat, b: Nat) -> Eq(Nat, add(a, Nat.succ(b)), Nat.succ(add(a, b))) { auto }
fn add_comm(a: Nat, b: Nat) -> Eq(Nat, add(a, b), add(b, a)) { auto }

fn sum(n: i64) -> i64 decreases n { if n <= 0 { 0 } else { sum(n - 1) + n } }
fn sum_is(n: i64) -> Eq(i64, 2 * sum(n), n * (n + 1)) where 0 <= n { auto }

fn count(s: Steps) -> i64 { match s { done => 0, step(_, r) => count(r) + 1 } }
fn onto(s: Steps, t: Steps) -> Steps { match s { done => t, step(a, r) => onto(r, Steps.step(a, t)) } }
fn onto_count(s: Steps, t: Steps) -> Eq(i64, count(onto(s, t)), count(s) + count(t)) { auto }
fn same(ghost v: Array(Nat, 8), i: i64, j: i64) -> Eq(Nat, v[i], v[j]) where 0 <= i, i < 8, i <= j, j <= i { auto }

type Colour { red, green, blue(n: i64) } derive (eq)
type Month = i64 where 1 <= self && self <= 12
fn next(c: Colour) -> Colour { match c { red => Colour.green, green => Colour.red, other => other } }
fn next_twice(c: Colour) -> Eq(Colour, next(next(c)), c) { auto }
fn next_same(a: Colour, b: Colour) -> Eq(Colour, next(a), next(b)) where a == b { auto }
fn after(m: Month) -> Month { if m == 12 { 1 } else { m + 1 } }
fn after_differs(m: Month) -> after(m) != m { auto }
```

**`auto(f, !g)`** uses the lemma `f` as well, whatever its name is and in whichever imported file it stands, and leaves `g` out. Any number of names may
stand there. `f` and `g` are functions or axioms with parameters whose result is an equation or a condition; anything else is `E2034`. A lemma that is named is used before the others, in the same
way: its arguments are found by comparing calls, and its conditions have to follow. The lemma that is being checked may name itself, which changes nothing: it is used for something smaller. So `ghost let _ = f(x);` is still what helps when no call in it says what `x` is.
`!g` also holds for the laws of 8.2 and for the lemma that is being checked, which then is not used for something smaller. Facts and functions in scope are always used.

```vow
type Row { end, more(n: i64, rest: Row) }
fn size(r: Row) -> i64 { match r { end => 0, more(_, t) => size(t) +% 1 } }
fn then(a: Row, b: Row) -> Row { match a { end => b, more(n, t) => Row.more(n, then(t, b)) } }
fn both(a: Row, b: Row) -> size(then(a, b)) == size(a) +% size(b) { auto }

// `both` is not named after `size` or `then`.
fn twice(a: Row) -> size(then(a, a)) == size(a) +% size(a) { auto(both) }
```

A lemma has to say enough for its own induction. `auto` does not find that `count(onto(s, Steps.done))` is `count(s)`, because the case of
a step is about another list than `Steps.done`: it proves the statement about every `t`, `onto_count`, and then uses that.
In the same way `add_comm` needs `add_zero` and `add_succ` in front of it.

The proof is a term of the language with `Eq.elim`, `match` and calls, which stands in the place of `auto` in the elaborated
program, and both checkers check it like a proof that was written. A lemma that is proved by induction is a recursive function
like any other, with its check of termination. So the search is not trusted.

Its limits count steps, not time, so the answer is the same on every machine: 8 rounds, 32 cases of which 4 are inside each other, 64
uses of lemmas and 64 unfolded calls in one case, and the work of one search. A search also stops after a few questions that the solver
does not settle. The searches of a declaration that find nothing share one amount of work, about 0.2 s; those that find a proof do not count.
A proof that is cut off by one of these needs a `ghost let` with a step in between, or a lemma.

A message says small values for which the goal is false, computed also through functions with `decreases`. It does so only if every fact
in scope was computed for them too and holds. Where the solver alone has values, the message says that it cannot exclude them, and which fact
it did not look at. Otherwise there is the case that is left, and a lemma to write, if the goal follows from it and no values refute it:

```text
error[E2035]: the arithmetic solver could not prove `h`, argument 3 of `need`
  = goal: count(app(a, b)) == count(a) + count(b)
  = hint: declare this lemma before, which `auto` proves and then uses here: `fn count_app(ghost a: Steps, ghost b: Steps) -> ..`
```

Where an argument of a recursive function in the goal is a number, a constructor or a variable that stands twice, the lemma may be one about every such argument:
for `len(onto(l, L.nil)) == len(l)` it is `fn len_onto(ghost l: L, ghost k: L) -> len(onto(l, k)) == len(l) + len(k)`. `auto` tries up to 12 statements of this kind, only for the message, and
shows one only if it proves it and the goal with it. It does not declare it: a proof by induction is a function that calls itself, and that is a declaration of its own.

## 9. Runtime and targets

### 9.1 What runs

Only code reachable from `proc main()` and from the exports is compiled. After ghost erasure
every run-time value is an `i64`, `Bool`, `Unit`, `f64`, a builtin type such as `Str` or `Array`, or a
data type, linear or not; functions appear only as arguments that are compiled away (5.5), and as
values of the types of `std/fun.vow` (5.7).
`main` is declared `-> i64`, or without a result, which is the status 0 (3.7). Its result is the exit status of a native program (low 8 bits) and the return value of the
exported `main` in WebAssembly. A file without a `main` is a library; a `main` of any other type is
an error (`E3002`), which `vow check` reports, too. Evaluation is strict and left to right.

Three kinds of recursive calls are guaranteed not to grow the stack, so they may run for any number of iterations:

1. A call in tail position to the enclosing function itself.
2. A call to the enclosing function whose result goes straight into a constructor in tail position: `cons(x, f(rest))`, also
   through several constructors, `cons(x, cons(y, f(rest)))`. The value is made first, with room for the rest, and `f` goes on as a loop that
   fills it. In detail:
   - The value has to be of the type that `f` returns. If several fields have such a call, `node(f(l), x, f(r))`, the last one is a
     loop, and the others are calls like any other: a tree takes stack for its depth to the left.
   - What stands after the call in the constructor would run after it. The call is a loop when that is only variables, numbers, constructors and
     arithmetic of these (a division only by a number; a sum that is tested, 5.13, is tested before the call); else give it a name before the call: `let y = g(x); cons(f(rest), y)`.
     If `f` is a proc, its call comes before every other field, so this holds for those in front of it, too: `cons(g(x), f(rest))` is
     a loop when `f` is a `fn`.
   - `let r = f(rest); cons(x, r)` is the same, if what stands between the two is of this kind, and so is `if c { r } else { cons(x, r) }` after it.
   - A function with a body of more than 100,000 nodes, or near a limit of the backends (`E3012`), stays as it is.

   Nothing else changes: a program has no name for the value that is not complete yet, so no part of it, no other thread and no
   `extern proc` can look at it, and if the memory runs out in the middle the program ends as it always does.

3. A call in tail position to a proc of the same group (5.9), so a state machine can be one proc for each state and run for ever. A loop at the
   end of a proc counts, too: `loop (..) { .. break(f(x)) }`. The procs that call each other in this way are compiled as one, with a number that
   says which of them runs, on every target and also with `--no-opt`.

For 1 and 3 the call is in tail position also as `let r = f(x); r`, and as the last statement `f(x);` of a proc without a result. A group that is
as one proc beyond a limit of the backends (`E3012`: more than 1,000 parameters, for example) keeps its calls.

Any other recursion, a call whose result a function gets (`vec.push(T, f(rest), x)`, `1 + f(n - 1)`) included, may use stack space,
as much as the optimiser leaves it (9.5). How deep a recursion goes is known when its measure says so,
`decreases` or that of a proc that `ends by` it (5.12), in one of two ways:

- At every recursive call the measure is at most a number, by the `where`s of the function and the conditions around the call:
  `fn sum(n: i64) -> i64 where n <= 1000 decreases n` is active at most 1001 times.
- Every recursive call leaves at most two thirds of the measure, as in what takes one half after the other. Then it is active at most 110 times.

Members of a group (5.9) that call each other in a circle count together. If the measure of each of them is at most `K` wherever it calls
one of them, at most `K + 1` calls are active, of all of them together, and at most 110 if every such call leaves at most two thirds of it.

The calls in tail position of 1 to 3 do not count here: a group whose procs call each other in no other way takes what one call takes, that of
the proc that needs the most. If all recursion in a native program has a bound, the compiler adds up what the calls take
in the finished code, and every thread gets a stack that is large enough, `main` too when the system gives it less (64 KB are taken to be there
in any case): such a program does not overflow its stack. `vow check --stack` (chapter 10) says how much each thread needs, and names the recursion that
has no bound: one on data is as deep as the data, and a `proc` that calls itself without a measure may do so for ever.
No thread gets less than it may need: if the system has no room for its stack, the program ends with status 134 and
`cannot start a thread with a stack of 1073741824 bytes`. A smaller number in a `where` helps then.
A function that calls C has no bound either, recursive or not, and nor has what calls it: nobody knows how much stack C takes, or how often it calls back.
In a program that calls C, `main` keeps the stack that the system gives it. In a library for C every function runs on the stack of its caller, which
no compiler of Vow can make larger.

A program without a bound has the stack that the system gives to `main`, for every thread. A native executable that overflows it
prints `stack overflow: the recursion is too deep` on the
standard error and is killed by `SIGSEGV` (status 139 in a shell; on Windows it ends with `0xC00000FD`); a page below every stack that nothing may touch makes sure of
it. In WebAssembly the engine decides how large a stack is and what a call takes. `web/vow.js` prints the same and gives the status 139 for `main` in every
engine, and an `export` throws a `VowAbort` with these words and the code 139. Running out of memory ends the program with status 134.

### 9.2 Erasure and instantiation

Lowering (`crates/lower`) does this:

- **Erased.** Ghost parameters, arguments, fields and `let`s, the equation binder of
  `match ... with h`, all types, and every value whose type normalises to an `Eq`. A value of an
  erased type in a non-ghost position (a `let`, an argument, a constructor field) is still
  evaluated, in source order, when it calls a `proc`, contains a loop or consumes a linear
  variable, at any depth; otherwise it is dropped (it is pure and total). A function whose result
  type is an `Eq` returns `Unit`.
- **Runtime types.** The type of every runtime parameter, field, `let` and result is put in normal
  form and must be `i64`, `f64`, `Bool`, `Unit`, `Str`, an array, an `Eq` (erased), or `D(args)` for a
  data type with at least one constructor (`E3010`) that does not contain itself, directly or through other types, unless
  it is linear or it does so only in a vector or a handle of 5.3 (`E3005`). A universe is `E3006`, a function type `E3003`, anything else `E3007`.
- **Type and value parameters.** A parameter of a data type, or a ghost parameter of a function,
  whose type normalises to a universe (`Type` or `Own`) or a function type is a *type parameter*.
  The data type or function is instantiated once per list of type arguments. Every other
  parameter is a *value parameter*: it stays abstract, so a value argument never changes a
  representation (`Below(3)` and `Below(n)` have the same layout). A type argument may depend on
  values known only at run time (`vec.Vec(Array(i64, n))`): one instance serves all `n`. What a
  type parameter stands for must be known, though: a type that comes out of a value, or a field
  whose type needs a value argument to normalise (`x: pick(b)`), is an error (`E3009`, `E3007`).
- In a recursive linear type with parameters, `type List(T: Own) : Own { nil, cons(head: T, tail: List(T)) }`,
  each `tail` is a pointer to a block that holds one `List(T)`, and `head` is stored in the block in
  its words, whatever `T` is. A field that contains the type through other types, such as `p: Pair(Tree, Tree)` in
  `Tree`, is a pointer to a block that holds the whole field.
- **Calls** at run time pass exactly as many arguments as the callee has parameters (`E3004`), to a
  global `fn`, `proc`, constructor or builtin, or to a function argument; an axiom has no
  implementation (`E3008`).
- **`Eq.elim`** at run time is its base value, which is allowed only when the base and the result
  have the same representation (`E3011`).
- A function may have at most 1000 instances, which rules out polymorphic recursion (`E3013`).
  Programs over a backend limit are `E3012`.

### 9.3 Representation

- Memory is one linear address space managed by an allocator that is part of every program that
  allocates. Adjacent free blocks are merged, small ones at the latest before the heap would grow,
  so a program whose live memory is bounded has a bounded heap. A string or vector that is the last
  block in the heap grows where it is. In native programs the pages inside of free space may go
  back to the system while the program runs.
- `Array(T, n)` is a pointer to a block holding the length and `n` elements. `T` must be a closed,
  non-linear runtime type.
- A value in memory, as an element of an `Array` or a `vec.Vec` or in the block of a recursive type, takes the bytes of its fields, and with
  several constructors a number that says which. That number takes one byte, or two with more than 256 constructors. An `i64`, an `f64` and what is a pointer
  take 8 bytes, a `Bool` one. A refinement of `i64` (5.11) takes 1, 2 or 4 bytes if its condition says of both ends that the number fits, with a sign
  or without:

  | declared | bytes | | declared | bytes |
  |---|---|---|---|---|
  | `u8`, `i8` | 1 | | `type Rgb { rgb(r: u8, g: u8, b: u8) }` | 3 |
  | `u16`, `i16` | 2 | | `type Token { token(kind: u8, start: u32, len: u32) }` | 12 |
  | `u32`, `i32` | 4 | | `type Colour { red, black }` | 1 |
  | `type Percent = i64 where self in 0..=100` | 1 | | `type Sale { sale(price: i64, percent: Percent) }` | 16 |

  Fields stand in an order that leaves few gaps. A number is at a multiple of its bytes, and a value with fields at a multiple of what its largest number takes, as
  its own bytes are: an `Rgb` can be at any address, a `Token` at each fourth. A type that would take as much room
  with narrow fields has fields of 8 bytes; one that is in blocks of its own (a recursive one) has them if its block would be as large.
- Comparisons of the number with constants count, joined by `&&`, `||`, `!` and `if`, and what the solver of `auto` proves of a condition that computes something: `0 <= self && self * 2 in 0..256`
  and `self - 48 in 0..10` take one byte. Both checkers prove the ends. In a condition `*` and `+` wrap around, so `where self * 2 < 256` takes 8 bytes: 2^62 is such a number, also with
  `0 <= self`. `-2^63` is one for `self * 2 in 0..256`. Say `self in 0..128`.
- In `type Below(n: i64) = i64 where self in 0..n` the end is a parameter, which can be known only at run time, so a `Below(n)` takes 8 bytes with every `n`: a function may work on an
  `Array(Below(n), k)` for all of them. A field that is declared as `x: Below(100)` takes one byte, because it is 100 for everybody. With
  `type Half(n: i64) = i64 where 0 <= self && self * 2 in 0..n` a field `x: Half(100)` takes one byte, too: the solver is asked for the 100, and both checkers prove the ends. A field
  `x: Half(m)` with a parameter or another field `m` takes 8 bytes, and so does one whose type is a parameter that is `Half(100)`.
- An `f32` ([`FLOATS.md`](FLOATS.md#f32)) takes 4 bytes, and so does a field `x: f64` of a type that has `ghost p: Eq(f64, F32s.round(x), x)` as a field, too.
- A `box.Box(T)` is a pointer to a block with the value, and an `arc.Arc(T)` one to a block with a lock, the count and the value.
- In registers, on the stack and as arguments numbers have 64 bits.
- `Str` is a pointer to a block holding a length, a capacity and bytes. `Bytes(n)` is a pointer to
  such a block of length `n`, one byte per element, so `Bytes.to_str` and `Str.to_bytes` only change
  the type. The empty string `""` takes no block.
- A `vec.Vec(T)` is one word, a pointer to `[length][capacity][elements]`; the empty vector is a
  pointer to a constant.
- A `const` of linear type (3.7) is in the memory when the program starts, in the same form as other values of its type but never freed or
  written: in WebAssembly the engine puts it there from the data of the module. In a native program the first 16 KiB of constants and string literals are
  copied when it starts, which takes less time than a system call for them. The rest is not copied on Linux and macOS: its pages in the file become pages of the memory that cannot be
  written. On Windows and FreeBSD it is copied, and its pages are made read-only then. One whose type may be copied
  is computed when the program is compiled and written where it is used.
- A `fun.Proc(A, R)` or `fun.Once(A, R)` is one word: `2 k + 1` for a function that place `k` made and that holds
  nothing, otherwise a pointer to `[k][env][captured variables]`. The places are numbered for each pair of
  run-time forms of `A` and `R`.
- A non-recursive linear data type is laid out like any other data type. In a recursive linear
  data type, each field whose type is the data type itself, or another data type with it as an argument
  (`kids: list.List(D)`), is a pointer to a heap block holding one value of the field's type.
  Building a value with such a field allocates the block, and the value owns it: a `match` that
  consumes the value frees the block, a `match` or a field access that borrows the value reads it. This
  does not depend on what is in the block. With `type Tag(T: Own) { tag(n: i64) }`, a field `t: Tag(D)` may be copied
  out of a borrowed `D`; the copy is the number, and the block stays with the `D`. A value that may be
  copied never has such a field (`E3005`), so no block has two owners or none.
- A call that consumes a linear variable is never dropped, wherever it stands and even when its
  result is unused or erased.

### 9.4 Host interface

- An `extern proc` becomes a WebAssembly import with the given module and name. Its parameters may
  have type `i64`, `f64`, `Bool` or `ref Str`, and its result `i64`, `f64`, `Bool` or `Unit`. An extern
  has no ghost parameters; a string is passed only as `ref Str`. The module name `vow` is reserved
  for the runtime, and externs that bind the same module and name must have the same types.
  Otherwise the declaration is `E3014`. An `i64` or `Bool` is passed as a Wasm `i64` (0 or 1 for
  `Bool`), an `f64` as a Wasm `f64`; a `ref Str` is passed as two `i64` values, the address of the
  bytes in the exported memory and their count.
- An `export fn` or `export proc` becomes a WebAssembly export under its own name. Its parameters
  may have type `i64`, `f64`, `Bool`, `Str`, `ref Str`, and at most one of a linear type (`T` or
  `ref T`); its result `i64`, `f64`, `Bool`, `Unit`, `Str` or a linear type. No export may be named
  `memory` or begin with `vow.`. Otherwise the declaration is `E3015` (`E3055`, `E3056`, `E3057`).
  Exports are compiled even when `main` does not reach them. The host proves nothing, so a condition
  (`where`) of an export is tested when it is called, and the program ends with status 133 if it is
  false. A condition that no program can test is `E4048`, except in a library for C. A `Bool` parameter is normalised on
  entry: any non-zero value the host passes is `true`. How JavaScript passes strings and linear
  values is in [`WEB.md`](WEB.md).
- `vow check` reports these errors for every `extern` and `export`, reached from `main` or not, and
  whatever the build target.
- The module exports its memory as `memory` whenever it has one.
- `vow build --emit obj|lib|shared` makes a library for C of the exports ([`FFI.md`](FFI.md#calling-vow-from-c)). An `export` there can also have several linear values, structs, arrays whose
  length is another parameter, functions of C as `proc`s and results in parts. `vow check` accepts these, and a build for WebAssembly refuses them with the codes above.

### 9.5 Targets and optimisation

| | `linux-x86_64` | `linux-arm64`, `macos-arm64`, `macos-x86_64` | `windows-x86_64`, `windows-arm64` | `freebsd-x86_64` | `wasm` in Node | `wasm` in a browser |
|---|---|---|---|---|---|---|
| Streams, arguments, environment | yes | yes | yes | yes | yes | those given to `loadVow` |
| Files and directories | yes | yes | yes | yes | yes | `io.unsupported()` |
| Locks of files: `fs.lock`, so `std/sqlite.vow` and `std/kv.vow` | yes | yes | yes, with [differences](internals/windows.md) | yes | `io.unsupported()` | `io.unsupported()` |
| Other programs and terminals: `std/process.vow`, `std/term.vow`, `std/pty.vow` | yes | yes | yes | yes | `io.unsupported()` | `io.unsupported()` |
| Clocks, random bytes | yes | yes | yes | yes | yes | yes |
| Waiting | yes | yes | yes | yes | yes | in a worker |
| Sockets, so `net` and `http` | yes | yes | yes | yes | in workers | `io.unsupported()` |
| `extern proc` | `E3900` when reached | `E3900` when reached | `E3900` when reached | `E3900` when reached | yes | yes |
| `extern "C" proc` ([`FFI.md`](FFI.md)) | yes, without threads | yes, on Linux without threads | yes | `E3900` when reached | `E3900` when reached | `E3900` when reached |
| `export` | in a library (`--emit`) | in a library, but not for `macos-x86_64` | in a library | no | yes | yes |
| `spawn`, channels | yes | yes | yes | yes | in workers | in workers, on a page that may share memory |
| `par let` | in threads | in threads | in threads | in threads | runs in order, or in workers (`--threads`) | runs in order, or in workers (`--threads`) |

`--target wasi` makes a module for hosts of WASI preview 1, such as wasmtime. It has files, streams, clocks, waiting and random bytes
as `wasm` in Node does. A program that reaches a socket, a `spawn` or a channel is `E3900` there, and a `par let` runs in order
([`WEB.md`](WEB.md#a-module-for-wasi)).

`--target wasi2` makes a component of a program with a `main`, for hosts of WASI 0.2. It has what `wasi` has, and sockets and channels; `spawn` is
`E3900` ([`WEB.md`](WEB.md#a-program-as-a-component)).

`--target component` makes a component of the exports, with a `.wit` file beside it, which names the interfaces of WASI 0.2 that they need. `spawn` is
`E3900` there, too. A host may drop a value of an owned type at any time, which frees it as a `?` would
(6.9), so an export with an owned type that no function frees is `E3900`, too ([`WEB.md`](WEB.md#a-component)).

Every target can be built on every machine. Without `--target`, `vow build` makes a program for the
machine it runs on, as `vow run` and `vow test` do. An executable for Linux is static, unless it calls C. One for
macOS needs macOS 11 or later, uses only `libSystem` and the libraries of C that it names, and has an ad-hoc signature, which the system
demands of every program for ARM64; a changed byte in it makes the system refuse to start it.
[`internals/arm64.md`](internals/arm64.md) lists the few things of macOS that show through. On an Intel Mac the memory of a program
grows to 32 GiB at most ([`internals/macos-x86.md`](internals/macos-x86.md)). One for Windows needs Windows 10 (version 1809) or later, on ARM64 Windows 11, and
libraries of the system only; its default name ends in `.exe`. [`internals/windows.md`](internals/windows.md) says what of Windows shows through.
One for FreeBSD is static and needs FreeBSD 14.4 or later ([`internals/freebsd.md`](internals/freebsd.md)).

`vow build --target web` writes a page: the module, the JavaScript that runs it and `index.html`
([`WEB.md`](WEB.md)). A WebAssembly module needs an engine with multi-value functions, saturating
conversions, bulk memory and, unless built with `--no-simd`, `simd128`. Only a program that reaches a `spawn` or
a channel, or a `par let` and is built with `--threads`, needs shared memory and atomic instructions, too
([`THREADS.md`](THREADS.md), section 5). `--small` makes a module for size instead of speed, and `--stoppable` one that its host can end
while it computes; a page and a module with threads always are that ([`WEB.md`](WEB.md)).

`vow build` optimises by default; `--no-opt` turns it off. As long as the stack and the memory are
enough, optimisation never changes what a program prints, what `main` returns, or whether it ends:
an endless loop stays one, also when nothing uses its result. What it does change is how much stack
a recursion needs, because it turns some recursion into loops. One that is too deep with `--no-opt`
may then give its result, and one without an end may run for ever, where without optimisation it
ends with a stack overflow. One without an end that puts its result under a constructor (9.1) takes memory until there is none.
Do not count on any of this.

Loops become vector loops on their own ([`VECTORS.md`](VECTORS.md)). Optimised code has no bounds
checks, since every index is proved; a program with axioms of its own gets them back. As a library that
uses memory of C, where they would say nothing, such a program is `E3015` ([`FFI.md`](FFI.md#arrays)).

### 9.6 Checking and trust

A declaration is *verified* only when the kernel and the second checker (`crates/recheck`, written
separately from this document) both accept it. The second checker re-checks the kernel's elaborated
form, ownership included. For arithmetic it reads the steps of the proof (8.1). With `--no-recheck`, which turns it off, the solver is believed.

The parser and the elaborator run only once, and what they get wrong both checkers would check. So the second checker
reads each declaration again from its file, with a parser of its own (`crates/recheck/src/read.rs`, `forms.rs`),
and compares it with the terms that were checked. Of a statement these are parameters, conditions, result, `decreases`, `needs`, the fields of a type, the
operations of a service, the law of an `axiom`, and the type and the value of a constant, which proofs know (3.7). Of a function they are the statement and the body, also for a member of
an instance, a `bench` block, and what `derive` or `by derive` writes. `E4109` is a difference, with the place of the first part that differs and both sides:

```text
t.vow:2:41: error[E4109]: the checked body of `f` does not do what the file says: the file says `a - b`, and what was checked is `(b - a)`
```

An `E4109` or `E4110` is a fault of Vow, of the compiler or of the comparison, and not one of the program, but for the names below. The message says so. Please
[report it](https://github.com/xnetcat/vow/issues) with the program. Until it is repaired, `--no-recheck` checks, tests, runs and builds the program: `vow build --no-recheck a.vow`. Then nothing is
compared and the kernel alone checks, so what runs can be something else than the file says. Another way to write the place that the message shows often does without the flag.

`E4110` is a declaration that is only in the file or only among the checked ones. A program that declares a name of the library for which this checker looks, such as `vec.Vec`, is `E4109`, too,
and so is a name that two files declare. A form that this parser does not know is no error; `vow check` lists the declaration as `not compared with its
file`. The library, the applications, the examples and the site have no such one. The length of a declaration does not matter: this parser stops at 20,000 operators, calls and `else` that nest in each other, and the first one refuses less than that
as nested too deeply (`E0103`).

**Bodies** are not elaborated a second time. The comparison walks the text along the checked term. Each node of the term is the one that the text says, by the rules of this document:
the operator and its order, the function or the variable that a name means, each constant and byte of a text, the arm for a pattern, what a `break` or a `continue` carries, which
operation of a service is meant. For an operator, `a[i]`, `for x in a` and `$"{a}"` it is the one function that they mean for the type of the value (3.7), and for a sum also the one of its package:
`a + b` of two `u64` is another function than `a +% b`, unless the package has `overflow wrap` (5.13). Or it is one of these, which the text leaves out:

| In the term | Why it can stand there |
|---|---|
| a `let` with a name that begins with `%`, for a call, a loop or a sum in an expression | its value is the text at the place where the name is used, and it stands in the branch where the text has it: `a && f()` calls `f` only behind the test, unless `f()` consumes an owned variable (7.3), and a sum of a branch of a `par let` stands in that branch (7.4). Each call of a proc and each `e?` is found once, in the order of the text. A sum that can end the program and a call of a `fn`, in which there can be one, are found as well, and none stands in front of a proc or an `e?` that is further left (7.3). So what is printed, and whether the program ends there, is as in the text |
| a proof, a `ghost let` with a fact | nothing of it runs, and both checkers check that it proves what is asked |
| the test of a sum (5.13) | it is found for each sum that says it needs it, with the same operands, in the same branch, and only where the file has `overflow trap` |
| a value into a refinement type or out of it (5.11) | it is the same value, and both checkers check the types |
| a first argument (3.7), a type of a variable | see below |
| what an `e?` frees when it leaves the function or the loop | each call is that of the one function which frees the type of its variable, the last variable first, and fields in their order (6.9). That none is left out both checkers check (7.2) |
| the name of the value of a match, the equation of an arm | it is another name for what the text matches on |

Two sums or calls of a `fn` with no proc between them can stand in the other order in the term, and either can stand behind a proc that is further right in the text (7.3). If one of them does not fit,
the program ends all the same; which one is named, and whether what is further right has run by then, can differ from the order of the text. Which files a file imports, and what its package says about sums, is what the loader found; the comparison takes it as given. The proof of a law is checked against the law,
and what else its term says is not compared.

A parameter, a `let` or a loop variable whose type is computed, as `f: Op(true)` with a type function `Op`, was checked with the function type
that comes out (5.5). For it the second checker computes the type from the text, and the two have to be equal by definition
(5.4). In such a type it does not compute a `match`, an `a[i]`, or a first argument that is left out and does not follow
from the types of the others. If the result depends on one of these, `vow check` lists it as not compared; the rest is compared.

**A first argument that a call leaves out** (3.7) is not in the text. In most calls the types decide it: its parameter stands in the type of an argument, both checkers check
that type, and another value would give another type. A refinement type hides that, because the comparison looks through it. There the comparison reads the type off the text by the rule of 3.7 and compares it, if something
that runs depends on it: which instance a member is taken from, the type of the parameters of a lambda, or that of a number. A value that no argument shows follows from the expected type. It is `ghost`,
so nothing that runs depends on it.

A function that a call leaves to an instance (5.14) is in no text and in no type, so it is compared wherever its parameter stands: with the function that the
instance has for the type in the parameter, or, for one of the first arguments that another argument shows, with the one that is shown. A `ghost` one that no argument
shows can be what the call was expected to give. If it is not that of the instance, or if its type is not found, `vow check` lists the statement as not compared.

The short forms of 3.7 are read by this parser, too, and compared with what they stand for. It counts the elements of a
table for `_` itself, and compares the names of arguments with the declaration. Where a value goes into
a refinement type or out of it (5.11), the text says nothing. The comparison looks through the change, because the value
is the same and both checkers check the types.

What an `interface` and an `instance` stand for, and the parameters behind `where T: Name` (5.14), are compared with the types that the
interface says. So a law that was checked is the law in the file. Which type a call takes its members for, `Size.size(p)` or `f(p)` with `where T: Size`, is compared, too, if the
comparison looks through a refinement in the call: the type is the one that is written, or the one that the first argument with `T` in its type shows. The declaration is
listed as not compared if that type has to be computed, or if the result of the call is a `T`, a refinement is expected there and the argument is none: then the
expected type decides (3.7). The interfaces of the operators have no instance for a refinement, so for them there is nothing to compare. In every term, in bodies as well, both checkers refuse the function of an instance where it is the argument for another type or member.

Of an `extern "C"` declaration ([`FFI.md`](FFI.md)) three things are compared with the text: the terms, the type `NAME.Result`, and
what C is told, which is no term: the width and the sign of each number, which pointers are lent and which C keeps, the library
and the symbol. Whether the function in C is as the text says, nobody checks.

The language server compares the open files as soon as it has had no message for 300 ms, and the playground at every check. Both
show a difference as an error at its place.

Accepted declarations are
cached in `.vow-cache` (or `$VOW_CACHE_DIR`), keyed by the sources of both checkers, and so are whole
files and whole runs. Only entries that were written with your key count, so a `.vow-cache` that came with
somebody else's files is not used; `$VOW_CACHE_KEY` can hold a key for CI. `--no-cache` checks
everything from scratch. If others can write to your `.vow-cache`, or to a directory in it that is
used, `vow` takes that right away. If they can write to a cache with another name, or to a directory in that, it is not used, and `vow` says so.
[TRUST.md](TRUST.md) says what is remembered, where the key is, and lists all that is trusted.

`vow` checks and builds with as many threads as the process may use processors, at most 8. `VOW_THREADS=N` sets another number, and `VOW_THREADS=1` does everything on one thread. While
N threads check declarations, one more waits for what they say. A small program uses one in any case. The messages, the files and what `--json` prints are the same with every number. `vow check --watch`, `vow test --watch` and `vow lint --watch` leave one processor free,
unless `VOW_THREADS` is set. `vow lsp` uses one thread.

## 10. Tools

```sh
vow check FILE|URL [--window] [--ends] [--waits] [--stack [--most BYTES] [--no-validate]] [--json] [--watch] [--no-cache] [--no-recheck]
vow build FILE [--target wasm|wasi|wasi2|component|linux-x86_64|linux-arm64|macos-arm64|macos-x86_64|windows-x86_64|windows-arm64|freebsd-x86_64] [-o OUT] [--window] [--json] [--no-opt] [--no-simd] [--no-validate] [--counts] [--cpu native|avx2] [--threads] [--small] [--stoppable] [--loader] [--symbols] [--no-cache] [--no-recheck]
vow build FILE --emit obj|lib|shared [--target linux-x86_64|linux-arm64|macos-arm64|windows-x86_64|windows-arm64] [-o OUT] [--json] [--no-opt] [--no-simd] [--no-validate] [--cpu native|avx2]
vow build FILE --target web [-o DIR] [--title TEXT] [--lang TAG] [--style FILE] [--script FILE] [--base PATH] [--threads] [--small]
vow run FILE|URL [--window] [--no-opt] [--no-simd] [--no-validate] [--cpu native|avx2] [--no-cache] [--no-recheck] [-- ARG...]
vow test [FILE...] [--filter TEXT] [--exact] [--json] [--timeout S] [--memory MIB] [--jobs N] [--rerun]
         [--cases N] [--seed N] [--shrink S] [--replay CHOICES] [--schedules N] [--order ORDER]
         [--watch] [--no-cache] [--no-recheck] [--no-opt] [--no-validate]
vow bench [FILE...] [--filter TEXT] [--exact] [--within PERCENT] [--seconds S] [--save DIR] [--against DIR] [--json] [--no-cache] [--no-recheck] [--no-opt]
vow bench [--within PERCENT] [--seconds S] [--json] -- CMD.. [-- CMD..]...
vow lint [FILE...] [--fix] [--rule NAME[,NAME]...] [--json] [--watch] [--no-cache] | vow lint --rules [--json]
vow doc [FILE...] [-o DIR] [--markdown] [--check] [--run-examples] [--json] [--no-cache]
vow profile FILE [--heap] [--seconds S] [-o OUT.html] [--json] [--no-cache] [--no-recheck] [--no-opt] [--no-simd] [-- ARG...]
vow effects FILE [--window] [--json]
vow fmt FILE... [--light] [--check]
vow expand FILE
vow query FILE (--at LINE:COL | --symbols) [--json]
vow core FILE -o OUT
vow lsp
vow new NAME [--cli | --lib | --server | --page]
vow add NAME (--path DIR | --git URL --rev HASH) | vow fetch
vow guide [TOPIC... | CODE... | MODULE... | FUNCTION... | --list]
vow mcp [DIR] [--timeout SECONDS]
vow help [COMMAND] | vow COMMAND --help
vow completions bash|zsh|fish
vow update [--check]
vow --version
```

`FILE` is the root file of the program. `--json` prints one JSON document on stdout instead of
text. Exit status: 0 success, 1 diagnostics, 2 usage or IO error. `vow run` exits with `main`'s
result modulo 256, 125 when the program does not check or build, and 126 when the file cannot be
read or the executable cannot be started. `vow help COMMAND` prints the usage of a command, its options and an example.

### `vow check`

Checks a program and prints how much was checked and what it assumes. Under this stands the statement of each function
that it exports, in the words of its file, comments left out. These are the statements that were compared with
the checked terms (9.6); `--no-recheck` prints none.

```text
$ vow check area.vow
ok: 204 declarations, 0 reused from cache, 204 re-checked by the second checker; axioms used: none
export fn area(w: i64, h: i64) -> i64
```

Between the two are the functions of C that are assumed to do what a declaration says ([`FFI.md`](FFI.md)), and those that a `compile fn` replaces (5.15), for
the program and for each package: the function, the one that runs, and the lemma about the function.

```text
replaced by `compile fn` of the program: 1 function
  sum runs as sum.fast (sum.fast_is)
```

With `--json` they are in `replaced`, each as `{"package", "name", "runs", "lemma", "file", "line"}`. `package` is `""` for the files of a program without a
`vow.pkg`. Those of the parts of the library that the program loads have `"std"` there; the text leaves them out.

With `--json` the exported functions are in `exports`, each as `{"name": .., "says": ..}`, and what was not compared is in `unread` as
`{"name": .., "why": ..}`.

### `vow check --ends`

Says how many procs of the program's files end (5.12), and for each of the others the first place that is in the way:

```text
1 of 3 procs end
not known to end: `spin` (t.vow:1:1): it has a loop without a measure (t.vow:1:28)
goes on `forever`: `serve` (t.vow:2:1): it has a loop that goes on `forever` (t.vow:2:24)
```

`--json` adds `ends`, a list of `{"name", "ends", "file", "line", "column", "open"}`: `ends` is `ends`, `forever` or `unknown`, and `open` has every such place as
`{"what", "forever", "file", "line", "column"}`.

### `vow check --waits`

Lists where the program's files wait for another thread without a place in an order ([`THREADS.md`](THREADS.md) 4, `std/order.vow`), with the way
to the operation that waits:

```text
2 places wait without a place in an order, so threads may wait for each other in a circle:
  `keep` (t.vow:9:11): chan.recv
  `count` (t.vow:21:1): shared.use -> shared.take_out -> chan.recv
```

If there is none, it says that every wait for a lock, a channel, a cell or a token has its place in an order, so that no threads wait for each
other in a circle there. It looks at what `main` reaches, and with `--window` at what the window of a page does.

A second list has the places that wait for something outside of the program while the thread may have a lock of `std/order.vow`: a
connection, a bell or another of the things of `std/watch.vow`, a signal, a file to open (a FIFO waits for its other side), and bytes from a
socket, a file or a terminal. Who is to send them may need that lock.

The last line says what is not looked at: a loop that asks again and again (`task.stopped`), writing, other processes, C,
and what is waited for outside without a lock. `--json` adds `waits`, a list of `{"name", "file", "line", "column", "way", "outside"}`.

### `vow check --stack`

Says how much stack `main` and the thread that needs the most take at most, with the deepest way there, and which recursion has no bound
(9.1). The numbers are those of a program that `vow build` makes for this machine. Its machine code is checked as there (`E4120`), unless
`--no-validate` says otherwise.

A file without a `main` that has an `export` is taken as a library for C ([`FFI.md`](FFI.md)): there is one number for each function, as in
`stack of series.add, called by C (linux-x86_64): at most 65800 bytes`. So much has to be left of the stack of the thread that calls it. 64 KB of it
are for the functions of the C library and of the system that the runtime calls, such as `malloc` for a text that C gets.

```text
stack of main (linux-x86_64): at most 4728 bytes
  main 8 -> fib 24 x 26
```

`fib 24 x 26`: one call takes 24 bytes, and at most 26 are active at once. The 4096 bytes that the runtime may take are in the
sum; on ARM64 Linux it is 18 KB, on macOS 64 KB, and on Windows 70 to 150 KB by what the program does, for functions of the system. A program that also adds up a tree has no bound, and `x ?` stands where nobody knows how many calls there are:

```text
stack of main (linux-x86_64): no bound
  main 16 -> total 56 x ?
no bound: `total` (tree.vow:5:1): as deep as the data it takes apart
```

`-> C ?` at the end of a way stands for a function of C. Procs of a group that call each other in a circle by calls that come last are one
function that jumps (9.1), and no recursion. With another call around the circle they have a bound if each has a measure (5.12) and the measures have one (9.1).

With `--window` it is about the program that shows a page in a window. That one has no bound: it calls C, on macOS AppKit, which calls
back into the program, and nobody knows how much stack that takes. `--stack` takes no `--target`: a WebAssembly module and a page run on the
stack of their host. An overflow there ends the program, too (9.4).

With `--most 1M` (bytes, or `K`, `M`, `G`) it is an error if a thread may need more (`E2701`) or
has no bound (`E2700`). `--json` adds `"stack": {"target", "main", "exports", "threads", "unbounded"}`: `main` and
`threads` are `{"bytes", "way": [{"name", "file", "line", "column", "bytes", "times", "calls_c"}]}`, with `null` for what is not known, for `main` of a library, and for `threads` if the program
starts none; `exports` is a list of the same with a `name`, empty for a program; and
`unbounded` is a list of `{"why", "functions"}`, where `why` is `data`, `measure`, `proc`, `runtime`, `c` or `other`.

### `vow build` and the check of its code

`vow build`, `vow run` and `vow test` compare the machine code of a program with what the program says, and each function in front of the optimiser's passes with what they made of it
([`internals/validate.md`](internals/validate.md)). If something is not the same, that is `E4120`, and nothing is written. `--no-validate` leaves the comparison out.

A function that is too large to be compared with what it was before the passes is made with the fewest passes, and `vow build` and `vow run` say on stderr how many of these there are (`vow test` does not):

```text
note: 1 function was not compared with what the program says, since that takes too long; the optimiser did little there
```

With `--json` the number is in `not_compared`. `--counts` prints how much was compared and how many functions have fewer passes than others because the check could not follow all of them, with the name of each and where the check stopped:

```text
the passes made 104 instructions of 90 in 3 functions, and 1 of these have fewer passes
fewer passes for calendar.day, as the check did not follow all of them
  it does not stand with what its passes are told of the numbers of others
```

### `vow guide`

The [guide for agents](AGENT_GUIDE.md) is in the compiler, so it is there without a network and fits the version. `vow guide`
prints all of it, `vow guide proofs loop` two of its parts, and `vow guide --list` the names of the parts, each with when to
read it. `vow guide E2035` prints what [`ERRORS.md`](ERRORS.md) has on a code: a program with the error, and its repair. For a code
that is not in there it prints the line of the table [below](#11-diagnostics). Where diagnostics have such a part, the text after
them ends with the command, for at most three codes:

```text
2 error(s)
more: vow guide E2035 E2503
```

### `vow new`

`vow new app` makes the directory `app` with a package that checks, passes its tests and runs. With `--cli`, `--lib`, `--server` or
`--page` it is a tool for the command line, a library, a web server or a page. [`TOOLS.md`](TOOLS.md) lists the files.

### `vow test`

Without files: every `.vow` file of the current package that declares `test.*`, excluding nested
packages and hidden directories. The tests of a file are the `proc test.NAME(..) -> Bool` it declares
itself, not those it imports; anything else it declares as a function under `test.` is `E4028`.
Each file is checked on its own, and each test runs in a process of its own (`main` is not part of
it), with standard input empty, 30 s, 2048 MiB of memory (on Linux of address space) and at most four at
a time by default; 64 KiB of each output stream is kept. A test fails when it returns `false`, times
out, overflows the stack, runs out of memory, trips a bounds check or ends in any other way. Exit
status 1 when a test fails or a file does not check. `--json`: `{"ok", "passed", "failed",
"unchanged", "filtered", "tests": [{"file", "name", "ok", "reason", "stdout", "stderr", "millis", "unchanged", "why", "because", "property"}], "errors":
[{"file", "diagnostics"}]}`. Put tests in files of their own, which import what they test:

```vow
fn double(x: i64) -> i64 { x + x }

proc test.double_of_two() -> Bool { double(2) == 4 }

proc test.double_of_less() -> Bool { double(-3) == -6 }

proc main() {}
```

The example `examples/workspace/` is an application with two packages.

**A test that passed is not run again** as long as it could only pass again: it is `ok   FILE: NAME (unchanged)`, with the output it had.
What it passed under is a SHA-256 over every declaration that the test reaches (types, proofs and those of the library, too), the compiler, the target, the
options, the limits on time and memory with those of `ulimit`, and `--cases` and `--seed`. A comment, a declaration that the test does not reach or another place in the file
changes nothing. These tests always run:

- one that reaches the system (4.4) other than by printing, so also one with threads or a clock;
- one that asks for something that can be another each time though it does nothing: `process.id`, a pipe, the size of a terminal, or what the processor
  can do (`std/crypto/hard.vow`);
- one with a hash in its hands (`T.hash`, `std/hash.vow`, `table.hash_str`, `html.key_text`, the slots of a table), which is another number in each process.
  Using the maps and sets, whose results do not depend on it, is fine;
- one that failed the last time, and all with `--rerun`, `--no-cache` or `--replay`;
- one that runs in many orders of its threads.

The lines before the last say why tests ran again: which declarations changed, that one failed the last time, or what makes it always
run ([`TOOLS.md`](TOOLS.md)). `vow test --watch` runs again after each change of a file.

Results are kept in the cache directory, `$VOW_CACHE_DIR` or `.vow-cache`, which is trusted like the checked declarations there. An entry that is damaged, or was written with the key of somebody else, counts as none.

**A test with parameters** is a property: it has to hold for all values, and `vow test` makes 200 (`--cases N`) of them.

```vow
import "std/gen.vow";
import "std/vec.vow";

type Percent { percent(n: i64) where ok: 0 <= n && n <= 100 } derive (show, gen)

fn part(p: Percent, of: i64) -> i64 { match p { percent(n) => i64.div(of * n, 100) } }

proc test.a_part_is_not_more(p: Percent, of: i64) -> Bool where 0 <= of && of <= 1000000000 {
  part(p, of) <= of
}

proc test.push_then_pop(v: vec.Vec(i64), x: i64) -> Bool {
  let n = vec.len(v);
  let v = vec.push(v, x);
  let longer = vec.len(v) == n + 1;
  vec.drop(v);
  longer
}

proc main() {}
```

1. **Parameters.** The file imports `std/gen.vow`. `i64`, `Bool`, `f64`, `Str` (any bytes), `Unit`, vectors, lists, maps and options can
   be made; a type `T` of the program needs `T.gen`, `T.show` and, when it is linear, `T.free`, by `derive (show, gen, free)` or by
   hand ([`LIBRARY.md`](LIBRARY.md), `std/gen.vow`). What is missing is `E1041`. What is after `where`, or a ghost parameter with an
   equation, is a condition: values that do not meet it are made again, and the number of these is said when it is large. If no values are
   left, the test fails. A `ref` parameter is freed after the test. The result is written `Bool`.
2. **The values.** The first case has the simplest values, later ones have larger ones. They depend on `--seed N` (0) and the number of the
   case alone, so a run repeats, on every target. Extreme numbers, equal numbers and neighbours are more frequent than by chance.
3. **A failure** is `false`, and every other way in which a test can fail, each case with 10 s or `--timeout`. `vow test` then looks for the
   smallest values that fail in the same way, for at most 20 s (`--shrink S`). It works on the choices that values are made from
   and not on the values, so whatever it shows was made by the generator and meets the conditions, and it works for each
   type without a word about it. It shows the values, the case, how many tries it took, what the test printed for these values, and
   a line to run this case again:

   ```text
   FAIL t.vow: test.sorted: returned false
     v = [0, 0]
     case 27 of 200 with seed 0; made smaller in 1 step (20 tried in 0.1 s)
     again: vow test t.vow --filter test.sorted --replay 1,0,1
   ```

   The numbers after `--replay` are the choices. They mean the same values as long as the parameters and the generators stay as they
   are, so what is worth keeping becomes a test without parameters. With `--replay`, a `--filter` that is the whole name of a test means only
   that one. When the same values do not fail again, that is said: such a test depends on time, on threads or on files.
4. **`--json`:** `property` is `null` for a test without parameters, and else `{"cases", "without_values", "refused", "seed", "failed"}`.
   `failed` is `null` or `{"case", "values": [{"name", "value"}], "steps", "tried", "millis", "stopped", "notes", "replay", "again"}`.

How small the values get is measured in [`internals/properties.md`](internals/properties.md).

**A test with threads** runs once, in the order that comes, unless `--schedules N` asks for up to `N` orders. Then the interpreter runs it with
every choice between threads made by the search, in all orders if there are no more than `N`. It finds results that are wrong in some orders, and deadlocks exactly:

```text
ok   t.vow: test.one_way (all 4 orders)
ok   t.vow: test.many (1000 orders, not all)
FAIL t.vow: test.two_ways: a deadlock: both threads wait for ever
```

Below the last line are a drawing with a column for each thread, the steps that lead there, who waits for what and who has it, and a line that does it again: `vow test t.vow --filter test.two_ways --order 1:1`.
`--order` runs one test in the one order that a failure printed. Tests without threads and channels, and those with parameters, run as always. One with threads that reaches the outside world is `E5070`: give it
fakes (5.10). `--timeout` ends the search for a test, after which it has passed in the orders so far. With `--json`, `orders` is `null` for a test that ran as always, and else
`{"orders", "all", "stopped", "seed", "failed"}`; `failed` is `null` or `{"names", "threads", "drawing", "steps": [{"number", "thread", "does", "waits", "starts", "text"}], "waiting", "changes", "fewest", "tried", "order", "again"}`.
[`THREADS.md`](THREADS.md), section 8, has an example, how it works and what it does not show.

### `vow bench`

`bench "name" { .. }` is a declaration that only `vow bench` runs: a proc without a name to call it by. The file has to import
`std/bench.vow`. The block is one round, whose value is kept so that it is computed. A block that calls `bench.each` or
`bench.fresh` itself measures what it gives to that call, and what stands around the call is preparation. In a package, only its own files
have such blocks. [`TOOLS.md`](TOOLS.md) says how it measures and compares, and what `--json` prints.

```vow
import "std/bench.vow";
import "std/vec.vow";

proc fill(n: i64) -> vec.Vec(i64) {
  loop (i: i64 = 0, v: vec.Vec(i64) = vec.new()) -> vec.Vec(i64) {
    if i < n { continue(i + 1, vec.push(v, i)) } else { break(v) }
  }
}

bench "fill 1000" {
  let v = fill(1000);
  let n = vec.len(v);
  vec.drop(v);
  n
}

bench "free 1000" {
  bench.fresh(proc(i) => fill(1000), proc(v) => vec.drop(v));
}

proc main() {}
```

### `vow effects`

Prints for `main`, every `export` and every test of the file what it reaches (4.4), with a shortest way to each kind, and then the same for
the part of each dependency. In a file without any of these, for each of its procs. What gives a test its services and makes the values
for its parameters belongs to the test.

```text
main: read-files output
  read-files: main -> load -> fs.read -> fs.open -> fs.open_with
  output: main -> io.print_i64
package json: none
```

`--json`: `{"ok", "procs": [{"name", "reaches": [{"kind", "way": [{"name", "file", "line", "column"}]}]}], "packages": [..]}`, where the packages are like
the procs. Each step of a way has the place where the step before mentions it, the first one that of its declaration.

### `vow fmt`

One layout: two spaces; a construct is on one line when it fits in 100 columns, except that a block
with statements and a `match` with several arms are broken; a list that does not fit is indented and
filled, with a trailing comma where the grammar allows one; comments stay, one before a `,` or `;` behind it; at most one empty line in
a row, kept only between declarations, statements, arms, constructors and around comments. It drops
what need not be written: a final argument `auto`, `= auto` of a ghost loop variable, a final
`Unit.unit`, an `else {}`, and the `;` after a statement that is a block. Nothing else changes, and
the result must parse to the same program with the same comments, or nothing is written. Short and
long forms (3.7) stay as they are written.

`vow fmt`, `vow lint --fix`, `vow add` and `vow fetch` write a new file beside the old one, which takes its name in one step. On Linux and macOS it has the owner, the group, the access
list, the extended attributes and the permissions of the old one before anything is in it. If the user cannot give it one of them, the old file is written over in
its place, or it is an error and the file stays as it is. A file that somebody changed in the meantime stays, too. After a kill a file `.vow-*.tmp` can stay beside it, also beside a new `vow.lock`, which can be deleted; if the old file was
being written over, it has the whole new content.

`--light` also writes a short form wherever the program stays the same: conditions, `where`, `a[i]`,
`a == b`, arguments that follow, texts with values, `print`, procs without a result. A `loop` that counts from `lo` by one while `i < hi`,
with `where lo <= i` and at most one other value, becomes `for i in lo..hi`, and a call of a constructor that takes a field over from another value, as
`P.p(p.x, 3)` does, becomes `p with { y = 3 }`. The file has to check. Each
change is kept only if the core term of its declaration has the same hash as before, so what a program
means and what is cached of it do not change: a loop stays that computes its end in every round (`i < vec.len(v)`), as a `for` does it once. A long
form with a comment inside stays, and so do a loop that is a `for` over elements or with `..=`, and a `match` that is a `with` of an owned value.

### `vow expand`

Prints what the file does not say itself, in its order. In the layout of `vow fmt`: the declarations that each `derive` stands
for (5.8), and each declaration that uses short forms (3.7), without its comments and with every argument that the checkers and
the backends see. A name in a text that is hidden there by a later variable gets a number after it, which the comment above the
declaration says. A `for` is its `loop`, a `with` the call of the constructor, a last arm `other => ..` the arms that it stands for, and a value that goes into
a refinement type (5.11) has its `Month.of(.., auto)`. Such a form stays where its long form would not be the same program: where a variable hides a
name that it needs, as in `for i in 0..=n { let n = i; .. }`, in a `with` with a `?` in a new value, beside patterns in patterns, and in a text with more than 128 parts. And as comments the parameters that each `needs` adds (5.10), those of each `where T: Name`, the functions of each instance and which of them a call takes (5.14), and what each `?` does with a failure (6.9), such as

```text
// `?` at prog.vow:10:27
//   error(code) => { Str.drop(first); Size.error(code) }
```

### `vow core`

`vow core FILE -o OUT` checks a program with both checkers and writes its declarations and those of all that it imports as bytes: elaborated, in
the order in which the second checker gets them, without places in the source. [The format](internals/self.md#the-format) has a version. It is for other checkers;
[`apps/vcheck`](internals/self.md) is one, in Vow. A declaration with more than 4,000,000 nodes and bytes of texts is written as its name only, and the command says so.

### `vow lsp` and `vow query`

`vow lsp` is a language server (LSP 3.17 over standard input and output). [`EDITORS.md`](EDITORS.md)
says how to set an editor up and what it can do. Its diagnostics are those of `vow check` for the
texts in the editor, saved or not, with one addition: after an error of the front end (`E0xxx`,
`E1xxx`) `vow check` stops, and the server still checks the declarations that do not depend on a
broken one.

`vow query` answers for one place, or lists the declarations of a file, for programs and agents
without an editor. What both say about types and goals is never a part of a check. `LINE:COL` is counted as in diagnostics, and
the rest of the file may be broken: only what is needed at the place counts. With this program as `prog.vow`:

```vow-error
// expect: E2001
import "std/list.vow";

// The numbers of `l` that are at least `least`.
proc count(ref l: list.List(i64), least: i64) -> i64 where h: 0 <= least {
  let all = list.len(i64, l);
  ?
}
```

```sh
vow query prog.vow --at 7:3
```

```text
prog.vow:7:3: `?`
goal: i64
scope:
  ref l: list.List(i64)
  least: i64
  ghost h: 0 <= least
  all: i64
```

At a name it says the `type` of the term, how the name is `declared` and where, with the comment:

```sh
vow query prog.vow --at 6:18
```

```text
prog.vow:6:18: `list.len(i64, l)`
type: i64
name: fn list.len(ghost T: Own, ref l: list.List(T)) -> i64
declared: std/list.vow:39:4
scope:
  ref l: list.List(i64)
  least: i64
  ghost h: 0 <= least
```

`vow query FILE --symbols` lists the declarations of a file without their bodies: each proc of a group for itself, and after a
type the functions that its `derive` writes. It takes the path of an import too, such as `vow query std/table.vow --symbols`.

The types in the text are written with conditions (3.7). `--json` prints one object on one line, with every type in full:
`Eq(Bool, 0 <= least, true)`. `--at`: `file`, `line`, `column`, `term`, `type`, `goal`
(null when there is none), `failure[i]` at a `?` that passes one on (6.9), `name` and `comment` of the declaration, `declared[i].file .line
.column`, `scope[i].name .mult .type`, where `mult` is `many`, `linear`, `ref` or `ghost`, and `name` is null for what is proved
without a name. What `derive` writes is declared at its word in the clause. `--symbols`: `symbols[i].name .kind .line .column .type
.comment .constructors .derived`. When nothing is known, for example because the declaration does not parse, the exit status is 1 and `error` says why.

## 11. Diagnostics

| Range | Source |
|---|---|
| `E0xxx` | Lexer and parser |
| `E1xxx` | Name resolution and desugaring |
| `E2xxx` | Kernel (`E25xx`: the ownership checker; `E26xx`: the second checker) |
| `E3xxx` | Lowering and code generation |
| `E4xxx` | The driver: loading the files of a program (`E41xx`: ownership and statements in the second checker) |

Codes are stable: a code is never reused or renumbered. An `E26xx` or `E41xx` on a declaration the kernel
accepted means the two checkers disagree, a compiler bug to report, except `E2690` and `E2691`,
which mean the second checker gave up (simplify or split the declaration).

Every code, generated from the code tables of the crates (`codes::ALL` in `vow-syntax`,
`vow-kernel`, `vow-linear`, `vow-recheck`, `vow-lower` and `vow-cli`; a test in `vow-cli` fails when a
code is missing here):

| Code | Meaning |
|---|---|
| `E0001` | A character that cannot start any token, or one that no source text has: a carriage return alone, another control character, a byte order mark, a character that changes the direction of what is shown (2) |
| `E0002` | An integer literal outside the range of i64 |
| `E0003` | An integer literal with a misplaced `_` separator |
| `E0004` | A string literal without a closing quote |
| `E0005` | A line break inside a string literal |
| `E0006` | An invalid escape in a string or byte literal, or a number in `\u{..}` that no character has |
| `E0007` | A float literal not of the form `1.0` or `2.5e-3` |
| `E0008` | A float literal too large for an f64 |
| `E0100` | A token the grammar does not allow here |
| `E0101` | Two different comparisons in one chain, without parentheses |
| `E0102` | A comparison used as an operand of the same comparison, such as `a < b < c` |
| `E0103` | Expressions nested too deeply or a core term too deep |
| `E0104` | A universe level larger than u32::MAX - 1 |
| `E0105` | `ref` on a parameter that cannot be borrowed |
| `E0106` | `decreases` on a proc, which says `ends by` (5.12) |
| `E0107` | An import after a declaration |
| `E0108` | An import path or extern name that is not valid UTF-8 |
| `E0110` | A constructor in a pattern written with its type (`Opt.some(x)`); it is written without |
| `E0111` | Patterns of one match that do not fit together: a constructor and a number, or different numbers of fields |
| `E0112` | An arm that nothing reaches, because the arms before it take every value |
| `E0113` | A match on numbers or strings without a last arm `_` |
| `E0114` | `as`, `with` or `returns` on a match with nested patterns, numbers or strings |
| `E0115` | Patterns whose translation would be too large |
| `E0116` | A byte literal `'..'` that is not one byte |
| `E0120` | A string of several lines whose quotes do not stand on lines of their own, or with a line that is indented less than its closing quotes |
| `E0121` | A range or a string after `in` without any number in it, or a string with a character outside ASCII |
| `E0122` | A field given twice after `with` |
| `E0123` | `type T = ..` without a `where` |
| `E0124` | `continue` in a `for` with more values than the loop has |
| `E0125` | `for x in v` over a value that nothing owns |
| `E0126` | An argument with a name that is not that of the parameter at its place |
| `E0127` | A `const` with a value that is not made of literals, operators, constructors and other constants, or a list that does not fit its type |
| `E0128` | The name of a constant in a pattern, which does not compare with it |
| `E1001` | A name that is not a local or an earlier global |
| `E1002` | `_` referenced or used where a real name is required |
| `E1003` | A declaration name that is already declared, or that the library has |
| `E1004` | Two constructors with the same name in one type |
| `E1005` | Two binders with the same name in one match arm |
| `E1006` | A zero-parameter fn or proc used other than as `f()` |
| `E1007` | `()` on something that is not a zero-parameter fn or proc |
| `E1008` | A proc not called with exactly its number of arguments |
| `E1009` | A special form not applied to exactly its arguments |
| `E1010` | A proc call or loop in a ghost let, type, lambda, fn body or known ghost argument |
| `E1011` | A declaration under a reserved path prefix such as `std` |
| `E1012` | A builtin declaration outside the standard library |
| `E1013` | Continue or break outside a loop |
| `E1014` | Continue with the wrong number of arguments |
| `E1015` | A global declared in a file that is not imported |
| `E1016` | A `proc(..) => ..` as the value of a `let` without a type |
| `E1040` | A word after `derive` that is none of `free`, `clone`, `eq`, `cmp`, `hash`, `show`, `json`, `gen` and `schema` and no function of an imported file, or one that comes twice |
| `E1041` | A function of a type that is needed and that is not there, or has other parameters: one that a derived one would call, or the `gen` of a parameter of a test, which `import "std/gen.vow";` or `derive (gen)` gives |
| `E1042` | A field whose type has no name to call a function by, such as a function type; or `derive (schema)` for a type that contains itself |
| `E1043` | `derive (json)` or `derive (gen)` for a type with a ghost field that nothing could prove |
| `E1044` | A `rec` group with something in it that is neither a proc nor a `fn`, with both, or with nothing in it |
| `E1050` | An operation of a service, or a proc that needs one, where nothing gives it; says who calls whom |
| `E1051` | A name after `needs` or `provide` that is no service, or a service where a value or a type is expected |
| `E1052` | A service with the wrong number of arguments, or twice in one `needs` or `provide` |
| `E1053` | A `provide` that does not give every operation of its service exactly once, with its parameters |
| `E1054` | `needs` on `main`, an `export` or a test for a service with an operation that no proc carries out |
| `E1055` | `needs` on a `fn`, or an operation of a service in one |
| `E1056` | A proc with `needs` as a function value, or a call of one that is started from outside |
| `E1058` | A `?` after an expression where more than the rest of the function would be left out: in a branch, block or loop whose value is used, after `&&` or `||`, in a type or a proof |
| `E1060` | `derive (gen)` for a type each of whose values contains another one, so that none ever ends |
| `E1061` | A test with a parameter for which no value can be made: a type, a function, a ghost one that is no equation, or one without a name of its own |
| `E1070` | A `}` in a text with values `$".."` that ends no value |
| `E1071` | A `where` with something that is not a condition |
| `E1072` | A second condition after the `where` of a constructor, which would be a constructor |
| `E1085` | A word after `derive` whose function has another type than `(ref d: derive.Data) -> derive.Made`, or is declared in the file that uses it |
| `E1086` | A `derive` that cannot run, does not end, needs too much memory, stops with an error or makes too much text |
| `E1087` | A `derive` that could reach the system: files, the clock, output, threads; says which way |
| `E1088` | A type for which a `derive` says that it cannot be used, or an option with other arguments than it wants |
| `E1089` | An option `@name` that no word of the `derive` reads there, that is there twice, or that does not fit its field |
| `E1090` | A `derive` that makes something it may not: a name that is not below that of the type, an `axiom`, an `extern`, an `import` |
| `E1091` | A name in what a `derive` made that means a field, a constructor or a variable, but also something that the `derive` sees or that the type means by it |
| `E1100` | `==` or `!=` between values of a type that has no function for it |
| `E1101` | `match ref` on a new value, which nothing would free, or a `for` over elements that are such values |
| `E1102` | The name of a constructor used as `other => ..` for the rest |
| `E1103` | `with { .. }` on a value whose type does not have exactly one constructor |
| `E1104` | A value for which the condition of a refinement type is not known, or false |
| `E1105` | A `const` with a value that is not known when the program is compiled |
| `E1120` | An interface that is not about one type, asks for nothing, or has a member twice, without a name or without parameters, or a parameter twice |
| `E1121` | Something that is no interface after `instance`, or after `T:` in a `where` |
| `E1122` | `where T: Name` for something that is no type parameter, or in a declaration that cannot ask for it; after `by` something else than the function of an interface or one whose arguments follow from its result |
| `E1123` | An instance for something that is no type, for only some of the types that a type with parameters makes, or for an owned type when the interface is for `T: Type`; one of `std.Ord` and the like for a refinement |
| `E1124` | An instance that is neither in the file of its interface nor in that of its type |
| `E1125` | A second instance of an interface for a type |
| `E1126` | An instance that lacks a function or an instance that its interface asks for, or has a member that does not fit or names a parameter twice |
| `E1127` | A call whose arguments have different types, each with its own instance of the interface that the call needs |
| `E1128` | A type without the instance that a call needs, or a function that is recorded as a member and has another type than the interface says |
| `E1129` | `instance .. by derive` for an interface or a type of which nothing says how to derive it |
| `E1130` | A function that would hide what an instance gives the operators |
| `E1150` | A sum, difference or product that does not fit into an `i64`, or with `overflow prove` one that may not (5.13) |
| `E2001` | A hole `?`; lists the goal and the variables in scope |
| `E2002` | Type mismatch; notes give the expected and actual types in normal form |
| `E2003` | A de Bruijn index outside the variables in scope |
| `E2004` | A global name that is not declared (yet) |
| `E2005` | A declaration or constructor name that is already declared |
| `E2006` | A term in a type position whose type is not a universe |
| `E2007` | An application whose function does not have a function type |
| `E2008` | A constructor field lives in a higher universe than its data type |
| `E2009` | A universe level too large to represent |
| `E2010` | A data type occurs in its own constructor other than on its own parameters as a field, an element of a vector or an argument that another type carries (5.3) |
| `E2011` | A recursive fn whose recursive calls are not all structurally decreasing on one parameter |
| `E2012` | A ghost variable used in runtime mode |
| `E2013` | A proc mentioned in ghost mode (a type, a ghost argument, a ghost let, a motive or a proof) |
| `E2014` | A proc mentioned in the body of a fn |
| `E2015` | A proc call that is unsaturated, nested in an expression, inside a lambda, or not a let value or tail of a proc body |
| `E2016` | A match scrutinee whose type is not a data type |
| `E2017` | A match with no arm for some constructor |
| `E2018` | A match with two arms for the same constructor |
| `E2019` | A match arm binding a different number of fields than its constructor has |
| `E2020` | A match arm naming a constructor that the scrutinee's type does not have |
| `E2021` | A term whose type cannot be inferred here (a match without `returns`, a hole, an escaping opaque let) |
| `E2022` | A match goal that cannot be generalised over the scrutinee because other hypotheses mention it |
| `E2023` | A lambda whose binder multiplicity differs from the expected function type |
| `E2024` | An Eq.elim motive that does not have type (y: A) -> Eq(A, a, y) -> Type(k) or Own |
| `E2025` | A normal form the kernel must write out (an inferred let type, a match motive) exceeds its size limit, or all of them in one declaration do |
| `E2026` | A declaration whose terms are nested more deeply than the kernel supports |
| `E2027` | A string literal while `Str` is not a declared builtin type with no parameters of sort Own |
| `E2028` | A data type in Type(n) with a non-ghost field of linear type |
| `E2029` | A `ref` binder that is not a parameter of a fn, proc, extern or builtin, or whose type is not linear |
| `E2030` | An imported (extern) function that is not a proc |
| `E2031` | A loop outside a proc body, in ghost code, inside a lambda, or not where a proc call may appear |
| `E2032` | A continue or break that is not in tail position of a loop body, or a loop-body tail that is neither |
| `E2033` | A continue whose number of arguments differs from the number of loop variables |
| `E2034` | An auto whose goal is unknown, or is no arithmetic fact and was not proved, or that is told to use or leave out something that is no lemma |
| `E2035` | An auto goal the arithmetic solver could not prove; lists the goal and the facts available |
| `E2036` | In a function with a measure, a recursive occurrence that is not a fully applied call |
| `E2037` | A recursive call whose measure the solver could not show to decrease; lists the goals and facts |
| `E2038` | The kernel gave up after its step budget for evaluation and conversion (or their depth limit): the declaration is not verified |
| `E2040` | A float literal while `f64` is not a declared builtin type with no parameters of sort Type |
| `E2050` | A part of a value (a field, or the result of a function `-> ref T`) or a constant of linear type where a value of its own is needed (7.5) |
| `E2051` | A projection such as `vec.at` at run time with fewer arguments than parameters |
| `E2052` | Field access on a value whose type is not a data type with exactly one constructor |
| `E2053` | Access to a field that the type does not have; lists its fields |
| `E2060` | `e?` where the type of `e` has not one constructor `ok` or `some`, with at most one value, and others |
| `E2061` | `e?` where the result type of the function has not every other constructor of the type of `e`; shows both |
| `E2062` | `?` where a value is alive that cannot be freed; names it |
| `E2063` | `?` that would pass on an owned part of a borrowed value |
| `E2064` | `?` in a function whose result type is not known |
| `E2070` | An argument that a call leaves out and that does not follow from the other arguments or from the expected type |
| `E2071` | A parameter of a lambda without a type, where nothing says what it is |
| `E2072` | `a[i]` on a value that has no elements by number |
| `E2073` | A value in a `$"..{x}.."` whose type has no text |
| `E2080` | An arm `_` although every constructor has an arm |
| `E2081` | An arm `_` for a constructor with a linear field, which it would lose |
| `E2082` | Arms `_` that stand for too much text |
| `E2083` | An unused variable in a pattern that has the name of a constructor of its type |
| `E2099` | The kernel failed without a more specific diagnostic (a kernel bug) |
| `E2501` | A linear variable is borrowed after it was consumed |
| `E2502` | A linear variable is consumed a second time |
| `E2503` | A linear variable is not consumed on some path through its scope |
| `E2504` | One arm of a match consumes an outer linear variable and another does not |
| `E2505` | A borrowed (`ref`) variable or a view is returned, stored or otherwise consumed |
| `E2506` | What is borrowed, such as a `ref` argument or the result of a function `-> ref T`, is a new value and not a view |
| `E2507` | A variable is passed as a `ref` argument and consumed in the same call |
| `E2508` | A loop body consumes a linear variable declared outside the loop |
| `E2509` | A function value consumes a linear variable from outside, or borrows one where it may not, or a type with a function in it is given to code that could keep one without seeing it (7.2, rule 9) |
| `E2510` | A borrowed part of a linear variable is used after that variable was consumed |
| `E2520` | A function that borrows a variable is used after that variable was consumed |
| `E2521` | A function that borrows a variable is or could be kept, in a `fun.Proc`, by a thread or in a value, beyond the call that it was given to (7.2, rule 9) |
| `E2530` | A branch of a `par let`, or what `spawn` starts, is not a call that can run on its own |
| `E2531` | A branch of a `par let` mentions the result of an earlier branch |
| `E2532` | A variable is borrowed by one branch of a `par let` and consumed by another |
| `E2533` | A `ref` parameter of what `spawn` starts |
| `E2538` | A `let` marked as a branch of a `par let` or as spawned that breaks a rule for these |
| `E2539` | A branch of a `par let` in a core term that mentions the result of an earlier one, or a last branch that is missing |
| `E2540` | A member of a `rec` group that is a `fn` without a measure, or not of the same kind as the others |
| `E2549` | Malformed input: the declaration was not elaborated by the kernel as expected |
| `E2550` | `-> ref` on a function that has no such `ref` parameter, or on one that is exported or comes from outside |
| `E2551` | `-> ref T` where a `T` may be copied |
| `E2552` | A view put together with a constructor that has a field of its own type, which is in a block of the heap |
| `E2553` | A view goes where something that it is a part of is not known or not there any more |
| `E2560` | The second checker: a view that is `E2552` or `E2553` |
| `E2600` | Internal failure of the rechecker (a bug in it); the declaration is not verified |
| `E2601` | A hole `?` in an elaborated declaration |
| `E2602` | A term whose type is not definitionally equal to the expected type |
| `E2603` | A de Bruijn index outside the variables in scope |
| `E2604` | A global name that has not been accepted before |
| `E2605` | A declaration, constructor or derived lemma name that already exists |
| `E2606` | A term in a type position whose type is not Type(n) or Own |
| `E2607` | An application of a term whose type is not a function type |
| `E2608` | A constructor field in a higher universe than its data type |
| `E2609` | A universe level whose successor is not representable |
| `E2610` | A data type occurring in its constructors other than as 5.3 allows |
| `E2611` | A recursive fn with no parameter decreasing structurally at every recursive occurrence |
| `E2612` | A ghost variable used in runtime mode |
| `E2613` | A proc mentioned in ghost mode |
| `E2614` | A proc mentioned in the body of a fn |
| `E2615` | A proc call that is unsaturated or not a let value or tail position of a proc body |
| `E2616` | A match scrutinee whose type is not a fully applied data type |
| `E2617` | A match whose arms are not exactly one per constructor binding every field |
| `E2618` | A binder multiplicity that disagrees with the sort of its type (LANGUAGE.md 7.1) |
| `E2619` | A lambda whose ghost-ness differs from the expected function type |
| `E2620` | An Eq.elim motive without type (y: A) -> Eq(A, a, y) -> Type(k) or Own |
| `E2621` | A missing annotation the kernel fills in (let type, match type or motive, arm multiplicities) |
| `E2622` | A term whose type cannot be inferred (auto, continue, break, an escaping opaque let) |
| `E2623` | A string literal while `Str` is not a declared builtin type without parameters |
| `E2624` | A non-ghost field of linear type in a data type of sort Type(n) |
| `E2625` | A `ref` binder that is not a parameter of a function declaration, or not of linear type |
| `E2626` | An extern (host) function that is not a proc |
| `E2627` | A loop outside a statement position of a proc body in runtime mode |
| `E2628` | A continue or break outside a loop tail position, or a loop tail that is neither |
| `E2629` | A continue whose argument count differs from the loop's variable count |
| `E2630` | An auto whose goal is not an arithmetic fact |
| `E2631` | An auto goal the solver did not prove from the facts in scope |
| `E2632` | In a function with a measure, a recursive occurrence that is not a full call |
| `E2633` | A recursive call whose measure the solver did not show to decrease and stay non-negative |
| `E2634` | A match's recorded scrutinee type that is not the scrutinee's type |
| `E2640` | A float literal while `f64` is not a declared builtin type with no parameters of sort Type |
| `E2650` | A projection at run time that is partial, or whose linear result is not in a place position |
| `E2651` | A match whose `borrow` mark disagrees with what it matches on |
| `E2660` | A member of a `rec` group that is a `fn` without a measure, or not of the same kind as the others |
| `E2661` | An argument for a member of an interface that is not the one of the type, or a function recorded as a member that has another type |
| `E2690` | Terms nested beyond the rechecker's limit; not verified |
| `E2691` | The reduction budget ran out, or a proof of the solver is too long to be followed; not verified |
| `E2700` | A thread whose stack has no bound, with `vow check --stack --most` |
| `E2701` | A thread that may need more stack than `vow check --stack --most` allows |
| `E2702` | A proc that says that it ends, or that only its loops go on `forever`, and does something of which that is not known |
| `E2703` | A measure of a loop that is not shown to get smaller in the next round |
| `E2704` | A `fn` that says whether it ends |
| `E2705` | A loop that says `ends` without a measure |
| `E2706` | The second checker: a claim that a proc ends without a reason |
| `E2707` | The second checker: a loop whose rounds do not get smaller as is claimed |
| `E2708` | An `order.run`, or a shape of threads such as `order.pool`, that a thread may reach while it has a turn of `std/order.vow` |
| `E2709` | A turn, a lock or an end of a channel of `std/order.vow` that a program makes or takes apart itself, or another part of that file that THREADS.md 4 does not name |
| `E2710` | A turn of `order.run`, or an end of a channel with one in it, that is given to another thread or kept |
| `E2720` | A `compile fn` whose statement is not `Eq(T, f(x), g(x))` for two functions of the same type, or whose `g` is not right for all types and functions that `f` takes (5.15) |
| `E2721` | The second checker: a `compile fn` whose statement does not say that one function is another of the same type |
| `E3001` | The program has no `main`; only a WebAssembly module may have `export`s alone |
| `E3002` | `main` is not `proc main() -> i64` |
| `E3003` | A function used at run time other than by passing it as an argument and calling it |
| `E3004` | A call at run time with fewer or more arguments than parameters |
| `E3005` | A value of a recursive data type that is not linear at run time |
| `E3006` | A runtime parameter, field or value whose type is a universe |
| `E3007` | A runtime value whose type does not normalise to i64, Bool, Unit, Str, Array, Bytes, an Eq or a data type |
| `E3008` | An axiom used at run time |
| `E3009` | A type that is not known at run time (polymorphism at run time) |
| `E3010` | A runtime value of a data type with no constructors |
| `E3011` | An Eq.elim at run time whose result has a different representation than its base |
| `E3012` | The lowered program exceeds a backend implementation limit |
| `E3013` | A function or data type needs too many instances: it calls itself with ever new type or function arguments |
| `E3014` | An `extern proc` whose signature the host interface does not allow (9.4) |
| `E3015` | An `export` function whose signature or name the host interface does not allow (9.4) |
| `E3055` | An `export` function with a linear parameter or result whose type depends on another parameter. In a library for C an array may |
| `E3056` | An `export` function with more than one linear parameter besides strings, but for a library for C |
| `E3057` | An `export` function with a name that belongs to the runtime (`vow.*`) |
| `E3058` | A program without the exports `page.start`, `page.step` and `page.stop`, or with ones that do not fit together, built with `--target web` |
| `E3060` | A page (`--target web`) that sends to a channel or receives from one outside of a `spawn`: its thread must not wait |
| `E3070` | Two `compile fn`s for one function, or one whose second function needs the first while it runs (5.15) |
| `E3071` | A `compile fn` that replaces a function of another package or of the library (5.15) |
| `E3072` | A `compile fn` whose second function has a sum that can end the program, where the first has none (5.15) |
| `E3900` | Something that the target does not have: an `extern proc` in a native program, an `extern "C" proc` in WebAssembly, a socket for WASI preview 1, a thread for WASI and in a component, a type that nothing frees in a component |
| `E3999` | Lowering produced an invalid program (a compiler bug) |
| `E4001` | An import cycle |
| `E4002` | An imported file that does not exist or cannot be read |
| `E4003` | An import path that does not end in `.vow` |
| `E4004` | An absolute import path |
| `E4005` | An imported file that is not valid UTF-8 |
| `E4006` | A program of more than 10,000 files |
| `E4010` | A malformed `vow.pkg` |
| `E4011` | A name that no package may have |
| `E4012` | A package version that is not MAJOR.MINOR.PATCH |
| `E4013` | A dependency listed twice, out of order or on itself |
| `E4014` | A dependency address that is refused: an absolute path, a git address that may not be fetched, a partial commit hash |
| `E4015` | A dependency that cannot be read, has no `vow.pkg` or has another name there |
| `E4016` | Two versions of one package in a program |
| `E4017` | A git package with a path dependency or a `file:` dependency it may not have |
| `E4018` | A `vow.lock` that is missing or does not match the manifests |
| `E4019` | A malformed `vow.lock` |
| `E4020` | A git dependency that has not been fetched |
| `E4021` | Package contents that do not match `vow.lock` |
| `E4022` | A package with contents that are not allowed: a symbolic link, a special file, too much |
| `E4023` | A `pkg:` import in a file that belongs to no package |
| `E4024` | An import of a package that is not a direct dependency |
| `E4025` | A malformed `pkg:` import path |
| `E4026` | An import of a file outside the importing package's directory |
| `E4027` | A declaration in a package file outside the package's names |
| `E4028` | A `test.` declaration that is not a `proc` returning `Bool` |
| `E4029` | Fetching a git dependency failed |
| `E4040` | An `extern "C"` in a file whose package does not say `ffi` |
| `E4041` | A dependency that calls C, without `ffi` on its `dep` line |
| `E4042` | A type in an `extern "C"` that has no counterpart in C there, or a name that is there twice or is that of a type |
| `E4043` | A proof that an `extern "C"` wants from C, or gives to it |
| `E4044` | What cannot be the name of a function of C or of a library |
| `E4045` | A proc for C that uses a variable from outside, or a `c.data(T)` that is not one word |
| `E4046` | A library of C with no file, or with two, on this target |
| `E4048` | An `export` of a WebAssembly module with a condition that cannot be tested while it runs |
| `E4050` | A library (`vow build --emit`) of a program without an `export` |
| `E4051` | An `export` whose name cannot be one in C, that has the same one there as another, or that has one of the C library |
| `E4100` | Second ownership checker: a variable, or a part of it, is used after it was consumed |
| `E4101` | Second ownership checker: a linear variable is not consumed on some path through its scope |
| `E4102` | Second ownership checker: the arms of a match consume different variables |
| `E4103` | Second ownership checker: a borrowed variable is consumed |
| `E4104` | Second ownership checker: a linear value is lent and is not a place |
| `E4105` | Second ownership checker: a variable is borrowed and consumed by one call or by one `par let` |
| `E4106` | Second ownership checker: a loop consumes a variable from outside of it |
| `E4107` | Second ownership checker: a function consumes what is outside of it, or it borrows something or holds an argument where it might be kept, also by code that gets its type and does not see that it is one, or by a declaration that keeps it and does not say so |
| `E4108` | Second ownership checker: a thread is given a borrow |
| `E4109` | The statement or the body of a declaration that was checked is not the one in the file |
| `E4110` | A declaration that was checked is not in the file, or one in the file was not checked |
| `E4120` | A mistake of the compiler: what the optimiser made of a function, or the machine code of it, does not do what the program says. Nothing is written |
| `E5050` | A package reaches a part of the system that a `vow.pkg` does not allow (4.4) |
| `E5070` | A test with threads reaches the outside world, so it cannot run in many orders (chapter 10, `vow test`) |
| `E5100` | The name of a `bench` block that is empty, too long, or has a control character, a quote, a backslash or a backquote |
| `E5101` | An example in a comment that does not hold (`vow doc`): it is false, prints something else than the comment says, or does not end well |
| `E5102` | A program from an address (`vow run URL`) imports something else than the library |

## 12. What the language does not have

- Universe polymorphism and cumulativity. All that a program computes with is in `Type` or `Own`, and a container `(T: Own)` holds both. Types of
  types are for proofs only, where a function takes the type it is about, so nothing in `std/` or `examples/` is written twice for want of it.
- Indexed families other than `Eq`, the arrays and the channel, vector and stored function types. A type whose index says something of its
  values is a refinement (5.11), `type Vec3 : Own = vec.Vec(i64) where vec.len(self) == 3`, and a tree with an invariant a type with a `fn` that computes it:
  `fn typed(e: Expr, t: Ty) -> Bool`, with `where typed(e, t)` where it is needed. `auto` then proves a condition where a family would unify types.
- Data types that are declared together (5.3 shows what to write instead).
- Two functions with one name: an operator or a member of an interface (5.14) has one function for each type. Laws for `std.Add`: numbers that wrap or round do not have the same ones.
- Pure functions that are stored or returned (procs can be, 5.7); methods, values that carry their instance (a type of procs does, 5.7); default values of parameters (3.7); tuples;
  mutation, exceptions, `return` (but 6.9 and `let .. else`, 3.4).
- Integer types other than `i64` that are built in: `u8` to `i32` are refinements of it in the library, `u64` and `i128` data types
  with operators (5.13). A field of the narrow ones takes their width in memory (9.3), and `f32` is a data type of the library ([`FLOATS.md`](FLOATS.md#f32)); no characters (a byte is an `i64`), no Unicode type.
- In `auto`: a more general statement for an induction than the one that was asked (8.3), division by a number that may be
  negative, products of three unknowns. Floats are opaque to proofs.
- Protection against deadlock, but for the locks, channels and shapes of `std/order.vow`, and against endless loops in a `proc` that does not say `ends`. Of the stack, only a program whose recursion has a bound is safe (9.1).
- Native targets other than Linux, macOS and Windows on x86-64 and ARM64 and FreeBSD on x86-64; sockets in a browser.

## Reference: every operator, builtin and form

The declarations of `std/builtins.vow` and `std/std.vow`, one a line: `ref` is borrowed, `ghost`
erased, anything else is consumed if linear. A test keeps this list complete.
The operators are in 3.3; the forms of declarations and expressions in 3.1 and 3.2.

### Core types and builtins

`i64`; `Bool` with `true`, `false` (internally `Bool.true`, `Bool.false`); `Unit` with
`Unit.unit`; `Type`, `Type(n)`; `Own`, the sort of linear types.

```text
fn i64.add(a: i64, b: i64) -> i64  // `a +% b`, wrapping
fn i64.sub(a: i64, b: i64) -> i64  // `a -% b`, wrapping
fn i64.mul(a: i64, b: i64) -> i64  // `a *% b`, wrapping
fn i64.add_fits(a: i64, b: i64) -> Bool  // whether the exact sum is an `i64`
fn i64.sub_fits(a: i64, b: i64) -> Bool  // whether the exact difference is an `i64`
fn i64.mul_fits(a: i64, b: i64) -> Bool  // whether the exact product is an `i64`
fn i64.add_exact(a: i64, b: i64, ghost fits: Eq(Bool, i64.add_fits(a, b), true)) -> i64  // `i64.add(a, b)`, proved to be the exact sum
fn i64.sub_exact(a: i64, b: i64, ghost fits: Eq(Bool, i64.sub_fits(a, b), true)) -> i64  // `i64.sub(a, b)`, proved to be the exact difference
fn i64.mul_exact(a: i64, b: i64, ghost fits: Eq(Bool, i64.mul_fits(a, b), true)) -> i64  // `i64.mul(a, b)`, proved to be the exact product
fn i64.add_or_stop(a: i64, b: i64) -> i64  // `i64.add(a, b)`, or the end of the program with status 134 if that is not the exact sum
fn i64.sub_or_stop(a: i64, b: i64) -> i64  // `i64.sub(a, b)`, or the end of the program with status 134 if that is not the exact difference
fn i64.mul_or_stop(a: i64, b: i64) -> i64  // `i64.mul(a, b)`, or the end of the program with status 134 if that is not the exact product
proc i64.add_must_fit(a: i64, b: i64) -> Eq(Bool, i64.add_fits(a, b), true)  // the proof that the sum fits, or the end of the program
proc i64.sub_must_fit(a: i64, b: i64) -> Eq(Bool, i64.sub_fits(a, b), true)  // the proof that the difference fits, or the end of the program
proc i64.mul_must_fit(a: i64, b: i64) -> Eq(Bool, i64.mul_fits(a, b), true)  // the proof that the product fits, or the end of the program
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
fn i64.mul_high(a: i64, b: i64) -> i64  // the high 64 bits of the product of 128, both without sign
fn i64.ctz(a: i64) -> i64  // how many zeros are below the lowest bit that is set; 64 for 0
axiom i64.ctz_range: (a: i64) -> Eq(Bool, 0 <= i64.ctz(a) && i64.ctz(a) <= 64 && (a == 0 || i64.ctz(a) < 64), true)  // law: a count from 0 to 64, and 64 only for 0
axiom i64.ctz_bit: (a: i64) -> (ghost nz: Eq(Bool, a == 0, false)) -> Eq(i64, i64.shl(1, i64.ctz(a)), i64.and(a, -a))  // law: where the lowest bit of `a` is, which is `a & -a`
axiom i64.ctz_is: (ghost a: i64) -> (ghost j: i64) -> (ghost lo: 0 <= j) -> (ghost hi: j < 64) -> Eq(Bool, if j < i64.ctz(a) { i64.and(a, i64.shl(1, j)) == 0 } else { j != i64.ctz(a) || i64.and(a, i64.shl(1, j)) != 0 }, true)  // law: the bits below that one are 0, and it is 1
proc io.print_i64(x: i64) -> Unit  // writes decimal and a newline
Eq(A, a, b)  // the proposition that `a` equals `b`, both of type `A`
refl(A, a)  // proof of `Eq(A, a, a)`
Eq.elim(A, a, b, P, h, d)  // from `h: Eq(A, a, b)` and `d: P(a, refl(A, a))`, gives `P(b, h)`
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
fn Array.len_is(ghost T: Type, ghost n: i64, ghost a: Array(T, n)) -> Eq(i64, Array.len(T, n, a), n)  // law: the run-time length is `n`
fn Array.len_nonneg(ghost T: Type, ghost n: i64, ghost a: Array(T, n)) -> 0 <= n  // law: every array has `0 <= n`
fn Array.get_irrel(ghost T: Type, ghost n: i64, ghost a: Array(T, n), ghost i: i64, ghost lo1: 0 <= i, ghost hi1: i < n, ghost lo2: 0 <= i, ghost hi2: i < n) -> Eq(T, Array.get(T, n, a, i, lo1, hi1), Array.get(T, n, a, i, lo2, hi2))  // law: a read does not depend on the bound proofs
fn Array.get_new(ghost T: Type, ghost n: i64, ghost fill: T, ghost nonneg: 0 <= n, ghost i: i64, ghost lo: 0 <= i, ghost hi: i < n) -> Eq(T, Array.get(T, n, Array.new(T, n, fill, nonneg), i, lo, hi), fill)  // law: a new array holds `fill` everywhere
fn Array.get_set_same(ghost T: Type, ghost n: i64, ghost a: Array(T, n), ghost i: i64, ghost v: T, ghost lo: 0 <= i, ghost hi: i < n, ghost lo2: 0 <= i, ghost hi2: i < n) -> Eq(T, Array.get(T, n, Array.set(T, n, a, i, v, lo, hi), i, lo2, hi2), v)  // law: read back what was written
fn Array.get_set_other(ghost T: Type, ghost n: i64, ghost a: Array(T, n), ghost i: i64, ghost v: T, ghost lo: 0 <= i, ghost hi: i < n, ghost j: i64, ghost lo2: 0 <= j, ghost hi2: j < n, ghost ne: Eq(Bool, i == j, false)) -> Eq(T, Array.get(T, n, Array.set(T, n, a, i, v, lo, hi), j, lo2, hi2), Array.get(T, n, a, j, lo2, hi2))  // law: other indices are unchanged
type Bytes(n: i64) : Own  // linear; `n` bytes, one byte of memory each
fn Bytes.new(n: i64, fill: i64, ghost nonneg: Eq(Bool, 0 <= n, true), ghost lo: Eq(Bool, 0 <= fill, true), ghost hi: Eq(Bool, fill < 256, true)) -> Bytes(n)  // `n` bytes `fill`
fn Bytes.len(ghost n: i64, ref b: Bytes(n)) -> i64  // the length, at run time
fn Bytes.get(ghost n: i64, ref b: Bytes(n), i: i64, ghost lo: Eq(Bool, 0 <= i, true), ghost hi: Eq(Bool, i < n, true)) -> i64  // byte `i`, as 0..255
fn Bytes.set(ghost n: i64, b: Bytes(n), i: i64, v: i64, ghost lo: Eq(Bool, 0 <= i, true), ghost hi: Eq(Bool, i < n, true), ghost vlo: Eq(Bool, 0 <= v, true), ghost vhi: Eq(Bool, v < 256, true)) -> Bytes(n)  // consumes `b`; byte `i` replaced
fn Bytes.drop(ghost n: i64, b: Bytes(n)) -> Unit  // frees the buffer
fn Bytes.to_str(ghost n: i64, b: Bytes(n)) -> Str  // the string with the bytes of `b`; no copy
fn Bytes.len_is(ghost n: i64, ghost b: Bytes(n)) -> Eq(i64, Bytes.len(n, b), n)  // law: the run-time length is `n`
fn Bytes.len_nonneg(ghost n: i64, ghost b: Bytes(n)) -> 0 <= n  // law: every buffer has `0 <= n`
fn Bytes.get_lo(ghost n: i64, ghost b: Bytes(n), ghost i: i64, ghost lo: 0 <= i, ghost hi: i < n) -> 0 <= Bytes.get(n, b, i, lo, hi)  // law: a byte is at least 0
fn Bytes.get_hi(ghost n: i64, ghost b: Bytes(n), ghost i: i64, ghost lo: 0 <= i, ghost hi: i < n) -> Bytes.get(n, b, i, lo, hi) < 256  // law: a byte is below 256
fn Bytes.get_irrel(ghost n: i64, ghost b: Bytes(n), ghost i: i64, ghost lo1: 0 <= i, ghost hi1: i < n, ghost lo2: 0 <= i, ghost hi2: i < n) -> Eq(i64, Bytes.get(n, b, i, lo1, hi1), Bytes.get(n, b, i, lo2, hi2))  // law: a read does not depend on the bound proofs
fn Bytes.get_new(ghost n: i64, ghost fill: i64, ghost nonneg: 0 <= n, ghost flo: 0 <= fill, ghost fhi: fill < 256, ghost i: i64, ghost lo: 0 <= i, ghost hi: i < n) -> Eq(i64, Bytes.get(n, Bytes.new(n, fill, nonneg, flo, fhi), i, lo, hi), fill)  // law: a new buffer holds `fill` everywhere
fn Bytes.get_set_same(ghost n: i64, ghost b: Bytes(n), ghost i: i64, ghost v: i64, ghost lo: 0 <= i, ghost hi: i < n, ghost vlo: 0 <= v, ghost vhi: v < 256, ghost lo2: 0 <= i, ghost hi2: i < n) -> Eq(i64, Bytes.get(n, Bytes.set(n, b, i, v, lo, hi, vlo, vhi), i, lo2, hi2), v)  // law: read back what was written
fn Bytes.get_set_other(ghost n: i64, ghost b: Bytes(n), ghost i: i64, ghost v: i64, ghost lo: 0 <= i, ghost hi: i < n, ghost vlo: 0 <= v, ghost vhi: v < 256, ghost j: i64, ghost lo2: 0 <= j, ghost hi2: j < n, ghost ne: Eq(Bool, i == j, false)) -> Eq(i64, Bytes.get(n, Bytes.set(n, b, i, v, lo, hi, vlo, vhi), j, lo2, hi2), Bytes.get(n, b, j, lo2, hi2))  // law: other indices are unchanged
fn Bytes.to_str_len(ghost n: i64, ghost b: Bytes(n)) -> Eq(i64, Str.len(Bytes.to_str(n, b)), n)  // law: the string has `n` bytes
fn Bytes.to_str_byte(ghost n: i64, ghost b: Bytes(n), ghost i: i64, ghost lo: 0 <= i, ghost hi: i < n, ghost lo2: 0 <= i, ghost hi2: i < Str.len(Bytes.to_str(n, b))) -> Eq(i64, Str.byte(Bytes.to_str(n, b), i, lo2, hi2), Bytes.get(n, b, i, lo, hi))  // law: which are those of the buffer
type Str : Own  // linear string of bytes
fn Str.len(ref s: Str) -> i64  // length in bytes
fn Str.byte(ref s: Str, i: i64, ghost lo: Eq(Bool, 0 <= i, true), ghost hi: Eq(Bool, i < Str.len(s), true)) -> i64  // byte `i`, as 0..255
fn Str.push(s: Str, b: i64, ghost lo: Eq(Bool, 0 <= b, true), ghost hi: Eq(Bool, b < 256, true)) -> Str  // appends byte `b`
fn Str.concat(a: Str, ref b: Str) -> Str  // appends a copy of `b` to `a`
fn Str.eq(ref a: Str, ref b: Str) -> Bool  // byte equality
fn Str.clone(ref s: Str) -> Str  // a copy
fn Str.from_i64(n: i64) -> Str  // decimal text of `n`
fn Str.drop(s: Str) -> Unit  // frees the string
fn text.cut(s: Str, n: i64) -> Str where 0 <= n, n <= Str.len(s)  // the first `n` bytes, without a copy
fn text.push_word(s: Str, x: i64) -> Str  // appends the eight bytes of `x`, the lowest first
fn Str.to_bytes(s: Str) -> Bytes(Str.len(s))  // the buffer with the bytes of `s`; no copy
proc io.print_str(ref s: Str) -> Unit  // writes the bytes, no newline
fn Str.len_nonneg(ghost s: Str) -> 0 <= Str.len(s)  // law: a length is never negative
fn Str.len_push(ghost s: Str, ghost b: i64, ghost lo: 0 <= b, ghost hi: b < 256) -> Eq(i64, Str.len(Str.push(s, b, lo, hi)), if Str.len(s) < 9223372036854775807 { Str.len(s) + 1 } else { Str.len(s) })  // law: a push adds one byte, if there is room
fn Str.len_concat(ghost a: Str, ghost b: Str) -> Eq(i64, Str.len(Str.concat(a, b)), if Str.len(b) <= 9223372036854775807 - Str.len(a) { Str.len(a) + Str.len(b) } else { 9223372036854775807 })  // law: joining adds the lengths, if there is room
fn Str.byte_lo(ghost s: Str, ghost i: i64, ghost lo: 0 <= i, ghost hi: i < Str.len(s)) -> 0 <= Str.byte(s, i, lo, hi)  // law: a byte is at least 0
fn Str.byte_hi(ghost s: Str, ghost i: i64, ghost lo: 0 <= i, ghost hi: i < Str.len(s)) -> Str.byte(s, i, lo, hi) < 256  // law: a byte is below 256
fn Str.to_bytes_get(ghost s: Str, ghost i: i64, ghost lo: 0 <= i, ghost hi: i < Str.len(s), ghost lo2: 0 <= i, ghost hi2: i < Str.len(s)) -> Eq(i64, Bytes.get(Str.len(s), Str.to_bytes(s), i, lo2, hi2), Str.byte(s, i, lo, hi))  // law: the buffer has the bytes of `s`
fn Bytes.at_in(ghost n: i64, ghost b: Bytes(n), ghost i: i64) -> Eq(Bool, 0 <= Bytes.at(n, b, i), 0 <= i && i < n)  // law: `Bytes.at` is not negative exactly inside of the buffer
fn Str.at_in(ghost s: Str, ghost i: i64) -> Eq(Bool, 0 <= Str.at(s, i), 0 <= i && i < Str.len(s))  // law: `Str.at` is not negative exactly inside of the string
fn Str.counted(ghost s: Str, ghost n: i64, ghost nonneg: 0 <= n, ghost has: (ghost i: i64) -> Eq(Bool, 0 <= Str.at(s, i), 0 <= i && i < n)) -> Eq(i64, Str.len(s), n)  // law: a string whose bytes are at `0..n-1` has the length `n`
fn Str.eq_true(ghost a: Str, ghost b: Str, ghost h: Str.eq(a, b)) -> Eq(Str, a, b)  // law: strings that `Str.eq` finds equal are equal
fn Str.eq_same(ghost s: Str) -> Str.eq(s, s)  // law: `Str.eq` finds a string equal to itself
```

### What memory does (`std/builtins.vow`)

The laws of arrays, buffers and strings are theorems, proved from the axioms here: six about every kind of
memory, and seven about strings. The rest are the steps of those proofs.

```text
type std.mem.Kind : Type(1)  // the kinds of memory: an array of `T`, a byte buffer, and arrays of narrow numbers
fn std.mem.Of(k: std.mem.Kind, n: i64) -> Own  // `Array(T, n)`, `Bytes(n)`, `I16s(n)`, `I32s(n)` or `F32s(n)`
fn std.mem.Element(k: std.mem.Kind) -> Type  // what a read gives: `T`, `i64` or `f64`
fn std.mem.kept(k: std.mem.Kind) -> (x: std.mem.Element(k)) -> std.mem.Element(k)  // what a place of this kind keeps of a value: all of it, its low bits, or the nearest binary32 number
fn std.mem.len(k: std.mem.Kind, n: i64) -> (ref a: std.mem.Of(k, n)) -> i64  // the function that gives the length
fn std.mem.new(k: std.mem.Kind, n: i64, ghost nonneg: 0 <= n) -> (x: std.mem.Element(k)) -> std.mem.Of(k, n)  // the function that makes `n` places with one value
fn std.mem.load(k: std.mem.Kind, n: i64, i: i64, ghost lo: 0 <= i, ghost hi: i < n) -> (ref a: std.mem.Of(k, n)) -> std.mem.Element(k)  // the function that reads place `i`
fn std.mem.store(k: std.mem.Kind, n: i64, i: i64, ghost lo: 0 <= i, ghost hi: i < n) -> (a: std.mem.Of(k, n)) -> (x: std.mem.Element(k)) -> std.mem.Of(k, n)  // the function that writes place `i`
axiom std.mem.nonneg: (ghost k: std.mem.Kind) -> (ghost n: i64) -> (ghost a: std.mem.Of(k, n)) -> 0 <= n  // axiom 1: memory has no negative length
axiom std.mem.len_is: (ghost k: std.mem.Kind) -> (ghost n: i64) -> (ghost a: std.mem.Of(k, n)) -> Eq(i64, std.mem.len(k, n)(a), n)  // axiom 2: the run-time length is `n`
axiom std.mem.load_kept: (ghost k: std.mem.Kind) -> (ghost n: i64) -> (ghost a: std.mem.Of(k, n)) -> (ghost i: i64) -> (ghost lo: 0 <= i) -> (ghost hi: i < n) -> Eq(std.mem.Element(k), std.mem.kept(k)(std.mem.load(k, n, i, lo, hi)(a)), std.mem.load(k, n, i, lo, hi)(a))  // axiom 3: what a read gives is a value that the place can keep
axiom std.mem.load_new: (ghost k: std.mem.Kind) -> (ghost n: i64) -> (ghost nonneg: 0 <= n) -> (ghost x: std.mem.Element(k)) -> (ghost i: i64) -> (ghost lo: 0 <= i) -> (ghost hi: i < n) -> Eq(std.mem.Element(k), std.mem.load(k, n, i, lo, hi)(std.mem.new(k, n, nonneg)(x)), std.mem.kept(k)(x))  // axiom 4: a read of new memory gives what is kept of the value it was made with
axiom std.mem.load_store: (ghost k: std.mem.Kind) -> (ghost n: i64) -> (ghost a: std.mem.Of(k, n)) -> (ghost i: i64) -> (ghost lo: 0 <= i) -> (ghost hi: i < n) -> (ghost x: std.mem.Element(k)) -> (ghost j: i64) -> (ghost lo2: 0 <= j) -> (ghost hi2: j < n) -> Eq(std.mem.Element(k), std.mem.load(k, n, j, lo2, hi2)(std.mem.store(k, n, i, lo, hi)(a, x)), if i == j { std.mem.kept(k)(x) } else { std.mem.load(k, n, j, lo2, hi2)(a) })  // axiom 5: a read after a write gives what is kept of the value written, and at another place what was there
axiom std.mem.ext: (ghost k: std.mem.Kind) -> (ghost n: i64) -> (ghost a: std.mem.Of(k, n)) -> (ghost b: std.mem.Of(k, n)) -> (ghost same: (ghost i: i64) -> (ghost lo: 0 <= i) -> (ghost hi: i < n) -> Eq(std.mem.Element(k), std.mem.load(k, n, i, lo, hi)(a), std.mem.load(k, n, i, lo, hi)(b))) -> Eq(std.mem.Of(k, n), a, b)  // axiom 6: two memories with the same elements are equal
fn Str.at(ref s: Str, i: i64) -> i64  // byte `i`, or -1 outside of the string
fn Bytes.at(n: i64, ref b: Bytes(n), i: i64) -> i64  // byte `i`, or -1 outside of the buffer
axiom Str.ext: (ghost a: Str) -> (ghost b: Str) -> (ghost same: (ghost i: i64) -> Eq(i64, Str.at(a, i), Str.at(b, i))) -> Eq(Str, a, b)  // axiom: two strings with the same bytes are equal
axiom Str.at_to_str: (ghost n: i64) -> (ghost b: Bytes(n)) -> (ghost i: i64) -> Eq(i64, Str.at(Bytes.to_str(n, b), i), Bytes.at(n, b, i))  // axiom: the string has the bytes of the buffer
axiom Bytes.at_to_bytes: (ghost s: Str) -> (ghost i: i64) -> Eq(i64, Bytes.at(Str.len(s), Str.to_bytes(s), i), Str.at(s, i))  // axiom: the buffer has the bytes of the string
axiom Str.at_push: (ghost s: Str) -> (ghost b: i64) -> (ghost lo: 0 <= b) -> (ghost hi: b < 256) -> (ghost i: i64) -> Eq(i64, Str.at(Str.push(s, b, lo, hi), i), if i == Str.len(s) && i < 9223372036854775807 { b } else { Str.at(s, i) })  // axiom: a push writes one byte after the others, unless the string has 2^63 - 1
axiom Str.at_concat: (ghost a: Str) -> (ghost b: Str) -> (ghost i: i64) -> Eq(i64, Str.at(Str.concat(a, b), i), if i < Str.len(a) { Str.at(a, i) } else if i < 9223372036854775807 { Str.at(b, i - Str.len(a)) } else { -1 })  // axiom: joining writes the bytes of `b` after those of `a`, up to 2^63 - 1 in all
axiom Str.clone_is: (ghost s: Str) -> Eq(Str, Str.clone(s), s)  // axiom: a copy is the same string
fn Str.Answer(ghost a: Str, ghost b: Str, e: Bool) -> Type  // what an answer of `Str.eq` says: that the strings are equal, or that they are not
axiom Str.eq_is: (ghost a: Str) -> (ghost b: Str) -> Str.Answer(a, b, Str.eq(a, b))  // axiom: `Str.eq` says whether two strings are equal
fn std.mem.Only(y: Bool, p: Eq(Bool, true, y)) -> Type  // that `p` is the only proof of `true = y`, for `y` either value
fn std.mem.only(ghost p: Eq(Bool, true, true)) -> Eq(Eq(Bool, true, true), p, refl(Bool, true))  // there is one proof of `true = true`
fn std.mem.any_proof(ghost b: Bool, ghost P: (ghost p: b) -> Type, ghost p: b, ghost q: b, h: P(p)) -> P(q)  // two proofs of one fact about a `Bool` are equal
fn std.mem.in_range(ghost lo: i64, ghost hi: i64, ghost P: (z: i64) -> (ghost a: lo <= z) -> (ghost b: z < hi) -> Type, ghost x: i64, ghost y: i64, ghost same: Eq(i64, x, y), ghost a: lo <= x, ghost b: x < hi, ghost a2: lo <= y, ghost b2: y < hi, h: P(x, a, b)) -> P(y, a2, b2)  // what holds of a number in a range holds of an equal one, whatever the proofs of the range are
fn std.mem.load_irrel(ghost k: std.mem.Kind, ghost n: i64, ghost a: std.mem.Of(k, n), ghost i: i64, ghost lo1: 0 <= i, ghost hi1: i < n, ghost lo2: 0 <= i, ghost hi2: i < n) -> Eq(std.mem.Element(k), std.mem.load(k, n, i, lo1, hi1)(a), std.mem.load(k, n, i, lo2, hi2)(a))  // what a read gives does not depend on the proofs
fn std.mem.then(ghost A: Own, ghost c: Bool, ghost x: A, ghost y: A, ghost h: c) -> Eq(A, if c { x } else { y }, x)  // an `if` whose condition holds is its first arm
fn std.mem.other(ghost A: Own, ghost c: Bool, ghost x: A, ghost y: A, ghost h: Eq(Bool, c, false)) -> Eq(A, if c { x } else { y }, y)  // an `if` whose condition does not hold is its second arm
fn std.mem.eq_trans(ghost A: Own, ghost a: A, ghost b: A, ghost c: A, h1: Eq(A, a, b), ghost h2: Eq(A, b, c)) -> Eq(A, a, c)  // two equations in a row
fn std.mem.load_same(ghost k: std.mem.Kind, ghost n: i64, ghost a: std.mem.Of(k, n), ghost i: i64, ghost lo: 0 <= i, ghost hi: i < n, ghost x: std.mem.Element(k), ghost lo2: 0 <= i, ghost hi2: i < n, ghost y: std.mem.Element(k), ghost is: Eq(std.mem.Element(k), std.mem.kept(k)(x), y)) -> Eq(std.mem.Element(k), std.mem.load(k, n, i, lo2, hi2)(std.mem.store(k, n, i, lo, hi)(a, x)), y)  // a read of the place just written
fn std.mem.load_other(ghost k: std.mem.Kind, ghost n: i64, ghost a: std.mem.Of(k, n), ghost i: i64, ghost lo: 0 <= i, ghost hi: i < n, ghost x: std.mem.Element(k), ghost j: i64, ghost lo2: 0 <= j, ghost hi2: j < n, ghost ne: Eq(Bool, i == j, false)) -> Eq(std.mem.Element(k), std.mem.load(k, n, j, lo2, hi2)(std.mem.store(k, n, i, lo, hi)(a, x)), std.mem.load(k, n, j, lo2, hi2)(a))  // a read of another place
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
fn std.sat_add(a: i64, b: i64) -> i64  // `a + b`, or the nearest number that is an `i64`
fn std.sat_sub(a: i64, b: i64) -> i64  // the same for `a - b`
fn std.sat_mul(a: i64, b: i64) -> i64  // and for `a * b`
fn std.min_le_left(a: i64, b: i64) -> Eq(Bool, std.min(a, b) <= a, true)  // `min(a, b) <= a`
fn std.min_le_right(a: i64, b: i64) -> Eq(Bool, std.min(a, b) <= b, true)  // `min(a, b) <= b`
fn std.le_min(c: i64, a: i64, b: i64, ghost ha: Eq(Bool, c <= a, true), ghost hb: Eq(Bool, c <= b, true)) -> Eq(Bool, c <= std.min(a, b), true)  // below both, so below `min(a, b)`
fn std.le_max_left(a: i64, b: i64) -> Eq(Bool, a <= std.max(a, b), true)  // `a <= max(a, b)`
fn std.le_max_right(a: i64, b: i64) -> Eq(Bool, b <= std.max(a, b), true)  // `b <= max(a, b)`
fn std.abs_nonneg(a: i64, ghost h: Eq(Bool, a == -9223372036854775808, false)) -> Eq(Bool, 0 <= std.abs(a), true)  // not negative, but for `MIN`
fn std.eight_digits(v: i64) -> i64  // the eight digits of `v`, 0 to 99999999, as the bytes 0 to 9 of a word, the first one lowest
fn std.push_low(s: Str, x: i64, n: i64) -> Str  // appends the `n` lowest bytes of `x`, at most 8
fn std.push_short(s: Str, v: i64) -> Str  // a part of `std.push_i64`: appends `v`, 1 to 99999999
fn std.push_above(s: Str, v: i64) -> Str decreases v  // a part of `std.push_i64`: appends `v`, above 0
fn std.push_i64(s: Str, n: i64) -> Str  // appends the decimal text of `n`
fn std.push_newline(s: Str) -> Str  // appends a newline
proc std.print(s: Str) -> Unit  // prints `s` and frees it
proc std.print_line(s: Str) -> Unit  // prints `s` and a newline, frees `s`
fn std.eq_bool(a: Bool, b: Bool) -> Bool  // whether both are the same truth value
fn std.eq_bool_at(a: Bool, b: Bool) -> (ghost h: Eq(Bool, std.eq_bool(a, b), true)) -> Eq(Bool, a, b)  // the next one, as a function of the proof
fn std.eq_bool_true(a: Bool, b: Bool, ghost h: Eq(Bool, std.eq_bool(a, b), true)) -> Eq(Bool, a, b)  // a true `std.eq_bool` gives the equation
fn std.unit_same(a: Unit, b: Unit) -> Eq(Unit, a, b)  // there is one value of type `Unit`
fn std.impossible(ghost A: Type, ghost h: Eq(Bool, false, true)) -> A  // from `false == true`, anything
fn std.eq_float(a: f64, b: f64) -> Bool  // equal as keys: a NaN is equal to a NaN, `-0.0` to `0.0`
fn std.cmp_int(a: i64, b: i64) -> i64  // -1 when `a` comes first, 1 when `b` does, 0 when they are equal
fn std.cmp_bool(a: Bool, b: Bool) -> i64  // the same; `false` comes first
fn std.cmp_float(a: f64, b: f64) -> i64  // the same; a NaN comes last
fn std.cmp_str_from(ref a: Str, ref b: Str, i: i64, ghost lo: Eq(Bool, 0 <= i, true)) -> i64 decreases Str.len(a) - i  // the next one, from byte `i` on
fn std.cmp_str(ref a: Str, ref b: Str) -> i64  // the same, by the values of the bytes
fn std.le_str(ref a: Str, ref b: Str) -> Bool  // `a <= b` for strings: `std.cmp_str(a, b) <= 0`
fn std.le_bool(a: Bool, b: Bool) -> Bool  // `a <= b` for `Bool`: `false` comes first
fn std.append(out: Str, s: Str) -> Str  // `out` and then `s`, which is freed
fn std.close(out: Str, n: i64) -> Str decreases n  // appends `n` closing brackets
fn std.show_bool(b: Bool) -> Str  // `true` or `false`
fn std.show_digit(out: Str, d: i64) -> Str  // appends the last hexadecimal digit of `d`
fn std.show_from(out: Str, ref s: Str, i: i64, ghost lo: Eq(Bool, 0 <= i, true)) -> Str decreases Str.len(s) - i  // the next one, from byte `i` on
fn std.show_str(ref s: Str) -> Str  // `s` as a literal of the language, with its quotes
```

### The interfaces of the operators (`std/operators.vow`)

`std.Equal`, `std.Ord`, `std.Show`, `std.Add`, `std.Sub`, `std.Mul` and their instances are described in 5.14. The functions behind `std.min_of` and `std.max_of` are the proofs for them; a program
seldom calls one.

```text
fn std.min_of(ghost T: Type, a: T, b: T) -> T where T: std.Ord  // the smaller of two values, and the first of two that are equal
fn std.max_of(ghost T: Type, a: T, b: T) -> T where T: std.Ord  // the larger one, and the second of two that are equal
fn std.cmp_step(ghost a: Str, ghost b: Str, ghost i: i64, ghost lo: 0 <= i) -> Eq(i64, std.cmp_str_from(a, b, i, lo), std.cmp_str_from(a, b, i + 1, auto)) where ha: i < Str.len(a), hb: i < Str.len(b), Str.byte(a, i, lo, ha) == Str.byte(b, i, lo, hb)  // `std.cmp_str_from` where the bytes at `i` are equal
fn std.cmp_differ(ghost a: Str, ghost b: Str, ghost i: i64, ghost lo: 0 <= i) -> Eq(i64, std.cmp_str_from(a, b, i, lo), std.cmp_int(Str.byte(a, i, lo, ha), Str.byte(b, i, lo, hb))) where ha: i < Str.len(a), hb: i < Str.len(b), !(Str.byte(a, i, lo, ha) == Str.byte(b, i, lo, hb))  // `std.cmp_str_from` where the bytes at `i` differ
fn std.cmp_ends(ghost a: Str, ghost b: Str, ghost i: i64, ghost lo: 0 <= i) -> Eq(i64, std.cmp_str_from(a, b, i, lo), if i < Str.len(b) { -1 } else if i < Str.len(a) { 1 } else { 0 }) where !(i < Str.len(a) && i < Str.len(b))  // `std.cmp_str_from` where one of the two ends at `i`
fn std.cmp_str_from_sign(ref a: Str, ref b: Str, i: i64, ghost lo: 0 <= i) -> std.cmp_str_from(a, b, i, lo) == -std.cmp_str_from(b, a, i, lo) decreases Str.len(a) - i  // the other way round `std.cmp_str` has the other sign
fn std.cmp_str_from_trans(ref a: Str, ref b: Str, ref c: Str, i: i64, ghost lo: 0 <= i) -> std.cmp_str_from(a, c, i, lo) <= 0 where ab: std.cmp_str_from(a, b, i, lo) <= 0, bc: std.cmp_str_from(b, c, i, lo) <= 0 decreases Str.len(a) - i  // `std.cmp_str` is transitive
fn std.le_str_from(ref a: Str, ref b: Str, i: i64, ghost lo: 0 <= i) -> Bool decreases Str.len(a) - i  // `a <= b` from byte `i` on, without three results
fn std.le_step(ghost a: Str, ghost b: Str, ghost i: i64, ghost lo: 0 <= i) -> Eq(Bool, std.le_str_from(a, b, i, lo), std.le_str_from(a, b, i + 1, auto)) where ha: i < Str.len(a), hb: i < Str.len(b), Str.byte(a, i, lo, ha) == Str.byte(b, i, lo, hb)  // `std.le_str_from` where the bytes are equal
fn std.le_differ(ghost a: Str, ghost b: Str, ghost i: i64, ghost lo: 0 <= i) -> Eq(Bool, std.le_str_from(a, b, i, lo), Str.byte(a, i, lo, ha) < Str.byte(b, i, lo, hb)) where ha: i < Str.len(a), hb: i < Str.len(b), !(Str.byte(a, i, lo, ha) == Str.byte(b, i, lo, hb))  // where they differ
fn std.le_ends(ghost a: Str, ghost b: Str, ghost i: i64, ghost lo: 0 <= i) -> Eq(Bool, std.le_str_from(a, b, i, lo), !(i < Str.len(a))) where !(i < Str.len(a) && i < Str.len(b))  // and at the end of one
fn std.le_str_from_is(ref a: Str, ref b: Str, i: i64, ghost lo: 0 <= i) -> Eq(Bool, std.cmp_str_from(a, b, i, lo) <= 0, std.le_str_from(a, b, i, lo)) decreases Str.len(a) - i  // the two agree
fn std.le_str_short(ref a: Str, ref b: Str) -> Bool  // what runs for `std.le_str` where this module is
compile fn std.le_str_is(ref a: Str, ref b: Str) -> Eq(Bool, std.le_str(a, b), std.le_str_short(a, b))  // why it may
fn std.or_true(ghost p: Bool) -> p || true  // a part of the proofs of `by derive` (5.14), like those that follow
fn std.clause(ghost goal: Bool, ghost x: Bool, ghost y: Bool, ghost p: !x || !y || goal, ghost h: x, ghost k: y) -> goal  // a law from its clause and its conditions
fn std.order_by(ab: Bool, ba: Bool, rest: Bool) -> Bool  // the order of two values from that of their first fields, both ways, and that of the rest
fn std.ordered(ab: Bool, ba: Bool, bc: Bool, cb: Bool, ac: Bool, ca: Bool) -> Bool  // whether the six comparisons of three values are those of an order
fn std.order_clause(ghost T: Own, ref a: T, ref b: T, ref c: T) -> !std.Ord.le(a, b) || !std.Ord.le(b, c) || std.Ord.le(a, c) where T: std.Ord  // `le_trans` as a clause
fn std.order_of(ghost T: Own, ghost a: T, ghost b: T, ghost c: T) -> std.ordered(std.Ord.le(a, b), std.Ord.le(b, a), std.Ord.le(b, c), std.Ord.le(c, b), std.Ord.le(a, c), std.Ord.le(c, a)) where T: std.Ord  // those of an instance of `std.Ord` are
fn std.order_first(ghost ab: Bool, ghost ba: Bool, ghost bc: Bool, ghost cb: Bool, ghost ac: Bool, ghost ca: Bool, ghost xy: Bool, ghost yx: Bool, ghost yz: Bool, ghost zy: Bool, ghost xz: Bool, ghost zx: Bool, ghost p: std.ordered(ab, ba, bc, cb, ac, ca), ghost q: std.ordered(xy, yx, yz, zy, xz, zx)) -> std.ordered(std.order_by(ab, ba, xy), std.order_by(ba, ab, yx), std.order_by(bc, cb, yz), std.order_by(cb, bc, zy), std.order_by(ac, ca, xz), std.order_by(ca, ac, zx))  // so are those with one more field in front
fn std.order_total(ghost ab: Bool, ghost ba: Bool, ghost bc: Bool, ghost cb: Bool, ghost ac: Bool, ghost ca: Bool, ghost p: std.ordered(ab, ba, bc, cb, ac, ca)) -> ab || ba  // one of two values is at most the other
fn std.order_step(ghost ab: Bool, ghost ba: Bool, ghost bc: Bool, ghost cb: Bool, ghost ac: Bool, ghost ca: Bool, ghost p: std.ordered(ab, ba, bc, cb, ac, ca)) -> !ab || !bc || ac  // transitivity, as a clause
fn std.both(p: Bool, q: Bool) -> Bool  // `p && q`
fn std.both_hold(ghost p: Bool, ghost q: Bool, ghost x: p, ghost y: q) -> std.both(p, q)  // `p && q` from both
fn std.same(ab: Bool, ba: Bool, bc: Bool, cb: Bool, ac: Bool, ca: Bool) -> Bool  // whether the six comparisons of three values are those of an equality
fn std.same_sides(ghost T: Own, ref a: T, ref b: T) -> std.eq_bool(std.Equal.eq(a, b), std.Equal.eq(b, a)) where T: std.Equal  // `eq_sym` for both sides
fn std.same_clause(ghost T: Own, ref a: T, ref b: T, ref c: T) -> !std.Equal.eq(a, b) || !std.Equal.eq(b, c) || std.Equal.eq(a, c) where T: std.Equal  // `eq_trans` as a clause
fn std.same_of(ghost T: Own, ghost a: T, ghost b: T, ghost c: T) -> std.same(std.Equal.eq(a, b), std.Equal.eq(b, a), std.Equal.eq(b, c), std.Equal.eq(c, b), std.Equal.eq(a, c), std.Equal.eq(c, a)) where T: std.Equal  // those of an instance of `std.Equal` are
fn std.same_both(ghost ab: Bool, ghost ba: Bool, ghost bc: Bool, ghost cb: Bool, ghost ac: Bool, ghost ca: Bool, ghost xy: Bool, ghost yx: Bool, ghost yz: Bool, ghost zy: Bool, ghost xz: Bool, ghost zx: Bool, ghost p: std.same(ab, ba, bc, cb, ac, ca), ghost q: std.same(xy, yx, yz, zy, xz, zx)) -> std.same(std.both(ab, xy), std.both(ba, yx), std.both(bc, yz), std.both(cb, zy), std.both(ac, xz), std.both(ca, zx))  // so are those of two fields together
fn std.same_sym(ghost ab: Bool, ghost ba: Bool, ghost bc: Bool, ghost cb: Bool, ghost ac: Bool, ghost ca: Bool, ghost p: std.same(ab, ba, bc, cb, ac, ca)) -> !ab || !true || ba  // symmetry, as a clause
fn std.same_step(ghost ab: Bool, ghost ba: Bool, ghost bc: Bool, ghost cb: Bool, ghost ac: Bool, ghost ca: Bool, ghost p: std.same(ab, ba, bc, cb, ac, ca)) -> !ab || !bc || ac  // transitivity, as a clause
```

### Floats (`std/builtins.vow`)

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

### Arrays of narrow numbers (`std/builtins.vow`)

```text
type I32s(n: i64) : Own  // linear; `n` numbers of 4 bytes each, in -2147483648..2147483647
fn I32s.new(n: i64, fill: i64, ghost nonneg: Eq(Bool, 0 <= n, true), ghost lo: Eq(Bool, -2147483648 <= fill, true), ghost hi: Eq(Bool, fill < 2147483648, true)) -> I32s(n)  // `n` elements `fill`
fn I32s.len(ghost n: i64, ref a: I32s(n)) -> i64  // the length, at run time
fn I32s.get(ghost n: i64, ref a: I32s(n), i: i64, ghost lo: Eq(Bool, 0 <= i, true), ghost hi: Eq(Bool, i < n, true)) -> i64  // element `i`
fn I32s.set(ghost n: i64, a: I32s(n), i: i64, v: i64, ghost lo: Eq(Bool, 0 <= i, true), ghost hi: Eq(Bool, i < n, true), ghost vlo: Eq(Bool, -2147483648 <= v, true), ghost vhi: Eq(Bool, v < 2147483648, true)) -> I32s(n)  // consumes `a`; element `i` becomes `v`
fn I32s.drop(ghost n: i64, a: I32s(n)) -> Unit  // frees the array
fn I32s.len_is(ghost n: i64, ghost a: I32s(n)) -> Eq(i64, I32s.len(n, a), n)  // law: the run-time length is `n`
fn I32s.len_nonneg(ghost n: i64, ghost a: I32s(n)) -> 0 <= n  // law: every array has `0 <= n`
fn I32s.get_lo(ghost n: i64, ghost a: I32s(n), ghost i: i64, ghost lo: 0 <= i, ghost hi: i < n) -> -2147483648 <= I32s.get(n, a, i, lo, hi)  // law: an element is in the range
fn I32s.get_hi(ghost n: i64, ghost a: I32s(n), ghost i: i64, ghost lo: 0 <= i, ghost hi: i < n) -> I32s.get(n, a, i, lo, hi) < 2147483648  // law: an element is in the range
fn I32s.get_irrel(ghost n: i64, ghost a: I32s(n), ghost i: i64, ghost lo1: 0 <= i, ghost hi1: i < n, ghost lo2: 0 <= i, ghost hi2: i < n) -> Eq(i64, I32s.get(n, a, i, lo1, hi1), I32s.get(n, a, i, lo2, hi2))  // law: a read does not depend on the bound proofs
fn I32s.get_new(ghost n: i64, ghost fill: i64, ghost nonneg: 0 <= n, ghost flo: -2147483648 <= fill, ghost fhi: fill < 2147483648, ghost i: i64, ghost lo: 0 <= i, ghost hi: i < n) -> Eq(i64, I32s.get(n, I32s.new(n, fill, nonneg, flo, fhi), i, lo, hi), fill)  // law: a new array holds `fill` everywhere
fn I32s.get_set_same(ghost n: i64, ghost a: I32s(n), ghost i: i64, ghost v: i64, ghost lo: 0 <= i, ghost hi: i < n, ghost vlo: -2147483648 <= v, ghost vhi: v < 2147483648, ghost lo2: 0 <= i, ghost hi2: i < n) -> Eq(i64, I32s.get(n, I32s.set(n, a, i, v, lo, hi, vlo, vhi), i, lo2, hi2), v)  // law: a read of what was written
fn I32s.get_set_other(ghost n: i64, ghost a: I32s(n), ghost i: i64, ghost v: i64, ghost lo: 0 <= i, ghost hi: i < n, ghost vlo: -2147483648 <= v, ghost vhi: v < 2147483648, ghost j: i64, ghost lo2: 0 <= j, ghost hi2: j < n, ghost ne: Eq(Bool, i == j, false)) -> Eq(i64, I32s.get(n, I32s.set(n, a, i, v, lo, hi, vlo, vhi), j, lo2, hi2), I32s.get(n, a, j, lo2, hi2))  // law: a write leaves the other elements alone
type I16s(n: i64) : Own  // linear; `n` numbers of 2 bytes each, in -32768..32767
fn I16s.new(n: i64, fill: i64, ghost nonneg: Eq(Bool, 0 <= n, true), ghost lo: Eq(Bool, -32768 <= fill, true), ghost hi: Eq(Bool, fill < 32768, true)) -> I16s(n)  // `n` elements `fill`
fn I16s.len(ghost n: i64, ref a: I16s(n)) -> i64  // the length, at run time
fn I16s.get(ghost n: i64, ref a: I16s(n), i: i64, ghost lo: Eq(Bool, 0 <= i, true), ghost hi: Eq(Bool, i < n, true)) -> i64  // element `i`
fn I16s.set(ghost n: i64, a: I16s(n), i: i64, v: i64, ghost lo: Eq(Bool, 0 <= i, true), ghost hi: Eq(Bool, i < n, true), ghost vlo: Eq(Bool, -32768 <= v, true), ghost vhi: Eq(Bool, v < 32768, true)) -> I16s(n)  // consumes `a`; element `i` becomes `v`
fn I16s.drop(ghost n: i64, a: I16s(n)) -> Unit  // frees the array
fn I16s.len_is(ghost n: i64, ghost a: I16s(n)) -> Eq(i64, I16s.len(n, a), n)  // law: the run-time length is `n`
fn I16s.len_nonneg(ghost n: i64, ghost a: I16s(n)) -> 0 <= n  // law: every array has `0 <= n`
fn I16s.get_lo(ghost n: i64, ghost a: I16s(n), ghost i: i64, ghost lo: 0 <= i, ghost hi: i < n) -> -32768 <= I16s.get(n, a, i, lo, hi)  // law: an element is in the range
fn I16s.get_hi(ghost n: i64, ghost a: I16s(n), ghost i: i64, ghost lo: 0 <= i, ghost hi: i < n) -> I16s.get(n, a, i, lo, hi) < 32768  // law: an element is in the range
fn I16s.get_irrel(ghost n: i64, ghost a: I16s(n), ghost i: i64, ghost lo1: 0 <= i, ghost hi1: i < n, ghost lo2: 0 <= i, ghost hi2: i < n) -> Eq(i64, I16s.get(n, a, i, lo1, hi1), I16s.get(n, a, i, lo2, hi2))  // law: a read does not depend on the bound proofs
fn I16s.get_new(ghost n: i64, ghost fill: i64, ghost nonneg: 0 <= n, ghost flo: -32768 <= fill, ghost fhi: fill < 32768, ghost i: i64, ghost lo: 0 <= i, ghost hi: i < n) -> Eq(i64, I16s.get(n, I16s.new(n, fill, nonneg, flo, fhi), i, lo, hi), fill)  // law: a new array holds `fill` everywhere
fn I16s.get_set_same(ghost n: i64, ghost a: I16s(n), ghost i: i64, ghost v: i64, ghost lo: 0 <= i, ghost hi: i < n, ghost vlo: -32768 <= v, ghost vhi: v < 32768, ghost lo2: 0 <= i, ghost hi2: i < n) -> Eq(i64, I16s.get(n, I16s.set(n, a, i, v, lo, hi, vlo, vhi), i, lo2, hi2), v)  // law: a read of what was written
fn I16s.get_set_other(ghost n: i64, ghost a: I16s(n), ghost i: i64, ghost v: i64, ghost lo: 0 <= i, ghost hi: i < n, ghost vlo: -32768 <= v, ghost vhi: v < 32768, ghost j: i64, ghost lo2: 0 <= j, ghost hi2: j < n, ghost ne: Eq(Bool, i == j, false)) -> Eq(i64, I16s.get(n, I16s.set(n, a, i, v, lo, hi, vlo, vhi), j, lo2, hi2), I16s.get(n, a, j, lo2, hi2))  // law: a write leaves the other elements alone
fn F32s.round(x: f64) -> f64  // the nearest binary32 number, ties to even; an infinity from 2^128 - 2^103 on; NaN for NaN
type F32s(n: i64) : Own  // linear; `n` numbers of 4 bytes each, IEEE 754 binary32
fn F32s.new(n: i64, fill: f64, ghost nonneg: Eq(Bool, 0 <= n, true)) -> F32s(n)  // `n` elements `F32s.round(fill)`
fn F32s.len(ghost n: i64, ref a: F32s(n)) -> i64  // the length, at run time
fn F32s.get(ghost n: i64, ref a: F32s(n), i: i64, ghost lo: Eq(Bool, 0 <= i, true), ghost hi: Eq(Bool, i < n, true)) -> f64  // element `i`, as the `f64` equal to it
fn F32s.set(ghost n: i64, a: F32s(n), i: i64, v: f64, ghost lo: Eq(Bool, 0 <= i, true), ghost hi: Eq(Bool, i < n, true)) -> F32s(n)  // consumes `a`; element `i` becomes `F32s.round(v)`
fn F32s.drop(ghost n: i64, a: F32s(n)) -> Unit  // frees the array
fn F32s.round_twice(ghost x: f64) -> Eq(f64, F32s.round(F32s.round(x)), F32s.round(x))  // law: a rounded number stays as it is
fn F32s.len_is(ghost n: i64, ghost a: F32s(n)) -> Eq(i64, F32s.len(n, a), n)  // law: the run-time length is `n`
fn F32s.len_nonneg(ghost n: i64, ghost a: F32s(n)) -> 0 <= n  // law: every array has `0 <= n`
fn F32s.get_rounded(ghost n: i64, ghost a: F32s(n), ghost i: i64, ghost lo: 0 <= i, ghost hi: i < n) -> Eq(f64, F32s.round(F32s.get(n, a, i, lo, hi)), F32s.get(n, a, i, lo, hi))  // law: an element is a rounded number
fn F32s.get_irrel(ghost n: i64, ghost a: F32s(n), ghost i: i64, ghost lo1: 0 <= i, ghost hi1: i < n, ghost lo2: 0 <= i, ghost hi2: i < n) -> Eq(f64, F32s.get(n, a, i, lo1, hi1), F32s.get(n, a, i, lo2, hi2))  // law: a read does not depend on the bound proofs
fn F32s.get_new(ghost n: i64, ghost fill: f64, ghost nonneg: 0 <= n, ghost i: i64, ghost lo: 0 <= i, ghost hi: i < n) -> Eq(f64, F32s.get(n, F32s.new(n, fill, nonneg), i, lo, hi), F32s.round(fill))  // law: a new array holds `fill` everywhere, rounded
fn F32s.get_set_same(ghost n: i64, ghost a: F32s(n), ghost i: i64, ghost v: f64, ghost lo: 0 <= i, ghost hi: i < n, ghost lo2: 0 <= i, ghost hi2: i < n) -> Eq(f64, F32s.get(n, F32s.set(n, a, i, v, lo, hi), i, lo2, hi2), F32s.round(v))  // law: a read of what was written, rounded
fn F32s.get_set_other(ghost n: i64, ghost a: F32s(n), ghost i: i64, ghost v: f64, ghost lo: 0 <= i, ghost hi: i < n, ghost j: i64, ghost lo2: 0 <= j, ghost hi2: j < n, ghost ne: Eq(Bool, i == j, false)) -> Eq(f64, F32s.get(n, F32s.set(n, a, i, v, lo, hi), j, lo2, hi2), F32s.get(n, a, j, lo2, hi2))  // law: a write leaves the other elements alone
```

