# Vow language reference

Vow is a programming language written by AI agents. Every program is checked by a small
dependent type theory before it is compiled, and proofs are ordinary terms of that theory.
The compiler emits WebAssembly and x86-64 Linux executables directly, with no external
toolchain. There is no garbage collector.

This document is the contract between the parser, the kernel and the backends.
Sections 1 to 7 describe version 0; section 9 describes version 1 and wins where they
differ. `docs/AGENT_GUIDE.md` is the task-oriented guide for writing programs.

## 1. Design rules

1. **Explicit over inferred.** There are no implicit arguments, no type classes, no
   overloading, no implicit conversions, no macros and no unification. Type arguments are
   passed like any other argument. The only inference is the type of a `let` from its value.
2. **One way to write each thing.** No optional syntax, no alternative spellings.
3. **Proofs are data.** A precondition is an argument whose type is a proposition. A
   postcondition is a field of the result. `ghost` marks what exists only at check time.
4. **Two kinds of function.** `fn` is total and pure and may be used in types and proofs.
   `proc` may loop forever and perform IO and exists only at run time.
5. **Errors are for machines.** Every diagnostic has a stable code, a source span, and the
   expected and actual types in normal form. A hole `?` prints its goal and context.

## 2. Lexical structure

- Identifiers: `[A-Za-z_][A-Za-z0-9_]*`. `_` alone is a binder that can never be referenced.
- Integer literals: decimal digits, optionally with `_` separators. Range is that of `i64`.
- Comments: `//` to end of line.
- Keywords: `type fn proc axiom ghost let match with as returns if else true false Type`.
- Punctuation: `( ) { } , ; : . -> => = == < <= > >= + - * ?`.

## 3. Grammar

```
file       := decl*
decl       := type_decl | fn_decl | axiom_decl

type_decl  := "type" path params? (":" universe)? "{" (ctor ("," ctor)* ","?)? "}"
ctor       := IDENT ("(" param ("," param)* ","? ")")?
fn_decl    := ("fn" | "proc") path "(" (param ("," param)* ","?)? ")" "->" expr block
axiom_decl := "axiom" path ":" expr ";"
params     := "(" param ("," param)* ","? ")"
param      := "ghost"? IDENT ":" expr
universe   := "Type" ("(" INT ")")?
path       := IDENT ("." IDENT)*

expr       := "(" "ghost"? IDENT ":" expr ")" "->" expr        // dependent function type
            | binary ("->" expr)?                              // non-dependent function type
binary     := chain (CMP chain)?                               // see 3.1
chain      := unary (AOP unary)*                               // one AOP only
unary      := "-" unary | postfix
postfix    := primary ("(" (expr ("," expr)* ","?)? ")")*
primary    := INT | "true" | "false" | path | universe | "?"
            | "(" expr ")" | block | match | if | lambda
lambda     := "fn" "(" param ("," param)* ")" "=>" expr
block      := "{" stmt* expr "}"
stmt       := "ghost"? "let" IDENT (":" expr)? "=" expr ";"
            | expr ";"
match      := "match" expr ("as" IDENT)? ("with" IDENT)? ("returns" expr)?
              "{" (arm ("," arm)* ","?)? "}"
arm        := (IDENT | "true" | "false") ("(" IDENT ("," IDENT)* ")")? "=>" expr
if         := "if" expr ("with" IDENT)? block "else" (block | if)
```

A `(` starts a dependent function type exactly when it is followed by `ghost IDENT :` or
`IDENT :`.

### 3.1 Operators

Operators exist only for `i64` and desugar to builtin functions:

| Syntax | Meaning |
|---|---|
| `a + b`, `a - b`, `a * b` | `i64.add(a, b)`, `i64.sub(a, b)`, `i64.mul(a, b)` |
| `a == b`, `a < b`, `a <= b` | `i64.eq(a, b)`, `i64.lt(a, b)`, `i64.le(a, b)` |
| `a > b`, `a >= b` | `i64.lt(b, a)`, `i64.le(b, a)` |
| `-a` | `i64.sub(0, a)`, or a negative literal when `a` is a literal |

There are two levels and no other precedence. The arithmetic operators (`AOP`: `+`, `-`,
`*`) form a `chain` that uses one operator only: `a + b + c` is fine and associates to the
left, `a + b * c` is error `E0101` and must be written `a + (b * c)` or `(a + b) * c`. A
comparison (`CMP`: `==`, `<`, `<=`, `>`, `>=`) joins two chains, so its operands need no
parentheses: `i + 1 < n`, `a + b == c` and `a - b < c - d` mean `(i + 1) < n`,
`(a + b) == c` and `(a - b) < (c - d)`. Comparisons do not chain or mix: `a < b < c` is
`E0102` and `a == b < c` is `E0101` (a comparison yields `Bool`, which no operator
takes). Unary minus applies to the operand right after it (`-a * b` is
`(-a) * b`). Division has no operator because it needs a proof argument.

### 3.2 Names

- A single identifier refers to the innermost local binder of that name, otherwise to a
  global.
- A dotted path always refers to a global. Locals have no members; there is no field
  access syntax in v0, fields are read with `match`.
- Constructors are referred to as `TypeName.ctor` in expressions and by their bare name in
  `match` arms. `true` and `false` are the constructors of `Bool`; they are written bare, and `Bool.true` is not a name.
- A `fn` or `proc` with no parameters is called as `f()`. `f()` is valid only for those,
  and a bare `f` is not. A constructor with no fields is written without parentheses.
- Declarations are checked in order. Only a `fn` or `proc` may refer to itself.

### 3.3 Special forms

These are parsed as calls and must be fully applied:

| Form | Meaning |
|---|---|
| `Eq(A, a, b)` | The proposition that `a` and `b` of type `A` are equal |
| `refl(A, a)` | The proof of `Eq(A, a, a)` |
| `Eq.elim(A, a, b, P, h, d)` | Equality elimination, see 5.6 |

### 3.4 Sugar

- `e;` in a block is `let _ = e;`.
- `if c { a } else { b }` is `match c { true => a, false => b }`, and `if c with h` passes
  `with h` on.
- **Proc call hoisting.** A call to a `proc` nested inside another expression is moved
  into a fresh `let` placed immediately before the enclosing sequence point, in
  left-to-right order. Sequence points are a block statement, a block's final expression,
  a `match` arm body and a `proc` body. So `fib(n - 1) + fib(n - 2)` means
  `let t0 = fib(n - 1); let t1 = fib(n - 2); t0 + t1`. A block, `match` or `if` that
  contains a proc call and is itself nested inside an expression is hoisted as a whole, so
  `f({ p(); 1 }, q())` runs `p` before `q`. Hoisting never moves a call out of a `match`
  arm or an `if` branch.
- A proc call may not appear inside a `ghost let`, a type, a lambda, a `fn` body, or an
  argument of `Eq`, `refl` or the first five arguments of `Eq.elim`; that is error `E1010`
  from the resolver, and the kernel enforces the same rule.

### 3.5 Limits

Expressions may nest at most 256 deep in the source and a declaration's core term at most
4000 deep; beyond that is error `E0103`. Universe levels are at most `u32::MAX - 1`.
The kernel spends at most a fixed number of evaluation and conversion steps on one
declaration (20,000,000, and a nesting depth of 100,000); a declaration that needs more
is rejected with `E2038`, never accepted.

## 4. Core terms

The parser resolves names to de Bruijn indices and produces core terms
(`crates/core/src/term.rs`). The kernel checks core terms and returns them with every
optional annotation filled in.

```
t ::= Var(i) | Global(name) | Type(n)
    | Pi(m, x, A, B) | Lam(m, x, A, t) | App(t, u)
    | Let(m, x, A?, t, u)
    | Int(n)
    | Eq(A, a, b) | Refl(A, a) | EqElim(A, a, b, P, h, d)
    | Match(scrut, eq?, motive?, arms)
    | Hole
m ::= ghost | many
```

Calls are curried: `f(a, b)` is `App(App(f, a), b)`.

## 5. Typing rules

The kernel is bidirectional: it either infers a type or checks against one. It tracks a
mode, **runtime** or **ghost**.

### 5.1 Modes and multiplicity

- A binder is `ghost` or `many`. Ghost binders are erased before code generation.
- In runtime mode a ghost variable may not be used. In ghost mode any variable may be used.
- These positions are checked in ghost mode: every type, the argument of a ghost
  parameter, the value of a `ghost let`, the motive of a `match`, the `A a b P h` parts of
  the special forms, and the whole of a `refl`.
- A term in ghost mode may not mention a `proc`. A `fn` body may not mention a `proc`.
- Every other position is checked in the current mode. In particular the base `d` of
  `Eq.elim` is, so in a function body a ghost hypothesis cannot be returned as `d`; it
  can be used as the proof `h` of an `Eq.elim` whose base is a `refl`.

### 5.2 Universes

`Type` is `Type(0)`. `Type(n) : Type(n + 1)`. There is no cumulativity and no universe
polymorphism. A function type `(x: A) -> B` with `A : Type(i)` and `B : Type(j)` has type
`Type(max(i, j))`. `Eq(A, a, b)` has the type of `A`'s universe.

### 5.3 Builtins

| Name | Type |
|---|---|
| `i64` | `Type` |
| `Bool` | `Type`, with constructors `true` and `false` |
| `Unit` | `Type`, with constructor `unit` |
| `i64.add`, `i64.sub`, `i64.mul` | `(a: i64) -> (b: i64) -> i64`, wrapping |
| `i64.and`, `i64.or`, `i64.xor` | `(a: i64) -> (b: i64) -> i64`, on each of the 64 bits |
| `i64.shl`, `i64.shr_u`, `i64.shr_s` | `(a: i64) -> (b: i64) -> i64`, `a` shifted by `b` bits |
| `i64.eq`, `i64.lt`, `i64.le` | `(a: i64) -> (b: i64) -> Bool`, signed |
| `i64.div`, `i64.rem` | `(a: i64) -> (b: i64) -> (ghost nz: Eq(Bool, i64.eq(b, 0), false)) -> i64` |
| `io.print_i64` | `proc (x: i64) -> Unit`, prints decimal and a newline |

Division truncates toward zero. `i64.div(MIN, -1)` is `MIN` and `i64.rem(MIN, -1)` is `0`.
The bit operations act on the two's complement representation. `i64.shl` shifts left and
fills with zeros, which is wrapping multiplication by a power of two. `i64.shr_u` shifts
right and fills with zeros (logical); `i64.shr_s` fills with copies of the sign bit
(arithmetic), which is division by a power of two rounding down. Every shift is defined for
every count: the count is taken modulo 64, that is, its low six bits. The bit operations
have no operators.
The kernel computes all `i64` functions on literals.

### 5.4 Data types

`type D(params) : Type(n) { c1(fields), ... }` declares an inductive type.

- `D : (params) -> Type(n)`. The default universe is `Type(0)`.
- A constructor `D.c : (ghost params) -> (fields) -> D(params)`. The type's parameters are
  ghost arguments of each constructor, so a value is written `Pair.mk(i64, Bool, 1, true)`.
- A field's type may depend on the parameters and on earlier fields. A field may be `ghost`.
- Every field type must live in `Type(k)` with `k <= n`.
- **Positivity.** Inside its own declaration, `D` may appear only as the whole type of a
  field, applied to exactly its own parameters in order. Any other occurrence is an error.
- A type with no constructors is the empty type.

### 5.5 Match

`match s as z with h returns T { c(x1, .., xk) => body, ... }`

- `s` must have a data type `D(args)` after normalisation.
- There must be exactly one arm per constructor, in any order, each binding every field.
  There are no wildcards, nested patterns or literal patterns.
- In an arm, field binders take the multiplicity of the field. With `with h`, the arm also
  binds `ghost h : Eq(D(args), s, D.c(args, x1, .., xk))` after the fields.
- **Result type.** With `returns T`, the motive is `T` with `z` bound to the scrutinee
  (`as z` is optional and only meaningful with `returns`); arm `c` is checked against
  `T[z := D.c(args, x1, .., xk)]` and the match has type `T[z := s]`. Without `returns`, the
  match must be checked against a known type `G`:
  - if `s` is a variable that is not a `let` binding, the motive is `G` with that variable
    abstracted, so arm `c` is checked against `G[s := D.c(args, x1, .., xk)]`. The kernel
    type-checks this motive and reports an error when `G` cannot be generalised because
    other hypotheses mention `s`;
  - otherwise, including when `G` does not mention `s`, every arm is checked against `G`.
- Without `returns` and without a known type, as in `let x = if c { 1 } else { 2 };`, the
  type of the first arm in the data type's constructor order is inferred and every other
  arm is checked against it. That type may not mention the arm's own binders.
- A match whose type cannot be determined in one of these ways, such as a match with no
  arms and no known type, needs `returns` and is error `E2021`.
- In runtime mode the scrutinee is checked in runtime mode. The motive is always ghost.
- Reduction: a match on a constructor application reduces to the arm with the fields
  substituted and `h` replaced by `refl`.

### 5.6 Equality

- `Eq(A, a, b) : Type(n)` when `A : Type(n)`, `a : A`, `b : A`.
- `refl(A, a) : Eq(A, a, a)`.
- `Eq.elim(A, a, b, P, h, d) : P(b, h)` when `P : (y: A) -> Eq(A, a, y) -> Type(k)` or
  `P : (y: A) -> Eq(A, a, y) -> Own` (9.4: the result may be a linear type, which is how
  an array's length is rewritten along an equation), `h : Eq(A, a, b)` and
  `d : P(a, refl(A, a))`. It reduces to `d` when `h` is a `refl`.

Two terms are definitionally equal when their normal forms agree, with eta for functions.

### 5.7 Functions and recursion

- `fn f(params) -> R { body }` is total. If `body` mentions `f`, the kernel must find one
  parameter on which every recursive call is structurally smaller: the argument in that
  position is a variable bound by a `match` arm on that parameter, or on a variable that
  is itself smaller. Otherwise the declaration is rejected. Recursive calls must be fully
  applied.
- A recursive `fn` unfolds during normalisation only when its structural argument is a
  constructor application. A non-recursive `fn` unfolds when fully applied.
- `proc p(params) -> R { body }` may recurse freely and is never unfolded.
- **Proc call placement.** A saturated proc call may appear only as the value of a
  non-ghost `let` or in tail position, where tail position is the body of a proc, the
  value of a non-ghost `let`, and from there the body of a `let` and the arms of a
  `match`. Its arguments must not contain proc calls. A variable bound by a `let` whose
  value contains a proc call is opaque; every other `let` is transparent.
- `axiom name: T;` assumes an inhabitant of `T`. Axioms are listed in the check report.

### 5.8 Holes

`?` is always an error, `E2001`. The diagnostic lists the goal type and every variable in
scope with its type and multiplicity. Checking continues past a hole so that one run
reports them all.

## 6. Runtime subset (v0)

Only code reachable from `proc main() -> i64` is compiled. After ghost erasure it must use:

- the types `i64`, `Bool`, `Unit` and non-recursive data types whose runtime fields are
  again of these types;
- fully applied calls to global `fn`s and `proc`s with no runtime parameter of type
  `Type`.

Values of type `Eq(..)` are erased. Lambdas, partial applications, recursive data types
and polymorphic functions at run time are rejected with an `E3xxx` error. They remain
usable in ghost code.

Evaluation is strict and left to right. `main`'s result is the process exit status on
Linux (low 8 bits) and the return value of the exported `main` function in WebAssembly.

Only a call in tail position to the enclosing function itself is guaranteed not to grow
the stack, so such loops may run for any number of iterations. Any other recursion uses
stack space (the optimiser turns some of it into loops), and its depth is bounded by the
platform stack: a native executable that overflows it prints `stack overflow: the recursion
is too deep` on the standard error output and is killed by `SIGSEGV`, and a WebAssembly
engine raises its own stack overflow error. Neither is detected at compile time.

### 6.1 Erasure and instantiation

Lowering (`crates/lower`) makes the rules above precise as follows.

- **Erased.** Ghost parameters, arguments, fields and `let`s, the equation binder of
  `match ... with h`, all types, and every value whose type normalises to an `Eq`. A
  value of an erased type in a non-ghost position (a `let`, an argument, a constructor
  field) is still evaluated, in source order, when it calls a `proc`, contains a loop or
  consumes a linear variable, at any depth; otherwise it is dropped (it is pure and
  total). A function whose result type is an `Eq` returns `Unit`.
- **Runtime types.** The type of every runtime parameter, field, `let` and result is put
  in normal form and must be `i64`, `Bool`, `Unit`, an `Eq` (erased), or `D(args)` for a
  data type `D` with at least one constructor (`E3010` otherwise) that does not mention
  itself in a runtime field (`E3005`). A universe is `E3006`, a function type `E3003`,
  anything else `E3007`.
- **Type and value parameters.** A parameter of a data type, or a ghost parameter of a
  function, whose type normalises to a universe or a function type is a *type
  parameter*. Its argument must be closed after normalisation (`E3009`), and the data
  type or function is instantiated once per list of type arguments. Every other
  parameter is a *value parameter*: it stays abstract, so a value argument never
  changes a representation (`Below(3)` and `Below(n)` have the same layout). A field
  whose type needs a value argument to normalise, such as `x: pick(b)` with `pick`
  matching on `b`, is therefore `E3007`.
- **Calls** at run time pass exactly as many arguments as the callee has parameters
  (`E3004`), to a global `fn`, `proc`, constructor or builtin; an axiom has no
  implementation (`E3008`).
- **`Eq.elim`** at run time is its base value, which is allowed only when the base and
  the result have the same representation (`E3011`).
- A function may have at most 1000 instances, which rules out polymorphic recursion
  (`E3013`). Programs over a backend implementation limit are `E3012`.

## 7. Diagnostics

| Range | Source |
|---|---|
| `E0xxx` | Lexer and parser |
| `E1xxx` | Name resolution and desugaring |
| `E2xxx` | Kernel (`E25xx`: the ownership checker; `E26xx`: the independent second checker) |
| `E3xxx` | Lowering and code generation |
| `E4xxx` | The driver: loading the files of a program |

Codes are stable: a code is never reused or renumbered. Name resolution reserves the
standard library's prefix: a user declaration named `std` or `std.*` is `E1011`.

Every code, generated from the code tables of the crates (`codes::ALL` in `vow-syntax`,
`vow-kernel`, `vow-linear`, `vow-recheck`, `vow-lower` and `vow-cli`; a test in `vow-cli` fails when a
code is missing here):

| Code | Meaning |
|---|---|
| `E0001` | A character that cannot start any token |
| `E0002` | An integer literal outside the range of i64 |
| `E0003` | An integer literal with a misplaced `_` separator |
| `E0004` | A string literal without a closing quote |
| `E0005` | A line break inside a string literal |
| `E0006` | An invalid escape in a string literal |
| `E0007` | A float literal not of the form `1.0` or `2.5e-3` |
| `E0008` | A float literal too large for an f64 |
| `E0100` | A token the grammar does not allow here |
| `E0101` | Two different comparisons in one chain, without parentheses |
| `E0102` | A comparison used as an operand of the same comparison, such as `a < b < c` |
| `E0103` | Expressions nested too deeply or a core term too deep |
| `E0104` | A universe level larger than u32::MAX - 1 |
| `E0105` | `ref` on a parameter that cannot be borrowed |
| `E0106` | `decreases` on a proc |
| `E0107` | An import after a declaration |
| `E0108` | An import path or extern name that is not valid UTF-8 |
| `E0110` | A constructor in a pattern written with its type (`Opt.some(x)`); it is written without |
| `E0111` | Patterns of one match that do not fit together: a constructor and a number, or different numbers of fields |
| `E0112` | An arm that nothing reaches, because the arms before it take every value |
| `E0113` | A match on numbers or strings without a last arm `_` |
| `E0114` | `as`, `with` or `returns` on a match with nested patterns, numbers or strings |
| `E0115` | Patterns whose translation would be too large |
| `E0116` | A byte literal `'..'` that is not one byte |
| `E1001` | A name that is not a local or an earlier global |
| `E1002` | `_` referenced or used where a real name is required |
| `E1003` | A declaration name that is already declared |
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
| `E2001` | A hole `?`; lists the goal and the variables in scope |
| `E2002` | Type mismatch; notes give the expected and actual types in normal form |
| `E2003` | A de Bruijn index outside the variables in scope |
| `E2004` | A global name that is not declared (yet) |
| `E2005` | A declaration or constructor name that is already declared |
| `E2006` | A term in a type position whose type is not a universe |
| `E2007` | An application whose function does not have a function type |
| `E2008` | A constructor field lives in a higher universe than its data type |
| `E2009` | A universe level too large to represent |
| `E2010` | A data type occurs in its own constructor other than as a whole field type applied to its parameters |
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
| `E2025` | A normal form the kernel must write out (an inferred let type, a match motive) exceeds its size limit |
| `E2026` | A declaration whose terms are nested more deeply than the kernel supports |
| `E2027` | A string literal while `Str` is not a declared builtin type with no parameters of sort Own |
| `E2028` | A data type in Type(n) with a non-ghost field of linear type |
| `E2029` | A `ref` binder that is not a parameter of a fn, proc, extern or builtin, or whose type is not linear |
| `E2030` | An imported (extern) function that is not a proc |
| `E2031` | A loop outside a proc body, in ghost code, inside a lambda, or not where a proc call may appear |
| `E2032` | A continue or break that is not in tail position of a loop body, or a loop-body tail that is neither |
| `E2033` | A continue whose number of arguments differs from the number of loop variables |
| `E2034` | An auto whose goal is unknown or is not an arithmetic fact |
| `E2035` | An auto goal the arithmetic solver could not prove; lists the goal and the facts available |
| `E2036` | A decreases clause on a proc, or a recursive occurrence that is not a fully applied call |
| `E2037` | A recursive call whose measure the solver could not show to decrease; lists the goals and facts |
| `E2038` | The kernel gave up after its step budget for evaluation and conversion (or their depth limit): the declaration is not verified |
| `E2040` | A float literal while `f64` is not a declared builtin type with no parameters of sort Type |
| `E2050` | A part of a value (a projection or a field) of linear type where a value is needed: only a `ref` argument or what is matched on may be one |
| `E2051` | A projection such as `vec.at` at run time with fewer arguments than parameters |
| `E2052` | Field access on a value whose type is not a data type with exactly one constructor |
| `E2053` | Access to a field that the type does not have; lists its fields |
| `E2080` | An arm `_` although every constructor has an arm |
| `E2081` | An arm `_` for a constructor with a linear field, which it would lose |
| `E2082` | Arms `_` that stand for too much text |
| `E2083` | An unused variable in a pattern that has the name of a constructor of its type |
| `E2099` | The kernel failed without a more specific diagnostic (a kernel bug) |
| `E2501` | A linear variable is borrowed after it was consumed |
| `E2502` | A linear variable is consumed a second time |
| `E2503` | A linear variable is not consumed on some path through its scope |
| `E2504` | One arm of a match consumes an outer linear variable and another does not |
| `E2505` | A borrowed (`ref`) variable is returned, stored, bound or otherwise consumed |
| `E2506` | An argument for a `ref` parameter is not a variable, a field, a projection of one or a string literal |
| `E2507` | A variable is passed as a `ref` argument and consumed in the same call |
| `E2508` | A loop body consumes a linear variable declared outside the loop |
| `E2509` | A function value (lambda or partial application) holds a linear or borrowed value |
| `E2510` | A borrowed part of a linear variable is used after that variable was consumed |
| `E2530` | A branch of a `par let`, or what `spawn` starts, is not a call that can run on its own |
| `E2531` | A branch of a `par let` mentions the result of an earlier branch |
| `E2532` | A variable is borrowed by one branch of a `par let` and consumed by another |
| `E2533` | A `ref` parameter of what `spawn` starts |
| `E2538` | A `let` marked as a branch of a `par let` or as spawned that breaks a rule for these |
| `E2549` | Malformed input: the declaration was not elaborated by the kernel as expected |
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
| `E2610` | A data type occurring in its constructors other than as a whole field type on its own parameters |
| `E2611` | A recursive fn with no parameter decreasing structurally at every recursive occurrence |
| `E2612` | A ghost variable used in runtime mode |
| `E2613` | A proc mentioned in ghost mode |
| `E2614` | A proc mentioned in the body of a fn |
| `E2615` | A proc call that is unsaturated or not a let value or tail position of a proc body |
| `E2616` | A match scrutinee whose type is not a fully applied data type |
| `E2617` | A match whose arms are not exactly one per constructor binding every field |
| `E2618` | A binder multiplicity that disagrees with the sort of its type (LANGUAGE.md 9.4) |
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
| `E2632` | A decreases measure on a proc, or a recursive occurrence that is not a full call |
| `E2633` | A recursive call whose measure the solver did not show to decrease and stay non-negative |
| `E2634` | A match's recorded scrutinee type that is not the scrutinee's type |
| `E2640` | A float literal while `f64` is not a declared builtin type with no parameters of sort Type |
| `E2650` | A projection at run time that is partial, or whose linear result is not in a place position |
| `E2651` | A match whose `borrow` mark disagrees with what it matches on |
| `E2690` | Terms nested beyond the rechecker's limit; not verified |
| `E2691` | The reduction budget ran out; not verified |
| `E3001` | The program has no `main` |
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
| `E3014` | An `extern proc` whose signature the host interface does not allow (9.11) |
| `E3015` | An `export` function whose signature or name the host interface does not allow (9.11) |
| `E3016` | A parameter ranging over linear types (`Own`) at run time: no polymorphism over linear types |
| `E3050` | `spawn` or a channel in a program built for WebAssembly, which has one thread |
| `E3055` | An `export` function with a linear parameter or result whose type depends on another parameter |
| `E3056` | An `export` function with more than one linear parameter besides strings |
| `E3057` | An `export` function with a name that belongs to the runtime (`vow.*`) |
| `E3058` | A program without the exports `page.start`, `page.step` and `page.stop`, or with ones that do not fit together, built with `--target web` |
| `E3900` | An `extern proc` in a program built for linux-x86_64 |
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
| `E4028` | A `test.` declaration that is not a `proc` with no parameters returning `Bool` |
| `E4029` | Fetching a git dependency failed |

## 8. Not yet in the language

- Universe polymorphism and cumulativity; indexed families other than `Eq`, `Array` and
  `Bytes`;
  mutual recursion (a `fn` or `proc` may refer only to itself and earlier declarations).
- Polymorphism over linear types at run time (9.4, E3016), arrays of linear values, and
  closures (lambdas and partial applications) at run time.
- Field access syntax, wildcard, nested and literal patterns, operator precedence.
- Floating point, integer types other than `i64`, characters (a byte is an `i64`).
- Input: a program reads nothing but what a host passes to an `export` (9.11).
- Facts in `auto` about products of two unknowns, about division or remainder by
  anything but a non-zero literal, and about single bits (9.9); laws of arrays, byte
  buffers and strings beyond the axioms of `std/builtins.vow`.
- Proof-relevant pattern matching on `i64` values, and a `fn` that loops.

## 9. Version 1

This section adds to sections 1 to 7 and wins where they disagree.

### 9.1 Syntax

New keywords: `Own ref loop continue break auto import extern export builtin decreases`.

String literals are written `"..."` on one line. The escapes are `\n \t \r \0 \\ \"` and
`\xHH` (two hex digits, one byte). Every other character stands for its UTF-8 bytes.

```
file         := import* decl*
import       := "import" STRING ";"
decl         := type_decl | fn_decl | axiom_decl | extern_decl | builtin_decl
type_decl    := "type" path params? (":" sort)? "{" (ctor ("," ctor)* ","?)? "}"
sort         := universe | "Own"
fn_decl      := "export"? ("fn" | "proc") path "(" (param ("," param)* ","?)? ")" "->" expr
                ("decreases" expr)? block
extern_decl  := "extern" "proc" path "(" (param ("," param)* ","?)? ")" "->" expr
                "=" STRING STRING ";"
builtin_decl := "builtin" ("fn" | "proc") path "(" (param ("," param)* ","?)? ")" "->" expr ";"
              | "builtin" "type" path params? ":" sort ";"
param        := ("ghost" | "ref")? IDENT ":" expr
primary      := ... | STRING | "Own" | "auto" | loop
              | "continue" "(" (expr ("," expr)* ","?)? ")" | "break" "(" expr ")"
loop         := "loop" "(" (loop_var ("," loop_var)* ","?)? ")" "->" expr block
loop_var     := "ghost"? IDENT ":" expr "=" expr
```

- `decreases` is allowed on a `fn` only. `ref` is allowed only on a parameter of a `fn`,
  `proc`, `extern` or `builtin` declaration, not on a lambda, a function type, a
  constructor field or a loop variable.
- `builtin` declarations are accepted only in the standard library; elsewhere they are an
  `E1xxx` error.
- A `loop`, like a proc call, is hoisted when nested inside another expression, and may
  appear only in a `proc` body.
- The temporaries introduced by hoisting are given binder names `t0`, `t1`, ... in core
  terms.

### 9.2 Imports

`import "dir/file.vow";` makes the declarations of another file visible. The path is
relative to the directory of the importing file and must end in `.vow`. All declarations
share one flat namespace, so a name may be declared only once across all loaded files. A
file may refer to the standard library, its own declarations and those of the files it
imports directly or transitively. Each file is loaded once however often it is imported.
An import cycle, an unreadable file and a path that is not a `.vow` file are `E4xxx`
errors from the driver. The file given on the command line is the root and must contain
`main`.

A path that starts with `std/` names a module of the standard library that is part of the
compiler: `import "std/option.vow";` makes `option.Option` and the other names of that
module visible. (A file in a directory `std` of your own is `./std/option.vow`.) Every name a
module `NAME.vow` declares is `NAME` or starts with `NAME.`. An unknown module is `E4002`.

Import paths use `/` as separator. An absolute path is `E4004`. A relative path may use
`..` and may leave the root file's directory: it is resolved against the directory of
the importing file as that file was reached. A file is identified by its canonical path
(symbolic links and `..` resolved), so a file reached by two paths is still loaded once.
A name declared in a loaded file that the referring file does not import, directly or
transitively, is `E1015`; the driver's note names the file to import. A program has at
most 10,000 files (`E4006`).

### 9.3 Core terms

```
t ::= ... | Own | Str(bytes) | Auto
    | Loop(vars, R, body) | Continue(args) | Break(t)
vars ::= (m, x, A, init)*
m ::= ghost | many | linear | ref
```

The parser produces `ghost`, `ref` and `many` only. The kernel replaces `many` with
`linear` on every binder whose type is linear (9.4), and fills in the multiplicity of
every `match` arm binder.

A declaration may also be an `extern` or `builtin` function (a signature without a body)
or a `builtin` type (a name, parameters and a sort). A data type has a sort instead of a
level. A function may be marked `export` and may carry a `decreases` measure.

In a `Loop`, the type of variable `i` is in scope of the variables before it, each `init`
is in the scope outside the loop, `R` is in the scope outside the loop, and `body` is in
scope of all the variables.

### 9.4 Linear types

- `Own` is a sort beside `Type(0)`: `Own : Type(1)`. A type `A` is **linear** when
  `A : Own`. Wherever a universe level is computed, `Own` counts as level 0: a function
  type whose domain or codomain is linear lives in `Type(max)`, and `Eq(A, a, b)` with
  `A : Own` has type `Type(0)`.
- `type D(params) : Own { ... }` declares a linear data type. Its fields may have types in
  `Type(0)` or `Own`. A data type in `Type(n)` may not have a non-ghost field of linear
  type. A linear data type may mention itself as the whole type of a field (5.4); such
  recursive values exist at run time (9.10).
- A type parameter of a data type, a builtin type such as `Array` or a function declared
  with a universe `Type(n)` ranges over `Type(n)`, so a linear type is never a valid
  argument for it (`Array(Str, 1)` is E2002). A ghost parameter may be declared
  `ghost T: Own` and used in ghost code and in `fn`s that are never run, but lowering
  rejects any such parameter that reaches run time (E3016): there is no polymorphism over
  linear types at run time.
- A non-ghost binder whose type is linear is a **linear binder**: a parameter, a `let`, a
  constructor field, a `match` arm binder or a loop variable. A parameter marked `ref`
  must have a linear type and is a **borrowed binder**.
- In ghost mode linearity does not exist: a linear or borrowed variable may be mentioned
  any number of times in types, ghost arguments and proofs, where it denotes its value.

### 9.5 Ownership rules

These rules apply to the runtime positions of every `fn` and `proc` body, after
elaboration. Ghost positions are ignored. Evaluation order is left to right.

1. A linear variable must be **consumed exactly once** on every path through its scope.
   It is consumed by appearing as: an argument for a linear parameter or constructor
   field; the value of a `let`; the scrutinee of a `match`; the initial value of a loop
   variable; an argument of `continue`; the value of `break`; the base of an `Eq.elim`;
   or the result of the enclosing body, block or arm.
2. It is **borrowed** by appearing as an argument for a `ref` parameter, or as the
   scrutinee of a `match` when the variable is itself borrowed. Borrowing does not consume.
   A `ref` argument must be a variable, never a compound expression.
3. After a variable is consumed it may not be used again, neither consumed nor borrowed.
4. In one call, a variable passed directly as a `ref` argument may not be consumed
   anywhere in the other arguments of that same call.
5. A borrowed variable can only be borrowed again or matched on. It can never be consumed,
   so it cannot be returned, stored in a constructor or bound by `let`.
6. Matching on a linear variable consumes it and binds its linear fields as linear
   binders. Matching on a borrowed variable binds its linear fields as borrowed binders.
7. All arms of a `match` must consume the same set of linear variables from outside the
   match.
8. A loop body may borrow, but not consume, a linear variable declared outside the loop.
   Ownership enters a loop through a loop variable's initial value and leaves through
   `break`.
9. A function value cannot hold a linear or borrowed variable: a lambda or a partial
   application that mentions one outside ghost positions is an error. A call with more
   arguments than the declaration has parameters (possible when the result is itself a
   function) evaluates every extra argument as consumed.
10. A linear variable that is not consumed on some path is an error. There is no implicit
   drop: free an array or string with its `drop` function and take a data value apart
   with `match`.

Violations are `E25xx` errors. Each names the variable, where it was consumed and where it
was used again or left unconsumed.

### 9.6 Builtin and extern declarations

- `builtin type N(params) : sort;` introduces an opaque type constructor.
- `builtin fn f(params) -> R;` introduces an opaque total function, and `builtin proc` an
  opaque procedure. They never reduce. Their signatures are trusted: the compiler
  implements them (9.10). They are not listed as axioms.
- `std/builtins.vow` declares the types `Array(T, n)`, `Bytes(n)` and `Str` with their
  functions, and states laws about them as axioms: what a read gives after `new` and after
  `set`, that a length is never negative, that a byte is in `0..255` (`Bytes.get_lo`,
  `Bytes.get_hi`, `Str.byte_lo`, `Str.byte_hi`), and that the conversions between buffers
  and strings keep every byte. `vow check` lists the ones a program uses as library laws, apart from the axioms the
  user's own files declare, whatever those are called. A test
  (`crates/syntax/tests/laws.rs`) evaluates every law in one model, where a buffer is a
  function from `0..n-1` to `0..255`.
- `extern proc p(params) -> R = "module" "name";` introduces an opaque procedure
  implemented by the host. A user file cannot declare an `extern fn`.
- `export` marks a `fn` or `proc` as callable by the host (9.11).

### 9.7 Strings

A string literal is a term of type `Str`, the builtin type of that name. Two literals are
definitionally equal exactly when their bytes are equal. Evaluating a literal at run time
creates a new string that the program owns.

A string only grows. To change bytes in place, turn it into a byte buffer and back:
`Str.to_bytes(s) : Bytes(Str.len(s))` and `Bytes.to_str(n, b) : Str` consume their argument
and copy nothing (9.10).

### 9.8 Loops

`loop (x1: A1 = e1, ..., xn: An = en) -> R { body }`

- A loop may appear only in a `proc`, in runtime mode, in the positions where a proc call
  may appear (5.7). A variable bound by `let` to a loop is opaque.
- `ei` is checked against `Ai` with the earlier variables replaced by the earlier initial
  values. A `ghost` loop variable and its values are checked in ghost mode; it is how a
  loop invariant is carried.
- `R` may not mention the loop variables. The loop has type `R`.
- The **tail positions** of `body` are the body itself and, from a tail position, the body
  of a `let` and the arms of a `match`. Every tail position that is not a `let` or a
  `match` must be `continue(a1, ..., an)`, with `ai` checked against `Ai` with the earlier
  variables replaced by the earlier arguments, or `break(e)`, with `e` checked against
  `R`. `continue` and `break` may not appear anywhere else and refer to the innermost
  enclosing loop.
- At run time `continue` starts the next iteration with new values for the variables and
  `break` ends the loop with its value. A loop does not grow the stack.

### 9.9 Arithmetic automation and `decreases`

- `auto` is a proof found by the kernel's arithmetic solver (`crates/arith`). It must be
  checked against a known goal. Any two `auto` proofs of the same proposition are
  definitionally equal. The goal and every hypothesis in scope are put in normal
  form. A **fact** is `Eq(Bool, c, true)`, `Eq(Bool, c, false)`, `Eq(Bool, true, c)` or
  `Eq(Bool, false, c)` where `c` is `i64.eq`, `i64.lt` or `i64.le` applied to two terms,
  or `Eq(i64, a, b)`. The terms are built from literals, `i64.add`, `i64.sub`,
  `i64.mul`, the bit operations of 5.3, `i64.div` and `i64.rem` (the proof that the divisor
  is not zero is not part of the term: the value depends only on the two operands); any
  other term of type `i64`
  is an atom, and two atoms are the same when their normal forms are identical. `auto` is accepted when the goal is a fact and the
  solver proves that it follows from the facts among the hypotheses for every assignment
  of 64-bit values to the atoms, under the wrapping semantics of 5.3. The solver is sound
  and incomplete. It is first given the hypotheses nearest the goal (those sharing atoms
  with it), then more, and finally all of them; each attempt uses a subset of the real
  hypotheses, so whatever it proves follows from the full set. A goal that is not a fact is `E2xxx`; a goal the solver cannot prove is
  `E2xxx` and lists the goal and the facts that were available.
- A goal of type `Eq(Bool, ..)` or `Eq(i64, ..)` whose two sides are definitionally equal
  is accepted and elaborated to `refl`, without the solver. This covers every true fact
  about literals: `0 <= 4` normalises to `Eq(Bool, true, true)`, which is not a fact. A
  false one (`Eq(Bool, false, true)`) is `E2034`.
- In practice the solver handles sums, differences and products by a literal, and
  division and remainder by a non-zero literal `d`, with the semantics of 5.3. For
  `q = i64.div(a, d, ..)` and `r = i64.rem(a, d, ..)` it knows exactly: `a == d * q + r`
  (which never wraps: `|d * q| <= |a|`), `-(|d| - 1) <= r <= |d| - 1`, `0 <= r` when
  `0 <= a` and `r <= 0` when `a <= 0`, and `q` lies between the quotients of the bounds
  of `a`; for `d = 1`, `q` is `a`; for `d = -1`, `q` is `0 - a`, wrapping (`i64.div(MIN,
  -1)` is `MIN`); for `d = 1` or `-1`, `r` is 0; on two literals it computes the value.
  So `0 <= lo` and `lo < hi` prove `lo <= lo + i64.div(hi - lo, 2, ..)` and
  `lo + i64.div(hi - lo, 2, ..) < hi`. A division or remainder whose divisor is not a
  literal is an unknown value determined by its two operands: two with identical
  operands are equal, and nothing else is known about them. The solver does not relate
  a product of two non-literal terms to its factors (it cannot show
  `g * (a + b) == (g * a) + (g * b)`). Every
  bound it proves holds under wrapping, so `x < (x + 1)` needs an upper bound on `x`.
- Of the bit operations the solver knows these facts. A literal may stand on either side of
  `and`, `or` and `xor`; `c` is a literal shift count modulo 64, from 1 to 63.
  - `r = i64.and(a, m)` with `0 <= m`: `0 <= r <= m`, and `r <= a` when `0 <= a`. The mask
    need not be a literal: `0 < cap` proves `i64.and(h, cap - 1) < cap`. With a literal
    `m < 0`: `r <= a` and, as integers, `a + m + 1 <= r` (`r` is `a` rounded down to a
    multiple of `-m` when that is a power of two).
  - `q = i64.shr_s(a, c)` and `r = i64.and(a, 2^c - 1)`: `a == 2^c * q + r` with
    `0 <= r <= 2^c - 1`, so `q` is `a` divided by `2^c`, rounded down.
  - `i64.shr_u(a, c)`: the same `q` when `0 <= a`; always between 0 and `2^(64 - c) - 1`.
  - `i64.shl(a, c)` is `2^c * a`, wrapping.
  - `i64.or(a, b)` and `i64.xor(a, b)` are below `2^j`, and not negative, when `a` and `b`
    are known to lie in `0 .. 2^j - 1`.
  - A right shift of `0 <= a` by any count lies between 0 and `a`.
  - `and`, `or` and `xor` are commutative; `i64.and(a, a)` and `i64.or(a, a)` are `a`, and
    `i64.xor(a, a)` is 0.

  Otherwise a bit operation is an unknown value determined by its operands. The solver
  does not look at single bits: it cannot show that `i64.and(i64.or(a, 1), 1)` is 1.
- A branch condition is a hypothesis only when it is bound: `if c with h`.
- `fn f(params) -> R decreases m { body }` declares a total function by well-founded
  recursion. `m` has type `i64` and is in scope of the parameters. Every recursive call
  must be fully applied, and at each one the solver must prove, from the facts in scope at
  the call, both `m' < m` and `0 <= m'`, where `m'` is the measure with the call's
  arguments. Otherwise the declaration is rejected and the diagnostic lists the two goals
  and the facts available.
- A `decreases` function never unfolds. The kernel declares beside it the lemma
  `f.unfold : (params) -> Eq(R, f(params), body)`, with every parameter ghost.

### 9.10 Runtime representation

- Memory is one linear address space managed by an allocator that is part of every
  program that allocates. Running out of memory ends the program with status 134; a native
  executable prints `out of memory` on the standard error output first.
- `Array(T, n)` is a pointer to a block holding the length and `n` elements. `T` must be a
  closed, non-linear runtime type: `T : Type` excludes linear types in the kernel, and a
  `T` that is a type parameter must be instantiated at a closed type (6.1, E3009). A type
  parameter that ranges over linear types (`ghost T: Own`) is rejected by lowering
  (E3016). An element takes the 8-byte words of its representation, except in
  `Array(Bool, n)`, where it takes one byte. A value of a type with one constructor takes
  the words of its fields and nothing more; with several, one word says which.
- `Str` is a pointer to a block holding a length, a capacity and bytes. `Bytes(n)` is a
  pointer to such a block of length `n`, one byte per element, so `Bytes.to_str` and
  `Str.to_bytes` only change the type.
- A non-recursive linear data type is laid out like any other data type (6.1). In a
  recursive linear data type, each field whose type is the data type itself is a pointer
  to a heap block holding one value of the type. Building a value with such a field
  allocates the block. A consuming `match` frees it and a borrowing `match` reads it.
- A call that consumes a linear variable is never dropped, wherever it stands and even
  when its result is unused or erased (6.1).
- Adjacent free blocks are merged, small ones at the latest before the heap would grow, so
  a program whose live memory is bounded has a bounded heap. The empty string `""` takes no
  block.
- The standard library declares these builtins (`std/builtins.vow`):

| Name | Meaning |
|---|---|
| `Array.new(T, n, fill, nonneg)` | A new array of `n` copies of `fill` |
| `Array.get(T, n, ref a, i, lo, hi)` | Element `i`; `lo` and `hi` prove `0 <= i < n` |
| `Array.set(T, n, a, i, v, lo, hi)` | The array with element `i` replaced, updated in place |
| `Array.len(T, n, ref a)` | The length as a runtime value, equal to `n` |
| `Array.drop(T, n, a)` | Frees the array |
| `Bytes.new(n, fill, nonneg, lo, hi)` | `n` bytes `fill`; the proofs are `0 <= n`, `0 <= fill` and `fill < 256` |
| `Bytes.get(n, ref b, i, lo, hi)` | Byte `i` as `0..255`; `lo` and `hi` prove `0 <= i < n` |
| `Bytes.set(n, b, i, v, lo, hi, vlo, vhi)` | The buffer with byte `i` replaced, in place; `vlo` and `vhi` prove `0 <= v < 256` |
| `Bytes.len(n, ref b)`, `Bytes.drop(n, b)` | The length, equal to `n`; frees the buffer |
| `Bytes.to_str(n, b)`, `Str.to_bytes(s)` | The string with the same bytes; the buffer of length `Str.len(s)` |
| `Str.len(ref s)`, `Str.byte(ref s, i, lo, hi)` | Length in bytes, and one byte as `0..255` |
| `Str.push(s, b, lo, hi)`, `Str.concat(a, ref b)` | Append a byte; append a copy of `b` |
| `Str.eq(ref a, ref b)`, `Str.clone(ref s)` | Byte equality; a copy |
| `Str.from_i64(n)`, `Str.drop(s)` | Decimal text of `n`; frees the string |
| `io.print_str(ref s)` | Writes the bytes to standard output, with no newline |

### 9.11 Host interface

- An `extern proc` becomes a WebAssembly import with the given module and name. Its
  parameters may have type `i64`, `Bool` or `ref Str`, and its result `i64`, `Bool` or
  `Unit`. An extern has no ghost parameters; a string is passed only as `ref Str`.
  The module name `vow` is reserved for the runtime, and externs that bind the same
  module and name must have the same parameter and result types. Otherwise the
  declaration is `E3014`. An `i64` or `Bool` is passed as a Wasm `i64` (0 or 1 for
  `Bool`); a `ref Str` is passed as two `i64` values, the address of the bytes in the
  exported memory and their count.
- An `export fn` or `export proc` becomes a WebAssembly export under its own name. An
  export's parameters may have type `i64` or `Bool`; its result `i64`, `Bool` or `Unit`.
  No export may be named `memory`. Otherwise the declaration is `E3015`. Exports are
  compiled even when `main` does not reach them. A `Bool` parameter of an export is
  normalised on entry: any non-zero value the host passes is `true`.
- `vow check` reports `E3014` and `E3015` for every `extern` and `export`, reached from
  `main` or not, and whatever the build target.
- The module exports its memory as `memory` whenever it has one.
- On `linux-x86_64` an `extern proc` that the program can reach is an `E3xxx` error, and
  `export` has no effect.

### 9.12 Optimisation

`vow build` optimises by default. Optimisation never changes what a program prints, what
`main` returns, or whether it terminates. `--no-opt` turns it off.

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
