# Functions behind type variables

A lambda may borrow a text, and nobody may call it after the text was freed (rule 9 of [`LANGUAGE.md`](../LANGUAGE.md#72-the-rules), 7.2).
Where the result of a call is a function one sees it. In generic code it may be a `T`:

```vow
fn keep(ghost T: Type, k: (f: (n: i64) -> i64) -> T, use: (x: T) -> i64) -> i64 {
  let s = Str.from_i64(1);
  let r = k(fn(n) => Str.len(s) + n);
  Str.drop(s);
  use(r)
}
proc main() -> i64 { keep(i64, fn(f) => f(1), fn(x) => x) - 2 }
```

With `(n: i64) -> i64` for `T` and `fn(f) => f` for `k`, `r` is the lambda, and `use` reads `s` after it was freed. This page says what the
checkers do about that, and why it is enough. The code is `crates/kernel/src/hidden.rs` and `returned.rs`, and, written on its own,
`crates/recheck/src/hidden.rs` and `own.rs`.

## The rule

A declaration has a list of what it *assumes* of its parameters (`FnDecl::assumes`): that a type has no function in it, or only that it is no
function itself. `keep` assumes the first of `T`.

1. A call in a body that is given a function which borrows needs a result without a function in it, neither as itself, nor in a field, nor in
   an argument of its type.
2. A call that is given something linear or borrowed needs a result that is no function itself. It may be a partial application that waits for
   more. This is asked of every call except that of a declaration with all its arguments and with a body that was checked: of a parameter, a
   field, a lambda, the result of a call, a constructor, an axiom, an `extern`, and a builtin that is in no list
   ([below](#what-has-no-body-that-was-checked)).
   A call of a name that a `let` gave to a function which borrows needs the same, where one sees the type. `proc(n: i64) => fn(m: i64) => ..` is one
   lambda. Its type is `proc(n: i64) -> (m: i64) -> i64`, and with `n` alone it waits for `m`.
3. If the type of the result depends on parameters of the declaration, these are assumed to be without a function. If it depends on another
   variable that can be a type, the call is refused: one that a lambda binds, that was read from a field, that a proc gave, or of a loop.
   Nobody is asked what these become.
4. Each use of the declaration at run time has to give for such a parameter what is without a function. Where that depends on a parameter of the
   caller, the caller assumes it in turn. Without an argument for it, as in `ask(keep)`, the declaration would be a function for all types, and is
   refused.

The kernel finds the least list. For a group of functions that call each other (`rec`) it starts with the calls that need something and goes
around until nothing is added. The list is written into the declaration that the kernel gives, so it is in its hash and in the cache.

The second checker takes the list for a claim of whoever wrote the declaration. It walks through each body with its own code. A call that needs
more than the list says is refused, and so is a use that gives something else. So a list with too little in it makes a program wrong, and
one with too much only makes more uses wrong. `what_a_body_assumes_cannot_be_left_out` in `crates/recheck/tests/hidden.rs` takes out each.

## When a type is without a function

Both checkers ask this of the normal form, from the head down:

| Type | It is without a function if |
|---|---|
| `(x: A) -> B` | never |
| a variable | it is a parameter, which is assumed to be; or it cannot be a type or hold one |
| `F(A)`, for a variable `F` | `F` and `A` are |
| `fn(X: Type) => B`, as an argument | `B` is, if `X` is |
| `match x { .. }` that waits for `x` | each arm is, and `x`, if `x` can hold a type |
| `Eq.elim(.., h, t)` that waits for `h` | `t` is |
| a data type | its arguments are, and its fields that are not ghost, with these arguments |
| a data type that waits for more arguments | it is for all arguments |
| `i64`, a builtin type | its arguments are |
| an axiom, or what it gives | never |
| a type function that does not unfold | its arguments are, and its body is if its parameters are |

A field of a data type may have a type that an earlier field holds (`type Any : Type(1) { any(A: Type, x: A) }`). That is any type, so `Any` has
a function in it. (Ghost fields count for the universe of a data type, `E2008`, so a value of one in `Type` holds no type.) A recursive type is without a function if nothing in it speaks against it.

`D(a)` for a `type D(a: Bool, b: Bool)` is a type function. The fields with `a` alone are not the fields of any type, so the answer is no if it
depends on the arguments. An axiom can be equal to the type of a function: `axiom F_is: Eq(Type, (n: i64) -> i64, F)`.

The walk stops at an arrow and looks at each data type and type function once, if the answer does not depend on its arguments. Otherwise it
looks at 10,000 parts at most, and then takes it that there is a function.

## Why this is enough

**What can go wrong.** A function borrows if it is a lambda that mentions something linear or borrowed from around it, a name that a `let` gave to
one, or a partial application that holds a linear or borrowed argument. Say that a value *holds* a borrow if such a function is the value or is in
it, in a field or as what a lambda in it mentions. No value that holds a borrow may be there after what is borrowed was consumed.

**Where borrows start.** The rules before this one let a lambda that borrows stand only as the argument of a call and as the value of a `let`,
whose name may only be called, be lent again or be an argument. A partial application of a name with such an argument is refused. What is left is
a partial application that does not look like one: a function that is given all arguments that its type shows, and still waits for more, because its
result is a function. That is 2. So a borrow starts at a call in some body, it is there while this call runs, and the one way to have it
afterwards is the result of this call. (The called function can also put it somewhere: see the last part.)

**What a result can hold.** Take one run of such a call, with all type variables replaced by what they are in this run. Let the type of its
result be without a function, in the sense of the table. Then the result holds no borrow: a value of a data type holds what its fields that
are not ghost hold, their types are in the table with the type, and no value of a type other than an arrow is a lambda or a partial application. So
for 1 it is enough that the type is without a function *in this run*. For 2 a borrow that is in a field of the result would have been put there by a
body, in a lambda or a partial application that stands in a field, which the rules refuse there. So the value itself is all that matters.

**What is known in the body holds in the run.** This is where the table is used for open types. It says: if the variables are without a
function then so is the type. The claim is that this stays true when the variables are replaced by something that is without a function.
Read "is without a function" as a relation by the kind of a term: for a type it is what the table says of its normal form, for a type function that
it gives such a type for each such argument, for a value that the types in it are. Each row keeps it:

- An application: by what the relation says of a function.
- A match: when `x` becomes a constructor its arm is taken, with the fields of `x`, and what types these hold is without a function because `x` is.
- `Eq.elim`: with `refl` it becomes `t`.
- A data type: the same with other arguments in its fields.
- A recursive function: by the steps that it takes, which are finite. A recursive data type: by the size of its values, which are finite.

An equation between types needs no rule. `Eq(Type, T, (n: i64) -> i64)` lets a body turn a function into a `T`, and then there is a call that is
given a function which borrows and has a `T` as its result, or one whose result is a function that one sees.
For the same reason nothing is asked of the types of the other parameters. What another function does with a `T` does not matter as long as the
body makes no such call.

**Everybody is asked.** In a run each type variable of a body that runs was given by someone. For a parameter of a declaration it was a call of the
declaration by its name with at least this argument, because without it the name is refused. That call is in a body, where 4 was
asked. It holds there for the same reason, one call further out, and the chain ends at `main` or at a proof, where no variable is left. For every other
variable the call was refused. A call in a proof, in a type or for a ghost argument does not run and is not asked.

**Interfaces** are parameters that are given functions. A member with an assumption is used as a value where the instance is made, and refused
there.

**The checker in Vow** ([`self.md`](self.md)) does not read the list. It has a rule of its own, which takes no function type for a type variable that
could hide one. A generic function that needs the list it does not judge, and it says of what calls it that this rests on a function that was not judged.

## What has no body that was checked

Rule 2 trusts a declaration because its own body went through the rules. This is all that has no such body:

- **Builtins** are trusted only if they are in a list, and each checker has its own: `Array.get`, `vec.at` and `arc.at`. Their result is of a type
  that they do not know, and it is an element. An element was made before it was put in, and a function that borrows is refused there, so it
  holds nothing. `fun.call` and `fun.run` have such a result, too, and are in no list: the function that is stored
  in a `fun.Proc` can wait for more and hold the environment or the argument. All others give a number, a text or a data type, which is
  no function. `what_is_known_of_each_builtin` in `crates/recheck/tests/hidden.rs` calls each of the library with a `T`, and fails when one is new
  that gives a `T` or is given a function.
- **Builtins that are given a function**: `fun.new` and `fun.once` keep it, and give a `fun.Proc` or a `fun.Once`. `task.threads` gives `Unit`. A function
  that borrows is refused as their argument. A declaration around them can hand it on, and the build looks at that.
- **Externs** are never trusted. Programs with one that gives a function or a `T` are not built (`E3014`), so nothing is lost.
- **Axioms** are never trusted, as a function or as a type. A call of one has the number of arguments that its type shows. No program runs one (`E3008`).
- **Constructors** keep all that they are given. Their value is of a data type and no function itself, which is enough for 2. A function that borrows
  is refused as their argument.
- **`compile fn`** lets `g` run where a program says `f`, and callers were asked for what `f` assumes. So each assumption of `g` has to be one of `f`
  (`E2720`, `E2721`), for the same parameter and at least as strong. With a second lemma about `g` the same holds once more.
- **What the compiler writes** has a body, and it is checked like one that somebody wrote: what a `derive` makes and the members of an instance.
- **`provide`** gives lambdas names with `let`, and the procs in it are given these as arguments. So 1 and 2 are asked as everywhere.
- **`spawn`** starts a call, of which 1, 2 and 4 are asked. Its result is `Unit`.
- **Lemmas** that the kernel makes (`f.unfold`) are proofs, and do not run.
- **A member of a group** that is not checked yet is trusted while the others are checked. If its own body is wrong the whole group is refused.

## What stays with the build

The function that is called can keep what it is given without giving it back: in a `fun.Proc`, for a thread, in a channel, behind a lock. Its type
does not say so. `vow check` accepts that. A program is only built with every function argument known
([`kept.rs`](../../crates/lower/src/kept.rs)): one that borrows and is kept is `E2521`, and functions in a channel or behind a type that is not
known are `E3003`.

## Right programs that are refused

- A lambda with a type of its own that calls something with what it owns: `fn(ghost R: Type, s: Str, to: (s: Str) -> R) => to(s)`. Nobody can be
  asked for `R`. Give it a name, so that it is a declaration. The message says so.
- A generic function with an assumption, as an argument for a parameter that is a function for all types.
- A call of this kind in a loop with a type as its variable, also if that is always a number.
- `vec.fold(i64, (n: i64) -> i64, v, ..)`: the step of `vec.fold` borrows an element, of which its body does not know that it is a number.
- `fun.call` and `fun.run` with the type of a function for the result, also if that function holds nothing.
- An axiom as such a type, also if it is equal to `i64`, and `D(a)` where another argument would bring a function.
- A `compile fn` from a function that assumes nothing to one that does, also if all its callers use numbers.
- A type with more than 10,000 parts. The message says so.

## How it was tried

`crates/recheck/tests/hidden.rs` makes random generic programs, all well typed, in which functions that borrow are handed on behind types that the
code between does not know. Each is run by a small interpreter that knows which texts were freed. In 90,000 of them none that
reads or frees such a text was accepted by either checker; 26,000 were of this kind. `hidden.txt` has 266 programs by hand. Those that are
refused are accepted when the function borrows nothing, where there is such a form.
