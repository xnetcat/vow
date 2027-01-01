# Functions that could outlive what they borrow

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

With `(n: i64) -> i64` for `T` and `fn(f) => f` for `k`, `r` is the lambda, and `use` reads `s` after it was freed. The first half of this page
says what the checkers do about that, and why it is enough. The code is `crates/kernel/src/hidden.rs` and `returned.rs`, and, written on its own,
`crates/recheck/src/hidden.rs` and `own.rs`.

The function that is called can also keep the lambda without giving it back, in a `fun.Proc` or for a thread. That is the second half,
[What a function keeps](#what-a-function-keeps). The code is `kept.rs` in both crates.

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
  that borrows is refused as their argument. For a declaration around them that hands it on see below.
- **Externs** are never trusted. Programs with one that gives a function or a `T` are not built (`E3014`), so nothing is lost.
- **Axioms** are never trusted, as a function or as a type. A call of one has the number of arguments that its type shows. No program runs one (`E3008`).
- **Constructors** keep all that they are given. Their value is of a data type and no function itself, which is enough for 2. A function that borrows
  is refused as their argument.
- **`compile fn`** lets `g` run where a program says `f`, and callers were asked for what `f` assumes. So each assumption of `g` has to be one of `f`
  (`E2720`, `E2721`), for the same parameter and at least as strong, and so has each entry of the list of what it may not be given (below). With a second lemma about `g` the same holds once more.
- **What the compiler writes** has a body, and it is checked like one that somebody wrote: what a `derive` makes and the members of an instance.
- **`provide`** gives lambdas names with `let`, and the procs in it are given these as arguments. So 1 and 2 are asked as everywhere.
- **`spawn`** starts a call, of which 1, 2 and 4 are asked. Its result is `Unit`.
- **Lemmas** that the kernel makes (`f.unfold`) are proofs, and do not run.
- **A member of a group** that is not checked yet is trusted while the others are checked. If its own body is wrong the whole group is refused.

## What a function keeps

```vow
import "std/fun.vow";

proc nothing(u: Unit) -> Unit { Unit.unit }
proc keep(f: proc(n: i64) -> i64) -> fun.Proc(i64, i64) {
  fun.new(Unit, i64, i64, Unit.unit, proc(ref e: Unit, n: i64) => f(n), nothing)
}
```

`keep(proc(n: i64) => n + Str.len(s))` is wrong, and nothing in the type of `keep` says so. So a declaration has a second list,
`FnDecl::limits`: which functions may not be given for its parameters. For `keep` that is one that borrows, for `f`.

### What counts about a function

A function value *borrows* as above. Four more things count for a function that takes functions. The first three are each for one of its parameters:

- It *keeps* what it is given there: it stores it, lets a thread have it, or gives it to another function that keeps it.
- It *lends* there: it gives a function that borrows to the one that it is given, as `lent` does, or to that one a function that lends to it.
- It *gives a keeper* there: it gives a function that keeps to the one that it is given, as `proc(body) => body(keep)` does.
- It *brings together* what it is given at two places: `fn(f, k) => k(f)`. It may not get one that borrows or lends at the one and one that keeps or gives a keeper at the other.

`fn lent(k: (f: (n: i64) -> i64) -> i64) -> i64 { let s = Str.from_i64(3); let r = k(fn(n) => Str.len(s) + n); Str.drop(s); r }`

This is what can go wrong, and we say that two such things *meet*:

| What is given | To what |
|---|---|
| a function that borrows | one that keeps what it gets there |
| a function that keeps what it gets at `q` | one that lends there, in the place `q` |
| a function that lends at `q` | one that gives a keeper there, in the place `q` |

Parameters are counted over all arrows: of `(a: A) -> (b: B) -> C` `b` is the second. A function with three parameters that was given
one has what is left. Those from number 64 on are not told apart. A place inside a place inside a place is not told apart either.

### The rules

Both checkers walk through each body and know of each function in it a set of reasons for which it does one of these: in any case; if what is
given for the parameter `p` of the declaration, or of a lambda around, does; and only if the type given for `T` is that of a function.

1. **A parameter** does what is given for it, as far as its type allows. One that takes no function keeps nothing. Behind a `T` there may be more parameters.
2. **Stored** is what is a field of a value, an argument of a builtin or an extern, a variable of a loop, or what is matched. A function there may
   do none of these. So one that is read from somewhere does none.
3. **A lambda** borrows what it mentions. If in its body two things meet, of which one depends on its own parameter, then it keeps, lends or gives a keeper there. If both do,
   on two parameters, it brings these together.
4. **A call of a function that is not known** (a parameter, a field, what another call gave): what it is given for a parameter may not meet what it does
   there. If it is given one that borrows or lends, and another one that keeps or gives a keeper, it could bring the two together. This is refused, but for two cases.
   A parameter of the declaration itself: then the list says that what is given for it may not do so. And a lambda or a declaration of which the walk has seen that it does not.
5. **A call of a declaration**: what its list says. An entry names a parameter, what may not be given for it, and can have a
   condition: only if a type is that of a function, or only if what is given for another parameter does something, too.
6. **A result** has what the function and all arguments of the call have, as far as its type allows, and at any place, for an argument can come back within another function.
   An entry for one parameter more than there are says what the result does on its own.
7. **A thread** is given nothing that borrows, neither as what it calls nor as an argument.

Whether something brings two together is looked up only where it is called or given to a declaration. It is not followed through results, data or the parameters of a lambda: there the answer is that it could.

### The least list

A *way* in which two things meet is three reasons: one for which the first brings something, one for which the second keeps it, and one for which the two are brought together, which
mostly is so in any case. Where there are several reasons for one of the three, there is a way for each. In `body(x, proc(f) => { keep(f); k(f) })` the lambda keeps `f` in any case and if `k` keeps. So there are two
ways: `x` borrows and `body` brings the two together, and `x` borrows, `k` keeps and `body` brings the two together.

Each way says one thing, and it does not matter which other ways there are:

- **In a lambda with one of its parameters** in it: what the lambda does (3). The reason for that is what is left of the way. With two of its parameters that is why the two are brought
  together. So `proc(exec, later) => body(exec, later)` brings together what `body` does, and a wrapper around `with_tx` asks the same of its own `body`.
- **Without a condition**: the program is wrong (`E2521`).
- **With one that is a type**: the declaration assumes that it is no function.
- **With one that is of a parameter**: an entry for it, with the type as its condition, if there is one. The same condition twice is one: in `b(fn(n) => Str.len(s) + n, proc(f) => b(f, keep))` the second function keeps if `b` brings two together, and `b` gets it with one that borrows.
- **With more of parameters**: an entry for the first two, in the order *brings*, *keeps*, *brings together*. Where only one can be written down, as in a lambda, it is the first one. What is left
  out makes that more is refused, not less.

The least list has all that the ways say and nothing else, but for entries that follow from another one. A declaration in a group uses the lists of the others, and its own. More entries there
make more ways, and never fewer, for no rule says *unless*. So there is one least list for each of them, in whatever order bodies, branches and members are looked at, and the kernel finds it by going
around until no list gets longer. An entry with 64 conditions of one kind or more has none.

The second checker makes the same ways with its own code. It asks of a list that for each way there is an entry with no more conditions than this way has. That is enough, and it is so for the least list, and for each that forbids more.

A checker may skip a way only if it says what another one says. It was a mistake to skip "if `k` keeps" because the lambda keeps in any case: with a third reason the two say different entries.

Each way is a step, in both checkers, and there are at most as many as for everything else (`E2038`). Both keep sets of reasons, and look at the same three sets once in each lambda.

The second checker takes the list for a claim. If a way is not in it, that is `E4107`. It first takes the
types of parameters as they are written. If the list falls short by these, it computes them and judges the body once more: `n: Number` with
`fn Number() -> Type { i64 }` is no function, and nothing is asked of it.

### Why this is enough

Look at a run of a program, and at what each function value really does, in the sense above, with what the variables that it mentions really
are. We claim: nothing ever meets. Then no function that borrows is stored, or given to a thread. So it is there only as an argument or the value
of a `let`, and the first half says that it is gone with the call.

Take the first step at which two things meet. It is in the body of a declaration or of a lambda, at a call or where something is stored.

- What the walk knew of both is true of them, or more than what is true: a parameter is what was given for it (1), what was read has nothing, because
  storing it was an earlier step (2), what a call gave is made of what went into it (6), and the rest was written there.
- So the walk saw that the two can meet, and for which parameters. If for none, the declaration was refused. If for a parameter of a declaration, the
  list says it, and whoever called it was asked (5). If for one of a lambda, the lambda has this property (3), and whoever called it was asked (4), or it was called by the one who
  wrote it, which is the same. If for two different parameters of a lambda, the lambda brings them together (3). Whoever called it gave it both, and this is refused (4), unless he saw
  the lambda, which then says so, or it is a parameter of his declaration. Then his list says so, and whoever gave the lambda for it was asked (5).
- Whoever called had then two things that meet already at the call, and the call was an earlier step. There is no such step.

What has no body is a step that nobody walks through. Therefore builtins keep everything that could be a function. Only three do not, and each
checker has its own list of these: `fun.call` and `fun.run` give their argument to a function that was stored, which does nothing of the three (2), and
`task.threads` waits until its threads have ended. `what_is_known_of_each_builtin` fails when a new builtin takes a function. Until somebody has looked at it, both checkers refuse what borrows there.

Types are only used to leave something out: a number keeps nothing. That is right for the reasons of the first half, and where a type is open, there is a condition on it.

The build still looks on its own ([`kept.rs`](../../crates/lower/src/kept.rs)). It knows every function argument, and refuses with the same `E2521`.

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
- A function in a data value, a loop or a vector that borrows, keeps or lends, also if nothing bad comes of it: `k(Hold.hold(f))` with a `k` that only calls it. These are not built
  (`E3003`).
- A call of a parameter **of a lambda** with one function that borrows and another one that keeps, if what is given for it does not bring them together:
  `outer(fn(h) => h(fn(n) => Str.len(s) + n, keep))`. The same for a function that was read from somewhere or that a call gave. Call them
  apart, or offer both with a `service` and `provide`. A parameter of a declaration is accepted, as in `proc with_tx(f: .., body: proc(exec: .., later: ..) -> i64) -> i64 { body(f, keep) }`.
- Such a `with_tx` as a value, `outer(with_tx)`: who gets it could give it any `body`.
- What three conditions together would allow and two do not: `proc h(x: .., body: .., k: ..) -> i64 { body(x, k) }` may not be given an `x` that borrows together with a `k` that keeps, also if this `body` does not
  bring them together.
- Code that is never reached, such as a proc that nothing calls. The build leaves it out. Both checkers judge every declaration.

## How it was tried

`crates/recheck/tests/hidden.rs` makes random programs, all well typed, in which functions that borrow are handed on behind types that the
code between does not know. In half of them there are also things that keep a function, functions of their own that hand on, wrap and keep, and
loops. Each is run by a small interpreter that knows which texts were freed, and calls in the end what was kept. In 900,000 none that reads or frees such a text
was accepted by either checker; 263,000 were of this kind. Those were made before *gives a keeper* and *brings together* were told apart; 200,000 after that gave the same result.

These did not often have a function that does something in any case and also if another one does, and in that the two checkers said different things (`E4107`), which was found by reading. A third kind of
programs is made of such bodies, in both orders and in groups, and of functions like `with_tx` and wrappers around them. They are compared for each declaration. Before the repair one of 30 showed the mistake. In 225,000 none did
after it, and none that reads or frees what is gone was accepted. `hidden.txt` has 406 programs by hand. Those that are
refused are accepted when the function borrows nothing, where there is such a form.

`crates/lower/tests/kept.rs` makes programs that can be built, and compares the checker with the build, which follows each function to where it is used. In 40,000 the checker
accepted none that the build refuses. It refused 234 of 18,028 that could be built (1.3 %). Of those in which functions take functions that take functions it is 2 %, and nine of ten of these are
a call of a parameter of a lambda, as above.

One mistake no random program found, for none has two types: if something is so for either of two types, a pair in a lambda had only the first one as its condition, in both checkers. `hidden.txt` has the program ("if the second of two types is that of a function").

These tests found a mistake in an earlier version of rule 6: the result of `ap(f, x)` kept its second argument where it keeps the first one.
