# Types that scale to real programs

Reference and guide text for part C of version 2, in the style of `LANGUAGE.md` sections 5
and 9. Each section gives the rule, why it is sound, and what checks it.

## 1. `Type(0)` where `Own` is asked for

**Rule.** In an application `f(a)` whose parameter has type `Own`, the argument `a` may have
type `Own` or `Type(0)`. This is the only place where one sort is accepted for another. It
applies to the argument itself, never inside a function type (`fn(x: i64) => i64` is not an
`i64 -> Own`), and not to the sides of an equation, the arms of a `match` or a `let`.

```vow
type Box(T: Own) : Own { box(x: T) }

fn id(ghost T: Own, x: T) -> T { x }

fn unbox(ghost T: Own, b: Box(T)) -> T {
  match b { box(x) => x }
}

// prints: hi
proc main() -> i64 {
  let s = unbox(Str, id(Box(Str), Box.box(Str, "hi\n")));
  io.print_str(s);
  Str.drop(s);
  let n = unbox(i64, Box.box(i64, 40));
  (n + n) - 80
}
```

- Whether a type is linear is decided by its **normal form**. In the declaration of `id`, `x`
  is linear, so the body uses it exactly once. In `id(i64, 5)` the result has type `i64`, and
  the variable it is bound to may be copied.
- The binder of a `match` arm gets its multiplicity from the type of the field in this
  instance: in `match b { box(x) => .. }` with `b: Box(i64)`, `x` may be copied; with
  `b: Box(Str)` it is linear, or borrowed when `b` is.
- A data type keeps its own sort: `Box(i64)` is linear, because `Box(T)` is declared `: Own`.
- A parameter `ref x: T` of a function over `T: Own` takes a variable of any `T`. When `T` may
  be copied the value is passed as usual, and none of the rules of 9.5 apply to the variable.

**Why it is sound.** In the model `Own` and `Type(0)` are the same universe of sets. `Own` adds
only a discipline on how values are used, checked by the ownership rules on elaborated
multiplicities. So the logic does not change, and three things have to hold for memory:

1. *No linear type is ever taken for a copyable one.* The rule replaces a parameter `T: Own` by
   a type of sort `Type(0)`, never the other way round. So substitution and computation can
   only lower the sort of a type from `Own` to `Type(0)`: a term whose type is `Type(0)` keeps
   that type when it reduces. A binder marked "many" because its type has sort `Type(0)`
   therefore never gets a linear type in an instance.
2. *A binder marked linear although its type may be copied is harmless.* A body checked for
   `T: Own` uses the value exactly once, which is allowed for every value. Normal forms and
   types can contain such binders (`(x: i64) -> i64` with `x` linear, from the type of `id`),
   and so do the declared fields of `Box`.
3. *Instances at run time.* Lowering compiles the elaborated body once per type argument. The
   body was accepted for every `T: Own`, so it never copies or drops a `T`.

What asks whether a type is linear, and what it does now:

| Place | Kernel | Second checker |
|---|---|---|
| Binder with a written type | the sort of the type; `Own` gives linear | the sort; many on a type of sort `Own` is E2618, linear on `Type(0)` is accepted (point 2) |
| `let` without a type | the inferred type | the recorded type, as above (or section 7) |
| `match` arm binder | the normal form of the field's type in this instance | the same, computed on its own; any other multiplicity is E2618 |
| Constructor field, data type sort | the declaration only (E2028) | the declaration only (E2624) |
| `Eq(A, a, b)`, universe levels | `Own` counts as level 0, unchanged | the same |
| `Eq.elim` | the motive ends in `Type(k)` or `Own`, unchanged. A proof of `Eq(Own, i64, T)` turns an `i64` into a `T`: closed proofs are reflexivity, so at run time `T` is `i64` | the same |

The second checker accepts `Type(0)` for `Own` wherever it checks a term against `Own`, not only
in arguments. It sees normal forms, in which an argument may have been substituted in any
position: a lemma of type `(ghost T: Own) -> Eq(Own, T, T)` applied to `i64` proves
`Eq(Own, i64, i64)`, a type that cannot be written in a source file. By the argument above
this adds no more than the rule itself. A cached result is not affected: the key of the proof
cache contains a fingerprint of the sources of both checkers.

## 2. Linear type parameters at run time

**Rule.** A parameter of type `Own`, of a function or of a data type, is a type parameter like
one of type `Type`: lowering makes one instance per argument. E3016 is no longer reported, and
the number is not used again.

The argument may depend on values that are only known at run time: with a parameter `n: i64`,
`vec.Vec(Array(i64, n))` and `identity(Array(i64, n), a)` are fine. Lowering makes one instance
for all values of `n`. This cannot confuse two representations, because a representation never
depends on a value: in the instance `n` is a variable that nothing is known about, and a field
or parameter whose type then does not normalise is an error (E3007), as it always was for
`x: pick(b)`. What a type parameter stands for must be known, though. A type that comes out of
a value, or the type parameter of a function that is itself an argument, has no representation
to use (E3009, "polymorphism at run time").

This holds for recursive linear types with parameters: in
`type List(T: Own) : Own { nil, cons(head: T, tail: List(T)) }` each `tail` is a pointer to a
block that holds one `List(T)`, and `head` is stored in the block in its words, whether it is
an `i64`, a `Str` or another list.

## 3. Vectors

`import "std/vec.vow";` gives `vec.Vec(T: Own) : Own`, a growable array of values of any type,
linear or not.

| Function | What it does |
|---|---|
| `vec.new(T)`, `vec.with_capacity(T, n)` | An empty vector. `new` allocates nothing. |
| `vec.len(T, v)` | The number of elements. |
| `vec.at(T, v, i, ..)` | Element `i`, as a place (section 4). |
| `vec.push(T, v, x)` | Appends. The memory doubles when it is full. |
| `vec.pop(T, v, some)` | The vector without its last element, and that element. |
| `vec.swap(T, v, i, x, ..)` | Puts `x` at `i` and gives back what was there. |
| `vec.exchange(T, v, i, j, ..)` | Exchanges two elements. |
| `vec.set(T, v, i, x, ..)` | Replaces an element of a type that may be copied. |
| `vec.free(T, v, empty)` | Frees a vector whose length is proved to be 0. |
| `vec.drop(T, v)` | Frees a vector of elements that need no freeing. |

```vow
import "std/vec.vow";

type Person : Own { person(name: Str, age: i64) }

fn older(ref p: Person, years: i64) -> i64 { p.age + years }

// prints: Ada
proc main() -> i64 {
  let v = vec.push(Person, vec.new(Person), Person.person("Ada\n", 36));
  let n = if 0 < vec.len(Person, v) with h {
    io.print_str(vec.at(Person, v, 0, auto, h).name);
    older(vec.at(Person, v, 0, auto, h), 4)
  } else { 0 };
  loop (v: vec.Vec(Person) = v) -> Unit {
    if 0 < vec.len(Person, v) with h {
      match vec.pop(Person, v, h) {
        taken(rest, p) => match p { person(name, age) => {
          Str.drop(name);
          continue(rest)
        } }
      }
    } else {
      ghost let nonneg = vec.len_nonneg(Person, v);
      break(vec.free(Person, v, auto))
    }
  };
  n - 40
}
```

A vector of linear values can only be freed when it is empty, so no element is ever lost: the
loop above is one way to free one. The functions of section 8 that shorten or free a vector
take a function that frees one element.

**The model.** `vec.Vec(T)` is the set of finite sequences over `T` of length at most
9223372036854775807. A push onto a sequence of the greatest length gives the same sequence
back; no program gets there, because an element takes at least 8 bytes. The laws in
`std/vec.vow` are true in this model, `crates/syntax/tests/laws.rs` evaluates every one of them
on small sequences and on lengths at the edges, and the functions are implemented in the
runtime library that lowering adds to a program (`crates/lower/src/rt/vec.rs`). They are used
through `axiom`s that `vow check` counts as library laws, like those of `Array`.

**Positivity.** A data type may occur in its own constructors as the element type of vectors:

```vow
import "std/vec.vow";
type Tree : Own { node(value: i64, kids: vec.Vec(Tree)) }
proc leaf(value: i64) -> Tree { Tree.node(value, vec.new(Tree)) }
```

A field type of the form `vec.Vec(A)`, where `A` is the data type on its own parameters or again
such a vector, is accepted, for the builtin type of that name only: a type or an axiom a
program declares as `vec.Vec` gets no such treatment. Finite sequences are a strictly positive
functor that keeps cardinals small (a finite sequence of members of a stage of the inductive
construction is made at a later stage), so the type has the usual least fixed point, and
constructors are injective and disjoint as before. What this does *not* give is recursion into
the elements: `vec.at(Tree, kids, i, ..)` is not a structural subterm for the termination
checker, so a `fn` over trees needs `decreases`, and a `proc` may simply loop.

**Memory.** A vector is one word, a pointer to a block `[length][capacity][elements]`; the empty
vector is a pointer to a constant. An element is stored in its words, at least one. Functions
that make a vector longer check the size and stop the program when memory runs out, like every
other allocation.

## 4. Places

**Rule.** A *place* names a part of a value that something else owns:

```text
P ::= x                      a variable
    | vec.at(T, P, i, lo, hi) a projection
    | P.f                    a field (section 5)
```

- A `ref` argument may be any place. The callee borrows the part it names.
- A `match` on a place other than an owned variable borrows it: the arms see the linear fields
  as `ref` variables, and nothing is consumed. A `match` on an owned variable takes it apart.
- A projection or a field whose type may be copied can be read anywhere, as a value. One of
  linear type can stand only where a place is asked for (`E2050`): it cannot be bound with
  `let`, returned, stored in a constructor or passed to a parameter that owns.
- In a type or a proof there are no such limits: there `vec.at` is an ordinary function.

The functions that make places are fixed (`PROJECTIONS` in `crates/core/src/builtins.rs`):
builtins of the library whose result is stored inside their one `ref` argument. At run time such a
function is always called with all its arguments (`E2051`).

**The rules of ownership.** The *root* of a place is its variable.

1. The root is borrowed for the whole call the place is an argument of, or for the evaluation of
   what is matched on. Another argument of the same call may borrow the same root again, but may
   not consume it, wherever it stands: `f(vec.at(T, v, i, ..), v)` and
   `f(vec.at(T, v, g(v), ..))` with a `g` that consumes `v` are `E2507`.
2. A linear field bound by a borrowing `match` is a `ref` variable. It is *part of* the variable
   that owns the root (or of nothing, when the root itself is a `ref` parameter). When that owner
   is consumed, its parts may not be used any more: `E2510`. The owner may be consumed in an arm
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

**Why it is sound.** A reference is never a value of the program: it cannot be stored or
returned, so it lives as long as the call or the arm it was made for. While a call runs, its
root has not been consumed, by rule 1 (consuming is the only way to free or to change a linear
value), and the callee cannot consume it either. In an arm the parts are used only while their
owner is intact, by rule 2. The rule is checked for each path on its own, like the other
ownership rules, and `crates/linear/tests/random.rs` compares the checker with a reference that
enumerates paths. A loop body cannot consume a variable declared outside (`E2508`), so an owner
cannot disappear between two rounds.

**Order of evaluation.** Arguments are evaluated from left to right. For a place this means: its
index and the other arguments of a projection are evaluated when its turn comes, and the element
is loaded then. An element of several words is loaded into several registers; this is not a copy
in the sense of the language, because a borrowed value is only read, and nothing can write to the
element before the call ends.

**In core terms** a projection is an ordinary call, and a field an ordinary `match`. A `match`
that borrows is marked `borrow` in the elaborated term. The kernel sets the mark, the ownership
checker requires it exactly when what is matched on is a place other than an owned variable, or
an owned variable whose field is read, and gives the arms' variables the multiplicity `ref`. The
second checker derives the multiplicities on its own and requires the mark to agree with them
(`E2651`). The mark has no meaning for reduction and two terms that differ in it are equal.

## 5. Field access

**Rule.** `x.f`, where `x` is a variable, names the field `f` of `x`. The type of `x` must be a
data type with exactly one constructor (`E2052`), and `f` one of its fields (`E2053`, which lists
the fields). It is written like a path; a path that names a global still means the global. The
same can follow another field or a call: `x.f.g`, `vec.at(T, v, i, ..).name`.

```vow
import "std/vec.vow";

type Bounded {
  bounded(v: i64, ghost lo: Eq(Bool, 0 <= v, true)),
}

type Line : Own { line(text: Str, width: Bounded) }

fn next(b: Bounded) -> Bounded {
  ghost let lo = b.lo;
  if b.v < 100 with small { Bounded.bounded(b.v + 1, auto) } else { b }
}

fn size(ref l: Line) -> i64 { next(l.width).v }

fn new_line(text: Str, w: Bounded) -> Line { Line.line(text, w) }

fn width_new(w: Bounded) -> Eq(i64, new_line("a", w).width.v, w.v) { refl(i64, w.v) }

// prints: x
proc main() -> i64 {
  let l = new_line("x\n", Bounded.bounded(8, auto));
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
- On a borrowed or linear `x` it borrows (section 4): a copyable field is read, a linear one
  stays where it is.
- `auto` uses the facts in scope, and the fields that are facts of every value of which it sees a
  field (docs/v2/surface.md).

## 6. Functions as arguments

A parameter that is not `ghost` may have a function type. What is passed may be a `fn`, a `proc`
or a lambda; there are no function pointers and no closures in memory.

```vow
import "std/vec.vow";

// A function type may name several parameters at once, and mark them.
fn count_if(ghost T: Own, ref v: vec.Vec(T), keep: (ref x: T) -> Bool, i: i64, n: i64,
            ghost lo: Eq(Bool, 0 <= i, true)) -> i64 decreases vec.len(T, v) - i {
  if i < vec.len(T, v) with h {
    let more = if keep(vec.at(T, v, i, lo, h)) { n + 1 } else { n };
    count_if(T, v, keep, i + 1, more, auto)
  } else { n }
}

proc each(ghost T: Own, ref v: vec.Vec(T), run: proc(i: i64, ref x: T) -> Unit) -> Unit {
  let n = vec.len(T, v);
  loop (i: i64 = 0, ghost lo: Eq(Bool, 0 <= i, true) = auto) -> Unit {
    if i < n with h {
      run(i, vec.at(T, v, i, lo, h));
      continue(i + 1, auto)
    } else { break(Unit.unit) }
  }
}

// prints: 0
// prints: one
// prints: 1
// prints: three
proc main() -> i64 {
  let v = vec.push(Str, vec.push(Str, vec.new(Str), "one\n"), "three\n");
  let limit = 4;
  let long = count_if(Str, v, fn(ref s: Str) => limit < Str.len(s), 0, 0, auto);
  each(Str, v, proc(i: i64, ref s: Str) => { io.print_i64(i); io.print_str(s) });
  loop (v: vec.Vec(Str) = v) -> Unit {
    if 0 < vec.len(Str, v) with h {
      match vec.pop(Str, v, h) { taken(rest, s) => { Str.drop(s); continue(rest) } }
    } else {
      ghost let nonneg = vec.len_nonneg(Str, v);
      break(vec.free(Str, v, auto))
    }
  };
  long - 1
}
```

**Function types.** `(x: A, ghost h: P, ref y: B) -> C` is short for one arrow after the other.
`ref` is allowed on a parameter of linear type, there and on the parameter of a lambda, and says
that a call borrows it. Two function types have to agree on `ghost` and on `ref`. The one
exception: where the type of the parameter may be copied, as after `T` became `i64`, `ref` may be
written but says nothing: such an argument is any value, and a function without `ref` may be passed
where one with it is expected, and the other way round. In ghost code `ref` never matters.

**Procs as arguments.** `proc(x: A) -> B` is the type of a function that has effects when it is
called: a *proc type*. It has at least one parameter. What may be passed for it: a `proc`, a
`fn`, a parameter of the same type, or `proc(x: A) => e` (or `fn(x: A) => e`), whose body is
checked like the body of a proc.

1. A variable of a proc type may be called only where a proc may be called (5.7), with all its
   arguments, and may be mentioned only in the body of a proc. In ghost code and in the body of a
   `fn` it is an error to mention it (`E2013`, `E2014`), as for the name of a proc.
2. A `let` whose value uses one is opaque, as with every other proc call.

**What a lambda may hold.** It may use the variables around it that may be copied, function
parameters among them, and ghost ones in its ghost parts. A linear or borrowed one is `E2509`:
the function can be called any number of times.

**At run time.** A function is only ever passed on and called. `let f = fn(..) => ..;` is allowed.
Returning one, storing it in a constructor, an array or a vector, changing one from round to
round of a loop, choosing one with `match` or `if`, and giving only some of the arguments of a
call are `E3003` or `E3004`: write a lambda that does the choosing or gives the rest. A
function argument is compiled away: lowering makes one instance of the called function for each
function passed, in which its calls go straight to it. What the lambda holds is passed along in
extra parameters. Two lambdas that are the same up to the values they hold share an instance, so
a recursive function that passes its function argument on compiles to one loop; one that passes
an ever larger function on needs endless instances (`E3013`).

**In core terms** `proc(x: A) -> B` is the function type `(x: A) -> proc(B)`, where `proc` is a
constant, a type with one parameter and nothing else: no constructor, no function and no law
takes it apart. The checkers know two rules about it, each in the body of a proc and at run
time only:

- a lambda is checked against `(x: A) -> proc(B)` by checking its body, as the body of a proc,
  against `B`;
- a call of a variable with all arguments, whose type is then `proc(B)`, has the type `B` where a
  proc may be called, and is an error anywhere else.

A `fn` or `proc` that is passed is elaborated to the lambda that calls it.

**Why it is sound.** Read `proc(B)` as a type with one element that says nothing about `B`.
Then no function of a proc type can prove anything, whatever its body does, and none of the two
rules is used in a term that the logic looks at: not in types, proofs and ghost arguments, where
such a variable cannot be mentioned, and not through a `let`, which is opaque. The body of a
`fn` cannot contain an effect either, neither directly nor through a parameter, so a `fn` still
always ends; a `fn` passed as an argument is a total function like any other, and a recursive
`fn` that passes itself on must give all arguments and show that they get smaller, also in a
lambda (`E2011`, `E2037`). Ownership: the types say for each call what is consumed and what is
borrowed, and a function value holds nothing that is linear, so calling it twice, or never, is
fine. Erased results: a call of a function variable may have effects, so it is made even when
its result is a proof.

## 7. Types that mention computed values

A type may mention values: after `let m2 = map.set(i64, m, k, 1);` the type of
`map.find(i64, m2, k)` is `table.Place(Str, i64, Str.eq, m2, k)`. A `let` is transparent, so this
is equal to the type in which `m2` is replaced by what the update computes to. Written out in
full, the type of the tenth version of a map contains ten bodies of `map.set`, one in the other.

**What the kernel records.** Where the elaborator writes down a type it computed (a `let` without
a type, the scrutinee of a `match`, a motive), it writes a short form of the normal form: a value
that a variable in scope was defined as is written as that variable, and a `match` that is the
stuck body of a `fn` as the call. Types and functions are always written out.

*Why it is right.* The variable and the call evaluate to the very same value, so the short form
is equal to the normal form by definition. Nothing is decided by looking at it as text: it is
evaluated again wherever it is used.

**The solver.** `auto` first reads its goal and the facts in scope in a short form, in which sums and
comparisons are in the open and everything else may be named. When that does not prove the goal,
the normal forms decide, as in version 1.

*Why it is right.* The two forms of a fact are equal by definition, and the solver treats what it
cannot read as an unknown. The same text is the same value, so one unknown never stands for two
values. Two unknowns may be equal without the solver knowing; that can only make a proof fail, and
then the normal forms are tried.

The second checker tries three forms, one after the other: the terms as they stand, where only the
variables that `let` defined are replaced, and only where they are operands; the computed form,
in which a call that stops at a `match` stays a call; and the normal form. The middle one is what
the kernel reads first, and it is needed: written out, one call that nothing decides becomes a
tree of `if`s, and a goal that is a comparison of two unknowns in the kernel would be one with
thousands of cases here. The obligations of `decreases` are proved in the same way. The forms are
never mixed in one attempt.

**Types that are not proved again.** A type can contain a proof that was found by `auto` in another
place. With

```vow
type Nat { nat(v: i64, ghost lo: Eq(Bool, 0 <= v, true)) }
type P(n: Nat) { p(x: i64) }
fn next(a: i64, ghost h: Eq(Bool, 0 <= a, true), ghost k: Eq(Bool, a < 100, true)) -> Nat {
  Nat.nat(a + 1, auto)
}
fn wrap(n: Nat) -> P(n) { P.p(n, n.v) }
```

`P(next(a, h, k))` computes to `P(Nat.nat(a + 1, auto))`, where the facts `h` and `k` that this
`auto` used are arguments of the call and need not be facts in scope. So a type that is equal to
one that is known to be a type is not checked again:

- The second checker compares the recorded type of a scrutinee with the one it finds itself, and
  uses its own from there on.
- When the recorded type of a `let` or a constant motive is not accepted as written, it compares it
  with the type it finds for the value, or with the type that is expected, and uses that. If they
  differ, the declaration is rejected.
- Lowering computes the types it reads from accepted declarations and does not check them again.

*Why it is right.* A type found by the rules, or expected by them, is well formed already. The
recorded one is used only to compare it, and two types that are equal by definition have the
same values.

## 8. The library

`vow check` proves everything in these modules except the laws of section 3; none of them adds an
`axiom`.

### `std/vec.vow`, the part written in Vow

| Function | What it does |
|---|---|
| `vec.take_last(T, v, some)`, `vec.remove(T, v, i, lo, hi)` | The vector without an element, and that element, with the new length proved (`vec.Removed`). `remove` puts the last element in the gap, so it takes constant time. |
| `vec.update(T, v, i, f, lo, hi)` | Replaces element `i` by what `f` makes of it. The length is proved to stay (`vec.Sized`). |
| `vec.truncate(T, v, n, drop)`, `vec.free_all(T, v, drop)` | Give elements to `drop`, from the end: those from `n` on, or all of them; `free_all` also frees the vector. |
| `vec.each(T, v, run)` | A proc that calls `run(i, x)` for every element, in order. |
| `vec.fold(T, A, v, start, f)` | `f(.. f(f(start, x0), x1) .., xn)`. |

`std/eq.vow` has the lemmas `eq.sym`, `eq.trans`, `eq.cong` and `eq.subst` for equations between values of
any type; those of `std.*` ask for a type whose values may be copied.

`std/option.vow` has `option.Owned(T: Own) : Own`, with `none` and `some(value)`, for values that
may be linear; `option.has` looks at one and `option.free` frees one.

### `std/list.vow`

`list.List(T: Own) : Own` is a linked list, `nil` or `cons(head, tail)`, with every cell in its own
block: `push`, `pop`, `is_empty`, `len`, `reverse`, `append`, `map`, `fold`, `each`, `free_all`,
`to_vec` and `of_vec`. All of them use constant stack space. A vector is smaller and faster for nearly every use; a list can be taken apart by
`match`, so a `fn` over it ends without a measure, and lemmas about it are proved by induction.

### `std/map.vow` and `std/intmap.vow`

`map.Map(V: Own) : Own` is a hash map with keys of type `Str`, which it owns; `intmap.Map(V: Own) : Own`,
in a module of its own, is one with keys of type `i64`. They have the same functions, and share the
table in `std/table.vow`:

| Function | What it does |
|---|---|
| `map.new(V)`, `map.len(V, m)` | An empty map, which has no memory yet; the number of keys. |
| `map.has(V, m, k)`, `map.get(V, m, k, other)` | Whether `k` is there; its value, for a `V` that may be copied. |
| `map.look(V, A, m, k, other, f)` | `f` of the value, which is lent to it, or `other`. |
| `map.find(V, m, k)` | `absent`, or `at(i, lo, khi, vhi, same)`: the position of the key. `vec.at(V, m.values, i, lo, vhi)` is then the value, as a place (section 4), and `same` proves that key number `i` equals `k`. |
| `map.set(V, m, k, v)`, `map.update(V, m, k, start, f)` | For a `V` that may be copied: sets the value; replaces it by `f` of it, or by `f(start)`. The key is copied when it is new. |
| `map.change(V, m, k, f)` | For any `V`: `f` gets the old value, if there is one, and gives the new one. |
| `map.insert(V, m, k, v)` | Takes the key and the value: `fresh(m)`, or `replaced(m, old)`. |
| `map.remove(V, m, k)` | `missing(m)`, or `removed(m, key, value)`. |
| `map.fold(V, A, m, start, f)`, `map.each(V, m, run)` | Goes through keys and values, in the order in which they came until a key is removed; then the last one takes its place. |
| `map.free(V, m, drop)` | Frees the map and gives every value to `drop`. |

```vow
import "std/map.vow";

// prints: be 2
// prints: to 2
// prints: or 1
proc main() -> i64 {
  let to = "to";
  let be = "be";
  let or = "or";
  let m = map.new(i64);
  let m = map.update(i64, m, be, 0, fn(n: i64) => n + 1);
  let m = map.update(i64, m, to, 0, fn(n: i64) => n + 1);
  let m = map.update(i64, m, or, 0, fn(n: i64) => n + 1);
  let m = map.update(i64, m, to, 0, fn(n: i64) => n + 1);
  let m = map.update(i64, m, be, 0, fn(n: i64) => n + 1);
  map.each(i64, m, proc(ref word: Str, n: i64) => {
    let s = std.push_newline(std.push_i64(Str.push(Str.clone(word), 32, auto, auto), n));
    io.print_str(s);
    Str.drop(s)
  });
  let r = match map.find(i64, m, or) {
    absent => 0,
    at(i, lo, khi, vhi, same) => vec.at(i64, m.values, i, lo, vhi),
  };
  map.free(i64, m, fn(n: i64) => Unit.unit);
  Str.drop(to);
  Str.drop(be);
  Str.drop(or);
  r - 1
}
```

*How it is made.* Keys and values stand in two vectors in the order in which they came. An index with
open addressing and linear probing holds, for each key, its number and the upper half of its hash
in one word, at most three quarters full; removing a key moves later entries of the index back, so
there are no marks for removed keys.

*The hash* takes a secret: five numbers that the process draws once, before `main` and before any other
thread starts (`table.secret0` to `table.secret4` in `std/table.vow`). Strings are hashed with
SipHash-1-3 keyed by words 3 and 4; a number `x` with `a = x + s0; b = (a ^ a >>> 32) * (s1 | 1);
h = (b ^ b >>> 32) * (s2 | 1)`, which is a bijection, so different numbers have different hashes. The
search for a key starts at the slot that the high half of the hash gives. Someone who chooses keys and
does not know the secret cannot tell which ones share a slot; [speed.md](speed.md#keys-that-an-attacker-chooses)
says how far that goes, what it costs and how it is tested.

The secret comes from `getrandom` natively (a program ends with status 134 and "the system gives no random
numbers" when that fails, rather than go on with numbers that others know), from the host in WebAssembly
(the immutable globals `vow.secret0` .. `vow.secret4`, which `web/vow.js` fills from
`crypto.getRandomValues`; a module imports only the words it reads, so a module without maps imports nothing
new), and it is fixed in the interpreter (digits of pi), so that the reference gives the same output in every
run. It is the same everywhere in one process, also in other threads.

Why this is sound: each word is a `builtin fn` without a body and without a law. Neither checker unfolds it,
so a proof can say that two calls are equal (`refl`) but never what a call is, and every theorem holds for
any numbers, so for the ones the process draws. The compiler never computes it either: `Secret(k)` in the
intermediate language is an operation, not a constant, which the optimiser may share or move like any pure
operation but cannot fold. The proof cache stores proofs, in which no word appears as a number. Nothing in
the library compares two maps at run time, and what a map does (find, change, fold in the order of
insertion) does not depend on the hash; only a program that prints a hash, the index of a map or a word
of the secret gives output that differs from run to run, and that gives the secret away.

*What is proved* is that no access is out of bounds, that everything is freed exactly once, that every
function ends, and that a key that is found is the one that was looked for. That a key
that is in the map is found is tested (against a model, with keys that collide and that wrap
around the end of the index), not proved. A map holds at most 3221225472 keys; one more ends the
program like running out of memory.

### `std/sort.vow`

`sort.vec(T, v, le)` sorts a vector and `sort.array(T, n, a, le)` an `Array(T, n)`, in place, with a
quicksort that turns into a heapsort when it makes no progress: O(n log n) comparisons whatever
the input is, no memory but the stack, O(log n) of it. `le(x, y)` says whether `x` may stand before
`y`, and borrows both. The order of elements that may stand before each other is not specified (the
sort is not *stable*). `sort.stable(T, v, le)` keeps their order. It allocates nothing either and takes
several times as long, because it merges in place: O(n log n) comparisons, O(n log n log n) exchanges. (To
have both, sort with `sort.vec` by a number of the place last, with `sort.both`.) `sort.stable_sorted`
gives the same proofs as `sort.sorted`; that equal elements keep their order is tested, not proved.

`sort.sorted(T, v, le)` does the same and also gives the proofs, as ghost fields of
`sort.Sorted(T, le, v)`: `value` is the result; `len`, its length is that of `v`; `swaps` and `same`, it
is `v` after a list of exchanges of two elements, so it holds the same elements; `ordered`, for a
total preorder `le` and positions `i <= j`, `le(value[i], value[j])` is `true`. `sort.sorted_array` is
the one for arrays.

```vow
import "std/sort.vow";

type Player : Own { player(name: Str, score: i64) }

// Higher scores first, and by name where the scores are the same.
fn score_order(ref a: Player, ref b: Player) -> Bool { b.score <= a.score }
fn name_order(ref a: Player, ref b: Player) -> Bool { sort.str_le(a.name, b.name) }
fn ranking(ref a: Player, ref b: Player) -> Bool { sort.both(Player, score_order, name_order, a, b) }

// prints: Cy 9
// prints: Al 7
// prints: Bo 7
proc main() -> i64 {
  let v = vec.push(Player, vec.new(Player), Player.player("Bo", 7));
  let v = vec.push(Player, v, Player.player("Cy", 9));
  let v = sort.vec(Player, vec.push(Player, v, Player.player("Al", 7)), ranking);
  vec.each(Player, v, proc(i: i64, ref p: Player) => {
    let s = std.push_newline(std.push_i64(Str.push(Str.clone(p.name), 32, auto, auto), p.score));
    io.print_str(s);
    Str.drop(s)
  });
  vec.free_all(Player, v, fn(p: Player) => match p { player(name, score) => Str.drop(name) });
  0
}
```

A comparison that is no total preorder is no danger: the result still holds the same elements, but in
no particular order. That `le` is one is a value of type `sort.Preorder(T, le)`, which only `ordered`
asks for: `sort.i64_order()`, `sort.str_order()`, `sort.key_order(T, key)` for the order of a number
that `key` gives, and `sort.both_order(T, first, second, a, b)` for two keys. `examples/records.vow`
uses one.

## 9. Limits

- A key in a map, and an element that `sort` compares, is compared by the function that is
  given; there is no equality or order for every type.
- A lambda cannot hold a borrowed variable (E2509), so a function passed to `map.fold` cannot
  look into another container. A loop over the positions can.
- `match` on a variable does not rewrite the facts already in scope about it: use
  `match x as y with h` and a lemma such as `eq.cong`.
- A `ref` argument is a variable, a part of one or a string literal. The result of a call is bound
  by a `let` first, so that somebody frees it.
