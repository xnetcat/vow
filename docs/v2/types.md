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
| `let` without a type | the normal form of the inferred type | the recorded type, as above |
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
one of type `Type`: its argument must be closed at run time (E3009), and lowering makes one
instance per argument. E3016 is no longer reported, and the number is not used again.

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
loop above is the way to free one, and `list.free_all` and `map.free` in the library take a
function that frees one element. There is no `truncate`: it would drop elements.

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
- `auto` uses the facts in scope, that is the variables whose type is an arithmetic fact. To use
  a field that is a fact, bind it first, as `next` does.
