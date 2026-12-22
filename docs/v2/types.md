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

proc main() -> i64 {
  let s = unbox(Str, id(Box(Str), Box.box(Str, "hi\n")));
  io.print_str(s);
  Str.drop(s);
  let n = unbox(i64, Box.box(i64, 40));
  n + n - 80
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
