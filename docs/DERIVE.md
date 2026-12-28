# Writing a `derive`

`derive (word)` after a type writes functions for the type. The words that the language has are in
[`LANGUAGE.md`](LANGUAGE.md#58-functions-that-are-written-for-you). Any other word is a function of a file or a package that you import. It
runs while the program is compiled, gets the type as data, and returns the text of the new functions. What it returned is checked like
code that you wrote.

`cli` in [`std/cli.vow`](../std/cli.vow) is such a function: it makes the command line of a program out of a type ([`LIBRARY.md`](LIBRARY.md#stdclivow)).
[`std/api.vow`](../std/api.vow) makes an HTTP API, [`std/row.vow`](../std/row.vow) the row of a table in a database, and
[`std/soa.vow`](../std/soa.vow) a container with one array for each field.

## An example

This `derive` gives a type of choices a text for people. The text can be set with `@label`:

```vow
// label.vow
import "std/derive.vow";

proc label.derive(ref d: derive.Data) -> derive.Made {
  let with_fields = for c in d.ctors with at: i64 = -1 {
    if 0 < vec.len(c.fields) { c.at } else { at }
  };
  if 0 <= with_fields {
    derive.Made.wrong(with_fields, "it has fields")
  } else {
    let arms = for c in d.ctors with out: Str = "" {
      let shown = derive.value(c.attrs, "label", c.name);
      let out = std.append(out, $"    {c.name} => {derive.quote(shown)},\n");
      Str.drop(shown);
      out
    };
    let code = $"""
    fn {d.name}.label(x: {d.name}) -> Str {{
      match x {{
    {arms}  }}
    }}

    """;
    Str.drop(arms);
    derive.Made.made("ctor.label(text)", code)
  }
}
```

A program imports the file and uses the word:

```vow
// main.vow
import "label.vow";

type State { open, in_review @label("being looked at"), closed } derive (label)

// prints: open
// prints: being looked at
proc main() {
  std.print_line(State.label(State.open));
  std.print_line(State.label(State.in_review));
}
```

`vow expand main.vow` prints what was made:

```text
// `label` of `State`
fn State.label(x: State) -> Str {
  match x {
    open => "open",
    in_review => "being looked at",
    closed => "closed",
  }
}
```

## Which function a word is

- A word of the language (`free`, `clone`, `eq`, `cmp`, `hash`, `show`, `json`, `gen`) is always that one.
- Another word `w` without a dot is the function `w.derive`.
- A word with a dot is the function with this name: `derive (shop.table)`.

The function is a `fn` or a `proc` with the type `(ref d: derive.Data) -> derive.Made`; anything else is `E1085`. It has to be declared in another file than the type,
and that file is imported. Words are carried out from left to right, and `d.functions` has those that the type has by then.

## What it gets

`derive.Data` is declared in [`std/derive.vow`](../std/derive.vow):

| Part | What it is |
|---|---|
| `d.name`, `d.params`, `d.owned` | the name, the parameters and whether the type is linear (`: Own`) |
| `d.ctors` | the constructors: `name`, `fields`, `fact` (the condition after `where`, as text for code that tests it: with `+%` for `+`, [because it wraps](LANGUAGE.md#513-sums-that-do-not-fit)), `doc`, `attrs`, `at` |
| `c.fields` | the fields: `name`, `ty`, `erased` (a `ghost` field), `doc`, `attrs`, `at` |
| `f.ty` | a type: `text` as it is written, `name` (`vec.Vec` of `vec.Vec(Str)`), `args`, `owned` |
| `d.refines` | the type is written `type T = i64 where ..`; it has one constructor with the field `self` |
| `doc` | the comment above a part or behind it, without `//` |
| `d.known` | the types of the program that the fields mention, each with the names of its functions |
| `at` | a place in the program, for `derive.Made.wrong` |

A type is given as it is written. A `derive` does not see what a function of the program does, or any type that is not mentioned.

These help to write the text:

| Function | What it gives |
|---|---|
| `derive.has(attrs, name)` | whether an option is there |
| `derive.value(attrs, name, other)` | the first argument of an option as a value: a text without its quotation marks |
| `derive.code(attrs, name, other)` | the same as it is written |
| `derive.can(d, data, function)` | whether the type `data` has `data.function` |
| `derive.quote(s)` | `s` as a literal |
| `derive.applied(d)` | the type with its parameters, `Pair(A, B)` |
| `derive.binders(d)` | the parameters for the head of a function, `ghost A: Own, ghost B: Own, ` |
| `derive.fresh(d, base)` | a name for a variable that the type does not use |
| `derive.broken(c.fact)` | an expression for the part of a condition that does not hold, for a message |

## Options

An option is `@name` or `@name(arguments)`. It stands behind the type of a field, behind a constructor in front of its `where`, or behind the whole type in front of `derive`:

```vow
import "std/json.vow";

type User : Own { user(id: i64 @rename("userId"), nick: Str @omit_empty) } derive (free, json)
```

`derive.Made.made(options, code)` says which options it reads, with where they stand and which arguments they take:

- `type.`, `ctor.` or `field.` and the name;
- in parentheses what each argument is: `text`, `number`, `name` or `any`; `*` behind the last one for as many as one likes.

`"type.name(text) ctor.hidden field.alias(text*) field.default(any)"` is an example. An option that no word of the clause reads at its place is an error (`E1089`), so
a misspelt one is not lost, and so is one that is there twice. Several words can read the same option. `@cli.name("x")` is for the word `cli` alone, which sees it as
`name` and before a `@name` for all.

## What it may make

- Every name that it declares starts with the name of the type and a dot: `State.label`. So it cannot clash with another part of the program, and
  two words clash only when both make the same function of the same type, which is an error.
- No `axiom`, `builtin`, `extern`, `export`, `import`, `interface`, `instance` or `compile fn` (`E1090`). So a `derive` cannot make a program believe something or
  replace one of its functions, and `vow check` finds in it what it would find in your code.
- A type that it makes, such as `State.Row`, can have a `derive` with words of the language.
- At most 1 MiB of text.

The text sees what the file of the `derive` sees and what the file of the type sees. A program that uses `label` needs no import of what `label.vow` imports.

**Names of variables.** The text is one text, and a field can have any name. If a field is called `size` and the text calls a function `size` of your file, it would mean the
field. The same can happen to a name in the type: in `o(level: i64, depth: i64 @default(level))` the default is the constant `level` of the program, and in a text that reads
the first field into a variable `level` it would be that field. Both are an error (`E1091`) and never another meaning. In a condition of the type a field is the field.

So read fields into variables that `derive.fresh(d, "x0")` names: it finds a name that neither the type nor its options use. Where a condition is tested, the
variables need the names of the fields, and `derive.mentions(c.fact, f.name)` says which.

## When something is wrong

- **The type does not fit.** Return `derive.Made.wrong(at, why)`, with the `at` of the part. The program gets `E1088` at this place: ``cannot derive `label` for `T`: it has fields``.
- **The text does not check.** The error is at the word in the clause and shows the line of the text that it is about. `vow expand` prints all of it, also when it does
  not check.
- **The `derive` does not end.** All `derive`s of a program have 100 million steps together, and each has 64 MiB of memory; what needs more is stopped (`E1086`). A step is a
  call, a round of a loop or one operation, so copying a long text costs what it takes. `cli` needs up to half a million for a type, `api` and `soa` 2 to 4 million for a large one. All 100 million
  take about 6 seconds. An editor gives them 15 million after each change, about a second, and what is in the cache costs it nothing.
- **A sum does not fit.** The setting `overflow` of the package that declares the `derive` holds in its functions, as in a program. One that stops is `E1086` and
  names the place of the sum. In what is made, the setting of the package with the type holds.

## What it cannot do

It runs in the interpreter of the compiler and cannot reach the system: no files, no network, no clock, no random numbers, no environment, no threads, no output, no host. A function that
could is refused before it runs, with the way there (`E1087`). It gives the same answer for the same type each time, on each machine and for each target. The answer is kept in the cache, and a
file that did not change does not run it again.

So importing a package never runs anything of it on your machine that could do harm. It may still make a function that does something you do not want when your program
calls it, as any code of a package can. `vow effects` shows what a program reaches, and made code counts for the package that has the `derive`: with `dep lib allow none` in `vow.pkg` a function that
`lib.derive` made may not read a file either. It is shown as `T.peek (made by lib.derive)`.

## What it costs

The first use after a change of a type checks the file of the `derive` once more on its own, then runs it. For `cli` this is about 0.2 s. Without a change of the type it is
the time that it takes to check the made functions, which are in the cache like others. The words of the language are written in Rust and take less than a tenth of that, which is why
they are not written in this way.
