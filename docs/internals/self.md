# The checker in Vow

`apps/vcheck` is a third checker for the core language, written in Vow. The other two are `crates/kernel` and `crates/recheck`, in
Rust. It knows a part of the core. For that part Vow proves: if the program accepts a declaration, there is a derivation of it by
the rules in [`rules.vow`](../../apps/vcheck/rules.vow).

```sh
vow core examples/nat.vow -o nat.core
vow run apps/vcheck/run.vow -- nat.core
```

```text
proved add_zero
proved add_succ
proved three
out triangle: a proc
proved gauss
out main: a proc
39 proved
12 proved, using axioms and functions without a body
3 proved, using what was not judged
80 believed: axioms, and functions and types without a body
83 not judged beyond their types
8 not judged at all
0 refused
```

`-q` prints only the counts and what is refused. The status is 0 if nothing is refused, 1 if something is, and 2 if the file cannot be read.

No part of `vow check` or `vow build` uses this checker. It is a first step, and a test of the second checker.

## What it knows

Universes, `Pi`, `fn`, calls, `let`, variables, declarations, numbers and the arithmetic of `i64` on them, `Eq`, `refl`, `Eq.elim`, data
types, `match` with and without `with h`, `fn`s that recurse on parts of a parameter, and equality by evaluation.

It says of each declaration one of five things:

| Verdict | Meaning |
|---|---|
| `proved` | it follows the rules. Behind the name stands what it uses that is not proved: axioms, or a declaration that was not judged |
| `believed` | an axiom, a builtin, an `extern`: there is nothing to check but the type |
| `not judged` | its type is right, and something in its body is not in the part that the checker knows. Others may use it by its type |
| `out` | it is not judged at all, and what mentions it is not either |
| `refused` | it breaks a rule |

Not judged are linear values and `ref`, `auto`, functions with `decreases`, procs, loops, texts, floating-point numbers, and data types
that have themselves inside another type, such as a tree with a list of trees. The reason stands behind the name.

On the 60 programs of `examples/`, each with all that it imports, together:

| | Declarations |
|---|---:|
| proved | 12,665 |
| proved, using axioms and functions without a body | 3,156 |
| proved, using what was not judged | 508 |
| believed | 8,725 |
| not judged beyond their types | 15,444 |
| not judged at all | 12,912 |
| refused | 0 |

Of the 15,444 there are 6,897 with linear values, 3,698 with `auto`, 2,763 with `decreases`, 1,824 that failed at something which was not judged, 197 with
texts, and the others with floating-point numbers or such data types. The library counts once for each program that imports it.

Of its own 529 declarations it proves 307, and refuses none. Most of the others have linear values.

## What is proved

| File | What it has |
|---|---|
| `term.vow` | terms, with numbers for variables; shifting and substitution |
| `rules.vow` | the rules: `tt.steps`, `tt.equal` (equality by definition), `tt.holds` (typing), `tt.ends` (recursion), `tt.makes` (constructors), `tt.stands` (a declaration), `tt.right` (a program). 813 lines without comments, none of which runs |
| `tree.vow`, `env.vow`, `parts.vow` | terms and declarations as the program has them in memory, and that each helper computes what the rules say |
| `reduce.vow`, `same.vow`, `infer.vow`, `program.vow` | the checker, with its proofs |
| `laws.vow` | laws about the rules |
| `read.vow`, `run.vow` | the reader of the format and the program |

To see what the claim is, read `term.vow` and `rules.vow` beside [Language](../LANGUAGE.md). Each rule names its section.

A derivation is a value of the type `tt.Why`: which rule, and the derivations of its premises. `tt.holds(l, w, proof, g, c)` says that `w` is a derivation
of the claim `c` in the scope `g` after the declarations `l`. The checker returns a derivation with each yes, as a `ghost` value that takes no room when it runs:

```text
type tt.Found(l: tt.Defs, proof: Bool, s: tt.Scope, t: tt.Term) : Own {
  yes(
    g: tt.Vars, a: tt.Tree, ghost w: tt.Why, ghost at: Eq(tt.Scope, tt.scope_of(g), s),
    ghost ok: tt.holds(l, w, proof, s, tt.Claim.has(t, tt.of(a)))
  ),
  no(g: tt.Vars, why: tt.No, ghost at: Eq(tt.Scope, tt.scope_of(g), s)),
}
```

Proved, without an axiom of its own:

- **What it accepts follows the rules.** `tt.Env.infer` and `tt.Env.check` give a derivation of the type, `tt.Env.same` one of the equality. `tt.Env.judge` adds a declaration
  only with a proof of `tt.stands`. So the declarations that the program holds always satisfy `tt.right`.
- **What that means for one declaration**: `tt.each_stands` in `laws.vow`. Each declaration of a right program that is not left out stands after those before it.
- **Evaluation follows the rules**, and so does the test that a function ends and that a data type may exist.
- **Laws of shifting and substitution**: shifting by nothing changes nothing, two shifts are one, a substitution undoes a shift, and a
  shift keeps a term in its scope.
- **The reader and the checker end on every input** and touch no memory that is not theirs, like each `fn` in Vow. The reader takes any bytes. `main`, which gets the file and prints, is a `proc`.

The proofs use eight laws of the library, which `vow check apps/vcheck/run.vow` lists: five on `vec.Vec`, two on `std.mem` and one on `Bytes`.

## What is not proved

- **That the rules are consistent.** No such system can prove its own consistency (Gödel's second theorem), if it is consistent. "Vow proves itself" can
  therefore only mean: this program follows these written rules. Whether they are good rules has to be judged by reading, by the attacks in the tests, and by a proof in a stronger system.
- **That types stay when a term computes**, that derivations survive a shift or a substitution, and that evaluation ends for every term that has a type. The checker does not
  need this for its proof, because it counts its steps. Nobody has shown it for these rules.
- **That everything right is accepted.** The checker gives up after 200,000 steps for a comparison, below a depth of 6,000, and with terms above 2^21 nodes. It says `not judged` then.
- **That the printed line is the verdict**, that the counts are right, and which declarations a proved one uses. That is ordinary code in `run.vow`.
- **That the reader reads what the compiler meant**, and that `vow core` writes what the kernel checked. Tests alone stand behind both. The reader decides
  what is not judged, but a mistake in it cannot make a declaration `proved` that breaks the rules: it can make it another declaration.
- **How ownership and marks of what runs work.** The rules know which variables may be used in what runs, and leave everything linear out.

## What has to be trusted

The rules; the reader and `run.vow`, as said above; the two checkers in Rust, which checked the proofs; the compiler that makes a program of
`apps/vcheck`, and the Rust compiler that made that one; the system and the processor.

The checkers in Rust check the proofs about the checker in Vow, so a mistake in both of them could hide one in it. The gain is that a third
program, with written rules, looks at the same declarations.

## Beside the second checker

`crates/cli/tests/vcheck.rs` compares the two:

- all programs in `examples/` and parts of `std/`: nothing is refused;
- declarations of four programs, damaged at random as in `crates/recheck/tests/fuzz.rs`. What the third proves, the second has to accept;
- 45 attacks made by hand: universes, wrong motives, recursion without an end, types that contain functions from themselves, a proof that uses itself, names twice;
- damaged files, files with a depth of 40,000, and terms of 2^60 nodes in a small file.

Of 1,174 damaged declarations of the test in the CI 195 were accepted by both, 755 refused by both, and 218 not judged; 6 had other marks in an arm. In the long run (20 seeds, 207,737
damaged declarations: 35,566, 131,072, 40,247 and 852) the third accepted none that the second refuses, but for those marks.

Differences that remain:

- **Marks in arms.** The file says for each variable of an arm how it is owned, as the constructor does. The third checker takes what the constructor says. Damage to
  the copy is refused by the second only.
- **`ref` on a parameter that is copied.** The second checker takes a function type with `ref x: i64` for one with `x: i64`. The third one refuses.
- **`Type(0)` where `Own` is asked for.** The second takes `fn F() -> Own { i64 }`, [as it says](../LANGUAGE.md#71-linear-types). The third takes a type that may be copied only as an argument and where a term is checked
  against `Own` itself.

The second and the third of these make the third checker refuse what the second takes: 8 of the damaged declarations of the long run, and none of the library or the examples.

The comparison found one mistake: the rules allowed `let ref` for a value that is copied, and `ref` parameters of data types, which are `E2625` in the language. Nothing false followed from it. The rules say so now.

The 60 programs of `examples/` take the third checker 7 to 8 s together, from the file to the verdicts, and none more than 0.5 s. The second checker takes about 16 s for them, and judges all: that is how much longer
`vow check --no-cache` takes than with `--no-recheck`, on one thread. Both on the same busy machine with eight processors.

## The format

`vow core FILE -o OUT` writes the declarations of a program and of all that it imports, elaborated, in the order in which the second checker gets them.
Both checkers have accepted them then. Nothing in the file refers to another file. Numbers have the lowest byte first. `u32 n, X..` is a number and as many `X`.

| What | Bytes |
|---|---|
| file | `vow-core 1` and a line feed; `u32 n, name..`; `u32 n, declaration..` |
| name | `u32 n`, and the bytes. Elsewhere `name` is a `u32`, a place in this table |
| declaration | `u32` length of the rest, a byte for the kind, and what follows below |
| 0 data | name, params, sort, 0 or 1 and two `i64` (the ends of its numbers), `u32 n`, and for each constructor its name `T.c` and params |
| 1 function | name, bits (1 proc, 2 lends, 4 compile, 8 member, 16 export, 32 constant), ends (0 unsaid, 1 `ends`, 2 `forever`), params, type of the result, 0 or 1 and the measure, body |
| 2 group | `u32 n`, and functions without their kind |
| 3 axiom | name, type |
| 4 extern | name, 0 `fn` or 1 `proc`, 0 builtin or 1 import or 2 C, params, type of the result, whether it lends |
| 5 builtin type | name, params, sort |
| 9 too large | name. A declaration with more than 4,000,000 nodes is left out, and `vow core` says so |
| params | `u32 n`, and for each its mark, name and type |
| mark | 0 `ghost`, 1 copied, 2 linear, 3 `ref` |
| sort | 2 and `u32 level` for `Type`, 3 for `Own` |

Terms are a byte and their parts. Variables are numbers: 0 is the innermost.

| Byte | Term | Parts |
|---:|---|---|
| 0 | variable | `u32` |
| 1 | declaration or constructor | name |
| 2, 3 | `Type`, `Own` | `u32` level; nothing |
| 4, 5 | `Pi`, `fn` | mark, name, type of the parameter, result or body |
| 6 | call | function, argument |
| 7 | `let` | mark, name, 0 or 1 `ghost` with the next or 2 `spawn`, type, value, body |
| 8 | number | `i64` |
| 9, 10 | `Eq`, `refl` | type, left, right; type, value |
| 11 | `Eq.elim` | type, left, right, motive, proof, base |
| 12 | `match` | bits (1 `with h`, 2 borrows), name of `h`, value, its type, name and type of the motive, `u32 n`, and for each constructor in order: its name, `u32 n` marks and names, body |
| 13, 14 | text, floating-point number | `u32 n` and bytes; `u64` |
| 15 to 20 | `auto`, a loop, `continue`, `break`, a field, an argument that was left out | see `crates/core/src/written.rs`; the reader in Vow skips such a declaration by its length |
| 21 | not finished by the kernel | nothing |

A change of the format changes the number in the first line. A test in `crates/core` compares version 1 byte by byte.

## Where the language stood in the way

What cost time, as a list for whoever works on the language or on `auto`:

- **Two types for one thing.** A recursive type without `: Own` cannot exist when a program runs, and rules over linear terms are awkward. So there are `tt.Term` and `tt.Tree`, a function between them, and
  for each helper a second one with a lemma that both agree: most of `tree.vow` and `parts.vow`.
- **No lemma by induction over a large type.** `auto` does not find proofs over the 17 constructors of a term. The laws in `laws.vow` are written arm by arm.
- **No types with indices.** A derivation cannot be a type that says what it derives. It is a plain value and a function that checks it, and proofs pass both.
- **An equation is not used inside a call.** `auto` uses `Eq(Bool, ..)` everywhere. For `a == b` of another type it proves little about `f(a)`. The way out is a lemma with a variable in the
  place, or `match e with h`.
- **`match` on an owned value says nothing about facts that mention it**, unless it has `with h`.
- **`auto` finds less with more facts.** A `ghost let` too many brought it over its limit in the arm of a `match`. The proof had to be split.
- **No case split on a condition that `auto` could choose itself**, such as whether `v[n]` is the last element.
- **A group (`rec`) needs a measure.** Functions that call each other cannot recurse on parts of their argument. The test that a function ends is one function over terms and arms for that reason, and the checker has a
  parameter `depth`.
- **A spec cannot build a constructor from borrowed parts** (`E2552`), and a function value cannot use a borrowed variable (`E2509`). Both need a named function.
- **A `ghost` parameter cannot be matched in what runs** (`E2012`), also where the result is a proof.
- **`fn(x) => e` has no place for the type of its result**, so a function that takes one needs the types written out elsewhere.
- **`i64` wraps.** Each law on numbers of variables has bounds as conditions, for terms that nobody can build.
- **`derive (eq_true)` stops at 12 constructors.** The one for terms is written by hand.
- **A `fn` cannot give an `arc.Arc` back.** The checker copies terms instead of sharing them.

## How others did it

- [Lean4Lean](https://arxiv.org/abs/2403.14064) is a checker for Lean in Lean, for the whole language. Its authors proved parts of it right, found a mistake in the first kernel, and it takes 20 to 50 % longer than the
  one in C++. From there: a typing judgement that is apart from the program, and running on real libraries from the start.
- [MetaRocq](https://metarocq.github.io/) proves a checker for Rocq sound and complete. That evaluation ends is an axiom there, as Gödel's theorem demands, and the test that functions end is a parameter. Here the steps are counted,
  so the axiom is not needed and completeness is not claimed.
- [Candle](https://cakeml.org/candle/) is HOL Light on CakeML, proved down to the machine code in another system. That is what the way on leads to: the rules, a
  checker that follows them, and a compiler that keeps what it means.

## The way on

The sizes of today's parts are lines of Rust without comments and tests. The sizes in Vow are estimates. This step has about 1,100 lines of rules and terms, 3,800 of checker and proofs, and 930 of reader and program.

| Part | Today | In Vow | Better proved, or checked afterwards |
|---|---:|---:|---|
| arithmetic | 3,563 | 1,500 | checked afterwards: the solver writes down why, and a small program in Vow, with a proof, follows it |
| `decreases`, groups, types inside types | in `recheck` | 1,000 | proved, in this checker |
| linear values, `ref` | 1,331 | 3,000 | proved, in this checker |
| procs, loops, `ends` | in `recheck` | 2,500 | proved, in this checker |
| parser and elaboration | 17,128, and `kernel` 13,090 | 25,000 | checked afterwards: the core terms are checked, and statements are compared with the text |
| lowering | 13,921 | 20,000 | a proof would gain most here: a mistake changes what a program does, and only tests look for it |
| optimiser passes, code generators | 58,405 | not all | checked afterwards, as [`crates/validate`](validate.md) does with registers: one checker for many passes, which may stay in Rust |

Most to gain from Vow have the parts that decide: checkers, and the program that follows a certificate. Parts that only search or make things faster can stay as they are if something small checks what they make.

Step 2 should be arithmetic. The two checkers in Rust share `crates/arith`, so neither can find a mistake there, and `auto` is the reason for 3,698 of the declarations that are not judged.
It needs a format for the reason that the solver gives (a sum of the known inequalities that cannot be, and the cases), a version 2 of the file above that has it at each `auto`, and a checker
for it here. After that `decreases`, which mostly asks for the same inequalities, and then linear values.
