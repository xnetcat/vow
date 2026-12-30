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

The language also has [`f` equal to `fn(x) => f(x)`](../LANGUAGE.md#54-equality). The rules here do not, and nothing in `examples/` or `std/` that was tried asks for it.

It says of each declaration one of five things:

| Verdict | Meaning |
|---|---|
| `proved` | it follows the rules. Behind the name stands what it uses that is not proved: axioms, or a declaration that was not judged |
| `believed` | an axiom, a builtin, an `extern`: there is nothing to check but the type |
| `not judged` | its type is right, and something in its body is not in the part that the checker knows. Others may use it by its type |
| `out` | it is not judged at all, and what mentions it is not either |
| `refused` | it breaks a rule, or cannot be read. What mentions it is `out` |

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

Of its own 557 declarations it proves 316, and refuses none. Most of the others have linear values.

## What is proved

| File | What it has |
|---|---|
| `term.vow` | terms, with numbers for variables; shifting and substitution |
| `rules.vow` | the rules: `tt.steps`, `tt.equal` (equality by definition), `tt.holds` (typing), `tt.ends` (recursion), `tt.makes` (constructors), `tt.stands` (a declaration), `tt.right` (a program). 906 lines without comments, none of which runs |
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
- **Equality by definition keeps constructors apart**: `tt.apart` in `laws.vow`. If `tt.equal` relates two terms, and both are calls of constructors, numbers, universes, function types, calls of
  data types, equations or `refl`, then they are of the same kind, with the same constructor or number. This holds in every scope and for all terms, also those without a type.
  `tt.true_is_not_false` says it for a right program that has the first 30 declarations: no derivation of `tt.equal` relates `true` and `false`.
- **One use of `conv` does not lead to `Eq(Bool, true, false)`** from `Eq(Bool, true, true)`: `tt.one_conv`, for such a program and in every scope. It does not cover several uses with other types in between.
- **Nothing with a body stands between a data type and its last constructor**, and no other data type: `tt.only_constructors`. There are constructors, and declarations of which only the type is known, or nothing.
- **Laws of shifting and substitution**: shifting by nothing changes nothing, two shifts are one, a substitution undoes a shift, and a
  shift keeps a term in its scope.
- **The reader and the checker end on every input** and touch no memory that is not theirs, like each `fn` in Vow. The reader takes any bytes. `main`, which gets the file and prints, is a `proc`.

The proofs use nine laws of the library, which `vow check apps/vcheck/run.vow` lists: six on `vec.Vec`, two on `std.mem` and one on `Bytes`.

## What is not proved

- **That the rules are consistent.** No such system can prove its own consistency (Gödel's second theorem), if it is consistent. "Vow proves itself" can
  therefore only mean: this program follows these written rules. Whether they are good rules has to be judged by reading, by the attacks in the tests, and by a proof in a stronger system.
- **That a chain of equalities keeps constructors apart.** `tt.apart` is about one use of `tt.equal`, and `tt.one_conv` about one use of the typing rule `conv`. `conv` can be used many times, and each time goes on from the type before. So a proof of
  `Eq(Bool, true, false)` could go through types in between, if evaluation were not confluent. [Below](#why-evaluation-should-be-confluent) is an argument that it is, and no proof.
- **That types stay when a term computes**, that derivations survive a shift or a substitution, and that evaluation ends for every term that has a type. The checker does not
  need this for its proof, because it counts its steps. Nobody has shown it for these rules.
- **That everything right is accepted.** The checker gives up after 200,000 steps for a comparison, below a depth of 6,000, and with terms above 2^21 nodes. It says `not judged` then.
- **That the printed line is the verdict**, that the counts are right, and which declarations a proved one uses. That is ordinary code in `run.vow`.
- **That the reader reads what the compiler meant**, and that `vow core` writes what the kernel checked. Tests alone stand behind both. The reader decides
  what is not judged, but a mistake in it cannot make a declaration `proved` that breaks the rules: it can make it another declaration.
- **How ownership and marks of what runs work.** The rules know which variables may be used in what runs, and leave everything linear out.

### What the first version had wrong

A review of the first version found that its rules made `true` and `false` equal, and so everything followed from them. Vow proves that with `auto`, for two derivations. The checker accepted nothing false, because it never builds such derivations,
and the checkers in Rust do not have these rules. But "there is a derivation" said nothing.

`tt.equal` had a rule `then`: `a` and `b` are equal if both are equal to some `c`. Nothing was asked of `c`.

- **Arms outside of a `match`.** Let `c` be `(fn(x) => match true { x })(arms)`, with a variable where the arms belong. If the call is computed first, `c` gives what the arm for `true` says. If the `match` is computed first, it has no arm
  and gives `done`. So with arms that say `true`, and with arms that say `false`, the result was equal to `done`, and `true` to `false`.
- **Numbers of variables that wrap.** By `eta` the variable with the largest `i64` was equal to the one with the smallest, and each step of a call lowers the first by one. From there any two variables were equal, and then any two terms.

What is different now:

- There is no `then`. Two terms are equal if both compute to terms whose parts are equal. A path (`tt.Path`) goes forward only.
- There is no `eta`.
- What a step makes has to be a term (`tt.fine`): a height and a scope of at most 10^9, variables that the scope has, arms only in a `match` and with `done` at their end, and 0 to 1,000,000 fields. The same is asked of what
  a rule of typing puts together or brings in: the type of a call, of a `let`, of a `match` and of its arms, the type in `conv`, and each declaration.
- Two `fn` are equal only if the types of their parameters are, and if both or neither have `ghost`, and `ref`.

A second review found that the rules took a type that is not positive, which the language refuses (`E2010`). After `type D` with two constructors came `fn F() -> Type { (D) -> Bool }`, and then the constructor `D.mk(f: F)`. The rule for constructors looks
for `D` in the fields as they are written, and `F` does not show it. Nothing false is known to follow: a `match` on `D` had no right arms, because one of its constructors was missing. Now, as long as a data type lacks constructors, the next declaration
has to be one, or one of which only the type is known, or nothing (`tt.due`, `tt.Def.fills`).

These derivations are in `crates/cli/tests/vcheck/forged.txt`, written for the rules of today, with nine others. A test asks that `vow check` refuses each of the twelve. It also takes the condition on steps out of the rules, and then four of them are accepted,
and the condition on what follows a data type, and then two others are.

### Why evaluation should be confluent

This is an argument. It has not been checked by a program.

It is about the rules without the limit of 10^9, and with numbers of variables that have no largest one. With the limit, two terms that come from the same one may have no common term that is small enough. Without it there are more derivations, and each one of these rules is among them.
So if `true` and `false` are not equal there, they are not equal here.

It is enough to look at well-formed terms. Each term with a type is one, but for the limit, by induction on `tt.holds`: variables are in scope, arms are only in a `match`, end in `done` and are as many as the constructors, and no rule gives a type to `done` or
to arms alone. `conv` does not ask it of the type `b` that a term had before. It does not have to: `b` is a type that another rule gave, and each rule gives a well-formed one.

Two things are taken as the same: marks that `tt.alike` does not tell apart, and `match` with and without the bit that says that it borrows. No step looks at either, so the steps are the same ones.

Each step has a pattern on its left side in which no variable of the pattern is there twice, and at most one step fits at one place. Systems of such rules are confluent (Klop's orthogonal combinatory reduction systems). Rule by rule:

- **Calls of `fn`, and `let`** put a term for a variable. Nothing else is asked of the term. A variable of a `let` in scope is replaced by its value, always the same one.
- **`match` on a constructor** needs the constructor with exactly its number of arguments, and takes one arm. Arms are part of the `match` and no term can be put for them, so a substitution does not change which arm it is. Without an arm for it the
  `match` gives `done`, which is not a term in this place, so there is no step.
- **`match .. with h`** puts `refl(t, s)` for `h`, where `s` is what it matched on. A step in `s` before or after leads to the same term. `match` without `with h` may be read as one with an `h` that no arm uses (`extend`). That goes in one direction,
  and the step on a constructor gives the same term before it and after it.
- **`Eq.elim(A, a, b, P, refl(B, c), d)`** gives `d` and does not compare `a`, `b` and `c`. A comparison there would be a second use of the same variable. That the ends are equal is a matter of the typing rule.
- **Functions unfold** with all their arguments, and one that recurses only if the argument it recurses on is a complete constructor. That argument stays a constructor whatever is computed in it.
- **Arithmetic** needs two numbers. There is no rule for `a + 0` or `a - a`.
- **No rule goes by the type**: no two proofs are equal because they prove the same, and no two values of `Unit` because it has one.

The numbers of variables cannot wrap: each term that a rule makes or brings in has a height and a scope of at most 10^9, and a rule adds a few such numbers.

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
- twelve derivations made by hand that the rules must not allow, and `laws.vow`, which the program does not need;
- a declaration that cannot be read among others, and files with a name twice or a line feed in a name;
- damaged files, files with a depth of 40,000, and terms of 2^60 nodes in a small file.

Of 1,174 damaged declarations of the test in the CI 195 were accepted by both, 743 refused by both, and 230 not judged; 6 had other marks in an arm. In the long run (20 seeds, 207,745
damaged declarations: 35,536, 128,853, 42,466 and 852) the third accepted none that the second refuses, but for those marks. The other 38 only the second accepted.

Differences that remain:

- **Marks in arms.** The file says for each variable of an arm how it is owned, as the constructor does. The third checker takes what the constructor says. Damage to
  the copy is refused by the second only.
- **`ref` on a parameter that is copied.** The second checker takes a function type with `ref x: i64` for one with `x: i64`. The third one refuses. The rules allow `ref x: i64` in a function type by itself (`tt.fits`), which the language refuses in a declaration (`E2029`).
- **`Type(0)` where `Own` is asked for.** The second takes `fn F() -> Own { i64 }`, [as it says](../LANGUAGE.md#71-linear-types). The third takes a type that may be copied only as an argument and where a term is checked
  against `Own` itself.

- **Two `fn` that differ only in `ghost` or `ref` on a parameter** are equal for the second checker, as arguments of a type for example. For the third they are not.

The last three make the third checker refuse what the second takes: 38 of the damaged declarations of the long run, 30 of them by the last one, and none of the library or the examples.

The comparison found one mistake: the rules allowed `let ref` for a value that is copied, and `ref` parameters of data types, which are `E2625` in the language. Nothing false followed from it. The rules say so now.

The 60 programs of `examples/` take the third checker 6 to 11 s together, from the file to the verdicts, depending on what else runs, and none more than 0.5 s. The second checker takes about 16 s for them, and judges all: that is how much longer
`vow check --no-cache` takes than with `--no-recheck`, on one thread. Both on the same busy machine with eight processors.

## The format

`vow core FILE -o OUT` writes the declarations of a program and of all that it imports, elaborated, in the order in which the second checker gets them.
Both checkers have accepted them then. Nothing in the file refers to another file. Numbers have the lowest byte first. `u32 n, X..` is a number and as many `X`.

| What | Bytes |
|---|---|
| file | `vow-core 2` and a line feed; `u32 n, name..`; `u32 n, declaration..` |
| name | `u32 n`, and the bytes. The reader in Vow refuses a file with a name twice, or with a name that has a byte outside of `!` to `~`, or `:`. Elsewhere `name` is a `u32`, a place in this table |
| declaration | `u32` length of the rest, a byte for the kind, and what follows below |
| 0 data | name, params, sort, 0 or 1 and two `i64` (the ends of its numbers), `u32 n`, and for each constructor its name `T.c` and params |
| 1 function | name, bits (1 proc, 2 lends, 4 compile, 8 member, 16 export, 32 constant), ends (0 unsaid, 1 `ends`, 2 `forever`), params, type of the result, 0 or 1 and the measure, body |
| 2 group | `u32 n`, and functions without their kind |
| 3 axiom | name, type |
| 4 extern | name, 0 `fn` or 1 `proc`, 0 builtin or 1 import or 2 C, params, type of the result, whether it lends |
| 5 builtin type | name, params, sort |
| 9 too large | name. A declaration with more than 4,000,000 nodes and bytes of texts is left out, and `vow core` says so |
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
| 15 | `auto` | its reason |
| 16 to 20 | a loop, `continue`, `break`, a field, an argument that was left out | see `crates/core/src/written.rs`; the reader in Vow skips such a declaration by its length |
| 21 | not finished by the kernel | nothing |

The reason of an `auto` is what the second checker found (`crates/recheck/src/decide.rs`):

| Byte | The goal holds because | What follows |
|---:|---|---|
| 0 | this is not known: the second checker did not get here, or the declaration is a builtin | nothing |
| 1 | its two sides are equal by definition | nothing |
| 2 | it follows from the types of some variables, by arithmetic | the form in which types are read, `u32 n` and as many `u32` variables, `u32 n` and as many bytes of certificate |

The form is 0 for a type as it stands, 1 and 2 for a type that is computed but for some calls, 3 for the normal form. The certificate counts the variables from 1; 0 is the
opposite of the goal. Its steps are the table in `crates/recheck/src/certificate.rs`.

A change of the format changes the number in the first line. Version 1 had no reasons. A test in `crates/core` compares version 2 byte by byte.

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

The sizes of today's parts are lines of Rust without comments and tests. The sizes in Vow are estimates. This step has about 1,200 lines of rules and terms, 4,500 of checker and proofs, and 1,000 of reader and program.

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
