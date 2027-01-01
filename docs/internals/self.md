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
proved triangle
proved gauss
not judged main: uses io.print_i64
59 proved
36 proved, using axioms and functions without a body
10 proved, using what was not judged
86 believed: axioms, and functions and types without a body
37 not judged beyond their types
0 not judged at all
0 refused
```

`-q` prints only the counts and what is refused. The status is 0 if nothing is refused, 1 if something is, and 2 if the file cannot be read.

No part of `vow check` or `vow build` uses this checker. It is a first step, and a test of the second checker.

## What it knows

Universes, `Pi`, `fn`, calls, `let`, variables, declarations, numbers and the arithmetic of `i64` on them, [texts](#texts), `Eq`, `refl`, `Eq.elim`, data
types, `match` with and without `with h`, [linear values, `ref` and views](#ownership), `fn`s that recurse on parts of a parameter or have [a measure that falls](#recursion-on-a-measure), [`proc`s and loops](#procs-and-loops), equality by evaluation, and `auto` where both sides of the goal are
equal by definition or the file has a [plan](#plans) for it.

The language also has [`f` equal to `fn(x) => f(x)`](../LANGUAGE.md#54-equality). The rules here have it for the name of a function that does not recurse, which is equal to its body with its parameters as `fn`s (`tt.spelled`). They do not have it for
other terms, and nothing in `examples/` or `std/` that was tried asks for it.

It says of each declaration one of five things:

| Verdict | Meaning |
|---|---|
| `proved` | it follows the rules. Behind the name stands what it uses that is not proved: axioms, or a declaration that was not judged |
| `believed` | an axiom, a builtin, an `extern`: there is nothing to check but the type |
| `not judged` | its type is right, and something in its body is not in the part that the checker knows. Others may use it by its type |
| `out` | it is not judged at all, and what mentions it is not either |
| `refused` | it breaks a rule, or cannot be read. What mentions it says so behind its own verdict: `uses f, which was refused`. If nothing is left of it but its name, what mentions it is `out` |

Not judged are an `auto` with neither equal sides nor a plan, functions that call each other and have a measure, floating-point numbers, threads, and data types
that have themselves inside another type, such as a tree with a list of trees. The reason stands behind the name.

A `proc` is `proved` only if all that it says is judged, and why it ends is part of that. If its body follows the rules of typing and ownership, and it says `forever`, or ends for a measure that it shares with other procs, then it is `not judged`, and the reason names that claim. If the body breaks a rule, it is `refused` all the same.

On the 61 programs of `examples/`, each with all that it imports, together:

| | Before procs | Before measures | Before texts | Before step 20 of a plan | Now | Of these procs |
|---|---:|---:|---:|---:|---:|---:|
| proved | 16,639 | 16,978 | 17,001 | 20,224 | 20,304 | 778 |
| proved, using axioms and functions without a body | 11,646 | 13,537 | 16,805 | 15,254 | 17,028 | 6,282 |
| proved, using what was not judged | 2,950 | 7,110 | 6,475 | 8,023 | 6,716 | 4,050 |
| believed | 9,418 | 10,735 | 10,735 | 10,735 | 10,735 | 1,317 |
| not judged beyond their types | 5,424 | 10,881 | 8,225 | 5,005 | 4,458 | 737 |
| not judged at all | 13,363 | 199 | 199 | 199 | 199 | 70 |
| refused | 0 | 0 | 0 | 0 | 0 | 0 |

Of the 13,234 procs, 1,317 have no body. Of the other 11,917 the checker proves 11,110. Before [step 20](#plans) it proved 10,973, before it knew texts 9,046, and before it knew why the measure of a loop or of a proc falls 6,390. 737 have a body that is not judged:

| Why not | Procs |
|---|---:|
| an `auto` without a plan | 422 |
| it uses something that is not judged at all, or whose type is a name for one that is not | 177 |
| linear values: the rules of ownership do not say. Most of these procs hand a `proc(..) => ..` to another one | 79 |
| threads | 30 |
| `forever` | 10 |
| a group | 9 |
| floating-point numbers | 9 |
| `ends`, for a measure that it shares with others | 1 |

The library counts once for each program that imports it. Of the 4,458 in the table above there are 1,770 with `auto` and 2,106 that use something which was not judged. A declaration has only the first reason that is met.
Over `examples/`, 233 files of `std/` and 94 of `apps/` there are 84,709 procs: 68,534 are proved, 8,830 have no body, 6,895 are not judged beyond their types, and 450 are not judged at all. None is refused. Of what was proved before procs, `tt.size_right` of this checker is lost: it is about `tt.right`, which says more now and is too large for a plan.
390 of the 6,895 are procs of a group that ends for a measure, 354 of them in `std.sqlite`: `that it ends`.

`std.mem.load` and `std.mem.store` are not judged, once for each program: they have a type under `ref` that has to be computed first.
`io.print_i64` is a builtin that the compiler knows and no file declares, so the 14 declarations that use it are not judged.

A function that is not judged has its `f.unfold` left out, and what uses that is not judged either.

The file with the checker itself has 2,661 declarations, which are 3,190 with each constructor and each `f.unfold` counted. It proves 2,815 of them: 1,929 outright, 591 with axioms and 295 with something that was not judged. 156 are believed,
213 are not judged beyond their types, 124 of these for `auto`, and 6 are not judged at all.

## What is proved

| File | What it has |
|---|---|
| `term.vow` | terms, with numbers for variables; shifting and substitution |
| `rules.vow` | the rules: `tt.steps`, `tt.equal` (equality by definition), `tt.holds` (typing), `tt.ends` (recursion), `tt.makes` (constructors), `tt.stands` (a declaration), `tt.right` (a program). None of it runs |
| `acts.vow`, `ends.vow` | what the program asks of [statements](#procs-and-loops) and of why they end, with its proof |
| `uses.vow` | the rules of [ownership](#ownership): `tt.use` (what a term does with a variable) and `tt.owns` (whether it may). None of it runs |
| `once.vow` | what these rules promise. None of it runs |
| `owner.vow` | the program that decides them, with its proof |
| `tree.vow`, `env.vow`, `parts.vow` | terms and declarations as the program has them in memory, and that each helper computes what the rules say |
| `reduce.vow`, `same.vow`, `infer.vow`, `program.vow` | the checker, with its proofs |
| `facts.vow`, `defs.vow` | what a type says about numbers: a comparison, or an equation of numbers |
| `number.vow`, `row.vow`, `steps.vow` | sums of natural numbers, and what follows from them |
| `bits.vow` | how large `&`, shifts, quotients and remainders by a constant get |
| `share.vow` | what follows for quotients, shifts to the right and `&` from a number that is not below 0 |
| `certain.vow`, `plan.vow`, `follow.vow` | what a plan is, and that a goal with a plan holds |
| `again.vow` | the types that a function with a measure has in its own body, as the program has them in memory |
| `bytes.vow`, `certify.vow`, `learn.vow`, `grant.vow`, `obey.vow` | the program that follows a plan from the bytes in the file |
| `laws.vow` | laws about the rules |
| `read.vow`, `run.vow` | the reader of the format and the program |

To see what the claim is, read `term.vow`, `rules.vow` and `uses.vow` beside [Language](../LANGUAGE.md). Each rule names its section.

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
- **What a declaration does with what it owns follows the rules**: `tt.stands` asks for `tt.owned_well`, and `tt.Env.owns` says yes only if it holds. [Below](#ownership) stands what that promises.
- **What that means for one declaration**: `tt.each_stands` in `laws.vow`. Each declaration of a right program that is not left out stands after those before it.
- **A goal with a plan holds for all numbers**: `tt.follows_true` in `follow.vow`. Give each term that is not arithmetic any `i64`, and each condition that is not a comparison any truth value. If the facts
  hold for them, so does the goal, with arithmetic that wraps as in `i64`. `&`, shifts, `i64.div` and `i64.rem` have their own meaning there if the right side is a number in the program. A quotient by 0 counts as 0: the program needs a proof
  that there is none. The rule for `auto` asks for two sides that are equal by definition, or for such a plan (`tt.follows`). `tt.Env.argue` returns a plan only with a proof that it is one, whatever the bytes are.
- **Evaluation follows the rules**, and so does the test that a function ends and that a data type may exist.
- **Equality by definition keeps constructors apart**: `tt.apart` in `laws.vow`. If `tt.equal` relates two terms, and both are calls of constructors, numbers, texts, universes, function types, calls of
  data types, equations or `refl`, then they are of the same kind, with the same constructor or number. This holds in every scope and for all terms, also those without a type.
  `tt.true_is_not_false` says it for a right program that has the first 34 declarations: no derivation of `tt.equal` relates `true` and `false`.
- **One use of `conv` does not lead to `Eq(Bool, true, false)`** from `Eq(Bool, true, true)`: `tt.one_conv`, for such a program and in every scope. It does not cover several uses with other types in between.
- **Nothing with a body stands between a data type and its last constructor**, and no other data type: `tt.only_constructors`. There are constructors, and declarations of which only the type is known, or nothing.
- **Laws of shifting and substitution**: shifting by nothing changes nothing, two shifts are one, a substitution undoes a shift, and a
  shift keeps a term in its scope.
- **The reader and the checker end on every input** and touch no memory that is not theirs, like each `fn` in Vow. The reader takes any bytes. `main`, which gets the file and prints, is a `proc`.
  How much stack and memory they take is not proved. Limits keep the stack small: terms are at most 6,000 deep, a plan has at most 2,000 steps in a row and fewer far down in a term, and at most 96 plans stand in one another.
  Tests try each limit. A file can still name facts and terms that need more memory than there is, and then the program ends with an error and no verdict.
  A step of a plan can take as long as its terms are large, and the limits do not count that: 1,000 steps over a goal of 1.6 MB took 27 s.

The proofs use nine laws of the library, which `vow check apps/vcheck/run.vow` lists: six on `vec.Vec`, two on `std.mem` and one on `Bytes`.

### Recursion on a measure

[A `fn` with `decreases m`](../LANGUAGE.md#65-functions-and-recursion) ends if `m` is less at each call of itself, and not below 0. The rule in `rules.vow` (`tt.Def.falls`) says it with types. The body of `f : (x) -> R(x)` is checked with one more variable in scope,
which stands for `f`:

```text
rec : (y) -> (ghost _: m(y) < m(x)) -> (ghost _: 0 <= m(y)) -> R(y)
```

`f` itself is not in scope. So each call brings two proofs, wherever it stands: in an argument, a type, a proof, or a `fn` that is called later. Nothing has to look for calls. The file has the calls in this form, with an `auto` and its plan for each of the
two proofs.

A function with a measure never unfolds by evaluation, as in the language. Instead there is `f.unfold : (ghost x) -> Eq(R(x), f(x), b)`, where `b` is the body with `f` in the place of `rec` and without the proofs. It is a declaration of its own
(`tt.Def.unfold`), and stands if its type is this one for a function that stands before it. The reader makes both of one function in the file.

Why this is right: the numbers that are at least 0 have no chain that falls for ever, so the body gives one value for each `x`, by induction on `m(x)`, and this value satisfies the equation. If `m(x)` is not above 0 there is no `y` to call `rec` with. The body cannot
see which proof it hands over, because proofs are `ghost`. This is an argument in words; the rules are written, and not proved consistent.

### Procs and loops

The file has no statements. `a; b` is a `let`, a test is a `match`, and a call of a `proc` is a call ([5.5](../LANGUAGE.md#55-function-types-and-functions-as-arguments)). So a statement is a term here too, and the question is which type it has.

`proc(A)` is the type of a statement that gives an `A`. `proc` is the number 30 of the 34 declarations that are there before a program. The type of `proc f(x: A) -> R` is `(x: A) -> proc(R)`. Rules in `tt.holds`:

| Rule | What it says |
|---|---|
| `glob` | the name of a `proc` has its type only in the body of a `proc` |
| `app` | so has a call that gives a `proc(A)`, also one of a variable |
| `give` | if `b : A`, then `b : proc(A)`: a statement that does nothing. Only in the body of a `proc` |
| `then` | if `v : proc(A)`, and `y : proc(C)` in the scope with `x : A`, then `let x: A = v; y` has the type `proc(C)`. `y` knows of `x` its type and not its value, `C` may not name `x`, and `x` is not `ghost` |
| `case` with `acts` | a `match` with a motive `P`, whose arms are statements that give a `P`, has the type `proc(P)`. So the facts of a test are the ones that an `fn` has: `with h`, and a `match` on a `Bool` for `if` |
| `round` | a loop, below |

All of these hold only in the body of a `proc`, and not in a proof or a type inside of it (`tt.acting`). While such a body is judged, the `proc` itself is the last declaration in scope, with the mark `now`. So nothing in an `fn` is a statement, not even in a `proc(..) => ..` that it gives: `E2614`.

No other rule has a premise or a parameter with such a type: `tt.holds` refuses it for the variable of a `Pi`, an `fn` and a `let`, and for an argument. And `proc(A)` may stand only as what a function gives (`tt.in_place`). So no declaration can give it another name, such as `fn P() -> Type { proc(Str) }`.

There is no rule that takes an `A` out of a `proc(A)` but `then`, and that gives a `proc` again. So no value of a type without `proc`, no type and no proof depends on what a statement gives. Evaluation has no step for a `proc`. This is read off the rules, and no theorem.

A loop is the term `round(n, T, m, b)` with its first values as arguments. `T` is `(x1: A1) -> .. -> (xn: An) -> proc(R)`, the variables of the loop with their types, and conditions as `ghost` ones. `m` says [why it ends](#why-a-proc-ends). `b` is the body as a function of the variables, `continue` and `break` ([6.6](../LANGUAGE.md#66-loops)):

```text
b        : (x1: A1) -> .. -> (xn: An) -> (continue : T) -> (break : (r: R) -> proc(R)) -> proc(R)
```

So `continue(v1, .., vn)` is a call with arguments of the types of the variables, and a condition that does not hold again in the next round has no proof there. `tt.turns` asks that each path through the body ends with one of the two and that neither is anywhere else: not in an argument, a type, or an `fn`.
`R` stands outside of the variables. A loop without variables is written with one of the type `Unit`.

Each variable of a loop is settled like a parameter: an owned one is consumed on each path, by `continue` too, or the proc is refused. The rules of ownership have one new case for what a loop takes from outside. The body runs any number of times, so `taken` is `wrong` and `lent` is `held` until the loop is over (`tt.many_times`). A `ref` variable is a part of what its first value is a part of,
and `continue` may not give it a part of something else (`tt.strays`, `E2553`). A loop that gives a view is not judged: these rules do not say what its `break` lends.

#### Why a proc ends

A proc that says `ends` stands if all that its body names ends, if each loop in it says why it ends, and if the proc does not call itself, or does so on parts of one parameter (`tt.all_end`, `tt.ends`). `fn`s end, as there is no statement in one.

**A loop with a measure.** In `round(n, T, m, b)` the measure is `m = fn(x1, .., xn) => e`, a function of the variables. Then `continue` asks for one proof more, that the measure of the next round is less than that of this one:

```text
continue : (y1: A1) -> .. -> (yn: An) -> (ghost _: m(y1, .., yn) < m(x1, .., xn)) -> proc(R)
```

There is no test that looks for measures. The type of `continue` has one (`tt.goes`), and a `continue` whose measure does not fall has no proof there. Nothing is asked about 0: numbers are `i64`, and no chain of them falls for ever. A proc that is `ends by e` is judged as a `fn` with [a measure](#recursion-on-a-measure) is (`tt.Def.lasts`): its calls of itself are those of a variable that asks for two proofs, and all
that it names ends.

**A loop that takes a variable apart.** `m = int(p)` says that each round goes on with a part of what the variable number `p` is, such as the rest of a list. This is the same test as the one for a function that calls itself on parts of a parameter (`tt.taken_apart`).

**A loop that says nothing** has `m = own`. It is right, and no proc that says `ends` may contain it.

What a rule believes of a name or of a loop, and which rule makes it true:

| What is believed | Where | What makes it true |
|---|---|---|
| a `fn` ends | `tt.all_end`, by `tt.Def.ends` | no rule gives a statement a type in a `fn` (`tt.acting`), and the rules for functions ask that each recursion falls |
| a proc with a body says `ends`, and does | the same | the rule for `acts`, or for `lasts`, asked for it where the proc was declared |
| a proc that was not judged, or has no body, says so | the same | nothing. What uses it has that behind its name: `uses f, which was not judged`, or `uses axioms` |
| a builtin ends, but for `fun.call`, `fun.run`, `fun.drop` and `fun.drop_once` | the same | nothing, as above |
| a proc ends while its own body is judged | the same | not believed: its calls of itself are counted by `tt.ends`. If it has a measure, its name is in scope as that of a proc which does not say `ends`, and only the variable calls it |
| the measure of a loop falls | `tt.says_why` | the type of `continue`, in the rule `round` |
| a round takes the variable `p` apart | the same | `tt.goes_on_for`, in the rule `round` |

What is called without a name is a variable, and who gave it a value named it there, as in [5.12](../LANGUAGE.md#512-procs-that-end).

The file has the reason of each `auto` in these proofs, as for a `fn`: `vow core` writes what the second checker found. The checker in Vow proves each goal itself with it. With a wrong reason it does not find a proof, and then the proc is not judged.

`par let` and `spawn` are not judged: `threads`. Nor is a loop with more than 62 variables, as the program has a bit for each (`linear values`), or a statement that gives a type, such as `proc f(n: i64) -> Type`. `proc(A)` asks here for an `A` whose values are no types.

### Texts

`"abc"` is a term with its bytes (`tt.Term.text`), and its type is `Str`. Two texts are equal when all their bytes are. The call `Str.len` of one computes to the number of its bytes, and `Str.byte` of one with a number `i` to the byte there, if `0 <= i` and `i` is less than that.
Like the second checker, the rule does not look at the two proofs in that call: with a text and a number, `0 <= i && i < Str.len(s)` is a comparison of numbers that are known.

| What is believed | Where | What makes it true |
|---|---|---|
| a text has the type `Str`, the declaration number 31 | `tt.holds`, the rule `text` | `tt.next`: the number 31 of every program is `Str`, a builtin type whose values have an owner |
| the declarations 32 and 33 compute as `Str.len` and `Str.byte` do | `tt.unfolds`, by `tt.len_of` and `tt.byte_of` | the same: they are always these two, with these types. No rule looks at a name, and a file has no way to say that another function is one of them |
| the bytes of a text | the reader | nothing to believe: they are the text, as a number in the file is a number |

`Str`, `Str.len` and `Str.byte` are there before a program, like `i64.add`. The library declares them, so a file says them again. If it says what they are, the report has them as `believed` and the program gets no second one. If it says anything else of them, that declaration is `refused`.
That the compiled `Str.len` counts the bytes of a string is believed of the compiler, and no rule here says it.

Of a string that is no text in the program these rules only know the types of `Str.len` and `Str.byte`. What the library says of them are its axioms.

A text stands in the program, so nobody has to own it where something lent is asked for: `Str.len("abc")`. Where something owned is asked for, it is a new value (`tt.owns`). As a view it has no anchor ([7.5](../LANGUAGE.md#75-views)), so each function `-> ref Str` may give one.

### Ownership

The rules of [chapter 7](../LANGUAGE.md#7-ownership) stand in `uses.vow`, beside the rules of typing. Those only ask whether a variable is there when the program runs. A type stays what it is, and nothing splits a scope between the parts of a term.

`tt.use` looks at one variable at a time and says what a term does with it on all of its paths: `none`, `lent`, `held` until the call that is being put together has run, `taken`, `never` for a term that no path leaves, `wrong`, or `open` if these rules do not
say. `tt.settled` says which of these the mark of the variable allows. `tt.owns` asks that for each variable of a term, and for each call whether it may stand where it does. An `open` ends as `not judged`.

What it says of a type without computing it is `yes`, `no` or `unknown`: whether its values may be copied, and whether it may be a function type. `unknown` is `not judged`, too.

| Rule | Here |
|---|---|
| 7.2, 1 and 10: consumed exactly once on every path | `tt.stood`: where a variable stands to be consumed. `tt.settled`: an owned one is `taken` |
| 7.2, 2: borrowed as a `ref` argument, or by a `match` on what is borrowed | `tt.placed`, `tt.stood` |
| 7.2, 3: nothing after it was consumed | `tt.then` |
| 7.2, 4: not consumed by the call that borrows it | `held`, in `tt.passed` and `tt.then` |
| 7.2, 5: what is borrowed is never consumed | `tt.stood` for the role `part`, `tt.settled` |
| 7.2, 6: the fields of an owned value are owned, those of a borrowed one borrowed | `tt.fields_well`, `tt.among` |
| 7.2, 7: all arms consume the same | `tt.either` |
| 7.2, 8: loops | `tt.many_times`. Each variable of a loop is settled like a parameter |
| 7.2, 9: what a function value borrows | `tt.closure` and the role `holds`: only where it is named or passed on. `tt.whole`: a call without all its arguments holds nothing. `tt.may_lend`, `tt.gives_bare`, `tt.stays`: what comes back has no function in it. `tt.arg_well`, `tt.arm_well`, `tt.elim_well`: no function type for a type variable that could hide one. `tt.arrow_in`, `tt.simple` and `tt.complete` say of a type that it is no function type only if they see what it is: a data type, a builtin type, a parameter, a name of a data type. `par let` and `spawn` are left out |
| 7.3, 1: the root is borrowed for the whole call | `tt.passed` at a `view` |
| 7.3, 2: no part of a value after its owner is gone | `tt.is_part_of`, `tt.looked`, `tt.among`, and rule 7.2, 3 for the parts |
| 7.3, 3: a copy is nobody's | `tt.may_copy`, `tt.part_if` |
| 7.3, in core terms: which `match` only looks | `tt.look_well`, a part of the rule of typing for `match`. The file does not tell a constant from a function without parameters, so there both marks are taken |
| 7.5, 1: `-> ref(a)` | the mark `kept` of a parameter. `tt.lent_well`: the result has an owner |
| 7.5, 2: what a view is | `tt.comes`, `tt.assembles` |
| 7.5, 3: its anchors | `tt.shows` |
| 7.5, 4: a view with a name | `tt.part_if`, `tt.then`. That of a loop: `tt.At.role` at `vars`, `tt.strays` |
| 7.5, 5: no anchor leaves its scope | `out` in `tt.kept_well` and `tt.fields_well` |
| 7.5, 6: where a view may stand | `tt.stood`, `tt.comes` |

Marks belong to it. The marks in a file, on the variables of a `match` too, are compared with those that the constructor and the type of what is matched say. A function with `ref x: A` in its type may stand where one with `x: A` is asked for if values of `A` are seen to be copied (`tt.lent_alike`),
as in the second checker. Behind a `match` it may not: that has the type that is written at it.

`once.vow` says what the rules promise, without an axiom. `tt.trace` lists what happens to a variable on one path through a term, from left to right.

- `tt.settled_once`: if `tt.owns` lets an owned variable pass, then on every path that does not end in a `match` without arms the variable is consumed exactly once, and nothing looks at it after that. `tt.param_once` says it of a parameter.
- `tt.every_round`: what `tt.use` says of a loop is so for any number of rounds one after the other, whatever path each of them takes. So a loop that `tt.owns` lets pass consumes nothing from outside of it.
- `tt.settled_lent`: if `tt.owns` lets a borrowed variable pass, then on every path that does not end in a `match` without arms it is only looked at, and never consumed.

Both say nothing of a path that ends in a `match` without arms, not even of what comes before its end. The rules refuse `Str.drop(s); match x {}` for a borrowed `s`; the theorems do not.

Three programs that both this checker and the second one refuse, from the tests (`first(p)` is a part of `p`):

```text
fn f(b: Bool, s: Str) -> Unit { if b { Str.drop(s) } else { Unit.unit } }
fn f(s: Str) -> i64 { Str.drop(s); Str.len(s) }
fn f(p: Pair) -> i64 { let a = first(p); let pair(x, n, y) = p; Str.drop(x); Str.drop(y); Str.len(a) }
```

An evaluation for types and proofs does not know who owns what, so none of this is needed for `Eq` or `auto`. A linear variable may stand in a type, a proof or for a `ghost` parameter any number of times, and that is no use of it.

## What is not proved

- **That the rules are consistent.** No such system can prove its own consistency (Gödel's second theorem), if it is consistent. "Vow proves itself" can
  therefore only mean: this program follows these written rules. Whether they are good rules has to be judged by reading, by the attacks in the tests, and by a proof in a stronger system.
- **That a chain of equalities keeps constructors apart.** `tt.apart` is about one use of `tt.equal`, and `tt.one_conv` about one use of the typing rule `conv`. `conv` can be used many times, and each time goes on from the type before. So a proof of
  `Eq(Bool, true, false)` could go through types in between, if evaluation were not confluent. [Below](#why-evaluation-should-be-confluent) is an argument that it is, and no proof.
- **That types stay when a term computes**, that derivations survive a shift or a substitution, and that evaluation ends for every term that has a type. The checker does not
  need this for its proof, because it counts its steps. Nobody has shown it for these rules.
- **That arithmetic in the rules is the arithmetic of the program.** `tt.follows_true` is about `+%`, `-%`, `*%`, comparisons, `&`, shifts, quotients and remainders in Vow, and `tt.prim.compute` in the rules uses the same ones. That a type which says something true about all
  numbers has a proof is the rule for `auto` itself; no proof term is built from a plan.
- **That a term keeps its meaning when it is flattened.** `tt.follows_true` is about goals and facts after `tt.flatten` (`facts.vow`), which writes a `match` on a `Bool` as a plain `if`: without its motive, and without the equation of `with h` if no arm uses it.
  Numbers and the values of `let`s go through it as well as conditions.
- **That there is a plan for what the solver proves.** `crates/recheck` writes the plan, and nothing is proved of it. A wrong plan is not followed. Below stands for which goals there is none.
- **That everything right is accepted.** The checker gives up after 200,000 steps for a comparison, below a depth of 6,000, and with terms above 2^21 nodes. It says `not judged` then. So it does if the rules of ownership would take more than about 2 s for a function. An `f.unfold` that would be larger is left out as `too large`, and what uses it is not judged.
- **That the printed line is the verdict**, that the counts are right, and which declarations a proved one uses. That is ordinary code in `run.vow`.
- **That the reader reads what the compiler meant**, and that `vow core` writes what the kernel checked. Tests alone stand behind both. The reader decides
  what is not judged, but a mistake in it cannot make a declaration `proved` that breaks the rules: it can make it another declaration.
- **That no memory is used after it was freed, and that all of it is freed.** `once.vow` is about paths through one body, and there is no heap in it. For a statement about memory one needs what the functions without a body do, that a function which is called keeps what its
  type says, and what the compiler makes of it. That a view shows only what its anchors hold is [an argument](../LANGUAGE.md#75-views), not a proof.
- **That evaluation keeps the rules of ownership.** They are asked of a body as it is written.
- **That the paths of `tt.trace` are those of the machine.** It is written beside `tt.use`, with the order of evaluation of 7.3, and has to be read.
- **That a call lets go of what it borrowed.** In `tt.trace` every borrow ends with its call. A call that gives a function keeps what it was given, and so does one without all its arguments. That there is none of these is a rule (`tt.whole`, `tt.complete`, `tt.stays`), and no theorem:
  a version of it that was wrong had the same proofs, as [below](#what-the-rules-of-ownership-had-wrong).
- **That a proc that says `ends` does end.** The rule is written, and that it is enough is an argument: all that the body names ends, each round of a loop has a smaller number or a smaller value than the one before, and so has each call of itself. As a theorem it would need three things that are not here:
  - a step relation for statements, in which a builtin gives any value of its type. `tt.trace` has only finite paths and says nothing of it;
  - that a derivation stays one when values are put for the variables. The proof at a `continue` is about `x`, and a run has a number there. That is the law of substitution for `tt.holds`, for each of its rules;
  - that a closed proof of `a < b` means that `a` is less than `b`. This is as strong as that the rules are consistent, so no proof in Vow can give it. The theorem could only say: if no closed proof of `Eq(Bool, false, true)` exists, then such a proc ends.
- **What a proc does.** The rules say which type a statement has and who owns what. They say nothing of the order of effects, or of what is printed or written. That `round` is run as a loop is for the compiler.
- **What happens on a path that stops**, as said [above](#ownership).

### What the first version had wrong

A review of the first version found that its rules made `true` and `false` equal, and so everything followed from them. Vow proves that with `auto`, for two derivations. The checker accepted nothing false, because it never builds such derivations,
and the checkers in Rust do not have these rules. But "there is a derivation" said nothing.

`tt.equal` had a rule `then`: `a` and `b` are equal if both are equal to some `c`. Nothing was asked of `c`.

- **Arms outside of a `match`.** Let `c` be `(fn(x) => match true { x })(arms)`, with a variable where the arms belong. If the call is computed first, `c` gives what the arm for `true` says. If the `match` is computed first, it has no arm
  and gives `done`. So with arms that say `true`, and with arms that say `false`, the result was equal to `done`, and `true` to `false`.
- **Numbers of variables that wrap.** By `eta` the variable with the largest `i64` was equal to the one with the smallest, and each step of a call lowers the first by one. From there any two variables were equal, and then any two terms.

What is different now:

- There is no `then`. Two terms are equal if both compute to terms whose parts are equal. A path (`tt.Path`) goes forward only.
- There is no `eta` for variables. The name of a function that does not recurse computes to its body as `fn`s (`tt.spelled`), and nothing computes back.
- What a step makes has to be a term (`tt.fine`): a height and a scope of at most 10^9, variables that the scope has, arms only in a `match` and with `done` at their end, and 0 to 1,000,000 fields. The same is asked of what
  a rule of typing puts together or brings in: the type of a call, of a `let`, of a `match` and of its arms, the type in `conv`, and each declaration.
- Two `fn` are equal only if the types of their parameters are, and if both or neither have `ghost`, and `ref`.

A second review found that the rules took a type that is not positive, which the language refuses (`E2010`). After `type D` with two constructors came `fn F() -> Type { (D) -> Bool }`, and then the constructor `D.mk(f: F)`. The rule for constructors looks
for `D` in the fields as they are written, and `F` does not show it. Nothing false is known to follow: a `match` on `D` had no right arms, because one of its constructors was missing. Now, as long as a data type lacks constructors, the next declaration
has to be one, or one of which only the type is known, or nothing (`tt.due`, `tt.Def.fills`).

These derivations are in `crates/cli/tests/vcheck/forged.txt`, written for the rules of today, with others. A test asks that `vow check` refuses each of the 79. It also takes the condition on steps out of the rules, and then four of them are accepted,
the condition on what follows a data type, and then two others are, the condition that an `auto` whose sides are not equal has a plan, and then eight others are, the condition that `f.unfold` says what the body is, and then one other is,
the condition on ownership, and then six others are, and the one on types that differ in marks, and then one other is. Fifteen conditions on [statements and loops](#procs-and-loops) are changed one at a time in the same way: that no statement is in a proof and that none is in an `fn`, and of what this rests on the name of a `proc`, a call and a value as a statement; no `ghost` name for what a statement gives, no name for `proc(..)`, where `continue` and `break` stand, the two behind `ends`, what a loop says of its end, and what a proc with a measure may name.
Each time others are accepted, and exactly those that were written for it.

### What the rules of ownership had wrong

The comparison with the second checker found four mistakes before anybody used these rules. In each one the third checker said `proved` of what `crates/recheck` refuses, and the program is a test now.

- **A function that comes back.** `fn f(ref s: Str) -> (n: i64) -> i64 { fn(n) => Str.len(s) }`: the `fn` counted as one more parameter of `f`, and a parameter's body may borrow. Now `tt.At.params` counts the parameters that have a name.
- **A call without all its arguments** kept a function that borrows: the borrow ended with the call, and the result still had it. `tt.whole` asks for all arguments now.
- **`ref` on a parameter that is copied**, which the language refuses in a declaration (`E2029`): `tt.lends_well`.
- **Marks at a `match`.** With `(ref x: i64) -> i64` written at the `match`, its value was taken for an `(x: i64) -> i64`. Nothing false follows, since a number is lent as it is given, but the second checker asks for the same type there: `tt.until_case`. In proofs the checker took it before it knew ownership, too, and no long run had found it. Only the third seed of this one did.

A fifth was in the file and not in the rules. `vow core` wrote the mark of `ref(b)` over the one that `b` had, so a declaration with an owned `b`, which both checkers in Rust refuse, came out as another one, which is right. The parser makes no such declaration. It is written as one that lends from
nothing now, and is not judged.

A review of these rules then found six more, which random damage had not reached. In the first four the checker did not recognise a type and took that for a yes, and each of them let a function keep a `Str` and read it after `Str.drop`:

- **No function type**, said of a type that is headed by a lambda which is applied, `(fn(z: i64) => (n: i64) -> i64)(0)`, and of a name whose own type has to be computed, `fn F() -> K() { (n: i64) -> i64 }`. `tt.arrow_in` says so now only of what it sees to be something else.
- **Nothing owned in it**, said of a name: `fn G(T: Type) -> Type { (ref s: Str) -> T }`. `tt.simple` looks at what the name stands for.
- **The same in the motive of `Eq.elim`**, which asks `tt.simple` too.
- **All arguments given**, said of a call whose result has such a type. `tt.complete` asks whether that is seen to be no function type.
- **The mark at a `match` that says whether it only looks** was believed: `tt.look_well`.
- **`-> ref` with a result that has no owner**, as `i64`, was taken: `tt.lent_well`.

The damaged declarations of the test have such types now, too: in every third of them one type is an applied lambda, a name, or a name with a computed kind.

### What was wrong with procs and loops

- **A name for the type of a statement.** The first version took `fn P() -> Type { proc(Str) }`. Then `P()` is a type like any other for the rules that look for `proc(..)` as it is written, and a parameter or a field could have it. No proof of something false came of it, and the parser makes no such declaration. `tt.in_place` refuses it.
- **A loop that gives a view** was refused, also if it was right. The programs of the second checker about ownership showed it. It is not judged now.
- **A type whose own type has to be computed.** After `fn K() -> Type(1) { Type }` and `fn T() -> K() { i64 }` a proc with the result `T()` was refused, and a `fn` with a parameter `Box(T())` before there were procs here. The program did not compute `K()` to see that `T()` is a type that may be copied. It does now. The rules were right.
- **A `fn` that is a `proc`.** Every `fn` was taken to end, and no rule asked that one may not be a loop or give a `proc(..) => ..` that calls something. So with a file in which `fn g() -> proc(n: i64) -> i64 { proc(k: i64) => spin(k) }` stands, a `proc` could say `ends`, call what `g` gives and run for ever, and was `proved`. The compiler writes no such file,
  as the kernel refuses the `fn`. A review found it. Now a statement has a type only in the body of a `proc`.
- **A proc that gives a `proc(..) => value`** was refused, such as `proc adder(n: i64) -> proc(m: i64) -> i64 { proc(m: i64) => n +% m }`, and so was one whose result has a name for this type. The body of the inner one was not compared with a statement. The same review found it. A statement that gives a type was refused, too, and is not judged now.
- **A loop with more than 64 variables** could be refused, as the program took the mark of another variable. It is not judged now.
- **A proc in a field of a named type.** `let a = f(k)` was refused if `f` came out of a field of the type `F()`, with `fn F() -> Type { proc(n: i64) -> i64 }`. The program guesses from the written type of `f` whether the rule `then` or the one for a plain `let` is meant. Where that does not show, a wrong guess is `not judged` now.

The one about a type whose own type has to be computed and the last one came out when each type of the procs in the tests was hidden in three ways. Nothing in `examples/`, `std/` or `apps/` has these two.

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
- **The name of a function that does not recurse** gives its body with its parameters as `fn`s. Here two steps fit: a call with all its arguments can unfold at once, or the name first and then each `fn` with its argument. Both give the same term, so the first is a short form of the second and adds nothing.
- **Arithmetic** needs two numbers. There is no rule for `a + 0` or `a - a`. `i64.add_or_stop(a, b)` and `i64.add_exact(a, b, h)` give `i64.add(a, b)` for all `a` and `b`, and so on for `sub` and `mul`.
  They have no rule for numbers of their own, so one step fits there and no more.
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
- declarations of six programs, one of them about ownership and one about procs and loops, damaged at random as in `crates/recheck/tests/fuzz.rs`. What the third proves, the second has to accept;
- 9 functions with measures, damaged at random. Each keeps the reasons of the calls that it had, so it lies about why it ends. Of 1,164, 222 were accepted by both, 814 by neither and 128 only by the second;
- 16 functions with a measure and without an end: it stays, grows, falls below 0, wraps at the smallest number, is no number, or the call is in a function value, a proof, a type or the function's own type. Each is tried with every reason that a call in the test has.
  The second checker refuses them and the third proves none;
- the programs in the tests of the second checker about ownership (`crates/recheck/tests/own.rs`), which keep and break each rule of 7.2 to 7.5: of 564, 381 can be read in the test. The second refuses 198 of their declarations. The third refuses 129 of these, leaves 69 open and proves none.
  Of what the second takes it refuses none;
- 34 pairs of programs, one that breaks a rule of ownership and one next to it that keeps it: a value used twice, never, in one arm, after it was moved, while it is borrowed, given away though it is borrowed, returned though it is borrowed, a part that outlives the whole, a function that is called twice or
  dropped with an owned value in it, a `ghost` place taken for a use, a field left behind by `_`, and types behind computed types and type parameters. The first is refused by both, the second accepted by both;
- 98 pairs of procs and loops, made in the same way: a value from outside that a loop consumes, an owned variable that `continue` or `break` leaves behind, a `ref` variable that gets a part of something else, `continue` with an argument of another type, one too few or a condition that does not hold, `break` in an argument or an `fn`, a proc in a proof, a type or a `ghost` place,
  and `ends` on what does not end. Some of them are damaged core terms that the parser cannot make. The first of each pair is refused by both, the second accepted by both;
- each type in 31 procs, hidden in the same three ways as in the `fn`s below: 1,050 declarations. The second takes all of them, and the third proves 1,015 and refuses none;
- five procs that go on for ever, or give a `proc`, each once as it is and once written as an `fn`: the second and the third take the first and refuse the other. Of the damaged declarations one in twelve is a `proc` that became an `fn`, or the other way round;
- loops with 62, 63 and 70 variables, and statements that give a type: what the third does not know it does not refuse;
- a proc that says `forever`, once as it is and once with a result of another type: the first is `not judged` with its reason, the second refused;
- 21 pairs of procs that say they end: a measure that stays, wraps around, falls on one of two ways, is another variable or belongs to the loop inside, variables that change places, a round that takes nothing apart or puts it together again, a part of something outside, a proc that calls itself with the same measure, below 0, or in a `proc` that it gives away,
  a loop without a reason in one that has one, and a call of what does not end. The first of each pair is refused by the second checker, and by the third it is refused or has no reason for an `auto`. The second of each pair is proved;
- the first of each pair once more with every reason that a right one has, and with each of four variables as the one that is taken apart: none is proved;
- these right ones damaged 120 times each, with the reasons of what they were, an other measure and values of `continue` that change places among the changes. What the third proves, the second accepts;
- a proc that goes on for ever, says `ends` and is not judged for another reason, and a builtin that is believed to end: what calls them has them behind its name. Groups of procs with a measure, true and false: none is proved;
- a file with another version in its first line, and each byte that says why a loop ends, known or not;
- nine pairs with [a type that hides a function](#what-the-rules-of-ownership-had-wrong), and each type in a program of 20 declarations hidden in three ways, one at a time. Of the 771 declarations that this gives the second refuses 205, and the third proves none of these. It refuses none that the second takes;
- each mark that a variable of an arm can have, on ten kinds of fields: only the right one is accepted, by both;
- the other mark at each `match` of 13 functions, each on a value of another kind, and `-> ref` at three results without an owner: both refuse the same ones;
- functions of 1,000 lines that hand on a `Str`, with 400 owned fields, and with 1,000 views in each other: judged within the limit, or not at all;
- 45 attacks made by hand: universes, wrong motives, recursion without an end, types that contain functions from themselves, a proof that uses itself, names twice;
- small programs with one kind of step in each plan, and copies of their plans, most with changed bytes and 4,920 of them for the opposite of the goal: none of these is proved;
- bounds of `&`, shifts, quotients and remainders by 16 numbers, with the ends of `i64` among them. The plan for each true bound is tried on all six operations and on a bound that is wrong by one: 709 of these are false for some number, and none is proved;
- bounds by a number that is not below 0, for 11 numbers: the plans for 212 true ones are tried on all six operations, and for a number from -1 on. 911 of these are false for some number, and none is proved;
- 10 claims that step 20 must not allow, each false for some number. With one condition of the rule left out, the claims that it was for are taken;
- 79 derivations made by hand that the rules must not allow, and `laws.vow` and `once.vow`, which the program does not need;
- a declaration that cannot be read among others, and files with a name twice or a line feed in a name;
- damaged files, files with a depth of 40,000, and terms of 2^60 nodes in a small file.

Of 2,440 damaged declarations of the test 547 were accepted by both, 903 refused by both, and 990 not judged. In a long run (20 seeds, 408,432 damaged declarations: 87,511, 159,711 and 161,178) the third accepted none that the second refuses. The other 32 only the second accepted, four of them procs.

Differences that remain:

- **`Type(0)` where `Own` is asked for.** The second takes `fn F() -> Own { i64 }`, [as it says](../LANGUAGE.md#71-linear-types). The third takes a type that may be copied only as an argument and where a term is checked
  against `Own` itself, and not against a name of it.
- **Two `fn` that differ only in `ghost` or `ref` on a parameter** are equal for the second checker, as arguments of a type for example, or as what a loop gives. For the third they are not.

They make the third checker refuse what the second takes: 32 of the damaged declarations of the long run, and none of the library or the examples.

The comparison found one mistake in the rules of typing: they allowed `let ref` for a value that is copied, and `ref` parameters of data types, which are `E2625` in the language. Nothing false followed from it. The rules say so now.

The 61 programs of `examples/` take 19.4 s of processor time, one after the other. Before measures and texts it was 17.2 s, and 11.4 s before procs and loops: now it is 1.13 and 1.70 times as much. The versions were run in turn, three times each, on a machine that was doing other work too. The time goes into 15,000 bodies that were skipped before.
Three changes saved 7 % of it: the type of a call is filled in without a copy, of a list of facts only the one that is asked for is read, and the second half of a case split takes the list of the first one.

Before procs they took the third checker 7.3 s together, from the file to the verdicts, and 2.1 s before it knew ownership, one after the other on the same machine with nothing else running. That is 3.5 times as much. Of the 7.3 s, 1.0 s go into the declarations that it proved before, and 4.7 s into
the 10,254 that it proves now and did not judge then, which are larger. Typing takes 43 % of the time, following plans 32 %, ownership 12 %, reading 8 % and comparing types 4 %. The second checker takes about 15 s for the same programs, and judges all: that is how much longer
`vow check --no-cache` takes than with `--no-recheck`, on one thread. That was measured earlier, on the same machine while it was busy. The repairs after the review of the rules of ownership
changed neither the counts above nor the time: 8.0 s against 8.1 s for the version before, one after the other.

The rules of ownership walk through all that is behind each variable that somebody owns. For 1,000 lines of `let s1 = s0;` on a `Str` that took 38 s. `tt.Tree.toil` estimates the steps in one pass before the work, and above 20,000,000 the function is `not judged`: `too many steps`. That is at about 370 such lines. The longest that is
below it takes about 1.3 s, and nothing in `examples/`, `std/` or this checker is above it.

## The format

`vow core FILE -o OUT` writes the declarations of a program and of all that it imports, elaborated, in the order in which the second checker gets them.
Both checkers have accepted them then. Nothing in the file refers to another file. Numbers have the lowest byte first. `u32 n, X..` is a number and as many `X`.

| What | Bytes |
|---|---|
| file | `vow-core 5` and a line feed; `u32 n, name..`; `u32 n, declaration..` |
| name | `u32 n`, and the bytes. The reader in Vow refuses a file with a name twice, or with a name that has a byte outside of printable ASCII, or `:`. A space is allowed, as in `bench "fill 1000"`. Elsewhere `name` is a `u32`, a place in this table |
| declaration | `u32` length of the rest, a byte for the kind, and what follows below |
| 0 data | name, params, sort, 0 or 1 and two `i64` (the ends of the first field that has some, `DataDecl::ends`), `u32 n`, and for each constructor its name `T.c` and params |
| 1 function | name, bits (1 proc, 2 lends, 4 compile, 8 member, 16 export, 32 constant), ends (0 unsaid, 1 `ends`, 2 `forever`; with another number the declaration cannot be read), params, type of the result, 0, or 1 or 2 and the measure, body. With 2 the body has one more variable behind the parameters, which stands for the function: its calls are calls of the variable, with two more arguments behind the parameters, the reasons that [the measure](#recursion-on-a-measure) is less and at least 0. Members of a group have 1, and their calls as they stand |
| 2 group | `u32 n`, and functions without their kind |
| 3 axiom | name, type |
| 4 extern | name, 0 `fn` or 1 `proc`, 0 builtin or 1 import or 2 C, params, type of the result, whether it lends |
| 5 builtin type | name, params, sort |
| 9 too large | name. A declaration with more than 4,000,000 nodes and bytes of texts is left out, and `vow core` says so |
| params | `u32 n`, and for each its mark, name and type |
| mark | 0 `ghost`, 1 copied, 2 linear, 3 `ref`, and 4 for a `ref` parameter of a function that the arrow of its result names, `-> ref(a)` |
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
| 16 | a loop, which is [`round`](#procs-and-loops) in the rules | `u32 n`, at least 1, and for each variable its mark, name, type and first value; type of the result; why it ends; body. A loop without variables has one here, `_ : Unit = Unit.unit` |
| why a loop ends | 0: it does not say. 1: [the measure](#why-a-proc-ends). 2: a variable is taken apart. 3: `forever` | nothing; the measure, in the scope of the variables; `u32`, which one, 0 for the first; nothing |
| in the body of a loop | the variables `x1` to `xn`, `continue` and `break` are in scope, `break` innermost | `continue` and `break` are calls of these two. If the loop has a measure, `continue` has one argument more, an `auto` with its reason |
| 17 to 20 | `continue` and `break` outside of a loop, a field, an argument that was left out | see `crates/core/src/written.rs`. The reader in Vow skips a declaration with one of them by its length |
| 21 | not finished by the kernel | nothing |

The reason of an `auto` is what the second checker found (`crates/recheck/src/decide.rs`):

| Byte | The goal holds because | What follows |
|---:|---|---|
| 0 | this is not known: the second checker did not get here, saying it was too much work, or the declaration is a builtin | nothing |
| 1 | its two sides are equal by definition | nothing |
| 2 | it follows from the types of some variables, by arithmetic | the form in which types are read, `u32 n` and as many `u32` variables, `u32 n` and as many bytes of certificate |
| 3 | the same | the same, and then `u32 n` and as many bytes of [plan](#plans) |

If a goal has a plan only for what the types compute to, the file has a term in the place of the `auto`: `let ghost h1: F1 = x1; .. let g: G = auto; g`. `F1` is what the type of the variable `x1` computes to, and `G` what the goal does. Any checker of terms sees that the types are equal. If one `auto` in memory stands at several places that need other terms, the file has byte 0 for it.

The form is 0 for a type as it stands, 1 and 2 for a type that is computed but for some calls, 3 for the normal form. The certificate counts the variables from 1; 0 is the
opposite of the goal. Its steps are the table in `crates/recheck/src/certificate.rs`.

A change of the format changes the number in the first line. Version 1 had no reasons, version 2 no measures with 2, version 3 no mark 4, and version 4 did not say why a loop ends. Tests in `crates/core` compare version 5 byte by byte. `vcheck` reads version 5 alone. Of another one it says so, and that `vow core` has to write the file again, with exit status 2.

## Plans

A certificate speaks of types after some computing, and one step of it can be a long sum. A plan proves the same goal in smaller steps, from the types as they stand. The second checker makes it from a certificate
(`crates/recheck/src/question.rs` and `certificate/plan.rs`). It does not need it, and does not check it.

A plan starts with the opposite of the goal and the facts that it takes, and ends each branch with something that cannot be. A fact is a row: `left <= right`, `left = right`, or that both sides differ by a
multiple of 2^64. Each side has natural numbers for up to 11 terms, for 2^62, and one number more. A term counts with its value plus 2^63, so nothing is below 0.

| Bytes | What |
|---|---|
| `u8 n`, and for each `u8`, `u32` | the facts: 0 and a variable for what its type says, 1 and a variable of a `let` for its value |
| `u8 n`, and for each `u32` | the terms: which of the numbers in the goal and the facts, from left to right, arithmetic before its parts, constants left out |
| steps | below, each branch after the other |

| Byte | Step | Parts |
|---:|---|---|
| 0 | what the goal or a fact says | `u32`, 0 for the goal |
| 1 | the term is the sum, difference or product that it is written as, or differs by a multiple of 2^64 | `u8` term |
| 2 | the term is less than 2^64 | `u8` term |
| 3 | a row with nothing on the left | row |
| 4, 5 | 2^62 is this number; 2^64 is a multiple of 2^64 | nothing |
| 6 | `f` times a row and `g` times another | `i64 f`, `u32`, `u8` 1 if turned round, and the same for `g` |
| 7 | two sides that differ by a multiple of 2^64, and by less than it, are equal | three `u32` |
| 8 | a row divided by a number, rounded | `u32`, `i64` |
| 9 | ends: this row cannot be | `u32` |
| 10, 11 | ends: `true` is `false`; two facts are opposites | `u32`; `u32`, `u32` |
| 12, 13 | a fact is an `if` or `c == d` for two conditions: the first condition holds, or not; a fact is `x != y`: `x < y`, or `y < x` | `u32`, two plans |
| 14 | `left <= right`, or not | row, two plans |
| 15 | a condition in a fact holds, or not | `u32`, `u8 n` and as many bytes of the way to it, two plans |
| 16 | a fact says that `x + y`, `x - y` or `x * y` fits: it is at least the smallest `i64` (0), or at most the largest (1) | `u32`, `u8` 0 or 1 |
| 17 | a term is an `if`: its condition holds and it is the first arm, or not and it is the second | `u32` term, two plans |
| 18 | a fact says that a sum, difference or product does not fit: it is too small, or too large | `u32`, two plans |
| 19 | a term is `x & k`, a shift of `x` by `k`, or its quotient or remainder by `k`, for a number `k`; this follows: 0 the least number that it can be, 1 the largest one, 2 it is at least 0, since `x` is, 3 it is `x`, 4 `x / k` is less than `x` | `u8` term, `u8` which, and `u32`, `u32`, the facts that say what `x` is |
| 20 | `x` is not below 0, as a row says. This follows for `q = x / k`, or `x >> k` for `2^k`, signed or not: 0 `k q <= x`, 1 `x <= k q + (k - 1)`. This follows for `x & y`: 2 it is not below 0, 3 it is at most `x`; 4 and 5 are the same by `y`, which is not below 0 | `u8` term, `u8` which, `u32` the row |

A row is `u8 n`, and for each number `u8` place (0 for 2^62, 1 to 11 for a term, 12 for the number alone), `u8` side and `i64`. Rows are counted from the last one, which is 0.

In steps 16 and 18 the sum is the one without a wrap. A constant at the end of `i64` is a number of 2^62s.

Step 19 gives a new fact, which counts among the facts from there on. For `x & 255`, `x & 65535`, `x & 4294967295`, `x & 9223372036854775807` and `i64.shr_s(i64.shl(x, k), k)` with `k` 32, 48 or 56 it says that they are `x` if `x` is in the range.

Step 20 believes nothing of a name or of a number in the file. Its row has to be `0 <= x`, number by number, for the `x` of the term, and `tt.Share.fact_holds` in `share.vow` says that the new row holds then.
The row does not have to be a fact of the program: the writer splits on `0 <= x` with step 14 first, and ends the other side. `k` is a number in the program from 1 to 2^60, and a shift is one by 1 to 60. What is larger is not read.

There is no plan yet, and `not judged` is what the checker says, for 1,247 goals in `examples/`, 312 of them different:

| What is missing | Goals | Different ones |
|---|---:|---:|
| sums and comparisons alone. One that was looked at, the measure of the merge in `sort`, takes the writer more than the 1,500 steps that it has. A row has room for 11 terms | 430 | 122 |
| two numbers that are equal only because a call has another proof as an argument, as in `Bytes.to_str_byte`, `Str.to_bytes_get` and `vec.pop`. The solver takes such numbers as one, and these rules do not | 221 | 9 |
| sums with several `&`, shifts and quotients by a number | 248 | 85 |
| products of two unknown numbers | 164 | 54 |
| quotients by an unknown number | 76 | 23 |
| `i64.or` and `i64.xor` | 62 | 12 |
| a signed shift of a number that may be below 0, such as `(q - 1) >> 1 < m` for `0 <= q` | 46 | 7 |

They were sorted by what the goal looks like, and each is counted once. A plan also may not have more than 96 plans in one another.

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
- **A value is as large as its largest form.** Each word more in one constructor of `tt.Tree` makes every function that holds trees larger, and the frame of a function has at most 8,192 words (`E3012`). The group that infers types is close to it. A place in the file is one word in a type
  of its own (`tt.Spot`) for that reason.
- **A `fn` cannot give an `arc.Arc` back.** The checker copies terms instead of sharing them.

## How others did it

- [Lean4Lean](https://arxiv.org/abs/2403.14064) is a checker for Lean in Lean, for the whole language. Its authors proved parts of it right, found a mistake in the first kernel, and it takes 20 to 50 % longer than the
  one in C++. From there: a typing judgement that is apart from the program, and running on real libraries from the start.
- [MetaRocq](https://metarocq.github.io/) proves a checker for Rocq sound and complete. That evaluation ends is an axiom there, as Gödel's theorem demands, and the test that functions end is a parameter. Here the steps are counted,
  so the axiom is not needed and completeness is not claimed.
- [Candle](https://cakeml.org/candle/) is HOL Light on CakeML, proved down to the machine code in another system. That is what the way on leads to: the rules, a
  checker that follows them, and a compiler that keeps what it means.

## The way on

The sizes of today's parts are lines of Rust without comments and tests. The sizes in Vow are estimates. The first step had about 1,200 lines of rules and terms, 4,500 of checker and proofs, and 1,000 of reader and program.

| Part | Today | In Vow | Better proved, or checked afterwards |
|---|---:|---:|---|
| arithmetic | 4,872 | 10,097 lines are here, for most of it | checked afterwards: the solver writes down why, and a program in Vow, with a proof, follows it |
| groups with a measure, types inside types | in `recheck` | 1,000 | proved, in this checker |
| linear values, `ref` | 1,331 | 5,050 lines are here, but for loops and threads | proved, in this checker |
| procs, loops, `ends` | in `recheck` | 2,500 lines are here, but for groups and threads | proved, in this checker |
| parser and elaboration | 17,128, and `kernel` 13,090 | 25,000 | checked afterwards: the core terms are checked, and statements and bodies are compared with the text |
| lowering | 13,921 | 20,000 | a proof would gain most here: a mistake changes what a program does, and only tests look for it |
| optimiser passes, code generators | 58,405 | not all | checked afterwards, as [`crates/validate`](validate.md) does with registers: one checker for many passes, which may stay in Rust |

Most to gain from Vow have the parts that decide: checkers, and the program that follows a certificate. Parts that only search or make things faster can stay as they are if something small checks what they make.

Arithmetic, `decreases`, ownership, procs and loops are there for most of what `examples/` and `std/` ask for. By count, what comes next in `examples/` is an `auto` that has no plan, in 1,770 declarations. 2,106 use
one of these.

- **`auto` without a plan**: [sorted above](#plans). Two calls that differ only in a proof need a rule. The sums need a better writer, which nobody has to trust.
- **`par let` and `spawn`** are marks on a `let`: two branches are joined like the arguments of one call, with `held` for all that they borrow.
- **A `proc(..) => ..` as an argument**: for 41 or more of the 79 procs with linear values in `examples/`, such as `chan.drop` and `net.lookup_until`, `tt.owns` ends in `unknown`. Why has not been looked at.
- **A loop that gives a view** needs a rule for what its `break` lends: what `tt.comes` says of each `break`, with the `ref` variables standing for their first values.
- **`io.print_i64`** can be one more of the first declarations.

What was learned with procs and loops:

- `continue` as a variable with the type of the loop needs no rule of its own for its arguments, the conditions and the mark of each: the rule for calls has them.
- `continue` and `break` do not give `never` in the rules of ownership. They end the round, and an owned value of the body that is left at a `continue` is lost. So both are calls whose result is the result, and a path through them has to consume all that a path of a function has to.
- The kernel makes a variable of the loop from an owned value that only a `break` consumes, so `break(eat(s))` is right for an `s` from outside, and comes here as `continue(.., s)` on the other paths.
- A condition that a claim needs, such as that a proc ends, is best kept apart from the typing: a proc can then be judged for all but this, and a mistake in it still be found.
- The frames of `infer.vow` have no room for more parameters in the group that infers types. New forms belong into functions of their own.

A group with a measure needs one variable for each member in the body of each, with the measure of the member that is called against the measure of the one that calls. No `fn` of `examples/` or `std/` waits for that alone; 5 functions of
`apps/vcheck` do.
