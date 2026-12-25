# Tools

What the `vow` command does around a program: a new package, tests that run again by themselves, measurements. The options of
`check`, `build`, `run`, `test`, `fmt` and the others are in [`LANGUAGE.md`](LANGUAGE.md), chapter 10. `vow COMMAND --help` prints
those of one command.

## A new package

```sh
vow new app              # a program, a library with a function, a test
vow new app --cli        # a tool for the command line: options, files, the standard input
vow new app --lib        # a library alone, with a test over many values
vow new app --server     # a web server that answers with JSON, and tests of its answers
vow new app --page       # a page written with std/ui.vow, and a server that sends it with its first view
```

Each checks, passes its tests and runs as it is. The last line that `vow new` prints says how to try it:

```text
$ vow new app --server
created package `app` in app/; try `vow run main.vow` there
```

| File | |
|---|---|
| `vow.pkg`, `vow.lock` | the name, the version and the dependencies ([`LANGUAGE.md`](LANGUAGE.md) 4.3) |
| `app.vow` | the library: what other files import |
| `main.vow` | the program; `--lib` has none |
| `tests.vow` | the tests, for `vow test` |
| `serve.vow`, `style.css` | only with `--page` |
| `.gitignore` | the cache, and what `vow build` writes |
| `AGENTS.md`, `CLAUDE.md` | ten rules for coding agents, and a line that leads Claude Code to them |

All of them are yours to change. `vow new` writes only into a directory that it makes itself.

## Again after each change

`vow check FILE --watch` and `vow test --watch` run the command, wait until a file changes, and run it again, until Ctrl-C. They look at
the `.vow` files, `vow.pkg` and `vow.lock` of the package, and at the files that the programs import from elsewhere. A change
while a round still runs ends that round.

A change costs what depends on it:

- `vow check` keeps each checked declaration in `.vow-cache`. One is checked again when it or something that it uses has changed.
- `vow test` runs a test again when something that it reaches has changed, and says so:

```text
$ vow test
ok   tests.vow: test.counts_lines
ok   tests.vow: test.reads_the_file (unchanged)
ran again: test.counts_lines: `app.count` changed
2 passed, 0 failed, 1 unchanged
```

A test that reads files, starts threads or can have a hash in its hands always runs, and the last lines say which and why. With
`--json` each test has `"why"` and `"because"`:

| `why` | |
|---|---|
| `unchanged` | it did not run: it passed, and nothing that it reaches has changed |
| `changed` | the declarations in `because` have |
| `new` | nothing is known of an earlier run |
| `failed` | it failed the last time |
| `conditions` | the compiler, the options or the limits are others |
| `always` | what is in `because` can make it end differently each time |
| `asked` | `--rerun`, `--no-cache`, `--replay` or `--schedules` asked for it |

The site of Vow is the largest package here: 3700 lines, 1770 declarations with those of the library, 26 tests, of which 9 read files. On a machine with
8 threads that had other work to do, medians of 5 runs of the first and 3 of the second:

| | `vow check build.vow` | `vow test tests.vow` |
|---|---|---|
| nothing in the cache | 2.3 s | 6.9 s |
| nothing changed | 0.7 s | 4.7 s, 9 tests run |
| one line in the body of a function | 0.9 s, 11 declarations checked | 4.8 s, 17 tests run |
| the signature of a function | 0.8 s, 11 declarations checked | 4.8 s, 17 tests run |

The rest of `vow check` is reading and parsing the files and what they import, and looking up each declaration. In `vow test` it is building
the tests that run, which share an executable for each file.

## Measurements

```vow
import "std/bench.vow";
import "std/sort.vow";
import "std/vec.vow";

proc mixed(n: i64) -> vec.Vec(i64) {
  loop (i: i64 = 0, x: i64 = 1, v: vec.Vec(i64) = vec.with_capacity(n)) -> vec.Vec(i64) {
    if i < n { continue(i + 1, x * 6364136223846793005 + 1, vec.push(v, x)) } else { break(v) }
  }
}

fn up(a: i64, b: i64) -> Bool { a <= b }

// The whole block is one round.
bench "make 1000 numbers" {
  let v = mixed(1000);
  let n = vec.len(v);
  vec.drop(v);
  n
}

// Only the second proc is measured. It gets a new vector each time.
bench "sort 1000 numbers" {
  bench.fresh(proc(i) => mixed(1000), proc(v) => vec.drop(sort.vec(v, up)));
}

// What stands around the call is not measured. `i` is the number of the round.
bench "add 1000 numbers" {
  let v = sort.vec(mixed(1000), up);
  bench.each(proc(i) => vec.fold(v, 0, fn(n, x) => n + x));
  vec.drop(v);
}

proc main() {}
```

```text
$ vow bench sort.vow
sort.vow
  make 1000 numbers  2.27 µs  ±19.6 % !  1.49 µs .. 5.85 µs  14.1k instructions
  sort 1000 numbers  18.5 µs  ±9.49 % !  15.7 µs .. 43.3 µs
  add 1000 numbers   90.3 ns  ±3.42 % !  76.9 ns .. 157 ns     505 instructions
! less exact than 1.00 %: the time was up (3.00 s for each); --seconds gives it more
```

`vow bench` runs the `bench` blocks of a file, without a file those of the package. The columns are the median time of a round, how far that can be off, the
times between which 80 % of the samples lie, and the instructions of a round. The last are there where the system lets a program count its own (on Linux
`perf_event_paranoid` is at most 2, and most virtual machines and containers have none), and not for `bench.fresh`, where they would include the preparation.

**How it measures.** A program is started again and again, since where its memory lies can change its speed more than all noise within one process. Each process
warms up for 20 ms and gives 20 samples of at least 2 ms. After five processes it stops as soon as the median is known to ±1 % (`--within 1`) with 95 % confidence,
and after 3 s (`--seconds 3`) in any case; a `!` then says that it is less exact. The interval comes from drawing processes and samples again at random
(a bootstrap). The value of a round is kept, so it is computed; a computation that is the same in every round may still be done once for all of them, which the output says.

**Before and after.** `--save DIR` keeps the results and the executables, and `--against DIR` runs those again, in turns with the new ones, a sample each. So
what happens to the machine happens to both, and a machine that is slower today changes nothing:

```text
$ vow bench sort.vow --save before
$ vow bench sort.vow --against before     # vec.new() in place of vec.with_capacity(n)
sort.vow
  make 1000 numbers  2.56 µs  ±6.91 % !  2.04 µs .. 4.85 µs  17.4k instructions
    slower by 41.8 % (+34.8 to +52.0 %); the saved one takes 1.80 µs, +23.3 % instructions
  sort 1000 numbers  19.3 µs  ±4.86 % !  16.4 µs .. 31.5 µs
    no verdict: between -2.08 and +9.02 %; the saved one takes 18.7 µs
  add 1000 numbers   93.8 ns  ±5.58 % !  78.9 ns .. 174 ns     505 instructions
    no verdict: between -4.16 and +6.45 %; the saved one takes 95.3 ns, +0.0 % instructions
```

Both outputs are from a machine with 8 threads that builds and tests ran on at the same time.

The verdict is `slower` or `faster` when 95 % of the interval is beyond 2 % and the processes agree, `the same` when all of it is within 2 %, and otherwise there is none: the noise is larger
than the difference. Exit status 1 when something is slower. `DIR` is one that `vow bench` made, or none yet. It has executables that `--against` runs, so use only your own.

**Whole programs.** `vow bench -- CMD -- CMD` runs commands in turns, their output thrown away, and compares each with the first:

```text
$ vow bench --seconds 2 -- ls /usr/bin -- ls -l /usr/bin
ls /usr/bin     7.07 ms  ±6.33 % !  6.14 ms .. 14.9 ms  5.41M instructions
  6.49 ms of all processors, 3.75 MiB
ls -l /usr/bin  34.2 ms  ±7.00 % !  28.9 ms .. 55.2 ms  20.8M instructions
  30.6 ms of all processors, 3.75 MiB
! less exact than 1.00 %: the time was up (2.00 s for each); --seconds gives it more
`ls -l /usr/bin` is 4.68 times slower (4.47 to 4.85) than `ls /usr/bin`
```

**`--json`** prints one document, which is also the file `bench.json` in the directory of `--save`: `{"format", "ok", "compiler", "target", "confidence", "within", "filtered", "benches":
[{"file", "name", "ok", "reason", "ns", "low", "high", "p10", "p90", "instructions", "cpu", "memory", "against": {"ns", "instructions", "verdict", "ratio", "low", "high"}, "notes", "samples"}],
"errors"}`. Times are in nanoseconds and memory in bytes, `samples` has a list for each process, `verdict` is `faster`, `slower`, `same` or `unclear`, and what is not known is `null`.
With programs there is `"among": [{"name", "than", "verdict", "ratio", "low", "high"}]`.

## What a program can do without

```text
$ vow lint
main.vow:3:8: warning[constant-condition]: `3 < n` is always true here
  |
3 |     if 3 < n { 1 } else { 2 }
  |        ^^^^^
main.vow:10:14: warning[needless-copy]: this copies `s` only to look at it: `s` itself does
   |
10 |   let copy = Str.clone(s);
   |              ^^^^^^^^^^^^
2 found; `vow lint --fix` takes care of 2
```

`vow lint` looks at the files, without files at those of the package here. They have to check. Exit status 1 when something is left.

| Rule | It finds | `--fix` |
|---|---|---|
| `unused-import` | an import that nothing in the file needs | removes it |
| `unused-variable` | a variable or a parameter that nothing uses | removes the `let`, or writes `_`; a parameter gets a `_` in front |
| `unused-declaration` | a declaration that nothing leads to from `main`, tests, benches, exports and what the package has for others | removes it |
| `ignored-failure` | `e;` where `e` can be a failure, as `?` knows them | |
| `no-effect` | `e;` that calls no proc and uses nothing up | removes it |
| `constant-condition` | the condition of an `if` that is always true, or never | leaves the branch that runs |
| `unneeded-fact` | a `ghost let` without which everything checks | removes it |
| `needless-copy` | `let c = T.clone(x)` that is only looked at and freed, while `x` is there | uses `x` |
| `allocates-in-loop` | a value that each round of a loop makes and frees, always the same | makes it once, before the loop |
| `could-be-fn` | a `proc` whose body is one of a `fn`; not of what a package has for others | writes `fn` |
| `unused-allow` | a comment that allows what nothing does | removes it |
| `unused-field` | a name in a pattern that nothing uses; only with `--rule` | writes `_` |
| `may-wrap` | `+`, `-` or `*` of `i64` that nothing shows to stay in range; only with `--rule` | |

`--rule NAME,NAME` looks only for these, and `--rule all` for all of them.

What is reported was tried: the change is made in a copy of the declaration, and both checkers accept it. A condition is always true when they accept a proof that the
other branch never runs. So a finding is no guess, but not all there is to find is found: `auto` has to see it.

`// lint: allow NAME, NAME: why` above a declaration, on a line or alone on the line before keeps what is meant like that. Before the first import, with an empty line
behind it, it counts for the whole file.

`--fix` changes the files, again and again until no change makes room for another. A file in the layout of `vow fmt` stays in it. If the files do not check
together with the changes, none is written.

`--json` prints `{"ok", "diagnostics", "findings": [{"rule", "message", "file", "line", "col", "end_line", "end_col", "notes", "fix"}], "fixed": [{"file", "fixes"}]}`. `fix` is `null` or
`{"title", "edits": [{"line", "col", "end_line", "end_col", "text"}]}`. When a file does not check, `diagnostics` has the errors as in `vow check --json`.

Trying takes time: 0.1 s for the file above, 2 s for `std/html.vow` with 1365 lines, and 48 s for `std/ui.vow` with 1219, where one long proc has conditions that `auto` needs seconds
for (a machine with 8 threads, half of which `vow lint` uses, that had other work to do).
