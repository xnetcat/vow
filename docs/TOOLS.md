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
created package `app` in app/; try `vow test` and `vow run main.vow` there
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
- `vow test` runs a test again when something that it reaches has changed, and says so. In the project of `vow new app --cli`, after a change
  in the body of `app.count_file`, which one test calls:

```text
$ vow test
ok   tests.vow: test.counts_lines (unchanged)
ok   tests.vow: test.reads_the_file
ran again: test.reads_the_file: `app.count_file` changed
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
| `always` | what is in `because` can make it end differently each time: a word of `vow effects`, `hashes`, or `system` |
| `asked` | `--rerun`, `--no-cache`, `--replay` or `--schedules` asked for it |

Measured on 26 December 2026 on the site of Vow, the largest package here, then 3700 lines, 1770 declarations with those of the library and 26 tests, of which 9 read files. On a machine with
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
    if i < n { continue(i + 1, x *% 6364136223846793005 +% 1, vec.push(v, x)) } else { break(v) }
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
  bench.each(proc(i) => vec.fold(v, 0, fn(n, x) => n +% x));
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
and after 3 s (`--seconds 3`) in any case; a `!` then says that it is less exact. A comparison that is still open after five processes gets up to eight, so that
one that the system held up does not decide. The interval comes from drawing processes and samples again at random
(a bootstrap). The value of a round is kept, so it is computed; a computation that is the same in every round may still be done once for all of them. The output says so when a round costs no
more than an empty one, which `vow bench` measures beside it.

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
ls /usr/bin     5.30 ms  ±2.29 % !  4.62 ms .. 6.77 ms
  4.89 ms of all processors, 2.94 MiB
ls -l /usr/bin  22.9 ms  ±2.16 % !  21.0 ms .. 26.5 ms
  22.5 ms of all processors, 3.30 MiB
! less exact than 1.00 %: the time was up (2.00 s for each); --seconds gives it more
`ls -l /usr/bin` is 4.40 times slower (4.21 to 4.49) than `ls /usr/bin`
```

The memory is the most that the program had at one time. On Linux each program runs once more for that, without being timed, and what it starts itself does not count.

**`--json`** prints one document, which is also the file `bench.json` in the directory of `--save`: `{"format", "ok", "compiler", "target", "confidence", "within", "filtered", "benches":
[{"file", "name", "ok", "reason", "ns", "low", "high", "p10", "p90", "instructions", "cpu", "memory", "against": {"ns", "instructions", "verdict", "ratio", "low", "high"}, "notes", "samples"}],
"errors"}`. Times are in nanoseconds and memory in bytes, `samples` has a list for each process, `verdict` is `faster`, `slower`, `same` or `unclear`, and what is not known is `null`.
With programs there is `"among": [{"name", "than", "verdict", "ratio", "low", "high"}]`.

## Documentation

`vow doc` writes pages about the package here: a page for each file that has something for others, which is each without a `main` and without tests. `vow doc FILE...`
does it for some files, `vow doc std/vec.vow` for a module of the library, and `vow doc std` for all of it. The files have to check.

````vow
// Lengths in whole millimetres.

// Two times `x`.
//
// ```vow
// geom.twice(4) == 8
// ```
fn geom.twice(x: i64) -> i64 { x + x }

// Doubling is adding.
fn geom.twice_add(ghost x: i64) -> Eq(i64, geom.twice(x), x + x) { refl(i64, x + x) }
````

```text
$ vow doc
2 declarations in 1 files, 0 of them without a comment; 1 example was tried
wrote doc/index.html
```

A declaration has its signature, in which each name of these files is a link, the comment above it, and what the compiler knows:

- **Laws**: the functions whose result is an equation or a condition about it, such as `geom.twice_add` for `geom.twice`, with what they say.
- **What it assumes**: the axioms that it needs, itself or through others, and the laws of what is built into the language, such as that a length is not negative.
- **What it reaches**, for a `proc`: files, the network, the clock and so on, as `vow effects` has it.
- **`derive`**: the functions that it wrote for a type.

The comment at the top of a file, with an empty line behind it, is about the file. Comments can have paragraphs, lists (`- `), headings (`# `), blocks between lines of three backquotes, and code between
backquotes, which is a link when it is the name of a declaration.

A block that begins with ```` ```vow ```` is an example, and `vow doc` tries it. It is what stands in a test: it ends with a `Bool` that has to be true. The declarations of its file are there, and it can begin with other imports. With
declarations in it, it is a program of its own; it has to check, its `main` runs, and a block ```` ```text ```` behind it is what it prints. An example that does not hold is [`E5101`](LANGUAGE.md#11-diagnostics) at its place in the
comment, and nothing is written. `vow doc --check` only checks and tries, for a CI job.

An example is run only if it does nothing outside of its own process: it can print, read a clock, start threads. One that reaches files, the network, the environment, other programs or C
([the words of `vow effects`](LANGUAGE.md#44-what-a-program-reaches)), or that rests on an `axiom` of the project, is checked and not run, so that whoever makes the pages of a strange project runs nothing that touches
their files:

```text
$ vow doc notes.vow --check
2 declarations in 1 files, 0 of them without a comment; 1 example was tried; 1 was only checked, because it reaches write-files: `--run-examples` runs it, too
```

`vow doc --run-examples` runs all of them, with your rights. [What is trusted](TRUST.md#which-commands-run-a-program) lists the commands that run what is in a project.

The pages work from a disk and load nothing from elsewhere; `/` goes to the search. `--markdown` writes Markdown. `-o DIR` names another directory than `doc`. What an earlier run wrote is replaced, and a directory with other files is left alone.
`--json` also prints `{"ok", "title", "examples", "examples_not_run": [{"file", "line", "reaches"}], "modules": [{"name", "file", "comment", "declarations": [{"name", "kind", "line", "signature", "comment", "derived", "laws", "axioms", "built_in_laws", "reaches"}]}]}`;
`kind` is `type`, `fn`, `proc`, `law`, `axiom` or `service`.

## Where the time goes

```text
$ vow profile words.vow
done
248 samples in 0.32 s; its exit status is 3
  itself with all  function
  41.5 %   41.5 %  words     words.vow:10
  35.9 %   36.7 %  mixed     words.vow:4
  21.8 %   21.8 %  fib       words.vow:33
   0.8 %    0.8 %  rt.flush
   0.0 %  100.0 %  main      words.vow:35
   0.0 %   36.7 %  filling   words.vow:22
wrote words.profile.html
```

`vow profile FILE` runs the program and looks up to a thousand times a second at which functions it is in. "With all" counts the functions that it calls, too. The page
has a flame graph: each function lies under the one that called it, as wide as its share. It is one file that loads nothing from elsewhere. `-o` says where it goes.

`--seconds S` stops a program that does not end by itself. Ctrl-C does it as well, and the profile is still written. What follows `--` are arguments for the program. The table goes to the standard error,
where the output of the program is not. The exit status is 0 whatever that of the program is, 1 when it does not check.

It needs no other tool and no rights, and runs on Linux on x86-64. A program that waits is not sampled: the shares are of the time in which it runs. Of a stack, the innermost 400 calls are followed; above them stands `(deeper)`.
Time in a library of C is `(C)`, under the function that called it, and time in the runtime of Vow outside of any function is `(runtime)`.

The program is optimised as by `vow build`, with one difference: a function of yours that calls others of yours, or has a loop, stays a function. Small ones, and most of the library,
become a part of those that call them, and so does their time. A function that ends with a call of another one is not above it on the stack, since it is done by then. `--no-opt` shows every function,
of a program that is several times slower and may spend its time elsewhere.

`--heap` counts allocations and not time:

```text
$ vow profile words.vow --heap
done
3030629 allocations in 9.02 s, 151 MB together; its exit status is 3
 allocations     bytes  with all  function
     3000000    143 MB    143 MB  Str.from_i64
       18000   6624 KB   6624 KB  Vec.alloc.8
       12628    606 KB    606 KB  Str.concat
           1      32 B    151 MB  main           words.vow:35
           0       0 B    144 MB  words          words.vow:10
..
```

Every allocation is counted, with the size of its block. The program is built without optimisation for it, so allocations that the optimiser removes are there, too. A `Str` or `Vec` that grows
in the block it has does not allocate. Memory that was freed is not taken off.

`--json` prints `{"ok", "diagnostics", "file", "kind", "seconds", "status", "end", "times", "in_system", "period_ns", "page", "functions": [{"name", "file", "line", "self", "total"}], "stacks": [{"frames", "times"}]}`.
`kind` is `time` or `heap`, `times` the number of samples or allocations, `frames` has places in `functions`, the outermost call first, and `status` is `null` when the program did not end by itself.
With `--heap` there are `bytes`, `self_bytes` and `total_bytes`. The output of the program then goes to the standard error.

## Symbols for `perf` and `gdb`

`vow build FILE --symbols` puts a table of the functions behind the program, and DWARF tables that give each function the line of its declaration. The program itself is the same, byte for byte, as without. It
is for the targets `linux-x86_64` and `linux-arm64`.

```text
$ vow build words.vow --symbols -o words
$ perf record ./words && perf report --stdio
    59.47%  words    words              [.] main
    38.30%  words    words              [.] fib
$ addr2line -f -e words 0x401b30
fib
words.vow:33
```

There are no lines for single expressions, and no names of variables.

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

`vow lint` looks at the files, without files at those of the package here. They have to check. Exit status 1 when something is left, or when a file was left out because it
takes too much work.

| Rule | It finds | `--fix` |
|---|---|---|
| `unused-import` | an import that nothing in the file needs | removes it; in a file without `main` and tests only with `--rule unused-import`, because who imports that file has its imports, too |
| `unused-variable` | a variable or a parameter that nothing uses | removes the `let`, or writes `_`; a parameter gets a `_` in front, also where a call names it |
| `unused-declaration` | a declaration that nothing leads to from `main`, tests, benches, exports and what the package has for others. `T.gen` counts as used when `vow test` needs it for a parameter of the type `T`, and `f.says` when `f` is | removes it with the comment above it and what else only uses it; when something else stands on its line, it goes alone |
| `ignored-failure` | `e;` where `e` can be a failure, as `?` knows them | |
| `no-effect` | `e;` that calls no proc and uses nothing up | removes it |
| `constant-condition` | the condition of an `if` that is always true, or never; not one that names a constant | leaves the branch that runs |
| `unneeded-fact` | a `ghost let` without which everything checks | removes it |
| `needless-copy` | `let c = T.clone(x)` that is only looked at and freed, while `x` is there | uses `x` |
| `allocates-in-loop` | a value that each round of a loop makes and frees, always the same | makes it once, before the loop |
| `could-be-fn` | a `proc` whose body is one of a `fn`; not of what a package has for others | writes `fn` |
| `unused-allow` | a comment that allows what nothing does | removes it |
| `unused-field` | a name in a pattern that nothing uses; only with `--rule` | writes `_` |
| `condition-may-wrap` | `+`, `-` or `*` in the condition of a type that wraps around for some values, so that the condition holds for them (docs/LANGUAGE.md 5.13) | |
| `may-wrap` | `+`, `-` or `*` of `i64` in a program that nothing shows to fit: it ends the program then, or wraps around with `overflow wrap`; only with `--rule` | |

`--rule NAME,NAME` looks only for these, and `--rule all` for all of them.

What is reported was tried: the change is made in a copy of the declaration, and both checkers accept it. A condition is always true when they accept a proof that the
other branch never runs. So a finding is no guess, but not all there is to find is found: `auto` has to see it.

`// lint: allow NAME, NAME: why` above a declaration, on a line or alone on the line before keeps what is meant like that. Before the first import, with an empty line
behind it, it counts for the whole file.

`--fix` changes the files, again and again until no change makes room for another. A file in the layout of `vow fmt` stays in it. If the files do not check
together with the changes, or one of them cannot be written, none is.

A fix is only offered when the program does the same after it. The kernel has every declaration as a term in which variables are places and not names. Both
terms, before and after, are brought into one form, without proofs and with every value without an effect written out where it is used, and have to be equal. For
a copy that goes, the original has to have the same value; for an `if` that goes, the checkers have accepted that its condition is always the same.

A value can also end the program: a sum, a difference or a product that nothing shows to fit ([LANGUAGE.md](LANGUAGE.md) 5.13), also one in a `fn` that is called or
passed on. No fix takes such a value out, moves it, or takes out a condition with one. The finding stays, and says so; an unused variable is still replaced by
`_`. Where the numbers are bounded, as with `where n in 0..100`, the sum cannot end the program, and the fix is there. A loop and a call of a proc always stay.
That a program needs less memory after a fix, or less of the stack, does not count as a difference.

Every comment stays, and in its order, but for those of a declaration that is removed. When a fix would take one away, as in `let _ = // why` with the value on the next
line, it is not made, and the finding stays and says so. And `vow test` has to make the same of the tests after a fix, also of those in other files that are looked at.

When a file that is not looked at imports one that is, what the fix would change for it is reported and stays: declarations that nothing uses, imports, a
`proc` that could be a `fn`, names of parameters. `vow lint` looks for such files in the package, or without one in the same directory and those in it. If they
cannot be read, or there are more than 5000 entries or 32 MiB of text, it is the same. `--rule` with the name of the rule makes these fixes, too. A file somewhere else is not found:
when there is no package, the file has no `main`, and a fix changed something that such a file can use, a line says that.

`--json` prints `{"ok", "diagnostics", "findings": [{"rule", "message", "file", "line", "col", "end_line", "end_col", "notes", "fix"}], "fixed": [{"file", "fixes"}], "left_out": [..]}`. `fix` is `null` or
`{"title", "edits": [{"line", "col", "end_line", "end_col", "text"}]}`. When a file does not check, `diagnostics` has the errors as in `vow check --json`.

A file whose trials take more than a fixed amount of work is left out. Nothing is known about it then, so the command fails with status 1 and `"ok": false`: a line on the
standard error names the file (`left_out` with `--json`), and the last line counts them. An editor gives a quarter of that work, for it asks again after every change. Such a file has long procs with many places to look at.

Trying takes time. On 26 December 2026 it took 0.1 s for the file above, 2 s for `std/html.vow`, then 1365 lines, and 48 s for `std/ui.vow`, then 1219, where one long proc has conditions that `auto` needs seconds
for (a machine with 8 threads, half of which `vow lint` uses, that had other work to do).

## A program from an address

```sh
vow run https://example.org/count.vow -- notes.txt
```

`vow run` and `vow check` take the address of a program of one file, which may import the library and nothing else. It is checked and built
like any other. Before it starts, a line on the standard error says what it can reach, in the words of `vow effects`:

```text
vow: https://example.org/count.vow (SHA-256 5d1e..) reaches: read-files arguments output
```

With `#sha256=` and the digest behind the address, a file that is another one is refused. An address begins with `https://`, also after a
redirection; `http://` is for this machine alone. `curl` does the download. A program has at most 16 MiB and two minutes to come. It is never a file here, belongs to no
package, and an import of anything but `std/` is [`E5102`](LANGUAGE.md#11-diagnostics). Nothing is kept, also no proofs: the next run gets the program and checks it again.

## The newest release

`vow update` gets the newest release for this system, compares the archive with its line in `SHA256SUMS`, starts the new `vow` once, and puts it in the place
of the one that runs. The tools of `apps/` that an installer put beside it are renewed as well ([`INSTALL.md`](INSTALL.md)). `vow update --check` changes nothing and exits with 1 when there is a newer `vow`; it does not look at the tools. No other command asks for releases.

It needs `curl` and `tar`. The new file has the permissions of the old one. An update that was killed leaves the old `vow` as it was; what else it left goes with the next update.
Windows does not remove a program that runs, so there the old one stays beside the new one as `.vow.NUMBER.vow.exe.old` until the next update. An update that is killed
in the moment between the two names leaves only that one: give it the name `vow.exe` again.

The sums come from the same place as the archive: they find a broken download, and not a release that somebody has tampered with. A `vow` that cargo
built or installed is left alone, and so is one of Homebrew, Nix, Guix, snap, dpkg, rpm, pacman or apk: the message names what replaces it. `VOW_BASE_URL` is a directory with the archive and `SHA256SUMS` to use instead of GitHub, as for `install.sh`.

## Completion in a shell

`vow completions bash`, `zsh` or `fish` prints what the shell needs to complete commands, options and `.vow` files:

```sh
vow completions bash > ~/.local/share/bash-completion/completions/vow
vow completions fish > ~/.config/fish/completions/vow.fish
vow completions zsh > ~/.zfunc/_vow     # a directory in $fpath
```
