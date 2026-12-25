# Tools

What the `vow` command does around a program: a new package, tests that run again by themselves, and more. The options of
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
