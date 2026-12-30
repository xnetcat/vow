# The compiler in a page

`play.js` checks, builds and runs Vow programs in a browser or in Node 22, without a server: the compiler and both checkers are
a WebAssembly module (`crates/play`) in a Worker. Its answers are those of `vow`, and `ci/play.mjs` compares them.

```js
import { startPlay } from "./play.js";

const play = startPlay();
const said = await play.check(text);      // null when a newer check took its place
if (said) show(said.diagnostics, said.proved);
const ran = await play.run(text, { onOutput: (text) => log.append(text) });
```

## Build

    site/play/build.py              # into site/play/dist/, which is not in git
    site/play/build.py OUT

It needs Rust with the target `wasm32-unknown-unknown` (`rustup target add wasm32-unknown-unknown`) and Python 3, nothing else.
A page needs the whole directory, under any URL; `play.js` finds the other files beside itself, or where `startPlay({ base })` says.

| file | what it is |
|---|---|
| `play.js`, `play.d.ts` | what a page imports, and its types |
| `play-worker.js`, `vow.wasm` | the worker with the compiler |
| `proofs/` | what the checkers found out about the library, a file for each of its modules, compressed. A page loads those that a program imports |
| `play-run.js`, `vow.js`, `vow-threads.js`, `vow-worker.js`, `vow-net.js` | what runs a program, in a worker or, when it has threads, in the page, which starts a worker for each; and `web/` |
| `vow-ui.js` | for `runPage` |
| `LICENSE-brotli` | the licence of the words of brotli, which `vow.wasm` has in it with the rest of the library |
| `test.html` | a page to try it by hand: `python3 -m http.server -d site/play/dist`, then `/test.html` |

Serve `vow.wasm` as `application/wasm`, so that it is compiled while it loads, and compress it: of its bytes brotli leaves about a
quarter. The files belong together. With proofs of another build everything still works, but the library is checked in the page.
Programs with threads run only in a page that came with the headers `Cross-Origin-Opener-Policy: same-origin` and
`Cross-Origin-Embedder-Policy: require-corp`; elsewhere `run` says so.

## What it answers

`files` is the text of `main.vow`, or an object with the text of each file by its name. Places are offsets in units of UTF-16, as in
every string of JavaScript. `play.d.ts` describes every field.

| call | answer |
|---|---|
| `check(files, { proved })` | `ok`, `diagnostics`, `proved`, `declarations`, `own`, `laws`, `axioms`, `hash`, `ms`; or null, see below |
| `run(files, { input, args, env, onOutput, seconds, most, megabytes, signal })` | what `check` says without `proved`, and `code`, `output`, `errors`, `stopped`, `size`, `ms` |
| `runPage(files, element, { effects, imports, failed })` | what `check` says without `proved`, and `stop()`; the program (`std/ui.vow`) runs in the element |
| `build(files, { page, megabytes, vectors })` | what `check` says without `proved`, and `wasm`, `size` |
| `format(text)`, `expand(files)` | `ok`, `text`, `diagnostics`: as `vow fmt` and `vow expand` |
| `hover(files, offset)`, `complete(files, offset)` | what the language server says there, or null |
| `paint(text)` | what each word is: `[{ from, to, kind }]` |
| `ready` | a promise: whether the compiler could be loaded |
| `stop()` | ends both workers; everything that waits is rejected |

**A diagnostic** has its `code`, `message`, `file`, `from`, `to`, and the whole `text` that `vow check` prints. For a proof that was
not found, `goal`, `facts` (`[{ name, text }]`) and `counterexample` (`[{ name, value }]`) are data. `from === to` where
something is missing, such as an argument.

**`proved`** lists what holds in the program's own declarations that check, `[{ kind, file, from, to, goal, by }]`: each fact that
the solver proved for an argument that was left out or written as `auto` (`at < n`, for "`hi` of `Array.set`"), and each linear
value that is used up exactly once (`seats is freed once`), at its last use. The kernel looks at the declaration a second time
for this, in a copy that is thrown away, so nothing here decides what is accepted.

**`hash`** is the SHA-256 of the program's own declarations. Comments and white space do not change it, names and every other word do.
It is there for a program that is wrong, too, but not for one that does not parse. Another version of the compiler may give another
one.

**A newer `check`** makes the older ones void: they answer null at once, or as soon as the declaration that is being checked is
done. `run` and the other requests are always answered.

**`run`** gives a program 10 seconds, 1024 MB and 1,048,576 characters of output unless told otherwise, then it is ended: `code` is null
and `stopped` says why. A program that was not built has the code 125.

## What can go wrong

The stack of a browser is much smaller than the one `vow` makes for itself, and a page cannot change that. Text is never nested too
deeply for it: the parser stops at 256 levels, in `vow` as well. A value can be, when a proof computes with it: a number built from
4,096 constructors is no problem, one from 8,192 ends the stack, and `vow` accepts that one. Its declaration gets the diagnostic
`E2026`, which says so, and everything else in the program is checked as before. The same happens with `E2038` when a declaration takes longer than `patience` (20 seconds), and with
`E2099` after an error in the compiler. The module is replaced by a new one each time, so the page goes on.

## What is trusted

The same as with `vow`: a declaration counts as proved when the kernel and the second checker both accept it. The program's own
declarations are always checked in the page, by both. The library's were checked by the build: `make-proofs` checks all of the
library from nothing, with both checkers from the same source, and stores the results by a hash of the declaration, all that it uses
and the versions of both checkers. The module has the SHA-256 of each file of results in it and takes no other. If a file is
missing or is another one, that part of the library is checked in the page.

So a reader who trusts `vow.wasm` needs to trust nothing else in this directory for what `check` says. What `run` shows also depends on the
code generator and on `web/vow.js`, which are not verified. The [README](../../README.md#what-is-trusted) lists all that is trusted.

## Size and speed

`vow.wasm` has 6.50 MB, 2.08 MB with gzip. Of that 2.45 MB (616 KB with gzip) are the text of `std/`, and 149 KB (63 KB) the words that
`std/brotli.vow` needs. `play.js` and the workers are about 10 KB with gzip, and what runs a program 23 KB more. `proofs/` has 2.23 MB in 101
files, of which a page loads `prelude` (21 KB) and those of the modules that a program imports.

Measured on a machine with 12 processors on which 30 to 60 other processes wanted to run, so the times are too long rather than too
short, and they differ much from one run to the next. The numbers are the lowest and the highest median of three runs, and in
brackets the best time.

| milliseconds | Chromium | Node 22 | goal |
|---|---|---|---|
| start, until `ready` | 456 to 753 (241) | 372 to 465 (211) | 300, missed under this load |
| the first `check` after it | 205 to 304 (144) | 214 to 240 (161) | |
| `check` after a keystroke, 40 lines | 8 to 15 (4) | 8 to 14 (3) | 20 |
| the same with `std/map.vow` | 5 to 7 (3) | 6 to 9 (3) | 60 |
| building and running "hello" | 25 to 122 (14) | 201 to 612 (100) | 100, missed in Node, and once in Chromium |

`node site/play/tests/run.mjs --speed` measures them again.

## Tests

    node site/play/tests/run.mjs            # play.js in Node and in a headless Chromium
    node site/play/tests/run.mjs --speed    # how long things take, in both
    node ci/play.mjs                        # the same answers as target/release/vow, for all examples
    cargo test -p vow-play
