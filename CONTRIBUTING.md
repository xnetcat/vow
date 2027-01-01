# Working on Vow

## Build and test

Vow is a Cargo workspace without dependencies outside this repository. It is built and tested
with Rust 1.100 (the version CI installs is in `.github/workflows/ci.yml`).

```sh
cargo build --release -p vow-cli     # the compiler is target/release/vow
cargo test -p vow-cli --test editors # one test target
cargo test -p vow-cli --test e2e every_example        # one test, by a part of its name
python3 ci/test.py                   # every test target, with a table of times and what was skipped
python3 ci/test.py --shard 1/5       # the share of one CI job
```

Run them on Linux (x86-64 or ARM64) or on a Mac with an Apple processor: they start native programs. What a system
cannot do, such as `ulimit -v` on macOS, is skipped and says so.

On macOS 15, set `MallocNanoZone=0` for a `cargo test` of your own; `ci/test.py` does. The system's allocator for blocks of up
to 256 bytes can give one block to two owners there when several threads use it. A program without unsafe code that shows this
failed within a second, and test programs of Vow crashed twice in CI. `vow` and the programs it makes have their own memory for
small blocks.

The tests use

| Tool | For | Without it |
|---|---|---|
| Node 22; 22.15 for zstd | running WebAssembly, comparing `std/` with other programs | those tests fail; the web tests skip, and before 22.15 the comparison of zstd |
| Bun, Deno | programs with threads as WebAssembly, which run in Node, too | left out |
| Git | tests of git packages | they fail |
| `openssl`, version 3 or later | TLS and certificates | their tests fail |
| `strace`, `taskset`, `readelf` | counting system calls, threads, executable headers | `strace` and `readelf` checks are left out; thread tests fail |
| a Chromium or a Firefox | the browser half of the web tests; a Chromium is found in Playwright's cache, or set `VOW_BROWSER` to either. CI runs both, Firefox without the accessibility tree | skipped |
| `qemu-aarch64` | the cryptographic instructions of ARM64 on another processor | left out; ARM64 runs them itself |

A passing test hides what it prints, so a skip is easy to miss with `cargo test`; `ci/test.py`
lists the skipped parts at the end.

What else CI runs, and you can run the same way:

```sh
cargo clippy --workspace --all-targets -- -D warnings
cargo build --release -p vow-cli && python3 ci/examples.py   # all examples, native and Wasm
site/play/build.py && node ci/play.mjs                       # the compiler in a page answers as `vow` does
node site/play/tests/run.mjs                                 # and its JavaScript, in Node and Chromium
python3 ci/bench_smoke.py                                    # benchmark programs print what C prints
python3 ci/check_links.py                                    # links in the Markdown files
python3 ci/arm_orders.py                                     # the order of memory of threads on ARM64
python3 ci/random/genvec.py 1 60                             # random programs against Python for a minute, after a release build (`ci/random/README.md`)
python3 ci/trusted.py                                        # the sizes of what is trusted, in docs/TRUST.md and on the site
ci/package.sh x86_64-unknown-linux-musl dist                 # a release archive, tried in an empty directory
```

`ci/platforms.json` says which platforms have CI jobs of their own and a release archive;
`enabled` there is the switch.

A release changes the version in `Cargo.toml` and in the `vow.pkg` of each tool in `apps/`; a test of `apps/` holds them together.

The Rust code is laid out by `cargo fmt --all` with `rustfmt.toml`, the Vow code in `std/`, `apps/`, `examples/`,
`bench/` and `site/` by `vow fmt`. CI checks both: `ci/format.sh`, and a test in `crates/cli/tests/fmt.rs`.
`std/builtins.vow`, `std/std.vow`, `examples/rejected/` and `bench/agents/` have a layout of their own.

## How it fits together

A source file passes through these crates, in this order:

| Step | Crates |
|---|---|
| Lexing, parsing, desugaring, names | `crates/syntax`, on the terms and diagnostics of `crates/core` |
| Type checking and proofs | `crates/kernel`, with `crates/arith` (`auto`) and `crates/linear` (ownership) |
| The same again, written separately | `crates/recheck`, with `crates/arith` |
| A part of it once more, in Vow and with proofs | [`apps/vcheck`](docs/internals/self.md), on what `crates/core/src/written.rs` writes |
| Remembering what was checked | `crates/cache` |
| Erasure and lowering to the IR | `crates/lower`, `crates/ir` |
| Optimiser, interpreter, x86-64 and WebAssembly emitters | `crates/backend` |
| The [check of the machine code](docs/internals/validate.md) | `crates/validate`, told by `crates/backend/src/told.rs` |
| The `vow` command, packages, formatter, web pages | `crates/cli`; its `build.rs` parses `std/` for the list of names that no program may declare |
| The site | `site/`: `vow run site/build.vow -- OUT` makes it from `docs/` and the page list `site/pages.toml`; `python3 ci/site.py` checks it, and with `--update` writes what is made from the documents and kept here. `site/demos/` has the parts of the start page, `site/examples.toml` the examples of the playground, `node site/draw.mjs` draws the icon and the card |
| The language server and `vow query` | `crates/lsp`; the kernel's side is `crates/kernel/src/look.rs` |
| The compiler in a page | `crates/play` on the engine of `crates/lsp`, and [`site/play`](site/play/README.md); what `auto` proved is from `crates/kernel/src/proofs.rs` |

`std/` (the standard library) and `web/` (the JavaScript of pages) are built into the compiler.

Read [`docs/LANGUAGE.md`](docs/LANGUAGE.md) for what the language means,
[`docs/internals/`](docs/internals) for [threads](docs/internals/threads.md), the
[vector pass](docs/internals/vectors.md), the [check of the machine code](docs/internals/validate.md), the [Wasm emitter](docs/internals/wasm.md) and
[speed](docs/internals/speed.md), and [`docs/ROADMAP.md`](docs/ROADMAP.md) for what is open.

## The rules of the project

1. **Soundness first.** A program that `vow check` accepts must not break memory safety or
   prove something false. No feature and no speed-up is worth a hole. Try to break a new rule
   before you hand it in, and keep the attempts as tests.
2. **A regression test for every bug.** It fails without the fix.
3. **No external dependencies.** Not in `Cargo.toml`, not in the Python or JavaScript of the
   tests and tools.
4. **Both checkers must agree.** A change to what the kernel accepts is made in
   `crates/recheck` too, written from the reference and not copied from the kernel. A
   disagreement (`E26xx`, `E41xx`) is a bug. A new form that a statement or a body can have goes into the second reader, too
   (`crates/recheck/src/read.rs` and `statement.rs`, `forms.rs` and `body.rs`), and so does what the elaborator puts into a term; a test fails while a declaration of the repository is not compared.
5. **Every target means the same.** The reference interpreter in `crates/backend` defines
   what a program does; native code, WebAssembly and `--no-opt` must agree with it.
6. **Documents follow behaviour.** Change the one document that describes what you changed.

## Adding a diagnostic code

1. Add the constant and its row in `ALL` in the `codes.rs` of the crate that reports it:
   `syntax` (`E0xxx`, `E1xxx`), `kernel` (`E1xxx`, `E2xxx`), `linear` (`E25xx`), `recheck` (`E26xx`, `E41xx`),
   `lower` (`E3xxx`), `cli` (`E2xxx` about the stack, `E3xxx` about targets, `E4xxx`, `E5xxx`). Never reuse or renumber a code.
2. Add its row to the table in section 11 of [`docs/LANGUAGE.md`](docs/LANGUAGE.md). The test
   `every_diagnostic_code_is_documented` fails without it.
3. Add a program that gets exactly this diagnostic. For the codes of `vow-lower` it goes in
   `crates/cli/tests/rejected/`, with `// expect: CODE`, and a test insists on it.

## Adding a builtin

A `builtin` is trusted: the checkers believe its signature. Prefer a function written in Vow
in `std/`. If it has to be a builtin:

1. Name it in `crates/core/src/builtins.rs`.
2. Declare it in the module of `std/` with `builtin fn` or `builtin proc`. Promise nothing in
   the signature that the code does not do on every input, on every target.
3. Lower it in `crates/lower`, to an instruction of the IR or to a function of the runtime.
4. A new instruction needs the validator, the interpreter, the optimiser and both emitters in
   `crates/backend`. A builtin that computes something while checking needs that rule in
   `crates/kernel` and in `crates/recheck`.
5. Add it to the list of declarations in [`docs/LANGUAGE.md`](docs/LANGUAGE.md) and correct the
   counts of trusted declarations in the documents; `ci/trusted.py --update` does it in `docs/TRUST.md`.
6. Test it at the edges (zero, the largest values, empty, out of memory) in the interpreter,
   natively and as WebAssembly, and check that no heap block stays allocated.

## Changes

Keep a pull request to one thing, say what you ran, and describe what users notice in
[`changes/BRANCH.md`](changes/README.md). A new keyword or operator also goes
into the grammar in [`editors/`](editors/README.md); a test says so.

Contributions are under the same terms as the project,
[Apache-2.0 WITH LLVM-exception](LICENSE).
