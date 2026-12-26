# Vow next to Blood, Rust, C and Python

One command builds the same programs in each language, checks that they print the same, measures them, tries what each language does with common
mistakes and what Vow can do, and writes [`docs/COMPARE.md`](../../docs/COMPARE.md) from that.

```sh
cargo build --release -p vow-cli
python3 bench/compare/run.py --runs 5                     # everything; an hour, on a machine that does nothing else
python3 bench/compare/run.py --parts library,tools        # some parts; the others keep their numbers
python3 bench/compare/run.py --parts safety --mistakes narrowing,deadlock --columns vow,rust   # shown, not kept
python3 bench/compare/run.py --page                       # only the page, from the numbers that are there
python3 bench/compare/run.py --check                      # the page is that of the numbers, and features.toml is whole; CI runs this
```

`--provisional` belongs to every run on a machine that is busy: the page then says that its times are not to be trusted. All results and the page are
written without a hand in between, so a number that looks wrong is repaired in the program that measures it.

| Part | What it does | Where |
|---|---|---|
| `programs` | the 17 programs of [bench/apps](../README.md): cycles, instructions, memory, size, time to compile | `../apps`, `../run.py` |
| `library` | hashes, JSON, sorting, base64, gzip, regular expressions, large numbers, containers, with what comes with the language or what everybody takes | `library/`, `../apps` |
| `tools` | `vgrep` and `vjq` with `bgrep` and `bjq` of Blood, ripgrep and jq | `speed.py` |
| `compiling` | a program of 50 files with 2,000 functions, checked and built from nothing, again, and after one number changed | `generate.py`, `compiling.py` |
| `size` | a program that says hello, `sieve` as WebAssembly, the compiler itself | `speed.py`, `wasm/` |
| `safety` | 25 wrong programs, and what happens | `safety/`, [`../safety`](../safety/README.md) |
| `features` | tries what Vow has, and checks the sources of the other cells | `features.toml` |

## What it needs

Linux on x86-64 with `perf`, `/usr/bin/time`, clang, rustc and cargo with the target `wasm32-unknown-unknown`, `wasm-ld`, Node, Python 3.11, ripgrep and
jq. Cargo fetches the crates of the library part into a project of its own under `target/bench/compare`.

Blood and the sources of Rattle are named by variables. Without them their columns stay empty, and quotations are not checked:

| Variable | |
|---|---|
| `BLOOD` | the compiler |
| `BLOOD_DIR` | the directory it was unpacked into, for its size |
| `BLOOD_SRC` | a checkout of its repository at the tag of the compiler, for `bgrep`, `bjq`, the package `regex` and the quotations |
| `RATTLE_SRC` | a checkout of Rattle at the commit in `features.toml` |

Neither has to be installed. Blood's release is an archive that runs where it is unpacked. It writes to its home directory and refuses a cache inside of a
checkout, so give it a home of its own:

```sh
mkdir -p /tmp/blood && cd /tmp/blood
gh release download v0.0.23 --repo anomalyco/blood --pattern blood-0.0.23-linux-x86_64.tar.gz --pattern SHA256SUMS.txt
sha256sum --check --ignore-missing SHA256SUMS.txt && mkdir dist && tar xzf blood-0.0.23-linux-x86_64.tar.gz -C dist
git clone --depth 1 --branch v0.0.23 https://github.com/anomalyco/blood src
printf '#!/bin/sh\nexport HOME=/tmp/blood/home\nexec /tmp/blood/dist/blood "$@"\n' > blood.sh && chmod +x blood.sh && mkdir -m 700 home
export BLOOD=$PWD/blood.sh BLOOD_DIR=$PWD/dist BLOOD_SRC=$PWD/src
```

## Mistakes

`safety/NAME/main.*` is the wrong program in each language, unless `../safety/NAME` has it already, and `fixed.vow` is the corrected one, which Vow has to
accept. The outcome is what a run shows. Only where a language cannot express the mistake does `mistakes.py` say so, with the reason.
`safety/expected.json` holds what was seen last, with the code of each error, and a run that sees something else fails. After a look at it,
`--accept` records it.

## Features

`features.toml` explains its cells at the top. An answer for Blood or Rattle carries a sentence that has to stand in the file it links, so a new version of
them cannot make the table wrong without notice. After a change of `commit`, set the date, too, and run the part.

For Vow the table holds something to try. When a branch brings a feature, its row becomes a *yes* in the next run, if the probe asks for the
name that the feature got. The run prints which rows are still a *no*: read that list, and correct the probes.

## What is not fair yet

- Whoever wrote the programs knows Vow better than Blood. The ports to Blood follow its guide and its own code, and nobody who works on Blood
  has read them.
- Vow and C run on every x86-64 processor (Vow looks for AVX2 when it starts), Blood builds for those with AVX2, as is its default. The column "C, this processor" is there for that.
- `sha2`, `regex` and the other crates are not part of Rust. Vow's and Blood's library are.
- The time to check is not the same work: Vow proves, twice; clang only reads.
- The program for compilers is made by a script, and all of its functions are alike.
- What an agent gets done is measured for Vow alone.
