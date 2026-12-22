# Safety comparison

One small program per common mistake, in Vow, C, safe Rust, C# and JavaScript. Each is
built and run, and what happens is compared with what `run.py` records.

```sh
python3 bench/safety/run.py                  # from the repository root
VOW=/path/to/vow python3 bench/safety/run.py # another compiler
```

It needs the Vow compiler (default `target/release/vow`), clang with the sanitizers,
rustc, a .NET 10 SDK and node 22, on Linux. Only the Python standard library is used.
It builds in a temporary directory under `target/bench/safety`, runs at most three cases
at once, prints the table and the evidence, writes `results.json`, and exits with status 1
if any outcome differs from the recorded one.

## Builds

| Column | Build |
|---|---|
| Vow | `vow build --target linux-x86_64` |
| C | `clang -O2` |
| C+san | `clang -O2 -fsanitize=address,undefined`, default sanitizer options |
| Rust | `rustc -C opt-level=3`; every Rust program is also built without options (debug) and the differences are listed |
| C# | the SDK's `csc /optimize+ /nullable:enable`, run on .NET 10 |
| JavaScript | `node` |

No other warning or checking flags are set. Compiler warnings are recorded but do not
change the outcome.

## Outcomes

- **compile error**: the build fails; the evidence is its first diagnostic line.
- **stopped at run time**: a signal or a non-zero exit status (panic, unhandled
  exception, sanitizer abort).
- **silently wrong**: exit status 0 and a wrong result.
- **undetected**: a leak (exit status 0 with a peak resident memory above 150 MiB, for a
  program that allocates 200 MiB and needs 1 MiB) or a hang (still running after 2 s of
  CPU time, so a loaded machine does not look like a hang).
- **reported, continued**: a sanitizer prints a diagnostic and the program carries on to
  exit status 0. UBSan does this unless recovery is turned off.
- **not expressible**: the language has no way to write the mistake; `run.py` says why.
- **runs correctly** (only for the corrected twins): exit status 0 and the right output.

The data race is run up to 8 times until it shows itself.

## Files

`<mistake>/main.*` are the programs of the table. Values that decide a mistake come from
the argument count, or in Vow (whose programs have no arguments) from a loop inside a
`proc`, which the checker knows nothing about.

Every rejected Vow program has an accepted twin (`fixed.vow`, or `NAME_fixed.vow` for
`NAME.vow`), which shows that the rejection is about the mistake; `run.py` fails if one is
missing or does not run. Other files are variants that change the picture: `nospec.vow`
(the clamp without a written specification), `spec.vow` (the overflow with a written
bound), `total.vow` (the loop or recursion written as a total `fn`), `heap.c` and
`library.c` (the C mistake in a form that the optimiser or the sanitizer treats
differently).
