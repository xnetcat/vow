#!/usr/bin/env python3
"""Builds the Vow programs of bench/apps, plain and tuned, for both targets and compares
what they print with the C port. Measures nothing, so it needs no `perf`.

    cargo build --release -p vow-cli && python3 ci/bench_smoke.py [APP...]

Needs x86-64 Linux, clang and Node. Uses the build recipes of bench/run.py, so that it
builds what the benchmark measures. Standard library only."""

import concurrent.futures
import os
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "bench"))
import run as bench  # noqa: E402

OUT = os.path.join(ROOT, "target", "bench-smoke")
LANGS = ["vow", "vow-wasm", "vow-tuned", "vow-tuned-wasm", "vow-simd"]


def output(app, lang, arguments):
    built = bench.build(app, lang, OUT, arguments)
    done = subprocess.run(built["run"], capture_output=True, timeout=bench.RUN_TIMEOUT)
    if done.returncode != 0:
        raise RuntimeError(f"exit status {done.returncode}: {done.stderr.decode(errors='replace')[-1000:]}")
    return bench.program_output(lang, done.stdout)


def check(app):
    """The list of what is wrong with `app`."""
    arguments = [bench.input_file(app, OUT)] if app in bench.INPUTS else []
    want = output(app, "c-O2", arguments)
    wrong = []
    for lang in LANGS:
        if bench.untuned(app, lang):
            continue
        try:
            if output(app, lang, arguments) != want:
                wrong.append(f"{app} {lang}: prints something else than C")
        except Exception as error:  # a build or a run that failed
            wrong.append(f"{app} {lang}: {error}")
    print(f"{'ok  ' if not wrong else 'FAIL'} {app}", flush=True)
    return wrong


def main():
    apps = sys.argv[1:] or bench.APPS
    unknown = [a for a in apps if a not in bench.APPS]
    if unknown:
        sys.exit(f"unknown app {unknown[0]}; known: {', '.join(bench.APPS)}")
    with concurrent.futures.ThreadPoolExecutor(2) as pool:
        wrong = [w for found in pool.map(check, apps) for w in found]
    for line in wrong:
        print(line)
    print(f"{len(apps)} benchmarks, {len(wrong)} wrong")
    return 1 if wrong else 0


if __name__ == "__main__":
    sys.exit(main())
