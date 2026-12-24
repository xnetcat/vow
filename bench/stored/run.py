#!/usr/bin/env python3
"""Calls of stored functions: std/fun.vow, function pointers in C, Box<dyn Fn> in Rust.

  one      eight stored functions that one place in the program made
  many     eight different ones, called in random order
  in turn  the same eight, called one after the other
  direct   the loop of `one` with a call that is known (Vow)

Builds each, checks that all print the same, and prints cycles and instructions per call (perf,
the least of five runs). Needs clang, rustc and perf. VOW=PATH chooses the compiler.
"""
import os
import subprocess

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
OUT = os.path.join(ROOT, "target", "bench", "stored")
VOW = os.environ.get("VOW", os.path.join(ROOT, "target", "release", "vow"))
CALLS = 100_000_000
# How each language chooses the function at random, and in turn.
ORDER = {"vow": ("i64.shr_u(x, 61)", "i64.and(i, 7)"), "c": ("x >> 61", "i & 7"), "rs": ("(x.0 >> 61)", "(i & 7)")}


def build(name, lang, source):
    exe = os.path.join(OUT, f"{name}-{lang}".replace(" ", "-"))
    path = f"{exe}.{lang}"
    with open(path, "w") as f:
        f.write(source)
    command = {"vow": [VOW, "build", "--target", "linux-x86_64", path, "-o", exe], "c": ["clang", "-O2", path, "-o", exe],
               "rs": ["rustc", "-O", "-C", "panic=abort", path, "-o", exe]}[lang]
    subprocess.run(command, check=True, stdout=subprocess.DEVNULL)
    return exe


def measure(exe):
    best, printed = [float("inf")] * 2, None
    for _ in range(5):
        r = subprocess.run(["perf", "stat", "-x,", "-e", "cycles:u,instructions:u", exe], capture_output=True, text=True, check=True)
        printed = r.stdout
        best = [min(b, int(line.split(",")[0]) / CALLS) for b, line in zip(best, r.stderr.splitlines())]
    return best, printed


def main():
    os.makedirs(OUT, exist_ok=True)
    print(f"{'':10}{'':6}{'cycles':>8}{'instructions':>14}")
    for name, file, langs in [("one", "one", "vow c rs"), ("direct", "direct", "vow"), ("many", "many", "vow c rs"), ("in turn", "many", "vow c rs")]:
        outputs = set()
        for lang in langs.split():
            with open(os.path.join(HERE, f"{file}.{lang}")) as f:
                source = f.read()
            if name == "in turn":
                old, new = ORDER[lang]
                assert source.count(old) == 1, lang
                source = source.replace(old, new)
            (cycles, instructions), printed = measure(build(name, lang, source))
            outputs.add(printed)
            print(f"{name:10}{lang:6}{cycles:8.1f}{instructions:14.1f}", flush=True)
        assert len(outputs) == 1, outputs


if __name__ == "__main__":
    main()
