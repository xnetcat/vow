#!/usr/bin/env python3
"""Writes std/regextab.vow, the characters beyond ASCII for `(?u)` in std/regex.vow, from std/unicode.vow.

    python3 ci/regex_tables.py [VOW]

VOW is the compiler, target/release/vow if it is left out. Run it after ci/unicode_tables.py."""
import os
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
VOW = sys.argv[1] if len(sys.argv) > 1 else os.path.join(ROOT, "target/release/vow")


def digit(d):
    """One of 90 characters, from `#` on without the backslash."""
    return chr(d + 35 if d < 57 else d + 36)


def number(n):
    """Digits to the base 45, the first ones first; 45 is added to all but the last."""
    out = [digit(n % 45)]
    while n >= 45:
        n //= 45
        out.append(digit(n % 45 + 45))
    return "".join(reversed(out))


def runs(chars, step):
    """The runs of `chars` with `step` between two, as lists of first, last."""
    out = []
    for c in chars:
        if out and c == out[-1][1] + step:
            out[-1][1] = c
        else:
            out.append([c, c])
    return out


def ranges(chars):
    out, last = [], 128
    for lo, hi in runs(chars, 1):
        out += [number(lo - last), number(hi - lo)]
        last = hi
    return "".join(out)


def moves(pairs):
    """For each distance the characters that have another one there: first, last, step and distance."""
    by = {}
    for c, d in pairs:
        by.setdefault(d, []).append(c)
    out = []
    for d, cs in by.items():
        rest = []
        for lo, hi in runs(cs, 1):
            if hi - lo >= 1:
                out.append((lo, hi, 1, d))
            else:
                rest.append(lo)
        out += [(lo, hi, 2 if lo < hi else 1, d) for lo, hi in runs(rest, 2)]
    text, last = [], 0
    for lo, hi, step, d in sorted(out):
        text += [number(lo - last), number((hi - lo) * 2 + step - 1), number(d * 2 if d > 0 else -d * 2 - 1)]
        last = lo
    return "".join(text), len(out)


def main():
    out = subprocess.run([VOW, "run", os.path.join(ROOT, "ci/regex_tables.vow")], stdout=subprocess.PIPE, check=True).stdout
    word, digits, pairs = [], [], []
    for line in out.decode().splitlines():
        c, kinds, *same = map(int, line.split())
        if c >= 128 and kinds & 1:
            word.append(c)
        if c >= 128 and kinds & 2:
            digits.append(c)
        for x in sorted(set(same)):
            # That small and capital letters of ASCII are the same is known without a table.
            if x != c and not (c < 128 and x < 128):
                pairs.append((c, x - c))
    same, n = moves(pairs)
    text = f"""// The characters beyond ASCII for `(?u)` in `std/regex.vow`: which ones `\\w` and `\\d` have, and which are the same without regard to case.
// Written by `ci/regex_tables.py` from what `std/unicode.vow` says; do not change it by hand. The data is that of `std/unitables.vow`, where its
// licence stands.

// Each number has digits to the base 45, the characters from `#` to `}}` without the backslash, and 45 is added to all but the last one.

// Ranges: how far the first character is from the last one of the range before, or from 128, and how far the last is from the first.
fn regextab.word() -> Str {{
  "{ranges(word)}"
}}

fn regextab.digits() -> Str {{
  "{ranges(digits)}"
}}

// {n} runs of characters: how far the first one is from the first one before; twice how far the last is from the first, and 1 more if
// every second one between them counts; and how far each is from one that is the same without regard to case, twice that if it is
// further on, else twice that less 1.
fn regextab.same() -> Str {{
  "{same}"
}}
"""
    with open(os.path.join(ROOT, "std/regextab.vow"), "w") as f:
        f.write(text)
    print(len(word), len(digits), len(pairs), n, len(text))


main()
