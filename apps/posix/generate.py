#!/usr/bin/env python3
"""Writes the tables of apps/posix/classes.vow: which characters beyond ASCII glibc has in a class, for the locale C.UTF-8.

    python3 apps/posix/generate.py > apps/posix/classes.vow
"""
import ctypes
import unicodedata

libc = ctypes.CDLL(None)
libc.setlocale(6, b"C.UTF-8")


def number(n):
    s = chr(65 + n % 26)
    n //= 26
    while n:
        s = "0123456789abcdefghijklmnop"[n % 26] + s
        n //= 26
    return s


def table(name):
    test = getattr(libc, "isw" + name)
    runs, at, inside, last = [], 128, False, 127
    for c in range(128, 0x110000):
        if 0xD800 <= c < 0xE000 or unicodedata.category(chr(c)) in ("Cn", "Co") and not test(c):
            continue  # no character: it goes with either side
        if bool(test(c)) != inside:
            end = last + 1 if inside else c
            runs.append(end - at)
            at, inside = end, not inside
        last = c
    if inside:
        runs.append(last + 1 - at)
    return "".join(map(number, runs))


print("""// Classes of characters beyond ASCII as glibc has them. Written by `apps/posix/generate.py`; do not change it by hand.
//
// A text has numbers in base 26. The last digit of each is a capital letter, those before it are `0` to `9` and `a` to `p`. They are, by
// turns, how many characters are left out and how many belong to the class, from 128 on.
""", end="")
for name in ("alpha", "upper", "lower"):
    print(f'\nconst posix.{name}: Str =\n  "{table(name)}";')
