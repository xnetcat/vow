#!/usr/bin/env python3
"""Writes the table of std/postgres/password.vow anew: python3 ci/password_table.py

What RFC 4013 (SASLprep) says of each character, from the tables of RFC 3454 that the module `stringprep` of Python has."""
import pathlib
import re
import stringprep as p
import unicodedata

FILE = pathlib.Path(__file__).parent.parent / "std/postgres/password.vow"
PROHIBITED = [p.in_table_c12, p.in_table_c21_c22, p.in_table_c3, p.in_table_c4, p.in_table_c5, p.in_table_c6, p.in_table_c7, p.in_table_c8, p.in_table_c9, p.in_table_a1]

# These have a compatible form in std/unitables.vow and are newer than Unicode 15, with which PostgreSQL 16 and Python 3.12 work: for them each is a
# character that they do not know, and the password stays as it is. When std/unitables.vow gets a newer Unicode, look for others:
# `unicode.nfkc` changes them, and `unicodedata.category` says `Cn`.
NEWER = {0xA7F1, *range(0x1CCD6, 0x1CCFA)}


def digits(x, n):
    """As `put` of ci/unicode_tables.py: 91 digits that stand in a text as they are."""
    out = ""
    for _ in range(n):
        x, d = divmod(x, 91)
        out = chr(d + (35 if d < 57 else 36)) + out
    return out


def kind(c):
    if ord(c) in NEWER:
        return 6
    if p.in_table_c12(c):
        return 4
    if p.in_table_b1(c):
        return 5
    if any(f(c) for f in PROHIBITED):
        return 3
    return 2 if p.in_table_d1(c) else 1 if p.in_table_d2(c) else 0


runs = []
for i in range(0x110000):
    c = chr(i)
    k = kind(c)
    if i < 0xD800 or 0xDFFF < i:
        # What disappears or becomes a space at first does not come back with the normal form.
        assert k > 3 or not any(kind(x) > 3 for x in unicodedata.normalize("NFKC", c)), hex(i)
    if 0x3FFFF < i < 0xE0000:
        assert k == 3, hex(i)
    elif not runs or runs[-1][1] != k:
        runs.append((i if i < 0x40000 else i - 655360, k))
table = "".join(digits(c, 3) + digits(k, 1) for c, k in runs)
text = FILE.read_text(encoding="utf-8")
text, n = re.subn(r'(?m)^const postgres.CLASSES: Str = ".*";$', lambda _: f'const postgres.CLASSES: Str = "{table}";', text)
assert n == 1, n
FILE.write_text(text, encoding="utf-8")
