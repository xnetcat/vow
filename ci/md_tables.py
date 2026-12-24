#!/usr/bin/env python3
"""Writes std/mdtables.vow, the tables of std/md.vow: python3 ci/md_tables.py entities.json > std/mdtables.vow

`vow fmt` puts the file in its form afterwards. entities.json is https://html.spec.whatwg.org/entities.json; the letters are those of the Unicode version of this
Python (the head of the file names it). Needed again only for a new version of Unicode.
"""
import json
import sys
import unicodedata

HEAD = '''// The tables of `std/md.vow`: names of characters in HTML, punctuation and small letters in Unicode {version}.
// Written by `ci/md_tables.py`; do not change it by hand.

import "std/text.vow";

// The number in the `n` hexadecimal digits of `s` from `i` on.
fn mdtables.hex(ref s: Str, i: i64, n: i64) -> i64 decreases n {{
  if 0 < n {{ mdtables.hex(s, i, n - 1) * 16 + text.hex_value(text.byte_at(s, i + n - 1)) }} else {{ 0 }}
}}

// The last of the records `lo` up to and without `hi`, each of `size` digits, that begins with a number of five digits not above
// `c`; or `lo`. The records are in the order of these numbers.
fn mdtables.last(ref s: Str, size: i64, c: i64, lo: i64, hi: i64, ghost ok: Eq(Bool, 0 <= lo && 0 <= hi && hi <= 100000, true)) -> i64
  decreases hi - lo {{
  if 1 < hi - lo {{
    let mid = lo + i64.div(hi - lo, 2);
    if c < mdtables.hex(s, mid * size, 5) {{ mdtables.last(s, size, c, lo, mid) }} else {{ mdtables.last(s, size, c, mid, hi) }}
  }} else {{ lo }}
}}

// What `s` has for `name`: the text between ` name=` and the next space.
fn mdtables.value(ref s: Str, ref name: Str) -> option.Owned(Str) {{
  let what = Str.push(Str.concat(" ", name), '=');
  let at = text.find(s, what, 0);
  let n = Str.len(what);
  Str.drop(what);
  match at {{
    none => option.Owned.none(Str),
    some(i) => match text.find_byte(s, ' ', i + n) {{
      none => option.Owned.none(Str),
      some(end) => option.Owned.some(Str, text.slice(s, i + n, end)),
    }},
  }}
}}
'''


def quoted(s):
    out = []
    for c in s:
        if c in '"\\':
            out.append("\\" + c)
        elif c == "\n":
            out.append("\\n")
        elif c == "\t":
            out.append("\\t")
        elif ord(c) < 127 or unicodedata.category(c)[0] in "LNPS":
            out.append(c)
        else:
            out.append("\\u{%x}" % ord(c))
    return '"' + "".join(out) + '"'


def main():
    names = {k[1:-1]: v["characters"] for k, v in json.load(open(sys.argv[1])).items() if k.endswith(";")}
    assert not any(" " in v for v in names.values())
    print(HEAD.format(version=unicodedata.unidata_version))

    print("// The characters that `&name;` stands for, if there are any.")
    print("fn mdtables.entity(ref name: Str) -> option.Owned(Str) {")
    print("  let b = text.byte_at(name, 0);")
    print("  ", end="")
    for letter in sorted({n[0] for n in names}):
        entries = " " + "".join(f"{n}={names[n]} " for n in sorted(names) if n[0] == letter)
        print(f"if b == '{letter}' {{\n    mdtables.value({quoted(entries)}, name)\n  }} else ", end="")
    print("{ option.Owned.none(Str) }\n}\n")

    every = [c for c in range(128, 0x110000) if not 0xD800 <= c < 0xE000]
    ranges = []
    for c in every:
        if unicodedata.category(chr(c))[0] in "PS":
            if ranges and ranges[-1][1] == c - 1:
                ranges[-1][1] = c
            else:
                ranges.append([c, c])
    print("// Whether the character `c`, from 128 on, is punctuation or a symbol (the categories P and S).")
    print("fn mdtables.is_punctuation(c: i64) -> Bool {")
    print(f'  let s = "{"".join("%05x%05x" % (a, b) for a, b in ranges)}";')
    print(f"  let i = mdtables.last(s, 10, c, 0, {len(ranges)}) * 10;")
    print("  let r = mdtables.hex(s, i, 5) <= c && c <= mdtables.hex(s, i + 5, 5);\n  Str.drop(s);\n  r\n}\n")

    # Runs of letters `lo`, `lo + step`, .. `hi` whose small letters are as far away.
    small = [(c, ord(chr(c).lower())) for c in every if len(chr(c).lower()) == 1 and chr(c).lower() != chr(c)]
    runs = []
    for c, to in small:
        if runs:
            lo, hi, step, first = runs[-1]
            gap = c - hi
            if to - c == first - lo and gap in (1, 2) and step in (0, gap):
                runs[-1] = (lo, c, gap, first)
                continue
        runs.append((c, c, 0, to))
    print("// The small letter for the character `c`, from 128 on, or `c`.")
    print("fn mdtables.lower(c: i64) -> i64 {")
    print(f'  let s = "{"".join("%05x%05x%x%05x" % (lo, hi, step or 1, to) for lo, hi, step, to in runs)}";')
    print(f"  let i = mdtables.last(s, 16, c, 0, {len(runs)}) * 16;")
    print("  let lo = mdtables.hex(s, i, 5);")
    print("  let inside = lo <= c && c <= mdtables.hex(s, i + 5, 5) && (text.byte_at(s, i + 10) == '1' || i64.and(c - lo, 1) == 0);")
    print("  let to = mdtables.hex(s, i + 11, 5);\n  Str.drop(s);\n  if inside { to + (c - lo) } else { c }\n}\n")

    folds = [c for c in every if chr(c).casefold() != chr(c).lower()]
    print("// The characters, if any, for the character `c`, given as a text, when capital and small letters are the same and")
    print("// its small letter is not the answer: `ß` is `ss`.")
    print("fn mdtables.fold(ref c: Str) -> option.Owned(Str) {")
    print(f'  mdtables.value({quoted(" " + "".join(f"{chr(c)}={chr(c).casefold()} " for c in folds))}, c)\n}}')


main()
