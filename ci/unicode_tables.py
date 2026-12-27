#!/usr/bin/env python3
"""Writes std/unitables.vow, the tables of std/unicode.vow: python3 ci/unicode_tables.py DIRECTORY > std/unitables.vow

DIRECTORY has these files of the Unicode Character Database, https://www.unicode.org/Public/17.0.0/ucd/, all in one place, and `license.txt` of
https://www.unicode.org/license.txt: UnicodeData.txt SpecialCasing.txt CaseFolding.txt DerivedCoreProperties.txt EastAsianWidth.txt
DerivedNormalizationProps.txt GraphemeBreakProperty.txt WordBreakProperty.txt emoji-data.txt.
Needed again only for a new version of Unicode. Then also change the numbers that tests/std/peer/unicode.mjs expects of Node.
"""
import bisect
import collections
import sys

D = sys.argv[1] + "/"
N = 0x110000
# A number is written with the digits 0 to 90: the characters from `#` to `~` without the backslash.
DIGITS = [chr(b) for b in range(35, 127) if b != 92]
B = len(DIGITS)
CATEGORIES = "Lu Ll Lt Lm Lo Mn Mc Me Nd Nl No Pc Pd Ps Pe Pi Pf Po Sm Sc Sk So Zs Zl Zp Cc Cf Cs Co Cn".split()
GRAPHEME = "Other CR LF Control Extend ZWJ Regional_Indicator Prepend SpacingMark L V T LV LVT".split()
WORD = "Other CR LF Newline Extend ZWJ Format Regional_Indicator Katakana Hebrew_Letter ALetter Single_Quote Double_Quote MidNumLet MidLetter MidNum Numeric ExtendNumLet WSegSpace".split()
CONJUNCT = "None Linker Consonant Extend".split()


def squeeze(c):
    """Characters above 0xe0000 come right after the last of the planes before, so that three digits are enough."""
    return c - 0xE0000 + 0x40000 if c >= 0xE0000 else c


def put(x, n):
    out = ""
    for _ in range(n):
        out = DIGITS[x % B] + out
        x //= B
    assert x == 0
    return out


def properties(name):
    out = collections.defaultdict(set)
    for line in open(D + name, encoding="utf-8"):
        line = line.split("#")[0].strip()
        if line:
            p = [x.strip() for x in line.split(";")]
            a, _, b = p[0].partition("..")
            out["=".join(p[1:3])].update(range(int(a, 16), int(b or a, 16) + 1))
    return out


def spread(sets, default):
    a = [default] * N
    for k, v in sets.items():
        for c in v:
            a[c] = k
    return a


def runs(f):
    """Where a function of a character begins to have another value; private characters above 0xf0000 are left to the code."""
    out = []
    for c in range(0xF0000):
        v = f(c)
        if not out or v != out[-1][1]:
            out.append((c, v))
        # `unitables.squeezed` takes all of these for 0x3ffff.
        assert not 0x40000 <= c < 0xE0000 or v == f(0x3FFFF), hex(c)
    return out


category, combining, parts, upper, lower, title = ["Cn"] * N, [0] * N, {}, {}, {}, {}
first = 0
for line in open(D + "UnicodeData.txt", encoding="utf-8"):
    p = line.rstrip("\n").split(";")
    c = int(p[0], 16)
    if p[1].endswith("First>"):
        first = c
        continue
    for x in range(first, c + 1) if p[1].endswith("Last>") else (c,):
        category[x], combining[x] = p[2], int(p[3])
    if p[5]:
        compat = p[5][0] == "<"
        parts[c] = (compat, [int(x, 16) for x in p[5].split()[compat:]])
    for m, x in ((upper, p[12]), (lower, p[13]), (title, p[14] or p[12])):
        if x:
            m[c] = int(x, 16)

grapheme = spread(properties("GraphemeBreakProperty.txt"), "Other")
word = spread(properties("WordBreakProperty.txt"), "Other")
derived = properties("DerivedCoreProperties.txt")
conjunct = spread({k[5:]: v for k, v in derived.items() if k.startswith("InCB=")}, "None")
picture = properties("emoji-data.txt")["Extended_Pictographic"]
eastern = properties("EastAsianWidth.txt")
wide = eastern["W"] | eastern["F"]
norm = properties("DerivedNormalizationProps.txt")

tables = {}

# ----- Kinds -----


def pair(c):
    """Letters that take turns, capital and small, are one kind: 30 if the even one is the capital, else 31."""
    x = category[c]
    if x in ("Lu", "Ll"):
        for d in (c - 1, c + 1):
            if d >= 0 and {category[d], x} == {"Lu", "Ll"}:
                return 30 if (x == "Lu") == (c % 2 == 0) else 31
    return CATEGORIES.index(x)


def word_letter(c):
    """What is a letter by its other properties and not by its category: `Alphabetic` and `Join_Control`."""
    return category[c][0] not in "LM" and category[c] not in ("Nd", "Nl", "Pc") and (c in derived["Alphabetic"] or c in (0x200C, 0x200D))


def kind(c):
    # The syllables of Hangul are parted by arithmetic.
    g = "Other" if grapheme[c] in ("LV", "LVT") else grapheme[c]
    return (pair(c), GRAPHEME.index(g), WORD.index(word[c]), CONJUNCT.index(conjunct[c]), int(c in picture), int(word_letter(c)))


all_runs = runs(kind)
kinds = sorted({v for _, v in all_runs}, key=lambda k: -sum(v == k for _, v in all_runs))
assert len(kinds) <= B, len(kinds)
common = {k: i for i, k in enumerate(kinds)}
tables["runs"] = "".join(put(squeeze(c), 3) + put(common[v], 1) for c, v in all_runs)
starts = [c for c, _ in all_runs]
tables["index"] = "".join(put(bisect.bisect_right(starts, b << 8) - 1, 2) for b in range(0x200 + 1))
for i, name in enumerate(("categories", "graphemes", "words", "conjuncts", "pictures", "letters")):
    tables[name] = "".join(put(k[i], 1) for k in kinds)
# Digits come in tens, the zero first.
digit = {}
for line in open(D + "UnicodeData.txt", encoding="utf-8"):
    p = line.split(";")
    if p[2] == "Nd":
        digit[int(p[0], 16)] = int(p[6])
for c, v in all_runs:
    if category[c] == "Nd":
        x = c
        while category[x] == "Nd":
            assert digit[x] == (x - c) % 10
            x += 1

tables["combining"] = "".join(put(squeeze(c), 3) + put(v // B, 1) + put(v % B, 1) for c, v in runs(lambda c: combining[c]))


tables["wide"] = "".join(put(squeeze(c), 3) + put(v, 1) for c, v in runs(lambda c: int(c in wide)))

# ----- Case -----


def steps(m):
    """Runs of characters at a distance of 1 or 2 with the same difference: first, last, distance, difference."""
    out = []
    for c in sorted(m):
        d = m[c] - c
        if out and out[-1][3] == d and c - out[-1][1] in ((1, 2) if out[-1][0] == out[-1][1] else (out[-1][2],)):
            out[-1][2] = c - out[-1][1]
            out[-1][1] = c
        else:
            out.append([c, c, 1, d])
    return "".join(put(a, 3) + put((b - a) // s * 2 + s - 1, 2) + put(d + 100000, 3) for a, b, s, d in out)


tables["upper"], tables["lower"] = steps(upper), steps(lower)
tables["title"] = steps({c: x for c, x in title.items() if x != upper.get(c, c)} | {c: c for c in upper if c not in title})


def text(cs):
    return "".join(map(chr, cs))


special = {"upper": {}, "lower": {}, "title": {}}
for line in open(D + "SpecialCasing.txt", encoding="utf-8"):
    p = [x.strip() for x in line.split("#")[0].split(";")]
    if len(p) == 5:
        for name, x in (("lower", p[1]), ("title", p[2]), ("upper", p[3])):
            x = [int(y, 16) for y in x.split()]
            if len(x) > 1:
                special[name][int(p[0], 16)] = x
fold_one, fold_all = {}, {}
for line in open(D + "CaseFolding.txt", encoding="utf-8"):
    p = [x.strip() for x in line.split("#")[0].split(";")]
    if len(p) == 4:
        x = [int(y, 16) for y in p[2].split()]
        if p[1] in "CS":
            fold_one[int(p[0], 16)] = x[0]
        if p[1] in "CF":
            fold_all[int(p[0], 16)] = x


def low(cs):
    return [lower.get(c, c) for c in cs]


# Most letters fold to the small one of their capital one, `fold(c) = lower(upper(c))`; these do not.
tables["fold"] = steps({c: fold_one.get(c, c) for c in range(N) if fold_one.get(c, c) != lower.get(upper.get(c, c), upper.get(c, c))})
fold_special = {c: fold_all[c] for c in fold_all if len(fold_all[c]) > 1}


def listed(m):
    """Longer mappings: three digits for the character and for each one of its text, which ends with a 0 if it is shorter."""
    most = max(map(len, m.values()))
    return most, "".join(put(c, 3) + "".join(put(x, 3) for x in v + [0] * (most - len(v))) for c, v in sorted(m.items()))


for name, m in special.items():
    n, tables["special_" + name] = listed(m)
    assert n == {"upper": 3, "title": 3, "lower": 2}[name], n
tables["special_fold"] = listed(fold_special)[1]
assert listed(fold_special)[0] == 3

# Letters that are the same without regard to case, where that is not only a capital and a small one: `K` and the sign for Kelvin.
same = collections.defaultdict(list)
for c in range(N):
    if c in upper or c in lower or c in fold_one:
        same[fold_one.get(c, c)].append(c)
for c, v in list(same.items()):
    if c not in v:
        v.append(c)
circles = {}
for v in same.values():
    v = sorted(set(v))
    for i, c in enumerate(v):
        next = v[(i + 1) % len(v)]
        simple = upper.get(c, c) if upper.get(c, c) != c else lower.get(c, c)
        if next != simple:
            circles[c] = next
tables["circles"] = "".join(put(c, 3) + put(x, 3) for c, x in sorted(circles.items()))

# ----- Normal forms -----

for c in parts:
    assert not 0xAC00 <= c < 0xD7A4
# Runs of characters one after the other whose parts are as many and of the same sort. A record: the first one (3), how many (2), what they are (1) and
# where the parts of the first one are among all (3). What they are: 4 times the number of parts, and 2 if a part has only two digits, and 1 if it is a form
# that is only compatible. With 0 parts it is one, which goes up with the character, and stands in the place of the place.
records, all_parts = [], ""
cs = sorted(parts)


def rising(i):
    """How many from the `i`th on have one part, which goes up with them."""
    c, (compat, x) = cs[i], parts[cs[i]]
    j = i
    while len(x) == 1 and j < len(cs) and cs[j] - c == j - i and parts[cs[j]] == (compat, [x[0] + j - i]):
        j += 1
    return j - i


i = 0
while i < len(cs):
    c = cs[i]
    compat, x = parts[c]
    n = rising(i)
    if n >= 4:
        records.append((c, n, compat, x[0]))
    else:
        small = max(x) < B * B
        n = 1
        while i + n < len(cs) and cs[i + n] - c == n and parts[cs[i + n]][0] == compat and len(parts[cs[i + n]][1]) == len(x) and (
                max(parts[cs[i + n]][1]) < B * B) == small and rising(i + n) < 4:
            n += 1
        records.append((c, n, len(x) * 4 + small * 2 + compat, len(all_parts)))
        all_parts += "".join(put(squeeze(y), 2 if small else 3) for k in range(i, i + n) for y in parts[cs[k]][1])
    i += n
tables["parts"] = "".join(put(a, 3) + put(n, 2) + put(k, 1) + put(at, 3) for a, n, k, at in records)
tables["all_parts"] = all_parts
composed = sorted((parts[c][1], c) for c in parts if not parts[c][0] and len(parts[c][1]) == 2 and c not in norm["Full_Composition_Exclusion"])
tables["composed"] = "".join(put(a, 3) + put(b, 3) + put(c, 3) for (a, b), c in composed)
seconds = sorted({b for (a, b), c in composed})
tables["seconds"] = "".join(put(squeeze(c), 3) + put(v, 1) for c, v in runs(lambda c: int(c in seconds or 0x1161 <= c < 0x1176 or 0x11A8 <= c < 0x11C3)))

CODE = open(sys.argv[0].replace("unicode_tables.py", "unicode_tables.vow"), encoding="utf-8").read()
for name in sorted(tables, key=len, reverse=True):
    CODE = CODE.replace(f'"<{name}>"', f'"{tables[name]}"')
notice = "".join(f"// {line}".rstrip() + "\n" for line in open(D + "license.txt", encoding="utf-8").read().strip().split("\n"))
print(CODE.replace("// <notice>\n", notice), end="")
print({k: len(v) for k, v in tables.items()}, sum(map(len, tables.values())), file=sys.stderr)
