#!/usr/bin/env python3
"""Compares tools of `apps/` with the programs that they are like, on random work.

    python3 ci/apps_test.py TOOL PROGRAM [--seed N] [--cases N]

TOOL is vjq, vawk, vsed or vdiff, and PROGRAM what `vow build apps/TOOL/main.vow` made. The work is about what single cases (`apps/*/cases.txt`) say
least about: streams that end early and empty matches in `vjq`, fields that are only read in `vawk`, anchors and repetitions in `vsed`,
and several options at once in `vdiff`. Where the known program is missing or of another version this says so, and compares nothing."""
import concurrent.futures
import os
import random
import re
import subprocess
import sys
import tempfile

# The version that the tools were made after, and what a run gets in front.
LIKE = {
    "vjq": (["jq"], r"jq-1\.7(\.1)?$"),
    "vawk": (["gawk"], r"GNU Awk 5\."),
    "vsed": (["sed"], r"sed \(GNU sed\) 4\.9"),
    "vdiff": (["diff"], r"diff \(GNU diffutils\) 3\.1[0-9]"),
}
ENV = dict(os.environ, LC_ALL="C.UTF-8", TZ="UTC")


def run(command, given, cwd):
    try:
        done = subprocess.run(command, input=given, capture_output=True, cwd=cwd, env=ENV, timeout=60)
    except subprocess.TimeoutExpired:
        return "no end", b""
    return done.returncode, done.stdout


# ----- vjq -----

def stream(rnd, depth):
    """A filter that gives any number of values, and may fail after some."""
    pick = rnd.random()
    if depth == 0 or pick < 0.35:
        return rnd.choice(["empty", "1", "null", "false", "(1,2,3)", ".[]", ".[]?", "range(4)", "range(5;0;-2)", "error(\"x\")", "(1,error(\"x\"))", "\"a\""])
    f, n = stream(rnd, depth - 1), rnd.choice(["0", "1", "2", "3", "7", "1.5", "(0,2)", "(2,1)"])
    if pick < 0.5:
        return f"({f},{stream(rnd, depth - 1)})"
    if pick < 0.65:
        return f"nth({n}; {f})"
    if pick < 0.75:
        return f"limit({n}; {f})"
    if pick < 0.95:
        return rnd.choice(["first({})", "last({})", "({}|select(. != 2))", "[{}]", "([{}]|.[0])", "([{}]|nth(1))", "isempty({})", "(try {} catch 5)", "(label $f|{}|.,break $f)"]).format(f)
    return f"(reduce {f} as $x (0; .+1))"


def expression(rnd, depth=2):
    """An expression of few letters. What is repeated is one part that takes something: about a repetition of nothing the two do not agree."""
    atom = lambda: rnd.choice(["a", "b", "x", "[ab]", "[^a]", ".", "(a)", "(?<n>b)", "(?:ab)", "(a|b)", "[ ]", "\\\\s", "\\\\w"])
    out = ""
    for _ in range(rnd.randint(0, 3)):
        out += rnd.choice(["^", "\\\\b", ""]) if rnd.random() < 0.15 else atom() + rnd.choice(["", "", "*", "?", "+", "*?", "??", "{0,2}"])
    return out + "|" + expression(rnd, depth - 1) if depth and rnd.random() < 0.3 else out


def one_name(text):
    """The same expression with the name of a group only once."""
    head, *rest = text.split("(?<n>")
    return head + ("(?<n>" + "(".join(rest) if rest else "")


def jq_filter(rnd):
    if rnd.random() < 0.45:
        return stream(rnd, 3)
    text = rnd.choice(["", "a", "b", "aabb", "abxab", "a b", " ", "ba\\na", "xx"])
    e, flags = one_name(expression(rnd)), "".join(f for f in "gnixs" if rnd.random() < 0.35)
    # Of a group that took no part jq 1.7 says "" if the match is empty and null otherwise, and `vjq` always null.
    ask = rnd.choice(["test(E; F)", "[match(E; F)|[.offset,.length,.string,(.captures[]|(.string//\"\"),.name)]]", "[scan(E; F)|(arrays|map(.//\"\"))//.]", "sub(E; \"-\"; F)",
                      "gsub(E; \"<>\"; F)", "[splits(E; F)]", "split(E; F)", "[capture(E; F)|map_values(.//\"\")]"])
    return f'"{text}" | ' + ask.replace("E", f'"{e}"').replace("F", f'"{flags}"')


def jq(rnd):
    # Several in one program, because jq takes long to start. What an error says is another matter.
    parts = [jq_filter(rnd) for _ in range(12)]
    return ["-c", ", ".join(f'(. as $in | try [limit(40; {p})] catch "failed")' for p in parts)], rnd.choice([b"[1,2]", b"[]", b"null", b"[[3],[],[4,5]]"]), {}


# ----- vawk -----

def awk(rnd):
    field = lambda: rnd.choice(["$1", "$2", "$3", "$5", "$NF", "$(NF+1)", "$(i+1)", "$(NF+3)"])
    value = lambda: rnd.choice([field(), field(), "x", "a[1]", "a[$4]", "NF", "$0", "1", "\"\"", "\"q\""])
    place = lambda: rnd.choice([field(), field(), field(), "x", "a[2]", "$0"])

    def step():
        pattern = rnd.choice(["/z/", "/a/", "/b/", "/^/", "/$/", "/ /", "/a*/", "\"b\""])
        return rnd.choice([
            f"n = {rnd.choice(['sub', 'gsub'])}({pattern}, \"{rnd.choice(['y', '', '&&', 'y z'])}\", {place()}); print n",
            f"n = {rnd.choice(['sub', 'gsub'])}({pattern}, \"{rnd.choice(['y', '', '&'])}\"); print n",
            f"x = {value()}",
            f"if ({value()} == {value()}) print \"same\"",
            f"if ({value()} < {value()}) print \"less\"",
            f"print length({value()}), index({value()}, \"a\"), substr({value()}, 2)",
            f"print toupper({value()}) {value()}",
            f"print split({value()}, b), b[1]",
            f"print match({value()}, {pattern}), RSTART, RLENGTH",
            f"print ({value()} in a), length(a)",
            f"n = (getline {rnd.choice(['$2', '$5', '$(NF+1)', 'x', 'a[3]'])} < \"{rnd.choice(['/dev/null', 'none', 'more'])}\"); print n",
            f"{place()} = {value()}",
            f"{rnd.choice(['x', '$2', '$4'])}{rnd.choice(['++', '--', ' += 2'])}",
            f"delete a[{field()}]",
            f"i = {rnd.choice(['0', '1', '3'])}",
            f"print and({rnd.randint(0, 99)}, {rnd.randint(0, 99)}), or({rnd.randint(0, 99)}, 5), xor({rnd.randint(0, 99)}, 7), lshift(3, {rnd.randint(0, 40)}), rshift({rnd.randint(0, 9999)}, 2), compl({rnd.randint(0, 9)})",
            f"print strtonum(\"{rnd.choice(['0x1f', '017', '08', '1e2', ' 7', 'q', '0x', '-3', '1.5'])}\")",
            "$1 = $1",
            "n = 0; for (k in a) if (k == 10) n++; print n",
        ])

    begin = rnd.choice(["", "", "FS = \",\"; ", "FS = \"\\t\"; "]) + rnd.choice(["", "", "OFS = \"-\"; "])
    body = "; print \"<\" $0 \">\"; print NF; ".join(step() for _ in range(rnd.randint(1, 5)))
    lines = [rnd.choice(["a   b", " a b  c ", "", "a,b,,c", "x\ty  z", "10 1e1 010", "a", "   ", "ab,ba", "1e1", "0"]) for _ in range(4)]
    program = f"BEGIN {{ {begin}a[\"010\"]; a[1] = 10 }} {{ {body}; print \"<\" $0 \">\"; print NF }}"
    return [program], "\n".join(lines + [""]).encode(), {"more": b"m  n\no\n"}


# ----- vsed -----

def sed(rnd):
    extended = rnd.random() < 0.4
    group = "(a|b)" if extended else "\\(a\\|b\\)"
    parts = [rnd.choice(["\\<", "\\>", "\\b", "^", "$", "\\`", "\\'", "a", "b", ".", "[ab]", "\\w", "\\W", " ", group, "\\*", "x"])
             + rnd.choice(["", "", "", "*", "*", "?" if extended else "\\?", "+" if extended else "\\+"]) for _ in range(rnd.randint(1, 3))]
    given = "".join(f"{x}\n" for x in rnd.choices(["a*b cd", "*a", "ab ab", "", " a ", "b*b*", "a", "xa  b", "a+b?"], k=5))
    return [*(["-E"] if extended else []), f"s/{''.join(parts)}/<&>/{rnd.choice(['', 'g', '2', 'gp'])}"], given.encode(), {}


# ----- vdiff -----

def diff(rnd):
    pool = [b"a", b"b", b"\ta", b"a ", b" a", b"A", b"", b"x\ty", b"c\r", b"."]
    words = rnd.sample(pool, rnd.randint(2, 6))

    def text(lines):
        out = b"".join(line + b"\n" for line in lines)
        return out[:-1] if rnd.random() < 0.25 else out

    one = [rnd.choice(words) for _ in range(rnd.choice([0, 1, 3, 8]))]
    two = list(one)
    for _ in range(rnd.randint(0, 3)):
        i = rnd.randint(0, len(two))
        two[i:i + rnd.randint(0, 2)] = [rnd.choice(pool) for _ in range(rnd.randint(0, 2))]
    how = rnd.choice([[], ["-u"], ["-c"], ["-e"], ["-U0"], ["-C1"], ["-q"], ["-y", "-W40"]])
    more = [o for o in ["-T", "-t", "-i", "-b", "-w", "-B", "-a", "-s", "--label=x", "--strip-trailing-cr"] if rnd.random() < 0.18]
    second = rnd.choice(["b"] * 9 + ["a"])
    return [*how, *more, "a", second], b"", {"a": text(one), "b": text(two)}


MAKE = {"vjq": (jq, 60), "vawk": (awk, 500), "vsed": (sed, 500), "vdiff": (diff, 500)}


def dated(text):
    """The heads of `diff -u` and `-c` have the times of the files."""
    return re.sub(rb"\d{4}-\d\d-\d\d \d\d:\d\d:\d\d\.\d+ \+0000", b"TIME", text)


def compare(tool, program, seed):
    rnd = random.Random(seed)
    options, given, files = MAKE[tool][0](rnd)
    with tempfile.TemporaryDirectory() as d:
        for name, content in files.items():
            with open(os.path.join(d, name), "wb") as f:
                f.write(content)
        theirs = run(LIKE[tool][0] + options, given, d)
        ours = run([program, *options], given, d)
    ours, theirs = (ours[0], dated(ours[1])), (theirs[0], dated(theirs[1]))
    if ours == theirs:
        return None
    if tool == "vjq" and ours[0] == theirs[0]:
        for i, (a, b) in enumerate(zip(ours[1].split(b"\n"), theirs[1].split(b"\n"))):
            if a != b:
                part = options[1].split("(. as $in | try ")[i + 1]
                return f"seed {seed}: {part}\n  input {given!r}\n  {tool}: {a!r}\n  {LIKE[tool][0][0]}: {b!r}"
    return f"seed {seed}: {options}\n  input {given!r} {files}\n  {tool}: {ours}\n  {LIKE[tool][0][0]}: {theirs}"


def main():
    tool, program = sys.argv[1], os.path.abspath(sys.argv[2])
    option = lambda name, otherwise: int(sys.argv[sys.argv.index(name) + 1]) if name in sys.argv else otherwise
    like, version = LIKE[tool]
    try:
        said = subprocess.run(like + ["--version"], capture_output=True, text=True).stdout.split("\n")[0]
    except FileNotFoundError:
        said = "nothing"
    if not re.match(version, said):
        print(f"skipped: {tool} is compared with {like[0]} of the version that it is made after, and here is {said}")
        return
    first = option("--seed", 1)
    with concurrent.futures.ThreadPoolExecutor(3) as pool:
        found = [x for x in pool.map(lambda s: compare(tool, program, s), range(first, first + option("--cases", MAKE[tool][1]))) if x]
    for x in found[:option("--show", 5)]:
        print(x)
    sys.exit(f"{tool}: {len(found)} differences" if found else 0)


if __name__ == "__main__":
    main()
