#!/usr/bin/env python3
"""Compares std/diff.vow with the programs `diff` and `patch` on random texts.

    python3 ci/diff_test.py PROGRAM [--seed N]

PROGRAM is crates/cli/tests/std/peer/diff.vow, built. For every pair of texts: `patch` makes the second text of the first one and the
patch of std/diff.vow, with and without lines around the changes, and so does std/diff.vow with the patch of `diff -u`; the patch changes as few lines as the
one of `diff --minimal`; and the edits by words give the second text."""
import concurrent.futures
import os
import random
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
CASES = 600


def text(rnd):
    """A text of few different lines, so that many of them are the same, now and then without a last newline."""
    words = [b"", b"a", b"b", b"c d", b"-", b"--- x", b"+++ y", b"@@ -1 +1 @@", b"\\ z", b"\xc3\xa9\xff", b"\t", b"x\r", b"diff a b"]
    lines = [rnd.choice(words[:rnd.randint(1, len(words))]) for _ in range(rnd.choice([0, 1, 2, 5, 12, 40]))]
    out = b"".join(line + b"\n" for line in lines)
    return out[:-1] if rnd.random() < 0.3 and not out.endswith(b"\n\n") and out != b"\n" else out


def changed(rnd, data):
    if rnd.random() < 0.2:
        return text(rnd)
    lines = data.splitlines(True) if b"\r" not in data else [x + b"\n" for x in data.split(b"\n")[:-1]]
    for _ in range(rnd.randint(0, 5)):
        i = rnd.randint(0, len(lines))
        what = rnd.random()
        if what < 0.4:
            lines[i:i + rnd.randint(1, 4)] = []
        elif what < 0.8:
            lines[i:i] = [rnd.choice([b"a\n", b"new\n", b"\n", b"c d\n", b"\\ q\n"])] * rnd.randint(1, 3)
        else:
            lines[i:i + 2] = lines[i:i + 2][::-1]
    out = b"".join(lines)
    return out[:-1] if rnd.random() < 0.2 and out[-2:-1] not in (b"\n", b"") else out


def count(patch):
    """How many lines a patch takes away or puts in."""
    return sum(line[:1] in (b"-", b"+") for line in patch.split(b"\n")[2:])


def ask(program, rows):
    lines = "".join(f"{op} {a.hex() or '-'} {b.hex() or '-'}\n" for op, a, b in rows)
    run = subprocess.run([program], input=lines, capture_output=True, text=True, timeout=60, check=True)
    return [bytes.fromhex(line) if line != "-" else b"" for line in run.stdout.split("\n")[:len(rows)]]


def with_tools(case):
    """What `patch` makes of the two patches, and the patch of `diff`."""
    a, b, patches = case
    with tempfile.TemporaryDirectory() as d:
        paths = [os.path.join(d, n) for n in ("a", "b", "p", "out")]
        for path, data in zip(paths, (a, b)):
            with open(path, "wb") as f:
                f.write(data)
        out = []
        for patch in patches:
            with open(paths[2], "wb") as f:
                f.write(patch)
            with open(paths[3], "wb") as f:
                f.write(a)
            run = subprocess.run(["patch", "--binary", "-s", "-F0", "-o", paths[3], paths[0], paths[2]], capture_output=True, timeout=30)
            with open(paths[3], "rb") as f:
                out.append(f.read() if run.returncode == 0 and patch else a if not patch else run.stdout + run.stderr)
        run = subprocess.run(["diff", "-u", "--minimal", "--label", "x", "--label", "y", "-a", paths[0], paths[1]], capture_output=True, timeout=30)
        return out, run.stdout


def main():
    rnd = random.Random(int(sys.argv[3]) if len(sys.argv) > 3 else 1)
    program = sys.argv[1]
    pairs = []
    for _ in range(CASES):
        a = text(rnd)
        pairs.append((a, changed(rnd, a)))
    ops = ("diff", "diff0", "words")
    got = ask(program, [(op, a, b) for op in ops for a, b in pairs])
    n = len(pairs)
    with concurrent.futures.ThreadPoolExecutor(4) as pool:
        tools = list(pool.map(with_tools, [(a, b, (got[i], got[n + i])) for i, (a, b) in enumerate(pairs)]))
    back = ask(program, [("apply", a, tools[i][1]) for i, (a, _) in enumerate(pairs)] + [("apply", a, got[k * n + i]) for k in (0, 1) for i, (a, _) in enumerate(pairs)])
    wrong = []
    for i, (a, b) in enumerate(pairs):
        (made, made0), theirs = tools[i]
        if made != b:
            wrong.append((a, b, "patch", made))
        if made0 != b:
            wrong.append((a, b, "patch without lines around", made0))
        if count(got[i]) != count(theirs):
            wrong.append((a, b, f"{count(theirs)} changed lines", got[i]))
        for k, name in enumerate(("the patch of diff", "its own patch", "its own patch without lines around")):
            if back[k * n + i] != b"ok: " + b:
                wrong.append((a, b, name + " applied", back[k * n + i]))
        out, at = b"", 0
        for line in got[2 * n + i].split(b"\n")[:-1]:
            place, old, to, new = map(int, line.split())
            out += a[at:place] + b[to:to + new]
            at = place + old
        if out + a[at:] != b:
            wrong.append((a, b, "words", out + a[at:]))
    print(f"{n} pairs of texts; {len(wrong)} wrong")
    for a, b, what, result in wrong[:5]:
        print(f"  {what}\n    a    {a!r}\n    b    {b!r}\n    got  {result!r}")
    sys.exit(1 if wrong else 0)


main()
