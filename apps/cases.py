#!/usr/bin/env python3
"""Fills in what the cases of a tool expect, by running the program that the tool is like.

    python3 apps/cases.py vgrep        # apps/vgrep/cases.txt; needs ripgrep 14.1

The lines of `cases.txt` have fields with tabs between them, in which \\n, \\t, \\\\ and \\xNN stand for bytes:

    like    PROGRAM ARG...   the program, with the options that it always gets
    errors                   what it prints about errors is written down and compared, too
    sorted                   its lines come in any order, and are sorted here; the tool prints them in this order
    unordered                the same, and the tool has an order of its own: the tests sort its lines, too
    steady                   it sometimes prints the same in another order: it is asked until it said the same three times,
                             and what is written down stays if only the order is another
    file    PATH  CONTENT    a file that is there for all cases
    dir     PATH             an empty directory
    link    PATH  TARGET     a symbolic link
    run     ARGUMENT...      a case: the tool runs in the directory with the files
    env     NAME  VALUE      a variable of the environment for this case
    in      TEXT             what it reads from its standard input, which is empty otherwise
    out     LINE             a line that it prints; this script writes these
    err     LINE             the same for errors
    status  N

Lines that begin with # are comments. A case after a comment that begins with `# ours` is about something in which the tool is different on purpose, or that the
other program lacks: what it expects was written by hand and stays. `crates/cli/tests/apps` runs the cases with our tools.
"""

import os
import re
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))


def plain(field):
    return re.sub(
        rb"\\(n|t|\\|x[0-9a-f]{2})",
        lambda m: {b"n": b"\n", b"t": b"\t", b"\\": b"\\"}.get(m[1]) or bytes([int(m[1][1:] or b"0", 16)]),
        field,
    )


def escaped(text):
    r = b""
    for b in text:
        if b == 92:
            r += b"\\\\"
        elif b == 9:
            r += b"\\t"
        elif b < 32 or 126 < b:
            r += b"\\x%02x" % b
        else:
            r += bytes([b])
    return r


def lines(kind, text):
    if text and not text.endswith(b"\n"):
        # Rare; the last line is marked as one without an end.
        kept = text.split(b"\n")
        return [kind + b"\t" + escaped(x) for x in kept[:-1]] + [kind + b"-\t" + escaped(kept[-1])]
    return [kind + b"\t" + escaped(x) for x in text.split(b"\n")[:-1]]


def main():
    path = os.path.join(HERE, sys.argv[1], "cases.txt")
    source = open(path, "rb").read().split(b"\n")
    head = [line.split(b"\t") for line in source]
    program = [plain(f) for f in next(f for f in head if f[0] == b"like")[1:]]
    errors, ordered, steady = [b"errors"] in head, [b"sorted"] in head or [b"unordered"] in head, [b"steady"] in head
    out = []
    with tempfile.TemporaryDirectory() as top:
        root = os.path.join(top, "files")
        os.mkdir(root)
        for fields in head:
            if fields[0] in (b"file", b"dir", b"link"):
                name = os.path.join(os.fsencode(root), plain(fields[1]))
                os.makedirs(os.path.dirname(name), exist_ok=True)
                if fields[0] == b"file":
                    with open(name, "wb") as f:
                        f.write(plain(fields[2]))
                elif fields[0] == b"dir":
                    os.makedirs(name, exist_ok=True)
                else:
                    os.symlink(plain(fields[2]), name)
        i = 0
        while i < len(source):
            fields = source[i].split(b"\t")
            if fields[0].startswith(b"# ours"):
                # Kept as it is, up to the next empty line, comment or case after its own.
                end = i + 2
                while end < len(source) and source[end] and not source[end].startswith((b"run\t", b"# ours")):
                    end += 1
                out += source[i:end]
                i = end
                continue
            if fields[0] in (b"out", b"out-", b"err", b"err-", b"status"):
                i += 1
                continue
            out.append(source[i])
            i += 1
            if fields[0] != b"run":
                continue
            given, before = b"", []
            for line in source[i:]:
                if line.startswith((b"out\t", b"out-\t")):
                    before.append(line)
                elif line.startswith((b"run\t", b"#")):
                    break
            env = dict(os.environ, HOME=top)
            # It is that of whoever runs this, and not `root`.
            env.pop("PWD", None)
            env.pop("XDG_CONFIG_HOME", None)
            while i < len(source) and source[i].startswith((b"in\t", b"env\t")):
                more = source[i].split(b"\t")
                if more[0] == b"env":
                    env[os.fsdecode(more[1])] = os.fsdecode(more[2])
                else:
                    given = plain(source[i][3:])
                out.append(source[i])
                i += 1
            # Without a text to read, there is none, and not an empty one.
            source_of = {"input": given} if given else {"stdin": subprocess.DEVNULL}
            seen = {}
            while max(seen.values(), default=0) < (3 if steady else 1):
                ran = subprocess.run(program + [plain(f) for f in fields[1:]], cwd=root, env=env, capture_output=True, **source_of)
                seen[ran.stdout] = seen.get(ran.stdout, 0) + 1
            text = re.sub(rb'("elapsed(?:_total)?":)\{[^}]*\}', rb"\1{}", ran.stdout)
            if ordered:
                text = b"".join(sorted(text.splitlines(keepends=True)))
            printed = lines(b"out", text)
            out += before if steady and sorted(before) == sorted(printed) else printed
            if errors:
                out += lines(b"err", ran.stderr)
            out.append(b"status\t%d" % ran.returncode)
    with open(path, "wb") as f:
        f.write(b"\n".join(out))


if __name__ == "__main__":
    main()
