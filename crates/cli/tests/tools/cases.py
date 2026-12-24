#!/usr/bin/env python3
"""Fills in what the cases in a file expect, by running the program that the tool is compared with.

    python3 cases.py vgrep.txt        # needs ripgrep 14.1
    python3 cases.py vjq.txt          # needs jq 1.7

The lines of a file have fields with tabs between them, in which \\n, \\t, \\\\ and \\xNN stand for bytes:

    file  PATH  CONTENT     a file that is there for all cases
    run   ARGUMENT...       a case: the tool runs in the directory with the files
    in    TEXT              what it reads from its standard input, which is empty otherwise
    out   LINE              a line that it prints; this script writes these
    err   LINE              the same for errors, only for jq
    status  N

Lines that begin with # are comments. `crates/cli/tests/tools.rs` runs the cases with our tools.
"""

import os
import re
import subprocess
import sys
import tempfile

PROGRAMS = {
    "vgrep.txt": ["rg", "--no-config", "--no-heading", "--color=never", "--sort=path"],
    "vjq.txt": ["jq", "-M"],
}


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
    path = sys.argv[1]
    program = PROGRAMS[os.path.basename(path)]
    source = open(path, "rb").read().split(b"\n")
    out = []
    with tempfile.TemporaryDirectory() as top:
        root = os.path.join(top, "files")
        os.mkdir(root)
        for line in source:
            fields = line.split(b"\t")
            if fields[0] == b"file":
                name = os.path.join(os.fsencode(root), plain(fields[1]))
                os.makedirs(os.path.dirname(name), exist_ok=True)
                with open(name, "wb") as f:
                    f.write(plain(fields[2]))
        i = 0
        while i < len(source):
            fields = source[i].split(b"\t")
            if fields[0] in (b"out", b"out-", b"err", b"err-", b"status"):
                i += 1
                continue
            out.append(source[i])
            i += 1
            if fields[0] != b"run":
                continue
            given = b""
            if i < len(source) and source[i].startswith(b"in\t"):
                given = plain(source[i][3:])
                out.append(source[i])
                i += 1
            env = dict(os.environ, PWD=root, HOME=top)
            env.pop("XDG_CONFIG_HOME", None)
            # Without a text to read, there is none, and not an empty one.
            source_of = {"input": given} if given else {"stdin": subprocess.DEVNULL}
            ran = subprocess.run(program + [plain(f) for f in fields[1:]], cwd=root, env=env, capture_output=True, **source_of)
            text = re.sub(rb'("elapsed(?:_total)?":)\{[^}]*\}', rb"\1{}", ran.stdout)
            out += lines(b"out", text)
            if program[0] == "jq":
                out += lines(b"err", ran.stderr)
            out.append(b"status\t%d" % ran.returncode)
    with open(path, "wb") as f:
        f.write(b"\n".join(out))


main()
