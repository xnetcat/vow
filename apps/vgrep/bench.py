"""vgrep against ripgrep and grep: the files of apps/walk/generate.py, and all of them in one file."""
import os
import random
import re
import subprocess
import sys

PATTERNS = [
    (["mutex_lock_rcu"], "a word that is nowhere"),
    (["kmalloc_wait"], "one word"),
    (["-l", "mutex_lock"], "names of files only"),
    (["-c", "return"], "a frequent word, counted"),
    (["(?i)export_symbol"], "small and capital letters"),
    ([r"[a-z]+_lock\("], "a word behind letters"),
    (["EXPORT_SYMBOL_GPL|Copyright|zone_queue"], "one of three words"),
    ([r"struct\s+\w+_operations\s*\{"], "words and classes"),
    ([r"0x[0-9a-f]{8}\b"], "only two letters to look for"),
    ([r"[A-Z][a-z]+ [A-Z][a-z]+ <"], "no word at all"),
]


def tables(b):
    count = 16_000 * b.size // 100
    tree = b.data("tree", lambda path: subprocess.run([sys.executable, os.path.join(os.path.dirname(__file__), "../walk/generate.py"), path, str(count)], check=True))

    def whole(path):
        with open(path, "wb") as f:
            for top, dirs, names in os.walk(tree):
                dirs.sort()
                for name in sorted(names):
                    if name.endswith((".h", ".c", ".S")):
                        with open(os.path.join(top, name), "rb") as part:
                            f.write(part.read())

    one = b.data("one", whole)
    rg = ["rg", "--no-config", "--no-heading", "--color=never"]
    # How an expression is written for `grep -E`, which has no `(?i)`, `\w` or `\s`.
    posix = lambda e: e.replace("(?i)", "").replace(r"\s", "[[:space:]]").replace(r"\w", "[[:alnum:]_]").replace(r"\{", "[{]")
    shown = lambda args: f"`{' '.join(args).replace('|', chr(92) + '|')}`"
    many, single = [], []
    for args, what in PATTERNS:
        # `(?-u)`: letters, digits and spaces of ASCII, as in vgrep.
        theirs = args[:-1] + ["(?-u)" + args[-1]]
        commands = {
            "vgrep": [b.tool("vgrep"), *args, tree],
            "rg --sort=path": [*rg, "--sort=path", *theirs, tree],
            "rg": [*rg, *theirs, tree],
        }
        if "-c" not in args:  # `grep -c` names all files
            plain = args[:-1] + (["-i"] if "(?i)" in args[-1] else [])
            commands["grep -rE"] = ["grep", "-rE", *plain, posix(args[-1]), tree]
        many.append((f"{shown(args)}<br>{what}", commands))
        if "-l" not in args:
            single.append((shown(args), {"vgrep": [b.tool("vgrep"), *args, one], "rg": [*rg, *theirs, one]}))
    yield f"A directory with {count:,} files", many
    yield f"One file of {os.path.getsize(one) / 1e6:.0f} MB", single
    yield "The same file, and many words", list(words(b, one, rg))


def words(b, one, rg):
    """Lists of words. One in 50 is a word of the file, the others are such words backwards."""
    with open(one, "rb") as f:
        found = sorted(set(re.findall(rb"[A-Za-z_]{6,}", f.read())))
    random.Random(1).shuffle(found)
    for n in (100, 1000, 10000):
        path = b.data(f"words{n}", lambda path: open(path, "wb").write(b"".join((w if i % 50 == 0 else w[::-1]) + b"\n" for i, w in enumerate(found[:n]))))
        args = ["-c", "-F", "-f", path]
        yield f"`-c -F -f words`<br>{min(n, len(found)):,} words", {"vgrep": [b.tool("vgrep"), *args, one], "rg": [*rg, *args, one], "grep": ["grep", *args, one]}
