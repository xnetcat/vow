"""vfd against fd and find: the directories of apps/walk/generate.py."""
import os
import subprocess
import sys


def tables(b):
    count = 100_000 * b.size // 100
    tree = b.data("many", lambda path: subprocess.run([sys.executable, os.path.join(os.path.dirname(__file__), "../walk/generate.py"), path, str(count)], check=True))
    rows = []
    for what, args, find in [
        ("everything", ["."], []),
        ("an expression", ["^zone.*[0-9]$|sched"], None),
        ("an ending", ["-e", "h", "."], ["-name", "*.h"]),
        ("a glob", ["-g", "*_lock*.c"], ["-name", "*_lock*.c"]),
        ("directories", ["-t", "d", "."], ["-type", "d"]),
        ("without the rules of `.gitignore`", ["-HI", "."], []),
        ("large files", ["-S", "+20k", "."], ["-type", "f", "-size", "+19k"]),
    ]:
        commands = {"vfd": [b.tool("vfd"), *args, tree], "fd": ["fd", *args, tree]}
        if find is not None:
            commands["find"] = ["find", tree, *find]
        rows.append((f"`{' '.join(args).replace('|', chr(92) + '|')}`<br>{what}", commands))
    yield f"A directory with {count:,} files", rows
