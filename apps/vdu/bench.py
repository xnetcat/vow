"""vdu against du of GNU coreutils: the directories of apps/walk/generate.py."""
import os
import subprocess
import sys


def tables(b):
    count = 100_000 * b.size // 100
    tree = b.data("many", lambda path: subprocess.run([sys.executable, os.path.join(os.path.dirname(__file__), "../walk/generate.py"), path, str(count)], check=True))
    rows = []
    for what, args in [
        ("the sum", ["-s"]),
        ("a line for each directory", []),
        ("a line for each file", ["-a"]),
        ("two levels, for people", ["-h", "-d2"]),
        ("a pattern", ["--exclude=*.h", "-s"]),
    ]:
        rows.append((f"`{' '.join(args).replace('*', chr(92) + '*')}`<br>{what}" if args else what, {
            "vdu": [b.tool("vdu"), *args, tree], "du": ["du", *args, tree],
        }))
    yield f"A directory with {count:,} files", rows
