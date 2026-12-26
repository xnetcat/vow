"""vloc against cloc, which is written in Perl: the directories of apps/walk/generate.py. tokei and scc are not on this machine."""
import os
import subprocess
import sys


def tables(b):
    count = 100_000 * b.size // 100
    tree = b.data("many", lambda path: subprocess.run([sys.executable, os.path.join(os.path.dirname(__file__), "../walk/generate.py"), path, str(count)], check=True))
    cloc = ["cloc", "--quiet", "--hide-rate", "--skip-uniqueness"]
    yield f"A directory with {count:,} files", [
        ("by language", {"vloc": [b.tool("vloc"), "-I", "-H", tree], "cloc": [*cloc, tree]}),
        ("by file", {"vloc": [b.tool("vloc"), "-I", "-H", "--by-file", tree], "cloc": [*cloc, "--by-file", tree]}),
    ]
