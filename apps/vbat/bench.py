"""vbat against bat: C files of apps/walk/generate.py, one after the other in one file, and the same as they are."""
import glob
import os
import subprocess
import sys


def tables(b):
    count = 100_000 * b.size // 100
    tree = b.data("many", lambda path: subprocess.run([sys.executable, os.path.join(os.path.dirname(__file__), "../walk/generate.py"), path, str(count)], check=True))

    def make(path):
        with open(path, "wb") as out:
            for name in sorted(glob.glob(tree + "/**/*.c", recursive=True)):
                with open(name, "rb") as f:
                    out.write(f.read())
                if out.tell() > b.bytes(20_000_000):
                    break

    code = b.data("code.c", make)
    yield f"A C file of {os.path.getsize(code) / 1e6:.1f} MB", [
        (shown, {t: [b.tool(t) if t == "vbat" else t, "--color=always" if color else "--color=never", *args, "--file-name=a.c", code] for t in ("vbat", "bat")})
        for shown, color, args in (
            ("colours and decorations", True, ["--decorations=always", "--terminal-width=100"]),
            ("only the numbers", False, ["--decorations=always", "--terminal-width=100", "-n"]),
            ("as it is", False, ["--decorations=never"]),
        )
    ]
