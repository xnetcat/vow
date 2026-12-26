"""vwc against GNU wc: all the source files of apps/walk/generate.py in one, and the same with letters beyond ASCII."""
import os
import subprocess
import sys


def tables(b):
    script = os.path.join(os.path.dirname(__file__), "../walk/generate.py")
    count = 16_000 * b.size // 100
    tree = b.data("tree", lambda path: subprocess.run([sys.executable, script, path, str(count)], check=True))

    def joined(change):
        def make(path):
            with open(path, "wb") as f:
                for _ in range(4):
                    for top, dirs, names in os.walk(tree):
                        dirs.sort()
                        for name in sorted(names):
                            if name.endswith((".h", ".c")):
                                with open(os.path.join(top, name), "rb") as part:
                                    f.write(change(part.read()))

        return make

    files = {
        "ASCII": b.data("wc.ascii", joined(lambda s: s)),
        "Greek": b.data("wc.greek", joined(lambda s: s.translate(bytes(range(256))).replace(b"e", "ε".encode()).replace(b"o", "ο".encode()))),
    }
    rows = []
    for kind, path in files.items():
        for args, what in ((["-l"], "lines"), ([], "lines, words, bytes"), (["-m"], "characters"), (["-L"], "the longest line")):
            if kind == "ASCII" or args != ["-l"]:
                rows.append((f"{kind}: `{' '.join(args)}`<br>{what}" if args else f"{kind}<br>{what}", {
                    "vwc": [b.tool("vwc"), *args, path],
                    "wc": ["env", "LC_ALL=C.UTF-8", "wc", *args, path],
                }))
    size = os.path.getsize(files["ASCII"]) / 1e6
    yield f"A file of {size:.0f} MB", rows

    def names(path):
        with open(path, "wb") as f:
            for top, _, files in os.walk(tree):
                f.write(b"".join(os.fsencode(os.path.join(top, name)) + b"\0" for name in files))

    listed = b.data("wc.names", names)
    yield f"{count:,} files", [("`--files0-from`<br>lines, words, bytes", {
        "vwc": [b.tool("vwc"), f"--files0-from={listed}"],
        "wc": ["env", "LC_ALL=C.UTF-8", "wc", f"--files0-from={listed}"],
    })]
