"""vsed against GNU sed: one file of lines with words, the size of a large log."""
import random


def words(b):
    def make(path):
        r = random.Random(5)
        w = """the of and to a in is it you that he was for on are with as his they be at one have this from or had by hot word but what
            some we can out other were all there when up use your how said an each she colour error Error warning failed path/to/file
            127.0.0.1 2024-05-01 foo_bar x=12""".split()
        with open(path, "w") as f:
            for _ in range(b.bytes(2_000_000)):
                f.write(" ".join(r.choice(w) for _ in range(r.randrange(2, 16))) + "\n")

    return b.data("words", make)


def tables(b):
    path = words(b)
    rows = []
    for args in (
        ["s/colour/color/g"],
        [r"s/[0-9]\{4\}-[0-9]*/DATE/"],
        ["-E", r"s/(foo)_(bar)/\2 \1/g"],
        ["-E", r"s/\b[a-z]/\U&/g"],
        ["s/ .*//"],
        ["s/e/E/g"],
        ["-n", "/error/p"],
        ["-n", "/error/Ip"],
        ["/error/d"],
        ["-n", "$="],
        ["p"],
        ["y/abc/xyz/"],
        [r"N;s/\n/ /"],
        ["G"],
        ["100,200000d;/foo/,/warn/s/the/THE/"],
    ):
        shown = " ".join(a if a.startswith("-") else f"'{a}'" for a in args)
        rows.append((f"`{shown}`".replace("|", "\\|"), {
            "vsed": [b.tool("vsed"), *args, path],
            "sed": ["env", "LC_ALL=C.UTF-8", "sed", *args, path],
        }))
    import os

    yield f"A file of {os.path.getsize(path) / 1e6:.0f} MB with {b.bytes(2_000_000):,} lines", rows
