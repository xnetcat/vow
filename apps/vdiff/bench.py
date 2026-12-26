"""vdiff against GNU diff: a file of lines with words, and the same one with changes."""
import random


def texts(b):
    def words(path):
        r = random.Random(5)
        w = "the of and to a in is it you that he was for on are with as his they be at one have this from or had by hot word".split()
        with open(path, "w") as f:
            for _ in range(b.bytes(2_000_000)):
                f.write(" ".join(r.choice(w) for _ in range(r.randrange(2, 20))) + "\n")

    old = b.data("prose", words)

    def few(path):
        r = random.Random(6)
        with open(old) as f, open(path, "w") as out:
            for line in f:
                x = r.random()
                out.write("" if x < 0.001 else f"changed line {x}\n" if x < 0.005 else line)

    def many(path):
        r = random.Random(7)
        lines = open(old).read().splitlines(True)
        with open(path, "w") as out:
            for line in lines:
                out.write(r.choice(lines) if r.random() < 0.02 else line)

    return old, b.data("prose-few", few), b.data("prose-many", many)


def tables(b):
    old, few, many = texts(b)
    rows = []
    for shown, args in (
        ("one line in 200 changed", [old, few]),
        ("the same, `-u`", ["-u", old, few]),
        ("the same, `-w`", ["-w", old, few]),
        ("the same, `-y`", ["-y", old, few]),
        ("the same, `-q`", ["-q", old, few]),
        ("one line in 50 replaced by another one of the file", [old, many]),
        ("the same file twice", [old, old]),
    ):
        rows.append((shown, {"vdiff": [b.tool("vdiff"), *args], "diff": ["diff", *args]}))
    yield "A file of 25 MB with 500,000 lines", rows
