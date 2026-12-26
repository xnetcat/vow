"""As queries.vow, with the C library."""
import sqlite3
import sys


def value(s):
    of = s[1:]
    if s[0] == "t":
        return of
    if s[0] == "x":
        return of.encode()
    return None if s[0] == "N" else float(of) if s[0] == "r" else int(of)


def plain(s):
    return "".join(c for c in s if c.isascii() and c.isalnum())


def cell(v):
    if v is None:
        return "n"
    if isinstance(v, int):
        return f"i{v}"
    if isinstance(v, float):
        return "r"
    return "t" + plain(v) if isinstance(v, str) else "x" + plain(v.decode("latin-1"))


c = None
print("SQLite", sqlite3.sqlite_version)
for line in sys.stdin:
    line = line.rstrip("\n")
    if line[:1] == "S":
        c = sqlite3.connect(":memory:", isolation_level=None)
        c.text_factory = lambda b: b.decode("latin-1")
        try:
            c.executescript(line[2:])
        except sqlite3.Error as e:
            print(f"schema: E {e}")
    elif line:
        q, *values = line[2:].split("\t")
        c.execute("begin")
        try:
            # `?1` stands for a name here.
            values = [value(v) for v in values]
            rows = c.execute(q, {str(i + 1): v for i, v in enumerate(values)} if "?1" in q else values).fetchall()
            print("R" + "".join("".join(" " + cell(v) for v in r) + " ;" for r in rows))
        except sqlite3.Error as e:
            print(f"E {e}")
        if c.in_transaction:
            c.execute("rollback")
