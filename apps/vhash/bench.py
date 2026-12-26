"""vhash against cksum of GNU coreutils, which has SHA-2 in assembly. b3sum is not on this machine: BLAKE3 stands beside SHA-256."""
import os


def data(b):
    def one(path):
        with open(path, "wb") as f:
            for _ in range(b.bytes(400)):
                f.write(os.urandom(1_000_000))

    def many(path):
        os.makedirs(path)
        for i in range(1000):
            with open(f"{path}/{i}", "wb") as f:
                f.write(os.urandom(b.bytes(400_000)))

    return b.data("random", one), b.data("random-files", many)


def tables(b):
    one, many = data(b)
    files = sorted(os.path.join(many, name) for name in os.listdir(many))
    for title, args in ((f"One file of {b.bytes(400)} MB", [one]), (f"1,000 files of {b.bytes(400)} kB", files)):
        rows = [("BLAKE3", {"vhash": [b.tool("vhash"), *args], "cksum, SHA-256": ["cksum", "-a", "sha256", "--untagged", *args]})]
        for kind in ("sha256", "sha512"):
            rows.append((kind.upper(), {
                "vhash": [b.tool("vhash"), "-a", kind, *args],
                "cksum": ["cksum", "-a", kind, "--untagged", *args],
            }))
        yield title, rows
