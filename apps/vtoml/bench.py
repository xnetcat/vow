"""vtoml against Python with tomllib: a lock file with many packages. taplo and dasel are not on this machine."""


def tables(b):
    count = 40_000 * b.size // 100

    def make(path):
        with open(path, "w") as f:
            for i in range(count):
                f.write(f'[[package]]\nname = "package-{i}"\nversion = "1.{i % 70}.{i % 9}"\nsource = "registry+https://example.org/index"\n')
                f.write(f'dependencies = [\n "package-{i // 2}",\n "package-{i // 3}",\n]\n\n')

    lock = b.data("lock.toml", make)
    last = count - 1
    read = "import sys, tomllib\nx = tomllib.load(open(sys.argv[1], 'rb'))\nprint(x['package'][int(sys.argv[2])]['version'])"
    vtoml = b.tool("vtoml")
    yield f"A lock file with {count:,} packages", [
        ("one value", {"vtoml": [vtoml, "get", lock, f"package.{last}.version"], "tomllib": ["python3", "-I", "-c", read, lock, str(last)]}),
        ("one change", {"vtoml": [vtoml, "set", "-p", lock, f"package.{last}.version", '"2"']}),
        ("the layout", {"vtoml": [vtoml, "fmt", "-p", lock]}),
    ]
