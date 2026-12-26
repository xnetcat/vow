"""vsort against GNU sort in the locale C: lines of words and numbers from a random generator with a fixed seed."""
import random


def lines(b, name, bytes_, line):
    def make(path):
        r = random.Random(1)
        left = bytes_
        with open(path, "w") as f:
            while 0 < left:
                part = "".join(line(r) for _ in range(20_000))
                f.write(part)
                left -= len(part)

    return b.data(name, make)


def tables(b):
    syllables = [a + e for a in "bdfgklmnprstvz" for e in "aeiou"]
    word = lambda r: "".join(r.choices(syllables, k=r.randint(1, 4)))
    size = b.bytes(200_000_000)
    words = lines(b, "sort.words", size, lambda r: " ".join(word(r) for _ in range(6)) + "\n")
    urls = lines(b, "sort.urls", size, lambda r: f"https://www.example.com/{word(r)}/{word(r)}/{r.randint(1, 999)}\n")
    numbers = lines(b, "sort.numbers", size // 4, lambda r: f"{r.randint(-10**9, 10**9)}\n")
    table = lines(b, "sort.table", size, lambda r: f"{r.randint(1, 10**7)},{word(r)},{r.random() * 1000:.2f},{word(r)} {word(r)}\n")
    few = lines(b, "sort.few", size, lambda r: f"{r.choice(['GET', 'POST'])} /{r.choice(syllables)}/{r.choice(syllables)} {r.choice([200, 404, 500])}\n")
    rows = []
    for what, args, path in [
        ("words", [], words),
        ("addresses that begin with the same bytes", [], urls),
        ("numbers", ["-n"], numbers),
        ("a table, by a text in it", ["-t,", "-k2,2"], table),
        ("a table, by a number in it and then by a text, backwards", ["-t,", "-k3,3nr", "-k2,2"], table),
        ("many equal lines, each once", ["-u"], few),
        ("words, with a quarter of the text in the memory", ["-S", f"{size // 4000}K"], words),
    ]:
        rows.append((f"`{' '.join(args) or 'no option'}`<br>{what}", {"vsort": [b.tool("vsort"), *args, path], "sort": ["env", "LC_ALL=C", "sort", *args, path]}))
    yield f"Files of {size / 1e6:.0f} MB, and of {size / 4e6:.0f} MB for the numbers", rows
