#!/usr/bin/env python3
"""generate.py DIRECTORY FILES: a tree of source code, the same in every run.

About FILES files in directories up to six deep, 4 KB each on average with a few long ones, in lines like those of a kernel written in
C: comments, functions, tables of numbers. With `.gitignore` files in some directories, files that those leave out, hidden files and
a few with zero bytes.
"""
import os
import random
import sys

top, count = sys.argv[1], int(sys.argv[2])
rng = random.Random(11)
WORDS = "alloc attr bio block bus byte cache cell chip clock cmd core cpu ctrl data dev dma driver entry event fault fd file flag frame free group handle head host index info inode irq key kmalloc len level line link list lock map mask mem mode mount mutex name net next node offset ops page parent pci phys pin port probe queue range read reg request reset ring root rx sched size skb slot sock spin state stats sync table task timer token tx type unit user vec vm wait work write zone".split()
TYPES = "int long bool u8 u16 u32 u64 size_t void".split()
NAMES = "Andrew Boris Clara David Elena Frank Grete Hanna Ingo Jonas Karin Linus Maria Nadia Oskar Paula".split()
# As in real text, few words are most of it.
WEIGHTS = [1 / (k + 3) for k in range(len(WORDS))]
rng.shuffle(WORDS)


def word():
    return rng.choices(WORDS, WEIGHTS)[0]


def name():
    return "_".join(word() for _ in range(rng.choice((1, 2, 2, 3))))


def prose(n):
    return " ".join(rng.choice(("the", "a", "of", "is", "to", word(), word())) for _ in range(n))


def lines():
    kind = rng.randrange(20)
    if kind == 0:
        a, b = rng.choice(NAMES), rng.choice(NAMES)
        return [f"/* Copyright (C) {rng.randrange(1995, 2025)} {a} {b} <{a.lower()}@example.org> */"]
    if kind < 4:
        return ["/*"] + [f" * {prose(rng.randrange(6, 14))}" for _ in range(rng.randrange(1, 6))] + [" */"]
    if kind < 7:
        return [f"#define {name().upper()}\t0x{rng.randrange(1 << rng.choice((8, 16, 32))):08x}" for _ in range(rng.randrange(1, 12))]
    if kind == 7:
        return [f"struct {name()}_operations {{"] + [f"\t{rng.choice(TYPES)} (*{word()})(struct {name()} *{word()});" for _ in range(rng.randrange(1, 9))] + ["};"]
    if kind == 8:
        return [f"static const u16 {name()}[] = {{"] + ["\t" + ", ".join(f"0x{rng.randrange(65536):04x}" for _ in range(8)) + "," for _ in range(rng.randrange(1, 20))] + ["};"]
    if kind == 9:
        return [f"#include <linux/{word()}.h>" for _ in range(rng.randrange(1, 6))]
    if kind == 10:
        return [f"EXPORT_SYMBOL{rng.choice(('', '_GPL'))}({name()});"]
    if kind == 11 and rng.randrange(12) == 0:
        return [f"/* München, Zürich und Århus: {prose(4)} – naïve… */"]
    lock = name()
    r = [f"static {rng.choice(TYPES)} {name()}(struct {name()} *{word()}, {rng.choice(TYPES)} {word()})", "{"]
    for _ in range(rng.randrange(1, 7)):
        k = rng.randrange(6)
        if k == 0:
            r += [f"\tif (!{word()}->{word()})", f"\t\treturn -E{rng.choice(('INVAL', 'NOMEM', 'BUSY'))};"]
        elif k == 1:
            r += [f"\t{rng.choice(('mutex', 'spin', 'rcu_read'))}_lock(&{lock}->lock);"]
        else:
            r += [f"\t{word()}->{name()} = {name()}({word()}, {rng.randrange(100)});"]
    return r + [f"\treturn {word()};", "}"]


# The files are put together from these.
BLOCKS = ["\n".join(lines() + ["", ""]).encode() for _ in range(20_000)]


def text(size):
    out, n = [], 0
    while n < size:
        out.append(BLOCKS[int(rng.random() * len(BLOCKS))])
        n += len(out[-1])
    return b"".join(out)


def main():
    dirs = [top]
    os.makedirs(os.path.join(top, ".git"))
    with open(os.path.join(top, ".git/HEAD"), "w") as f:
        f.write("ref: refs/heads/main\n")
    with open(os.path.join(top, ".gitignore"), "w") as f:
        f.write("# made by the build\n*.o\n*.ko\n.*\n!.gitignore\n/dist/\n*.mod.c\nmodules.order\ngenerated/**/tables\n")
    while len(dirs) < max(2, count // 14):
        parent = rng.choice(dirs)
        if parent[len(top):].count("/") < 6:
            path = os.path.join(parent, word() + rng.choice(("", "", str(rng.randrange(100)))))
            if not os.path.exists(path):
                os.mkdir(path)
                dirs.append(path)
    for k in range(count):
        where = rng.choice(dirs)
        kind = rng.choices((".h", ".c", ".S", ".txt", ".py", ".o", ""), (50, 30, 2, 5, 3, 6, 4))[0]
        path = os.path.join(where, ("." if rng.randrange(80) == 0 else "") + name() + kind)
        if os.path.isdir(path):
            continue
        body = text(int(min(rng.lognormvariate(7.6, 1.2), 600_000)))
        if kind == ".o":
            body = body[:2000] + b"\0\1\2\3" * 50 + body[2000:]
        with open(path, "wb") as f:
            f.write(body)
        if rng.randrange(400) == 0:
            with open(os.path.join(where, ".gitignore"), "w") as f:
                f.write(f"{word()}*\n!{word()}.h\n{word()}/\n")


main()
