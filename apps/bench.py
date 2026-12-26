#!/usr/bin/env python3
"""The tools in apps/ against the programs that they are like.

    cargo build --release -p vow-cli && python3 apps/bench.py [--vow PATH] [--runs N] [--size PERCENT] [TOOL]...

It builds the tools into target/tmp/apps, makes the data there, and prints a table for the README of each tool. `apps/TOOL/bench.py`
says what is measured: its `tables(b)` gives titles and rows, and `b` is the `Bench` below.

Each command runs once to fill the cache and then N times (5), by turns with the others; the medians are shown: the time, the
instructions of all threads in the program, the cycles in the program and in the kernel (`perf stat`), and the most memory. The output of
each command is compared with that of the second one of its row, byte by byte. Needs Linux, perf and GNU time; a program that is not
installed is left out, and the table says so.
"""
import argparse
import hashlib
import importlib.util
import os
import shutil
import statistics
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
WORK = os.path.join(ROOT, "target/tmp/apps")


class Bench:
    def __init__(self, size, vow):
        self.size = size
        # A bare name is looked for in PATH, as the shell does.
        self.vow = os.path.abspath(shutil.which(vow) or vow)
        self.work = WORK

    def tool(self, name):
        return os.path.join(WORK, name)

    def bytes(self, n):
        """So many bytes of data, or the share that `--size` asks for."""
        return n * self.size // 100

    def data(self, name, make):
        """The file `name` in the working directory; `make(path)` makes it if it is not there."""
        path = os.path.join(WORK, f"{name}.{self.size}")
        if not os.path.exists(path):
            make(path + ".new")
            os.rename(path + ".new", path)
        return path

    def script(self, script, *args):
        """What a Python script prints, as a maker for `data`."""

        def make(path):
            with open(path, "wb") as f:
                subprocess.run([sys.executable, os.path.join(HERE, script), *map(str, args)], check=True, stdout=f)

        return make


def once(command, stdout):
    """Time in ms, instructions, cycles in the program and in the kernel in millions, memory in MB."""
    log, size = os.path.join(WORK, "perf"), os.path.join(WORK, "size")
    # `time` starts the program from a small process, so that the memory is that of the program.
    events = "instructions:u,cycles:u,cycles:k,duration_time"
    measured = ["perf", "stat", "-x,", "-o", log, "-e", events, "/usr/bin/time", "-q", "-f", "%M", "-o", size]
    subprocess.run(measured + command, stdin=subprocess.DEVNULL, stdout=stdout, stderr=subprocess.DEVNULL, cwd=WORK)
    v = [line.split(",")[0] for line in open(log) if "," in line and line[0] != "#"]
    return [int(v[3]) / 1e6, int(v[0]) / 1e6, int(v[1]) / 1e6, int(v[2]) / 1e6, int(open(size).read().split()[-1]) / 1024]


def printed(command):
    child = subprocess.Popen(command, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, cwd=WORK)
    hashed, size = hashlib.sha256(), 0
    while block := child.stdout.read(1 << 20):
        hashed.update(block)
        size += len(block)
    child.wait()
    return hashed.digest(), size


def table(title, rows, runs):
    """`rows`: what is done, and the commands by name; the first is ours, the second sets the example."""
    print(f"\n### {title}\n\n| | | time | instructions | cycles | kernel | memory | output |\n|---|---|--:|--:|--:|--:|--:|---|")
    for what, commands in rows:
        missing = [name for name, c in commands.items() if not shutil.which(c[0])]
        commands = {name: c for name, c in commands.items() if name not in missing}
        outputs = {name: printed(c) for name, c in commands.items()}
        example = outputs[list(commands)[1 % len(commands)]]
        got = {name: [] for name in commands}
        with open(os.devnull, "wb") as sink, open(os.path.join(WORK, "out"), "wb") as file:
            for _ in range(runs):
                for name, c in commands.items():
                    # grep stops at the first match if its output is /dev/null, and ripgrep is asked for all of it here, too.
                    file.seek(0)
                    file.truncate()
                    got[name].append(once(c, file if name.startswith("grep") else sink))
        for i, name in enumerate(commands):
            time, all_, user, kernel, memory = (statistics.median(run[k] for run in got[name]) for k in range(5))
            digest, size = outputs[name]
            same = f"{size:,} bytes" if i == 1 or len(commands) == 1 else "the same" if (digest, size) == example else "the same size, in another order" if size == example[1] else "**not the same**"
            print(f"| {what if i == 0 else ''} | {name} | {time:,.0f} ms | {all_:,.0f} M | {user:,.0f} M | {kernel:,.0f} M | {memory:,.0f} MB | {same} |", flush=True)
        for name in missing:
            print(f"| | {name} | not installed | | | | | |")


def main():
    known = sorted(d for d in os.listdir(HERE) if os.path.exists(os.path.join(HERE, d, "main.vow")))
    parser = argparse.ArgumentParser()
    parser.add_argument("--vow", default=os.path.join(ROOT, "target/release/vow"))
    parser.add_argument("--runs", type=int, default=5)
    parser.add_argument("--size", type=int, default=100, help="the size of the data, in percent")
    parser.add_argument("tools", nargs="*", default=known)
    a = parser.parse_args()
    os.makedirs(WORK, exist_ok=True)
    for tool in a.tools:
        subprocess.run([a.vow, "build", os.path.join(HERE, tool, "main.vow"), "-o", os.path.join(WORK, tool)], check=True, stdout=subprocess.DEVNULL)
    for tool in a.tools:
        spec = importlib.util.spec_from_file_location(tool, os.path.join(HERE, tool, "bench.py"))
        module = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(module)
        for title, rows in module.tables(Bench(a.size, a.vow)):
            table(title, rows, a.runs)


main()
