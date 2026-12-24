#!/usr/bin/env python3
"""The tools in examples/tools against the programs that they are like: vgrep against ripgrep and grep, vjq against jq.

    python3 bench/tools/run.py [--vow PATH] [--tree DIRECTORY] [--json BYTES] [--runs N] [vgrep|vjq]...

It builds the tools into target/tmp/tools, generates the JSON there, and prints tables for bench/tools/README.md.
Each command runs once to fill the cache and then N times (5), by turns with the others; the medians are shown:
the time, the cycles of all threads in the program and in the kernel (`perf stat`), and the most memory. The output
of each command is compared with that of the program that sets the example, byte by byte.
"""
import argparse
import glob
import hashlib
import os
import re
import statistics
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
WORK = os.path.join(ROOT, "target/tmp/tools")

PATTERNS = [
    (["kmalloc"], "one word"),
    (["zzzzqqqq"], "a word that is nowhere"),
    (["-l", "mutex_lock"], "names of files only"),
    (["-c", "return"], "a frequent word, counted"),
    (["(?i)spinlock"], "small and capital letters"),
    ([r"[a-z]+_lock\("], "a word behind letters"),
    (["EXPORT_SYMBOL|MODULE_LICENSE|late_initcall"], "one of three words"),
    ([r"struct\s+\w+_operations\s*\{"], "words and classes"),
    ([r"0x[0-9a-f]{8}\b"], "only two letters to look for"),
    ([r"[A-Z][a-z]+ [A-Z][a-z]+ <"], "no word at all"),
]

FILTERS = [
    ("lines", ["-c", "."], "read and written"),
    ("lines", ["-r", ".actor.login"], "one member"),
    ("lines", ["-c", "select(.score > 50) | {id, title}"], "some records"),
    ("lines", ["-r", 'select(.tags | contains(["story"])) | .title | ascii_upcase'], "a test on a list"),
    ("list", ["."], "read and written, pretty-printed"),
    ("list", ["map(select(.public)) | length"], "counted"),
    ("list", ["-c", "group_by(.type) | map({type: .[0].type, stars: map(.stats.stars) | add})"], "grouped and added"),
    ("list", ["-c", "sort_by(.created_at) | .[-3:] | map(.id)"], "sorted by a text"),
]


def once(command, stdout):
    """Time in ms, cycles in the program and in the kernel, memory in MB, and what was printed as a hash."""
    log, size = os.path.join(WORK, "perf"), os.path.join(WORK, "size")
    # `time` starts the program from a small process, so that the memory is that of the program.
    measured = ["perf", "stat", "-x,", "-o", log, "-e", "cycles:u,cycles:k,duration_time", "/usr/bin/time", "-q", "-f", "%M", "-o", size]
    subprocess.run(measured + command, stdin=subprocess.DEVNULL, stdout=stdout, stderr=subprocess.DEVNULL, cwd=WORK)
    v = [line.split(",")[0] for line in open(log) if "," in line and line[0] != "#"]
    return [int(v[2]) / 1e6, int(v[0]) / 1e6, int(v[1]) / 1e6, int(open(size).read().split()[-1]) / 1024]


def printed(command):
    child = subprocess.Popen(command, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, cwd=WORK)
    hashed = hashlib.sha256()
    size = 0
    while block := child.stdout.read(1 << 20):
        hashed.update(block)
        size += len(block)
    child.wait()
    return hashed.digest(), size


def table(title, rows, runs):
    """`rows`: what is done, and the commands by name; the first is ours, the second sets the example."""
    print(f"\n{title}\n\n| | | time | cycles | kernel | memory | output |\n|---|---|--:|--:|--:|--:|---|")
    for what, commands in rows:
        outputs = {name: printed(c) for name, c in commands.items()}
        example = outputs[list(commands)[1]]
        got = {name: [] for name in commands}
        with open(os.devnull, "wb") as sink, open(os.path.join(WORK, "out"), "wb") as file:
            for _ in range(runs):
                for name, c in commands.items():
                    # grep stops at the first match if its output is /dev/null, and ripgrep is asked for all of it here, too.
                    file.seek(0)
                    file.truncate()
                    got[name].append(once(c, file if name.startswith("grep") else sink))
        for i, name in enumerate(commands):
            time, user, kernel, memory = (statistics.median(run[k] for run in got[name]) for k in range(4))
            same = f"{example[1]:,} bytes" if i == 1 else "the same" if outputs[name] == example else "the same, in another order" if outputs[name][1] == example[1] else "**not the same**"
            print(f"| {what if i == 0 else ''} | {name} | {time:,.0f} ms | {user:,.0f} M | {kernel:,.0f} M | {memory:,.0f} MB | {same} |", flush=True)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--vow", default=os.path.join(ROOT, "target/release/vow"))
    headers = sorted(glob.glob("/usr/src/linux-headers-*[0-9]"))
    parser.add_argument("--tree", default=headers[-1] if headers else None)
    parser.add_argument("--json", type=int, default=100_000_000)
    parser.add_argument("--runs", type=int, default=5)
    parser.add_argument("tools", nargs="*", default=["vgrep", "vjq"])
    a = parser.parse_args()
    os.makedirs(WORK, exist_ok=True)
    for tool in a.tools:
        subprocess.run([a.vow, "build", f"examples/tools/{tool}/{tool}.vow", "-o", os.path.join(WORK, tool)], check=True, cwd=ROOT, stdout=subprocess.DEVNULL)

    if "vgrep" in a.tools:
        if not a.tree:
            sys.exit("--tree: which files to search?")
        ours = os.path.join(WORK, "vgrep")
        rows = []
        for args, what in PATTERNS:
            shown = " ".join(args)
            # What the expression is for `grep -E`, which has no `(?i)`, `\d` or `\s`.
            e = args[-1].replace("(?i)", "").replace(r"\s", "[[:space:]]").replace(r"\{", "[{]")
            plain = [x for x in args[:-1]] + (["-i"] if "(?i)" in args[-1] else [])
            rows.append((f"`{shown.replace('|', chr(92) + '|')}`<br>{what}", {
                "vgrep": [ours] + args + [a.tree],
                "rg --sort=path": ["rg", "--no-config", "--no-heading", "--color=never", "--sort=path"] + args + [a.tree],
                "rg": ["rg", "--no-config", "--no-heading", "--color=never"] + args + [a.tree],
            } | ({} if "-c" in args else {"grep -rE": ["grep", "-rE"] + plain + [e, a.tree]})))  # `grep -c` names all files
        table("### vgrep: a directory", rows, a.runs)
        # All of it in one file, which one processor searches.
        one = os.path.join(WORK, "one")
        with open(one, "wb") as f:
            for top, dirs, names in os.walk(a.tree):
                dirs.sort()
                for name in sorted(names):
                    path = os.path.join(top, name)
                    if name.endswith((".h", ".c", ".S")) and os.path.isfile(path):
                        text = open(path, "rb").read()
                        f.write(b"" if b"\0" in text else text)
        rows = [(f"`{' '.join(args).replace('|', chr(92) + '|')}`", {
            "vgrep": [ours] + args + [one],
            "rg": ["rg", "--no-config", "--color=never"] + args + [one],
        }) for args, _ in PATTERNS if args[0] != "-l"]
        table(f"### vgrep: one file of {os.path.getsize(one) / 1e6:.0f} MB", rows, a.runs)
        os.remove(one)

    if "vjq" in a.tools:
        names = {}
        for kind in ("lines", "list"):
            names[kind] = os.path.join(WORK, kind + ".json")
            with open(names[kind], "wb") as f:
                subprocess.run([sys.executable, os.path.join(ROOT, "bench/tools/generate.py"), str(a.json)] + (["--lines"] if kind == "lines" else []), check=True, stdout=f)
        rows = [(f"{kind}: `{re.sub('[|]', chr(92) + '|', ' '.join(args))}`<br>{what}", {
            "vjq": [os.path.join(WORK, "vjq")] + args + [names[kind]],
            "jq": ["jq", "-M"] + args + [names[kind]],
        }) for kind, args, what in FILTERS]
        table(f"### vjq: {a.json / 1e6:.0f} MB of JSON", rows, a.runs)
        for name in names.values():
            os.remove(name)


main()
