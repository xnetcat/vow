#!/usr/bin/env python3
"""How much faster programs with several threads get with more processors: wall time and CPU
time with 1, 2 and 4 of them, in Vow, C, Rust and C#, and in Vow as WebAssembly. With `--apps start,pingpong`,
what starting a thread and handing a value to another cost, in Vow only. Standard library only; Linux."""

import argparse
import json
import os
import shutil
import subprocess
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
VOW = os.path.abspath(os.environ.get("VOW", os.path.join(ROOT, "target", "release", "vow")))
APPS = ["trees", "mandelbrot", "blocks"]
CHANNELS = ["start", "pingpong"]
LANGS = {"vow": "vow", "c": "clang", "rust": "rustc", "cs": "dotnet", "node": "node", "bun": "bun", "deno": "deno"}
# Vow as WebAssembly: how each engine runs a script.
ENGINES = {"node": ["node"], "bun": ["bun"], "deno": ["deno", "run", "-A"]}
HOST = os.path.join(ROOT, "crates", "cli", "tests", "program.mjs")

ENV = dict(os.environ, DOTNET_CLI_TELEMETRY_OPTOUT="1", DOTNET_NOLOGO="1", DOTNET_SKIP_FIRST_TIME_EXPERIENCE="1")


def source_of(app, lang):
    """The program in C, Rust or C#; not every one is written in each."""
    return os.path.join(HERE, app) + {"c": ".c", "rust": ".rs", "cs": ".cs"}[lang]


def build(app, lang, out):
    """Builds one program; returns the command that runs it."""
    path = os.path.join(out, f"{app}-{lang}")
    source = os.path.join(HERE, app)
    if lang in ENGINES:
        path += ".wasm"
        command = [VOW, "build", source + ".vow", "--target", "wasm", "--threads", "--no-cache", "-o", path]
    elif lang == "vow":
        command = [VOW, "build", source + ".vow", "--no-cache", "-o", path]
    elif lang == "c":
        command = ["clang", "-O2", "-pthread", source + ".c", "-o", path]
    elif lang == "rust":
        command = ["rustc", "--edition", "2021", "-C", "opt-level=3", source + ".rs", "-o", path]
    else:
        os.makedirs(path, exist_ok=True)
        with open(os.path.join(path, f"{app}.csproj"), "w") as f:
            f.write(f"""<Project Sdk="Microsoft.NET.Sdk">
  <PropertyGroup>
    <OutputType>Exe</OutputType>
    <TargetFramework>net10.0</TargetFramework>
    <EnableDefaultCompileItems>false</EnableDefaultCompileItems>
    <Nullable>disable</Nullable>
  </PropertyGroup>
  <ItemGroup><Compile Include="{source}.cs" /></ItemGroup>
</Project>
""")
        command = ["dotnet", "build", path, "-c", "Release", "-o", os.path.join(path, "bin")]
    done = subprocess.run(command, capture_output=True, text=True, env=ENV)
    if done.returncode != 0:
        sys.exit(f"{' '.join(command)}:\n{done.stdout}{done.stderr}")
    if lang in ENGINES:
        return ENGINES[lang] + [HOST, path]
    return ["dotnet", os.path.join(path, "bin", f"{app}.dll")] if lang == "cs" else [path]


def busy():
    """For each processor, how long it was busy so far."""
    with open("/proc/stat") as f:
        rows = [line.split() for line in f if line.startswith("cpu") and line[3].isdigit()]
    return {int(r[0][3:]): sum(map(int, r[1:4])) + sum(map(int, r[6:9])) for r in rows}


def idlest(n):
    """The `n` processors that did least in the last moment: other work disturbs less there."""
    before = busy()
    time.sleep(0.1)
    after = busy()
    allowed = os.sched_getaffinity(0)
    return sorted((c for c in after if c in allowed), key=lambda c: after[c] - before[c])[:n]


def measure(command, threads):
    """Wall seconds, CPU seconds and the output of one run on `threads` processors."""
    cpus = idlest(threads)
    start = time.perf_counter()
    process = subprocess.Popen(command, stdout=subprocess.PIPE, env=ENV, preexec_fn=lambda: os.sched_setaffinity(0, cpus))
    output = process.stdout.read()
    _, status, usage = os.wait4(process.pid, 0)
    wall = time.perf_counter() - start
    process.returncode = os.waitstatus_to_exitcode(status)
    if process.returncode != 0:
        sys.exit(f"{command[-1]} ended with {process.returncode}")
    return wall, usage.ru_utime + usage.ru_stime, output


def cycles(command, threads):
    """The cycles in user mode of all threads together, in one run."""
    cpus = idlest(threads)
    done = subprocess.run(["perf", "stat", "-x,", "-e", "cycles:u"] + command, check=True, env=ENV, text=True,
                          stdout=subprocess.DEVNULL, stderr=subprocess.PIPE,
                          preexec_fn=lambda: os.sched_setaffinity(0, cpus))
    return int(next(line for line in done.stderr.splitlines() if ",cycles:u," in line).split(",")[0])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--runs", type=int, default=15)
    parser.add_argument("--threads", default="1,2,4")
    parser.add_argument("--apps", default=",".join(APPS))
    parser.add_argument("--langs", default=",".join(LANGS))
    parser.add_argument("--out", default=os.path.join(ROOT, "target", "bench", "threads"))
    parser.add_argument("--cycles", action="store_true", help="also the cycles of all threads, with perf")
    parser.add_argument("--json", help="where to write the results")
    args = parser.parse_args()
    os.makedirs(args.out, exist_ok=True)
    counts = [int(t) for t in args.threads.split(",")]
    langs = [lang for lang in args.langs.split(",") if shutil.which(LANGS[lang]) or lang == "vow"]
    results = {}
    for app in args.apps.split(","):
        there = [lang for lang in langs if lang == "vow" or lang in ENGINES or os.path.exists(source_of(app, lang))]
        programs = {lang: build(app, lang, args.out) for lang in there}
        cases = [(lang, t) for lang in programs for t in counts]
        runs = {case: [] for case in cases}
        counted = {case: [] for case in cases}
        outputs = set()
        # Every case once, then all of them again: what else the machine does meets each alike.
        for _ in range(args.runs):
            for lang, t in cases:
                wall, cpu, output = measure(programs[lang], t)
                runs[lang, t].append((wall, cpu))
                outputs.add(output)
                if args.cycles:
                    counted[lang, t].append(cycles(programs[lang], t))
        if len(outputs) != 1:
            sys.exit(f"{app}: the programs print different things")
        print(f"{app} (the best of {args.runs} runs)", flush=True)
        print(f"  {'':10}{'processors':>10}{'wall ms':>10}{'speed-up':>10}{'CPU ms':>10}"
              + f"{'10^6 cycles':>13}" * args.cycles)
        for lang, t in cases:
            wall, cpu = (min(r[i] for r in runs[lang, t]) for i in range(2))
            alone = min(r[0] for r in runs[lang, counts[0]])
            row = {"wall_ms": round(wall * 1e3, 1), "cpu_ms": round(cpu * 1e3, 1),
                   "all_wall_ms": [round(r[0] * 1e3, 1) for r in runs[lang, t]]}
            line = f"  {lang:10}{t:10}{wall * 1e3:10.0f}{alone / wall:10.2f}{cpu * 1e3:10.0f}"
            if args.cycles:
                row["cycles"] = min(counted[lang, t])
                line += f"{row['cycles'] / 1e6:13.0f}"
            results.setdefault(app, {})[f"{lang}/{t}"] = row
            print(line)
    if args.json:
        with open(args.json, "w") as f:
            json.dump(results, f, indent=1)
            f.write("\n")


if __name__ == "__main__":
    main()
