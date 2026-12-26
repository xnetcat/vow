#!/usr/bin/env python3
"""Builds the benchmark apps in every language, checks that they print the same bytes,
and measures them. Standard library only; Linux with `perf` and GNU time, or macOS."""

import argparse
import concurrent.futures
import datetime
import hashlib
import json
import os
import platform
import random
import re
import shutil
import subprocess
import sys
import tempfile
import threading

BENCH = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(BENCH)
APPS_DIR = os.path.join(BENCH, "apps")
APPS = ["sieve", "matmul", "json", "wordcount", "vm", "trees", "queens", "life", "editdist", "path",
        "nbody", "mandelbrot", "wc", "maps", "sorting", "blur", "saxpy"]
LANGS = ["vow", "vow-wasm", "c-O2", "c-O3", "c-tuned", "c-native", "gcc-O2", "rust", "rust-tuned", "cs", "node", "bun", "deno",
         "python", "c-wasm", "vow-tuned", "c-O3-native", "vow-tuned-wasm", "c-wasm-simd", "c-tuned-wasm", "vow-simd", "blood"]
# The tuned ports: NAME.EXT where there is one, else the plain port.
TUNED = {"vow-tuned": "tuned.vow", "vow-tuned-wasm": "tuned.vow", "rust-tuned": "tuned.rs", "c-tuned": "tuned.c",
         "c-native": "tuned.c", "c-tuned-wasm": "tuned.c", "vow-simd": "simd.vow"}
QUICK_LANGS = ["vow", "vow-wasm", "c-O2", "rust", "node"]
REFERENCE = "c-O2"
MACOS = sys.platform == "darwin"
# The native target of this machine.
NATIVE = "macos-arm64" if MACOS else "linux-arm64" if platform.machine() == "aarch64" else "linux-x86_64"
VOW = os.path.abspath(os.environ.get("VOW", os.path.join(ROOT, "target", "release", "vow")))
BLOOD = os.path.abspath(os.environ["BLOOD"]) if "BLOOD" in os.environ else shutil.which("blood")
WASM_LOADER = os.path.join(ROOT, "crates", "cli", "tests", "run_wasm.mjs")

# C for Wasm: the few functions of the C library that the apps use, as there is none for it.
WASM_LIBC = os.path.join(BENCH, "wasm")
# What runs in an engine that has to start first, and a program that does nothing.
ENGINES = {"vow-wasm": "wasm", "vow-tuned-wasm": "wasm", "c-wasm": "wasm", "c-wasm-simd": "wasm", "c-tuned-wasm": "wasm", "node": "js", "bun": "js", "deno": "js"}
# (module (func (export "main") (result i64) i64.const 0))
EMPTY = {"js": b"", "wasm": bytes.fromhex("0061736d01000000 0105016000017e 03020100 070801046d61696e0000 0a0601040042000b")}

# Python apps that run at a reduced size: the argument, and what it means. The same
# argument is given to the JavaScript port to make the output to compare with.
PYTHON_REDUCED = {
    "matmul": ("1", "1 of 8 multiplications"),
    "json": ("3", "3 of 30 parse passes"),
    "life": ("20", "20 of 200 generations"),
    "editdist": ("2500", "strings of 2,500 instead of 10,000 bytes (1/16 of the cells)"),
    "nbody": ("500000", "500,000 of 5,000,000 steps"),
    "mandelbrot": ("400", "400 of 1,000 rows"),
    "blur": ("4", "4 of 400 rounds"),
    "saxpy": ("200", "200 of 200,000 rounds"),
}


def words_file(path):
    """100 MiB of words of 1 to 12 letters, 1 to 12 of them on a line: a text of 1 MiB,
    100 times, each time from another place on."""
    rng = random.Random(1)
    text = bytearray()
    while len(text) < 1 << 20:
        words = ("".join(rng.choices("etaoinshrdlucmfwypvbgkqjxz.,-", k=rng.randint(1, 12))) for _ in range(rng.randint(1, 12)))
        text += " ".join(words).encode() + b"\n"
    del text[1 << 20:]
    with open(path, "wb") as f:
        for i in range(100):
            at = i * 10007
            f.write(text[at:] + text[:at])


# Apps that read a file, whose path is their only argument, and what makes it (unless
# `--input` names another).
INPUTS = {"wc": words_file}

FLAGS = {
    "vow": f"vow build --target {NATIVE} --no-cache",
    "vow-wasm": "vow build --target wasm --no-cache; node run_wasm.mjs",
    "c-O2": "clang -O2",
    "c-O3": "clang -O3",
    "c-tuned": "clang -O3, NAME.tuned.c (NAME.c where there is none)",
    "c-native": "clang -O3 -march=native, NAME.tuned.c (NAME.c where there is none)",
    "gcc-O2": "gcc -O2",
    "rust": "rustc --edition 2021 -C opt-level=3",
    "rust-tuned": "rustc --edition 2021 -C opt-level=3, NAME.tuned.rs (NAME.rs where there is none)",
    "cs": "dotnet build -c Release (JIT; native AOT is not available offline)",
    "node": "node",
    "bun": "bun",
    "deno": "deno run",
    "python": "python3 -I",
    "c-wasm": "clang -O2 --target=wasm32 -mbulk-memory, wasm/libc.c; node run_wasm.mjs",
    "vow-tuned": f"vow build --target {NATIVE} --no-cache, NAME.tuned.vow (NAME.vow where there is none)",
    "vow-simd": f"vow build --target {NATIVE} --no-cache, NAME.simd.vow (NAME.vow where there is none)",
    "blood": "blood build (overflow checked, for x86-64-v3 on x86-64, as is its default), its cache empty",
    "c-O3-native": "clang -O3 -march=native",
    "vow-tuned-wasm": "vow build --target wasm --no-cache, NAME.tuned.vow (NAME.vow where there is none); node run_wasm.mjs",
    "c-wasm-simd": "clang -O3 --target=wasm32 -mbulk-memory -msimd128, wasm/libc.c; node run_wasm.mjs",
    "c-tuned-wasm": "clang -O3 --target=wasm32 -mbulk-memory -msimd128, NAME.tuned.c (NAME.c where there is none), wasm/libc.c; node run_wasm.mjs",
}

VERSION_COMMANDS = {
    "clang": ["clang", "--version"],
    "gcc": ["gcc", "--version"],
    "rustc": ["rustc", "--version"],
    "dotnet": ["dotnet", "--version"],
    "node": ["node", "--version"],
    "bun": ["bun", "--version"],
    "deno": ["deno", "--version"],
    "python3": ["python3", "--version"],
    "perf": ["perf", "--version"],
}
NEEDS = {
    "c-O2": "clang", "c-O3": "clang", "c-tuned": "clang", "c-native": "clang", "gcc-O2": "gcc",
    "rust": "rustc", "rust-tuned": "rustc", "cs": "dotnet",
    "node": "node", "bun": "bun", "deno": "deno", "python": "python3", "vow-wasm": "node", "c-wasm": "clang",
    "vow-tuned-wasm": "node", "c-O3-native": "clang", "c-wasm-simd": "clang", "c-tuned-wasm": "clang",
}

RUN_TIMEOUT = 900
ENV = dict(os.environ, DOTNET_CLI_TELEMETRY_OPTOUT="1", DOTNET_NOLOGO="1",
           DOTNET_SKIP_FIRST_TIME_EXPERIENCE="1", DOTNET_GENERATE_ASPNET_CERTIFICATE="false",
           NO_COLOR="1", DENO_NO_UPDATE_CHECK="1")


def source(app, ext):
    return os.path.join(APPS_DIR, app, f"{app}.{ext}")


def untuned(app, lang):
    """Whether the column of tuned ports has only the plain port of this app to show."""
    return lang in TUNED and not os.path.exists(source(app, TUNED[lang]))


def port(app, lang, ext):
    """The source of the app in a language whose plain ports end with `ext`."""
    return source(app, ext if lang not in TUNED or untuned(app, lang) else TUNED[lang])


def timed(command, cwd, env=ENV):
    """Runs a build command; returns (CPU seconds of it and its children, its output)."""
    log = os.path.join(cwd, "build.log")
    with open(log, "wb") as out:
        process = subprocess.Popen(command, cwd=cwd, env=env, stdout=out, stderr=out)
        _, status, usage = os.wait4(process.pid, 0)
        process.returncode = os.waitstatus_to_exitcode(status)
    with open(log, "rb") as f:
        text = f.read().decode(errors="replace")
    if process.returncode != 0:
        raise RuntimeError(f"{' '.join(command)} failed ({process.returncode}):\n{text[-3000:]}")
    return usage.ru_utime + usage.ru_stime, text


def stripped_size(path, directory):
    copy = os.path.join(directory, "stripped")
    shutil.copyfile(path, copy)
    if shutil.which("strip"):
        subprocess.run(["strip", copy], check=True)
    size = os.path.getsize(copy)
    os.remove(copy)
    return size


def input_file(app, out):
    """The path of the file that the app reads by default; makes it when it is not there."""
    path = os.path.join(out, "input", app)
    if not os.path.exists(path):
        os.makedirs(os.path.dirname(path), exist_ok=True)
        INPUTS[app](path + ".new")
        os.rename(path + ".new", path)
    return path


def build(app, lang, out, arguments):
    """Returns a dict with the run command, compile CPU seconds and binary size."""
    directory = os.path.join(out, lang, app)
    shutil.rmtree(directory, ignore_errors=True)
    os.makedirs(directory)
    binary = os.path.join(directory, app)
    command = None
    size = None
    if lang in ("vow", "vow-tuned", "vow-simd"):
        command = [VOW, "build", port(app, lang, "vow"), "--target", NATIVE, "--no-cache", "-o", binary]
        run = [binary]
    elif lang in ("vow-wasm", "vow-tuned-wasm"):
        binary += ".wasm"
        command = [VOW, "build", port(app, lang, "vow"), "--target", "wasm", "--no-cache", "-o", binary]
        run = ["node", WASM_LOADER, binary]
    elif lang in ("c-wasm", "c-wasm-simd", "c-tuned-wasm"):
        binary += ".wasm"
        main = [os.path.join(WASM_LIBC, "arguments.c")] if app in INPUTS else ["-Wl,--export=main"]
        command = ["clang", *(["-O2"] if lang == "c-wasm" else ["-O3", "-msimd128"]), "--target=wasm32", "-mbulk-memory", "-nostdlib", "-isystem", WASM_LIBC, "-Wl,--no-entry",
                   *main, port(app, lang, "c"), os.path.join(WASM_LIBC, "libc.c"), "-o", binary]
        run = ["node", WASM_LOADER, binary]
    elif lang in ("c-O2", "c-O3", "gcc-O2"):
        compiler, level = ("gcc", "-O2") if lang == "gcc-O2" else ("clang", lang[1:])
        command = [compiler, level, source(app, "c"), "-o", binary]
        run = [binary]
    elif lang in ("c-tuned", "c-native", "c-O3-native"):
        command = ["clang", "-O3"] + (["-march=native"] if lang != "c-tuned" else [])
        command += [port(app, lang, "c"), "-o", binary]
        run = [binary]
    elif lang in ("rust", "rust-tuned"):
        command = ["rustc", "--edition", "2021", "--crate-name", app, "-C", "opt-level=3", port(app, lang, "rs"), "-o", binary]
        run = [binary]
    elif lang == "blood":
        # Blood builds packages.
        with open(os.path.join(directory, "package.blood"), "w") as f:
            f.write(f'Package {{ name: "{app}", version: "0.1.0" }}\n')
        shutil.copy(source(app, "blood"), directory)
        command = [BLOOD, "build", f"{app}.main", "-o", binary]
        run = [binary]
    elif lang == "cs":
        project = os.path.join(directory, f"{app}.csproj")
        with open(project, "w") as f:
            f.write(f"""<Project Sdk="Microsoft.NET.Sdk">
  <PropertyGroup>
    <OutputType>Exe</OutputType>
    <TargetFramework>net10.0</TargetFramework>
    <EnableDefaultCompileItems>false</EnableDefaultCompileItems>
    <Nullable>disable</Nullable>
  </PropertyGroup>
  <ItemGroup><Compile Include="{source(app, "cs")}" /></ItemGroup>
</Project>
""")
        # No build servers, so that the compiler's CPU time is our child's.
        command = ["dotnet", "build", project, "-c", "Release", "-o", os.path.join(directory, "bin"),
                   "--disable-build-servers", "-p:UseSharedCompilation=false"]
        binary = os.path.join(directory, "bin", f"{app}.dll")
        run = ["dotnet", binary]
    elif lang == "node":
        run = ["node", source(app, "js")]
    elif lang == "bun":
        run = ["bun", source(app, "js")]
    elif lang == "deno":
        run = ["deno", "run"] + (["--allow-read"] if app in INPUTS else []) + [source(app, "js")]
    else:
        run = ["python3", "-I", source(app, "py")]
        if app in PYTHON_REDUCED:
            run.append(PYTHON_REDUCED[app][0])

    compile_seconds = None
    if command:
        # What an earlier build left in Blood's cache is not used. It has to be outside of the checkout.
        with tempfile.TemporaryDirectory(prefix="vow-bench-") as cache:
            compile_seconds, _ = timed(command, directory, dict(ENV, BLOOD_CACHE_DIR=cache) if lang == "blood" else ENV)
        size = os.path.getsize(binary)
    result = {"run": run + arguments, "compile_cpu_s": compile_seconds, "binary_bytes": size}
    native = lang.startswith(("c-", "gcc-", "rust", "blood")) and lang not in ENGINES
    if size is not None and native:  # Vow's has no symbols
        result["stripped_bytes"] = stripped_size(binary, directory)
    return result


def program_output(lang, stdout):
    """The program's own output: the Wasm loader also reports main's result."""
    if ENGINES.get(lang) == "wasm":
        if not stdout.endswith(b"main: 0\n"):
            raise RuntimeError("the Wasm loader did not report `main: 0`")
        return stdout[: -len(b"main: 0\n")]
    return stdout


# What `time -l` of macOS counts: the name there, the name here, and the factor.
MACOS_EVENTS = {"cycles elapsed": ("cycles", 1), "instructions retired": ("instructions", 1),
                "maximum resident set size": ("rss_kb", 1 / 1024)}


def measure_macos(lang, command, scratch, accept=(0,)):
    """The same, with cycles and instructions of the kernel for the process, too."""
    log = os.path.join(scratch, "time.txt")
    done = subprocess.run(["/usr/bin/time", "-l", "-o", log] + command, cwd=scratch, env=ENV, capture_output=True, timeout=RUN_TIMEOUT)
    if done.returncode not in accept:
        raise RuntimeError(f"{' '.join(command)} exited {done.returncode}: {done.stderr.decode(errors='replace')[-2000:]}")
    sample = {}
    with open(log) as f:
        for line in f:
            number, _, name = line.strip().partition(" ")
            if name.strip() in MACOS_EVENTS:
                key, scale = MACOS_EVENTS[name.strip()]
                sample[key] = int(number) * scale
            user = re.search(r"([0-9.]+) user", line)
            if user:
                sample["user_s"] = float(user.group(1))
    if set(sample) != {"cycles", "instructions", "user_s", "rss_kb"}:
        raise RuntimeError(f"time did not count every event: {open(log).read()}")
    return sample, program_output(lang, done.stdout)


def measure(lang, command, scratch, accept=(0,)):
    """One run: user-mode cycles and instructions, user seconds, peak RSS, output. `accept`: the exit statuses that are no failure."""
    os.makedirs(scratch, exist_ok=True)
    if MACOS:
        return measure_macos(lang, command, scratch, accept)
    stats = os.path.join(scratch, "perf.csv")
    memory = os.path.join(scratch, "rss.txt")
    full = ["perf", "stat", "-x", ",", "-o", stats, "-e", "cycles:u,instructions:u,user_time", "--",
            "/usr/bin/time", "-o", memory, "-f", "%M"] + command
    done = subprocess.run(full, cwd=scratch, env=ENV, capture_output=True, timeout=RUN_TIMEOUT)
    if done.returncode not in accept:
        raise RuntimeError(f"{' '.join(command)} exited {done.returncode}: {done.stderr.decode(errors='replace')[-2000:]}")
    sample = {}
    with open(stats) as f:
        for line in f:
            fields = line.strip().split(",")
            if len(fields) < 3 or line.startswith("#"):
                continue
            # On a hybrid CPU an event can appear once per core type.
            for event, key, scale in (("cycles", "cycles", 1), ("instructions", "instructions", 1), ("user_time", "user_s", 1e-9)):
                if event in fields[2] and fields[0].replace(".", "").isdigit():
                    sample[key] = sample.get(key, 0) + float(fields[0]) * scale
    if set(sample) != {"cycles", "instructions", "user_s"}:
        raise RuntimeError(f"perf did not count every event: {open(stats).read()}")
    with open(memory) as f:
        sample["rss_kb"] = int(f.read().split()[-1])
    return sample, program_output(lang, done.stdout)


def empty_program(lang, out):
    """The command that runs a program that does nothing in the engine of `lang`."""
    kind = ENGINES[lang]
    path = os.path.join(out, f"empty.{kind}")
    with open(path, "wb") as f:
        f.write(EMPTY[kind])
    if kind == "wasm":
        return ["node", WASM_LOADER, path]
    return ["deno", "run", path] if lang == "deno" else [lang, path]


def summarise(samples):
    result = {}
    for key in ("cycles", "instructions", "user_s", "rss_kb"):
        values = [s[key] for s in samples]
        result[key] = min(values)
        result[f"{key}_all"] = values
    for key in ("cycles", "user_s"):
        values = result[f"{key}_all"]
        result[f"{key}_spread"] = (max(values) - min(values)) / min(values) if min(values) else 0.0
    return result


def table(title, apps, langs, cell, footer=None):
    rows = [["app"] + langs]
    for app in apps:
        rows.append([app] + [cell(app, lang) for lang in langs])
    if footer:
        rows.append(footer)
    widths = [max(len(row[i]) for row in rows) for i in range(len(rows[0]))]
    print(f"\n{title}")
    for row in rows:
        print("  ".join(v.ljust(w) if i == 0 else v.rjust(w) for i, (v, w) in enumerate(zip(row, widths))))


def report(results, apps, langs):
    def get(app, lang, key):
        return results.get(app, {}).get(lang, {}).get(key)

    def mark(app, lang):
        return "*" if lang == "python" and app in PYTHON_REDUCED else ""

    def relative(key):
        def cell(app, lang):
            value, base = get(app, lang, key), get(app, REFERENCE, key)
            if value is None:
                return "-"
            if mark(app, lang):
                return f"({value / 1e9:.2f}G)*" if key == "cycles" else f"({value:.2f}s)*"
            return f"{value / base:.2f}" if base else "-"
        return cell

    def geomean(key):
        row = ["geomean"]
        for lang in langs:
            ratios = [get(a, lang, key) / get(a, REFERENCE, key) for a in apps
                      if get(a, lang, key) and get(a, REFERENCE, key) and not mark(a, lang)]
            product = 1.0
            for r in ratios:
                product *= r
            suffix = "" if len(ratios) == len(apps) else f" ({len(ratios)})"
            row.append(f"{product ** (1 / len(ratios)):.2f}{suffix}" if ratios else "-")
        return row

    def plain(key, fmt):
        def cell(app, lang):
            value = get(app, lang, key)
            return "-" if value is None else fmt(value) + mark(app, lang)
        return cell

    if REFERENCE in langs:
        table(f"cycles:u relative to {REFERENCE} (minimum of the runs)", apps, langs, relative("cycles"), geomean("cycles"))
        table(f"user CPU seconds relative to {REFERENCE}", apps, langs, relative("user_s"), geomean("user_s"))
    table("cycles:u, millions", apps, langs, plain("cycles", lambda v: f"{v / 1e6:.0f}"))
    table("instructions:u, millions", apps, langs, plain("instructions", lambda v: f"{v / 1e6:.0f}"))
    table("user CPU seconds", apps, langs, plain("user_s", lambda v: f"{v:.3f}"))
    engines = [l for l in langs if l in ENGINES]
    if engines:
        table("cycles:u without those of an empty program in the same engine, millions", apps, engines,
              plain("own_cycles", lambda v: f"{v / 1e6:.0f}"))
    table("spread of cycles:u, (max - min) / min", apps, langs, plain("cycles_spread", lambda v: f"{v:.0%}"))
    table("peak resident memory, MiB", apps, langs, plain("rss_kb", lambda v: f"{v / 1024:.1f}"))
    table("size of the built file, KiB (stripped where it is native code)", apps, langs,
          lambda a, l: (lambda v: "-" if v is None else f"{v / 1024:.1f}")(get(a, l, "stripped_bytes") or get(a, l, "binary_bytes")))
    table("compile CPU seconds (Vow: proofs checked, no cache)", apps, langs, plain("compile_cpu_s", lambda v: f"{v:.2f}"))
    for lang in TUNED:
        plain_ports = [a for a in apps if lang in langs and untuned(a, lang)]
        if plain_ports:
            print(f"\n{lang} is the plain port, for want of a tuned one: {', '.join(plain_ports)}")
    reduced = [f"{a}: {why}" for a, (_, why) in PYTHON_REDUCED.items() if a in apps and "python" in langs]
    if reduced:
        print("\n* Python at a reduced size, not comparable: " + "; ".join(reduced))


def machine():
    cpu = ""
    try:
        with open("/proc/cpuinfo") as f:
            cpu = next(line.split(":", 1)[1].strip() for line in f if line.startswith("model name"))
    except (OSError, StopIteration):
        if MACOS:
            cpu = subprocess.run(["sysctl", "-n", "machdep.cpu.brand_string"], capture_output=True, text=True).stdout.strip()
    return {"cpu": cpu, "logical_cpus": os.cpu_count(), "kernel": platform.release(),
            "load_average": os.getloadavg()}


def versions(langs):
    found = {}
    for name, command in VERSION_COMMANDS.items():
        if shutil.which(command[0]):
            done = subprocess.run(command, capture_output=True, text=True, env=ENV)
            found[name] = (done.stdout or done.stderr).strip().split("\n")[0]
    if "blood" in langs:
        found["blood"] = subprocess.run([BLOOD, "--version"], capture_output=True, text=True, env=ENV).stdout.strip()
    if any(lang.startswith("vow") for lang in langs):
        with open(VOW, "rb") as f:
            digest = hashlib.sha256(f.read()).hexdigest()
        # Results are kept in the repository: no directory of this machine in them.
        inside = VOW.startswith(ROOT + os.sep)
        found["vow"] = {"path": os.path.relpath(VOW, ROOT) if inside else os.path.basename(VOW), "sha256": digest}
    return found


def parse_list(text, known, what):
    chosen = [x for x in text.split(",") if x]
    unknown = [x for x in chosen if x not in known]
    if unknown:
        sys.exit(f"unknown {what}: {', '.join(unknown)} (known: {', '.join(known)})")
    return chosen


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--apps", help="comma separated; default: all")
    parser.add_argument("--langs", help="comma separated; default: all that are installed")
    parser.add_argument("--runs", type=int, help="measured runs of each program (default 5, quick 1)")
    parser.add_argument("--quick", action="store_true", help=f"about a minute: {', '.join(QUICK_LANGS)}, 1 run")
    parser.add_argument("--jobs", type=int, default=3, choices=(1, 2, 3), help="processes measured or built at once")
    parser.add_argument("--out", default=os.path.join(ROOT, "target", "bench"), help="build directory")
    parser.add_argument("--input", help=f"file for the programs that read one ({', '.join(INPUTS)}); default: made by this script")
    parser.add_argument("--json", help="result file (default: OUT/results.json)")
    args = parser.parse_args()

    apps = parse_list(args.apps, APPS, "app") if args.apps else APPS
    langs = parse_list(args.langs, LANGS, "language") if args.langs else (QUICK_LANGS if args.quick else LANGS)
    runs = args.runs or (1 if args.quick else 5)
    if runs < 1:
        sys.exit("--runs must be at least 1")
    out = os.path.abspath(args.out)

    missing = [l for l in langs if (l in NEEDS and not shutil.which(NEEDS[l])) or (l == "blood" and not BLOOD)]
    if missing:
        print(f"skipped, not installed: {', '.join(missing)}", file=sys.stderr)
        langs = [l for l in langs if l not in missing]
    for tool in ("/usr/bin/time",) if MACOS else ("perf", "/usr/bin/time"):
        if not shutil.which(tool):
            sys.exit(f"{tool} is needed")
    if any(l.startswith("vow") for l in langs) and not os.access(VOW, os.X_OK):
        sys.exit(f"no Vow compiler at {VOW}; set VOW")

    started = machine()
    failures = []
    lock = threading.Lock()
    builds = {}

    def fail(app, lang, stage, error):
        with lock:
            failures.append({"app": app, "lang": lang, "stage": stage, "error": str(error)})
            print(f"FAILED {stage} {app} {lang}: {error}", file=sys.stderr)

    def do_build(pair):
        try:
            builds[pair] = build(*pair, out, inputs.get(pair[0], []))
        except (OSError, RuntimeError, subprocess.SubprocessError) as error:
            fail(*pair, "build", error)

    inputs = {app: [os.path.abspath(args.input) if args.input else input_file(app, out)] for app in apps if app in INPUTS}
    pairs = [(app, lang) for app in apps for lang in langs]
    print(f"building {len(pairs)} programs into {out}", file=sys.stderr)
    with concurrent.futures.ThreadPoolExecutor(args.jobs) as pool:
        list(pool.map(do_build, pairs))

    # The languages are interleaved: each round runs every program once, and the order of
    # the languages rotates from round to round.
    jobs = []
    for r in range(runs):
        for a, app in enumerate(apps):
            shift = (r + a) % len(langs)
            jobs += [(r, app, lang) for lang in langs[shift:] + langs[:shift] if (app, lang) in builds]

    samples, outputs = {}, {}

    def do_run(job):
        index, (r, app, lang) = job
        pair = (app, lang)
        if any(f["app"] == app and f["lang"] == lang for f in failures):
            return
        try:
            sample, output = measure(lang, builds[pair]["run"], os.path.join(out, "run", str(index)))
        except (OSError, ValueError, RuntimeError, subprocess.SubprocessError) as error:
            fail(app, lang, "run", error)
            return
        with lock:
            samples.setdefault(pair, []).append(sample)
            if outputs.setdefault(pair, output) != output:
                failures.append({"app": app, "lang": lang, "stage": "run", "error": "output differs between runs"})

    print(f"measuring: {len(jobs)} runs, {args.jobs} at a time", file=sys.stderr)
    shutil.rmtree(os.path.join(out, "run"), ignore_errors=True)
    with concurrent.futures.ThreadPoolExecutor(args.jobs) as pool:
        list(pool.map(do_run, enumerate(jobs)))

    # Every output must be byte-identical to the reference's (or, for a reduced Python
    # run, to JavaScript at the same size).
    checked = {}
    for app in apps:
        produced = {l: outputs[(app, l)] for l in langs if (app, l) in outputs}
        if not produced:
            continue
        reference_lang = REFERENCE if REFERENCE in produced else next(iter(produced))
        reference = produced[reference_lang]
        for lang, output in produced.items():
            expected, against = reference, reference_lang
            if lang == "python" and app in PYTHON_REDUCED:
                against = f"node at the same reduced size ({PYTHON_REDUCED[app][0]})"
                try:
                    expected = subprocess.run(["node", source(app, "js"), PYTHON_REDUCED[app][0]], capture_output=True,
                                              check=True, timeout=RUN_TIMEOUT, env=ENV).stdout
                except (OSError, subprocess.SubprocessError) as error:
                    fail(app, lang, "verify", error)
                    continue
            if output != expected:
                fail(app, lang, "verify", f"output differs from {against}:\n{output[:500]!r}\nexpected\n{expected[:500]!r}")
        checked[app] = reference.decode(errors="replace")

    # What an engine needs to start, with nothing to do.
    starts = {}
    for lang in [l for l in langs if l in ENGINES]:
        try:
            values = [measure(lang, empty_program(lang, out), os.path.join(out, "run", "empty"))[0]["cycles"] for _ in range(max(runs, 5))]
            starts[lang] = min(values)
        except (OSError, ValueError, RuntimeError, subprocess.SubprocessError) as error:
            fail("empty", lang, "run", error)

    results = {}
    for (app, lang), values in samples.items():
        entry = summarise(values)
        if lang in starts:
            entry["own_cycles"] = entry["cycles"] - starts[lang]
        entry.update({k: v for k, v in builds[(app, lang)].items() if k != "run"})
        if lang == "python" and app in PYTHON_REDUCED:
            entry["reduced_size"] = PYTHON_REDUCED[app][1]
        if untuned(app, lang):
            entry["plain_port"] = True
        results.setdefault(app, {})[lang] = entry
    report(results, apps, langs)

    path = os.path.abspath(args.json) if args.json else os.path.join(out, "results.json")
    os.makedirs(os.path.dirname(path), exist_ok=True)
    document = {
        "date": datetime.datetime.now(datetime.timezone.utc).isoformat(timespec="seconds"),
        "machine": dict(started, load_average_at_end=os.getloadavg()),
        "versions": versions(langs),
        "flags": {l: FLAGS[l] for l in langs},
        "runs": runs,
        "jobs": args.jobs,
        "apps": apps,
        "empty_program_cycles": starts,
        "failures": failures,
        "output": checked,
        "results": results,
    }
    with open(path, "w") as f:
        json.dump(document, f, indent=1)
        f.write("\n")
    print(f"\nwrote {path}")
    if failures:
        print(f"{len(failures)} failure(s)", file=sys.stderr)
        sys.exit(1)
    print(f"output identical in every language for: {', '.join(checked)}")


if __name__ == "__main__":
    main()
