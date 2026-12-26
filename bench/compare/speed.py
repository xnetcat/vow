"""The parts of the comparison that run programs: the 17 of bench/apps, the library, the tools, and the sizes of what is built."""

import concurrent.futures
import gzip
import json
import os
import re
import shutil
import subprocess
import sys

from common import BENCH, BLOOD, BLOOD_SRC, ENV, HERE, ROOT, VOW, bench, call, fresh, keep, least, manifest, write

PROGRAMS = ["vow", "blood", "c-O3", "c-O3-native", "rust", "python"]


def programs(a):
    """bench/run.py with the languages of the comparison; Python apart and once, because it is slow and has no spread worth knowing."""
    langs = [l for l in PROGRAMS if l != "blood" or BLOOD]
    kept, versions = {}, None
    for chosen, runs in ((["python"], 1), ([l for l in langs if l != "python"], a.runs)):
        path = os.path.join(a.out, f"programs-{chosen[0]}.json")
        # Python alone has nothing to compare its output with, so C runs with it; the later numbers of C count.
        with_c = chosen + (["c-O2"] if "python" in chosen else [])
        call([sys.executable, os.path.join(BENCH, "run.py"), "--langs", ",".join(with_c), "--runs", str(runs), "--jobs", str(a.jobs),
              "--out", os.path.join(a.out, "apps"), "--json", path] + (["--apps", a.apps] if a.apps else []), timeout=3600)
        with open(path, encoding="utf-8") as f:
            d = json.load(f)
        for app, by in d["results"].items():
            for lang, r in by.items():
                if lang in chosen:
                    kept.setdefault(app, {})[lang] = {k: r[k] for k in ("instructions", "cycles", "rss_kb", "compile_cpu_s", "stripped_bytes", "binary_bytes", "reduced_size") if r.get(k) is not None}
    keep("programs", a.provisional, {"runs": a.runs, "flags": {l: bench.FLAGS[l] for l in langs}, "results": kept})


# ----- The library: what comes with the language, or what everybody takes -----

LIBRARY = {
    "sha256": "SHA-256 of 512 MiB",
    "jsondom": "JSON read into values, five times 20 MB",
    "numbers": "5,000,000 numbers sorted, three times",
    "base64": "Base64 of 1 MiB, there and back, 200 times",
    "gzip pack": "gzip, 6 MB of text packed three times",
    "gzip unpack": "gzip, unpacked ten times",
    "regex dates": "expression `([0-9]{4})-([0-9]{2})-([0-9]{2})`",
    "regex words": "expression `[0-9A-Za-z_]+`",
    "regex mail": "expression `[a-z0-9.]+@[a-z0-9]+\\.(com|org)`",
    "regex errors": "expression `(?m)^.*ERROR.*$`",
    "regex ending": "expression `[a-z]+ing\\b`",
    "regex names": "expression `timeout|cache|request [a-z]+`",
    "bigint mul": "numbers of 3,000 bits multiplied",
    "bigint long": "numbers of 300,000 bits multiplied",
    "bigint div": "6,000 bits divided by 3,000",
    "bigint text": "a number of 9,500 digits printed",
    "bigint parse": "a number of 9,500 digits read",
    "bigint powmod": "power modulo a number of 2,000 bits",
    "bigint gcd": "greatest common divisor of 3,700 bits",
    "deque": "a queue with two ends",
    "heap": "a priority queue",
    "ordmap": "a map in order: get, next, range, remove",
}
# What does the work in Rust and Python. "std" is the library that comes with the language.
RUST = {"sha256": "sha2 0.10", "jsondom": "serde_json 1", "base64": "base64 0.22", "gzip": "flate2 1.1 (miniz_oxide)", "regex": "regex 1", "bigint": "num-bigint 0.4"}
CRATES = '''sha2 = "0.10"
serde_json = "1"
base64 = "0.22"
flate2 = "1.1"
crc32fast = "1"
regex = "1"
num-bigint = "0.4"
num-integer = "0.1"
'''
C_LIBRARY = ["numbers"]


def library_source(app, ext):
    for top in (os.path.join(HERE, "library"), os.path.join(BENCH, "apps")):
        path = os.path.join(top, app, f"{app}.{ext}")
        if os.path.exists(path):
            return path
    return None


def rust_library(out, apps):
    """One Cargo project with a program for each source. It lies outside of the repository's workspace."""
    top = os.path.join(out, "crates")
    os.makedirs(top, exist_ok=True)
    bins = "".join(f'\n[[bin]]\nname = "{x}"\npath = "{library_source(x, "rs")}"\n' for x in apps)
    write(os.path.join(top, "Cargo.toml"), f'[package]\nname = "library"\nversion = "0.1.0"\nedition = "2021"\n\n[workspace]\n\n[dependencies]\n{CRATES}{bins}')
    env = dict(ENV, CARGO_TARGET_DIR=os.path.join(top, "target"))
    env.pop("CARGO_PROFILE_RELEASE_DEBUG", None)
    try:
        call(["cargo", "build", "--release", "-q", "--offline"], cwd=top, env=env)
    except RuntimeError:  # the crates are not on this machine yet
        call(["cargo", "build", "--release", "-q"], cwd=top, env=env)
    lock = open(os.path.join(top, "Cargo.lock"), encoding="utf-8").read().split("[[package]]")
    found = {b.split('"')[1]: b.split('"')[3] for b in lock[1:]}
    return {x: os.path.join(top, "target", "release", x) for x in apps}, {k.split(" ")[0]: found[k.split(" ")[0]] for k in CRATES.strip().split("\n")}


def blood_library(out, app):
    top = fresh(os.path.join(out, "blood-library", app))
    # The namespace of the expressions is that of the package, so the program has another name.
    name = "rx" if app == "regex" else app
    if app == "regex":
        if not BLOOD_SRC:
            raise RuntimeError("BLOOD_SRC is needed for the package `regex`")
        shutil.copytree(os.path.join(BLOOD_SRC, "pkg", "regex"), os.path.join(top, "pkg", "regex"))
        write(os.path.join(top, "workspace.blood"), 'Workspace { members: ["app", "pkg/regex"] }\n')
        package = os.path.join(top, "app")
        manifest(package, name, ', deps: [Dep { name: "regex" }]')
    else:
        package = top
        manifest(package, name)
    shutil.copy(library_source(app, "blood"), os.path.join(package, name + ".blood"))
    binary = os.path.join(top, app + ".bin")
    call([BLOOD, "build", f"{name}.main", "-o", binary], cwd=top)
    return binary


def library(a):
    apps = sorted({x.split(" ")[0] for x in LIBRARY})
    out = os.path.join(a.out, "library")
    os.makedirs(out, exist_ok=True)
    commands, missing = {}, {}

    def attempt(app, lang, make):
        try:
            commands[(app, lang)] = make()
        except (RuntimeError, OSError) as error:
            missing[f"{app} {lang}"] = str(error)[:1500]
            print(f"library: {app} {lang}: {error}", file=sys.stderr)

    def vow(app):
        binary = os.path.join(out, app + ".vow.bin")
        call([VOW, "build", library_source(app, "vow"), "-o", binary])
        return [binary]

    def c(app):
        binary = os.path.join(out, app + ".c.bin")
        call(["clang", "-O3", library_source(app, "c"), "-o", binary])
        return [binary]

    rust, crates = rust_library(a.out, apps)
    for app in apps:
        commands[(app, "rust")] = [rust[app]]
    with concurrent.futures.ThreadPoolExecutor(a.jobs) as pool:
        for app in apps:
            pool.submit(attempt, app, "vow", lambda app=app: vow(app))
            if BLOOD:
                pool.submit(attempt, app, "blood", lambda app=app: [blood_library(a.out, app)])
            if app in C_LIBRARY:
                pool.submit(attempt, app, "c", lambda app=app: c(app))
            if library_source(app, "py"):
                commands[(app, "python")] = ["python3", "-I", library_source(app, "py")]

    data = os.path.join(out, "records.json")
    with open(data, "wb") as f:
        f.write(call([sys.executable, os.path.join(BENCH, "tools", "generate.py"), "20000000"]))

    def one(job):
        row, lang = job
        app, _, part = row.partition(" ")
        command = commands.get((app, lang))
        if not command:
            return None
        arguments = [data] if app == "jsondom" else [part] if part else []
        try:
            return least(command + arguments, 1 if lang == "python" else a.runs, os.path.join(out, "run", f"{app}-{part}-{lang}"))
        except (RuntimeError, OSError, subprocess.SubprocessError) as error:
            missing[f"{row} {lang}"] = str(error)[:1500]
            print(f"library: {row} {lang}: {error}", file=sys.stderr)

    jobs = [(row, lang) for row in LIBRARY for lang in ("vow", "blood", "rust", "c", "python")]
    results, wrong = {}, []
    with concurrent.futures.ThreadPoolExecutor(a.jobs) as pool:
        for (row, lang), got in zip(jobs, pool.map(one, jobs)):
            if got is None:
                continue
            by = results.setdefault(row, {"what": LIBRARY[row], "output": None, "by": {}})
            by["output"] = by["output"] or got[1].decode(errors="replace")
            if by["output"] != got[1].decode(errors="replace"):
                wrong.append(f"{row}: {lang} prints {got[1][:200]!r}, {next(iter(by['by']))} prints {by['output'][:200]!r}")
            by["by"][lang] = got[0]
    for by in results.values():
        del by["output"]
    for w in wrong:
        print("library: " + w, file=sys.stderr)
    keep("library", a.provisional, {"runs": a.runs, "crates": crates, "missing": missing, "different_output": wrong, "results": results})
    if wrong or missing:
        raise RuntimeError(f"library: {len(wrong)} outputs differ, {len(missing)} programs do not build or run")


# ----- Tools: a grep and a jq in each language -----

GREPS = [["kmalloc"], ["zzzzqqqq"], ["-c", "return"], ["(?i)spinlock"], [r"[a-z]+_lock\("], ["EXPORT_SYMBOL|MODULE_LICENSE|late_initcall"], [r"0x[0-9a-f]{8}\b"]]
FILTERS = [("lines", ["-c", "."]), ("lines", ["-r", ".actor.login"]), ("lines", ["-c", "select(.score > 50) | {id, title}"]),
           ("list", ["map(select(.public)) | length"]), ("list", ["-c", "group_by(.type) | map({type: .[0].type, stars: map(.stats.stars) | add})"])]


def tools(a):
    out = os.path.join(a.out, "tools")
    os.makedirs(out, exist_ok=True)
    for tool in ("vgrep", "vjq"):
        source = next(p for p in (os.path.join(ROOT, "apps", tool, tool + ".vow"), os.path.join(ROOT, "examples", "tools", tool, tool + ".vow")) if os.path.exists(p))
        call([VOW, "build", source, "-o", os.path.join(out, tool)], cwd=os.path.dirname(source))
    missing = {}
    if BLOOD and BLOOD_SRC:
        for tool in ("bgrep", "bjq"):
            try:
                call([BLOOD, "build", f"{tool}.main", "-o", os.path.join(out, tool)], cwd=BLOOD_SRC)
            except RuntimeError as error:
                missing[tool] = str(error)[:1500]
                print(f"tools: {tool}: {error}", file=sys.stderr)
    tree = a.tree
    if not tree:
        # Those that end with a flavour, such as -generic, are mostly links to the others.
        headers = sorted(d for d in os.listdir("/usr/src") if re.fullmatch(r"linux-headers-[\d.]+-\d+", d)) if os.path.isdir("/usr/src") else []
        if not headers:
            raise RuntimeError("--tree: which files to search?")
        tree = os.path.join("/usr/src", headers[-1])
    data = {}
    for kind in ("lines", "list"):
        data[kind] = os.path.join(out, kind + ".json")
        with open(data[kind], "wb") as f:
            f.write(call([sys.executable, os.path.join(BENCH, "tools", "generate.py"), "30000000"] + (["--lines"] if kind == "lines" else [])))
    rows = []
    quiet = ["--no-config", "--no-heading", "--color=never", "--sort=path"]
    for args in GREPS:
        rows.append(("grep", " ".join(args), {"vgrep": ["vgrep"] + args + [tree], "bgrep": ["bgrep"] + quiet + args + [tree], "ripgrep": ["rg"] + quiet + args + [tree]}))
    for kind, args in FILTERS:
        rows.append(("jq", f"{kind}: {' '.join(args)}", {"vjq": ["vjq"] + args + [data[kind]], "bjq": ["bjq"] + args + [data[kind]], "jq": ["jq", "-M"] + args + [data[kind]]}))

    def one(job):
        _, command = job
        path = os.path.join(out, command[0])
        if command[0][1:] in ("grep", "jq") and command[0][0] in "vb":
            if not os.path.exists(path):
                return None
            command = [path] + command[1:]
        elif not shutil.which(command[0]):
            return None
        return least(command, a.runs, os.path.join(out, "run", "-".join(map(str, job[0]))), accept=(0, 1) if command[0].endswith(("grep", "rg")) else (0,))

    jobs = [((i, name), command) for i, (_, _, by) in enumerate(rows) for name, command in by.items()]
    results = [{"kind": kind, "what": what, "by": {}} for kind, what, _ in rows]
    outputs = {}
    with concurrent.futures.ThreadPoolExecutor(a.jobs) as pool:
        for ((i, name), _), got in zip(jobs, pool.map(one, jobs)):
            if got:
                lines = got[1].split(b"\n")
                results[i]["by"][name] = got[0]
                outputs[(i, name)] = got[1] if rows[i][0] == "jq" else b"\n".join(sorted(lines))
    for (i, name), output in outputs.items():
        results[i]["by"][name]["same_output"] = output == outputs[(i, list(rows[i][2])[-1])]
    keep("tools", a.provisional, {"runs": a.runs, "tree": os.path.basename(tree), "missing": missing, "results": results})


# ----- Sizes -----

HELLO = {
    "vow": ('proc main() { std.print_line("Hello, world") }\n', "hello.vow"),
    "blood": ('namespace hello\n\npub fn main() needs { std.sys.Stdio } fails { std.sys.IoError } { std.sys.Stdio.write_out("Hello, world\\n")? }\n', "hello.blood"),
    "c": ('#include <stdio.h>\n\nint main(void) { puts("Hello, world"); }\n', "hello.c"),
    "rust": ('fn main() {\n    println!("Hello, world");\n}\n', "hello.rs"),
}


def tree_size(path):
    total = 0
    for top, _, names in os.walk(path):
        total += sum(os.path.getsize(os.path.join(top, n)) for n in names if not os.path.islink(os.path.join(top, n)))
    return total


def size(a):
    out = fresh(os.path.join(a.out, "size"))
    results = {"hello": {}, "wasm": {}, "toolchain": {}}
    for lang, (text, name) in HELLO.items():
        if lang == "blood" and not BLOOD:
            continue
        directory = os.path.join(out, lang)
        write(os.path.join(directory, name), text)
        binary = os.path.join(directory, "hello")
        if lang == "blood":
            manifest(directory, "hello")
        command = {"vow": [VOW, "build", name, "-o", binary], "blood": [BLOOD, "build", "hello.main", "-o", binary],
                   "c": ["clang", "-O2", name, "-o", binary], "rust": ["rustc", "--edition", "2021", "-C", "opt-level=3", name, "-o", binary]}[lang]
        call(command, cwd=directory)
        if call([binary]) != b"Hello, world\n":
            raise RuntimeError(f"size: {lang} does not say hello")
        # Vow's file has no symbols to take away. What a program loads is not in its size.
        results["hello"][lang] = {"bytes": os.path.getsize(binary) if lang == "vow" else bench.stripped_size(binary, directory), "loads": loaded(binary)}
    # The programs as modules for a page: `compute` of wasm.*, the same function in each language.
    for lang, command in {
        "vow": [VOW, "build", "sieve.vow", "--target", "wasm", "-o", "sieve.wasm"],
        "rust": ["rustc", "--edition", "2021", "--crate-type", "cdylib", "--target", "wasm32-unknown-unknown", "-C", "opt-level=s", "-C", "lto=fat", "-C", "panic=abort", "-C", "strip=symbols", "sieve.rs", "-o", "sieve.wasm"],
        "c": ["clang", "-Oz", "--target=wasm32", "-mbulk-memory", "-nostdlib", "-Wl,--no-entry", "-Wl,--export=compute", "-Wl,--strip-all", "-isystem", os.path.join(BENCH, "wasm"), "sieve.c", os.path.join(BENCH, "wasm", "libc.c"), "-o", "sieve.wasm"],
        "blood": [BLOOD, "build", "sieve.compute", "--emit", "cdylib", "--target", "wasm32-unknown-unknown", "--opt", "s", "-o", "sieve.wasm"],
    }.items():
        if lang == "blood" and not BLOOD:
            continue
        directory = fresh(os.path.join(out, "wasm-" + lang))
        shutil.copy(os.path.join(HERE, "wasm", "sieve." + {"rust": "rs"}.get(lang, lang)), directory)
        if lang == "blood":
            manifest(directory, "sieve", ', ffi: Ffi { symbols: ["compute"] }')
        try:
            call(command, cwd=directory)
            module = open(os.path.join(directory, "sieve.wasm"), "rb").read()
            value = call(["node", os.path.join(HERE, "wasm", "call.mjs"), os.path.join(directory, "sieve.wasm")]).decode().strip()
            results["wasm"][lang] = {"bytes": len(module), "gzip": len(gzip.compress(module, 9, mtime=0)), "value": value}
        except RuntimeError as error:
            results["wasm"][lang] = {"error": str(error)[:600]}
            print(f"size: wasm {lang}: {error}", file=sys.stderr)
    if len({r.get("value") for r in results["wasm"].values() if "value" in r}) > 1:
        raise RuntimeError(f"size: the modules do not agree: {results['wasm']}")
    results["toolchain"]["vow"] = {"bytes": os.path.getsize(VOW), "needs": "nothing else"}
    sysroot = call(["rustc", "--print", "sysroot"]).decode().strip()
    # Only the library for this machine: others may be installed next to it.
    host = next(l.split(" ")[1] for l in call(["rustc", "-vV"]).decode().split("\n") if l.startswith("host: "))
    rustlib = os.path.join(sysroot, "lib", "rustlib")
    others = sum(tree_size(os.path.join(rustlib, d)) for d in os.listdir(rustlib) if d != host and os.path.isdir(os.path.join(rustlib, d, "lib")))
    results["toolchain"]["rust"] = {"bytes": tree_size(os.path.join(sysroot, "lib")) + tree_size(os.path.join(sysroot, "bin")) - others, "needs": "a C linker"}
    if BLOOD and os.environ.get("BLOOD_DIR"):
        results["toolchain"]["blood"] = {"bytes": tree_size(os.environ["BLOOD_DIR"]), "needs": "Clang 16 or later"}
    keep("size", a.provisional, {"results": results})


def loaded(binary):
    """The shared libraries that a program needs to start."""
    done = subprocess.run(["readelf", "-d", binary], capture_output=True, text=True)
    return [line.split("[")[1].rstrip("]\n") for line in done.stdout.split("\n") if "(NEEDED)" in line]
