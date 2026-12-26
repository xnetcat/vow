#!/usr/bin/env python3
"""Build and run every safety case and compare what happens with what is recorded here."""

import concurrent.futures
import glob
import json
import os
import re
import resource
import shutil
import signal
import subprocess
import sys
import tempfile
import time

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
VOW = os.environ.get("VOW") or os.path.join(ROOT, "target", "release", "vow")
RUN_TIMEOUT = 60      # wall seconds; far more than any program that ends needs
HANG_CPU = 2.0        # a program expected to hang must still run after this much CPU time
BUILD_TIMEOUT = 120
LEAK_KB = 150 * 1024  # the leak programs allocate 200 MiB
FREED_KB = 80 * 1024  # the corrected twin must stay below this

CE, STOP, WRONG, UNDET, REPORT, NE, RUNS = (
    "compile error", "stopped at run time", "silently wrong", "undetected",
    "reported, continued", "not expressible", "runs correctly")

COLUMNS = ["Vow", "C", "C+san", "Rust", "C#", "JavaScript"]
MAIN = {"Vow": "main.vow", "C": "main.c", "C+san": "main.c", "Rust": "main.rs",
        "C#": "main.cs", "JavaScript": "main.js"}


# A cell is (outcome, regex that must be found in the evidence). The evidence of a compile
# error is its first diagnostic line; of a run it is "HOW | message | stdout: OUTPUT".
def ce(code):
    return (CE, code)


def stop(pattern):
    return (STOP, pattern)


def wrong(output):
    return (WRONG, r"stdout: " + output + r"$")


def runs(output):
    return (RUNS, r"stdout: " + output + r"$")


def hang():
    return (UNDET, r"^still running after")


def leaks():
    return (UNDET, r"^exit 0, peak memory \d+ MiB")


def ne(reason):
    return (NE, reason)


# mistake -> (cells per column, what a careful programmer elsewhere uses against it)
TABLE = {}


def row(mistake, title, defence, **cells):
    names = dict(vow="Vow", c="C", san="C+san", rust="Rust", cs="C#", js="JavaScript")
    TABLE[mistake] = dict(title=title, defence=defence,
                          cells={names[k]: v for k, v in cells.items()})


# Other programs of a mistake: (mistake, column, file, expected)
EXTRA = []
# Rust debug builds (overflow checks and debug assertions on): (mistake, file) -> expected
RUST_DEBUG = {}


class Proc:
    pass


def cpu_seconds(pid):
    """CPU time of a live process, all threads."""
    with open(f"/proc/{pid}/stat") as f:
        fields = f.read().rsplit(")", 1)[1].split()
    return (int(fields[11]) + int(fields[12])) / os.sysconf("SC_CLK_TCK")


def execute(cmd, cwd, timeout, cpu=None):
    """Runs cmd, returning its status, output and peak resident memory."""
    with tempfile.TemporaryFile() as out, tempfile.TemporaryFile() as err:
        p = subprocess.Popen(cmd, cwd=cwd, stdin=subprocess.DEVNULL, stdout=out, stderr=err,
                             start_new_session=True)
        deadline = time.monotonic() + timeout
        r = Proc()
        r.timed_out = False
        while True:
            pid, status, usage = os.wait4(p.pid, os.WNOHANG)
            if pid:
                break
            if time.monotonic() > deadline or (cpu and cpu_seconds(p.pid) >= cpu):
                r.timed_out = True
                os.killpg(p.pid, signal.SIGKILL)
                _, status, usage = os.wait4(p.pid, 0)
                break
            time.sleep(0.005)
        p.returncode = os.waitstatus_to_exitcode(status)
        r.code = p.returncode
        r.peak_kb = usage.ru_maxrss
        out.seek(0)
        err.seek(0)
        r.out = out.read(65536).decode(errors="replace")
        r.err = err.read(65536).decode(errors="replace")
        return r


class Dotnet:
    def __init__(self):
        exe = shutil.which("dotnet")
        if not exe:
            sys.exit("dotnet not found")
        self.exe = os.path.realpath(exe)
        home = os.path.dirname(self.exe)

        def newest(pattern):
            found = sorted(glob.glob(os.path.join(home, pattern)),
                           key=lambda s: [int(x) for x in re.findall(r"\d+", s[len(home):])])
            if not found:
                sys.exit(f"no .NET 10 files at {home}/{pattern}")
            return found[-1]

        self.csc = newest("sdk/10.*/Roslyn/bincore/csc.dll")
        ref = newest("packs/Microsoft.NETCore.App.Ref/10.*/ref/net10.0")
        self.refs = ["/r:" + p for p in sorted(glob.glob(ref + "/*.dll"))]
        self.version = newest("shared/Microsoft.NETCore.App/10.*").rsplit("/", 1)[1]


def build_command(column, src, out, dotnet):
    if column == "Vow":
        return [VOW, "build", src, "-o", out]
    if column in ("C", "C+san"):
        san = ["-fsanitize=address,undefined"] if column == "C+san" else []
        return ["clang", "-O2", *san, "-pthread", src, "-o", out]
    if column in ("Rust", "Rust debug"):
        opt = ["-C", "opt-level=3"] if column == "Rust" else []
        return ["rustc", "--edition", "2021", *opt, src, "-o", out]
    if column == "C#":
        return [dotnet.exe, dotnet.csc, "/nologo", "/optimize+", "/nullable:enable",
                "/target:exe", "/out:" + out + ".dll", *dotnet.refs, src]
    return ["node", "--check", src]


def diagnostic(text, word):
    for line in text.splitlines():
        if re.search(word, line):
            return line.strip()
    return ""


def message(err):
    """The line of stderr that says why a program stopped."""
    lines = [x.strip() for x in err.splitlines() if x.strip()]
    keys = (r"panicked at|Unhandled exception|^\w*Error\b|AssertionError|ERROR: \w+Sanitizer|"
            r"runtime error:|double free|Assertion|Stack overflow|overflowed its stack")
    for i, line in enumerate(lines):
        if re.search(keys, line):
            if "panicked at" in line and i + 1 < len(lines):
                line += " " + lines[i + 1]
            return re.sub(r"==\d+==|0x[0-9a-f]+", "", line)[:200]
    return lines[0][:200] if lines else ""


def observe(mistake, column, name, expected, work, dotnet):
    """Builds and runs one program; returns (outcome, evidence, compiler warning)."""
    src = os.path.join(mistake, name)
    out = os.path.join(work, f"{mistake}-{column}-{name}".replace(" ", "_"))
    b = execute(build_command(column, src, out, dotnet), HERE, BUILD_TIMEOUT)
    text = b.out + "\n" + b.err
    if b.timed_out:
        return "build timed out", "", ""
    if b.code != 0:
        line = diagnostic(text, r"\berror\b|Error")
        return (CE if line else "build failed"), line or message(b.err), ""
    warning = diagnostic(text, r"\bwarning\b")
    if column == "C#":
        with open(out + ".runtimeconfig.json", "w") as f:
            json.dump({"runtimeOptions": {"tfm": "net10.0", "framework": {
                "name": "Microsoft.NETCore.App", "version": dotnet.version}}}, f)
        cmd = [dotnet.exe, out + ".dll"]
    elif column == "JavaScript":
        cmd = ["node", os.path.join(HERE, src)]
    else:
        cmd = [out]

    cpu = HANG_CPU if expected == hang() else None
    # A race need not show itself on every run: give it a few chances.
    attempts = 8 if mistake == "data_race" else 1
    for _ in range(attempts):
        r = execute(cmd, work, RUN_TIMEOUT, cpu)
        if not (mistake == "data_race" and r.code == 0 and r.out.strip() == "40000000"):
            break
    stdout = " ".join(r.out.split())[:200]
    if r.timed_out:
        how = f"{cpu:.0f} s of CPU time" if cpu else f"{RUN_TIMEOUT} s"
        return UNDET, f"still running after {how}", warning
    if r.code != 0:
        how = signal.Signals(-r.code).name if r.code < 0 else f"exit {r.code}"
        return STOP, f"{how} | {message(r.err)} | stdout: {stdout}", warning
    if "runtime error:" in r.err:
        return REPORT, f"exit 0 | {message(r.err)} | stdout: {stdout}", warning
    if mistake == "leak":
        if r.peak_kb > LEAK_KB:
            return UNDET, f"exit 0, peak memory {r.peak_kb // 1024} MiB | stdout: {stdout}", warning
        if r.peak_kb > FREED_KB:
            return "unclear", f"peak memory {r.peak_kb // 1024} MiB", warning
    outcome = RUNS if expected and expected[0] == RUNS else WRONG
    return outcome, f"exit 0 | stdout: {stdout}", warning


def cases():
    for mistake, r in TABLE.items():
        for column in COLUMNS:
            yield mistake, column, MAIN[column], r["cells"][column], "table"
    for mistake, column, name, expected in EXTRA:
        yield mistake, column, name, expected, "extra"
    for (mistake, name), expected in RUST_DEBUG.items():
        yield mistake, "Rust debug", name, expected, "debug"


def coverage_errors():
    """Every source file is used, and every rejected Vow program has an accepted twin."""
    used = {(m, n) for m, _, n, _, _ in cases()}
    found = {(os.path.basename(os.path.dirname(p)), os.path.basename(p))
             for p in glob.glob(os.path.join(HERE, "*", "*.*"))
             if p.rsplit(".", 1)[1] in ("vow", "c", "rs", "cs", "js")}
    errors = [f"{m}/{n}: not in the table" for m, n in sorted(found - used)]
    errors += [f"{m}/{n}: missing file" for m, n in sorted(used - found)
               if (m, n) not in {(m2, MAIN[c]) for m2, r in TABLE.items()
                                 for c, v in r["cells"].items() if v[0] == NE}]
    twins = {(m, n) for m, c, n, e in EXTRA if c == "Vow" and e[0] == RUNS}
    rejected = [(m, "main.vow") for m, r in TABLE.items() if r["cells"]["Vow"][0] == CE]
    rejected += [(m, n) for m, c, n, e in EXTRA if c == "Vow" and e[0] == CE]
    for m, n in rejected:
        twin = "fixed.vow" if n == "main.vow" else n.replace(".vow", "_fixed.vow")
        if (m, twin) not in twins:
            errors.append(f"{m}/{n}: rejected, but has no accepted twin {twin}")
    return errors


def version(cmd):
    return execute(cmd, HERE, 30).out.split("\n")[0].strip()


def main():
    start = time.monotonic()
    if not os.access(VOW, os.X_OK):
        sys.exit(f"no Vow compiler at {VOW} (set VOW)")
    resource.setrlimit(resource.RLIMIT_CORE, (0, resource.getrlimit(resource.RLIMIT_CORE)[1]))
    hard = resource.getrlimit(resource.RLIMIT_STACK)[1]
    resource.setrlimit(resource.RLIMIT_STACK, (8 << 20, hard))
    for name in ("RUST_BACKTRACE", "ASAN_OPTIONS", "UBSAN_OPTIONS", "NODE_OPTIONS"):
        os.environ.pop(name, None)
    os.environ["DOTNET_DbgEnableMiniDump"] = "0"
    dotnet = Dotnet()
    scratch = os.path.join(ROOT, "target", "bench", "safety")
    os.makedirs(scratch, exist_ok=True)
    failures = coverage_errors()
    records = []
    with tempfile.TemporaryDirectory(dir=scratch) as work:
        def one(case):
            mistake, column, name, expected, kind = case
            if expected[0] == NE:
                outcome, evidence, warning = NE, expected[1], ""
            else:
                outcome, evidence, warning = observe(mistake, column, name, expected, work, dotnet)
            evidence = evidence.replace(work + "/", "").replace(HERE + "/", "")
            ok = outcome == expected[0] and re.search(expected[1], evidence) is not None \
                if expected[0] != NE else True
            return dict(mistake=mistake, language=column, file=None if outcome == NE else
                        f"{mistake}/{name}", kind=kind, outcome=outcome, evidence=evidence,
                        warning=warning.replace(HERE + "/", ""), expected=expected[0],
                        pattern=None if expected[0] == NE else expected[1], ok=ok)

        with concurrent.futures.ThreadPoolExecutor(max_workers=3) as pool:
            records = list(pool.map(one, list(cases())))

    for r in records:
        if not r["ok"]:
            failures.append(f"{r['file']} [{r['language']}]: expected {r['expected']} "
                            f"/{r['pattern']}/, got {r['outcome']}: {r['evidence']}")

    def short(x):
        how = x["evidence"].split(" |")[0]
        if x["outcome"] == STOP:
            return f"{STOP} ({how})"
        if x["outcome"] == UNDET:
            return f"{UNDET} ({'leak' if x['mistake'] == 'leak' else 'hang'})"
        return x["outcome"]

    print("| mistake | " + " | ".join(COLUMNS) + " |")
    print("|---" * (len(COLUMNS) + 1) + "|")
    for mistake, r in TABLE.items():
        cells = [short(x) for x in records if x["mistake"] == mistake and x["kind"] == "table"]
        print(f"| {r['title']} | " + " | ".join(cells) + " |")
    print("\nRust debug builds that differ from release:")
    release = {x["file"]: x for x in records if x["kind"] == "table" and x["language"] == "Rust"}
    for x in records:
        if x["kind"] == "debug" and short(x) != short(release[x["file"]]):
            print(f"  {x['file']}: {short(x)}, release: {short(release[x['file']])}")
    print("\nWhat was observed:")
    for r in records:
        where = r["file"] or r["mistake"]
        print(f"  {where} [{r['language']}] {r['outcome']}: {r['evidence']}")
        if r["warning"]:
            print(f"      compiler warning: {r['warning'][:200]}")
    print("\nWhat a careful programmer in the other languages uses:")
    for r in TABLE.values():
        print(f"  {r['title']}: {r['defence']}")

    result = dict(
        tools=dict(vow=os.path.relpath(VOW, ROOT), clang=version(["clang", "--version"]),
                   rustc=version(["rustc", "--version"]), dotnet=dotnet.version,
                   node=version(["node", "--version"])),
        passed=not failures,
        mistakes={m: dict(title=r["title"], defence=r["defence"]) for m, r in TABLE.items()},
        cases=records)
    with open(os.path.join(HERE, "results.json"), "w") as f:
        json.dump(result, f, indent=2)
        f.write("\n")
    print(f"\n{len(records)} cases in {time.monotonic() - start:.0f} s")
    if failures:
        print(f"\nFAILED: {len(failures)} difference(s) from the recorded outcomes:")
        for x in failures:
            print("  " + x)
        return 1
    print("all outcomes as recorded")
    return 0


# ------------------------------------------------------------------ recorded outcomes
# Run-time evidence patterns that several cells share.
ASAN = r"ERROR: AddressSanitizer: "
CS = r"SIGABRT \| Unhandled exception\. System\."
PANIC = r"exit 101 \| .*"
NO_FREE = "Memory is freed by the garbage collector; the language has no operation that frees it."
INDEX = stop(CS + "IndexOutOfRangeException")
BOUNDS = stop(PANIC + "index out of bounds")

row("oob_read", "out-of-bounds read",
    "C: a length check and ASan in tests. Rust, C#: the built-in bounds check (`get` / a test). "
    "JavaScript: an explicit range check, TypeScript `noUncheckedIndexedAccess`.",
    vow=ce("E2035"), c=wrong(r"\d+"), san=stop(ASAN + "heap-buffer-overflow"), rust=BOUNDS,
    cs=INDEX, js=wrong("undefined"))
row("oob_write", "out-of-bounds write",
    "C: ASan and UBSan in tests, _FORTIFY_SOURCE. Rust, C#: the built-in bounds check. "
    "JavaScript: an explicit range check (typed arrays drop the write).",
    vow=ce("E2035"), c=wrong("balance 999"),
    san=(REPORT, r"index 4 out of bounds.*stdout: balance 999"), rust=BOUNDS, cs=INDEX,
    js=wrong("stored undefined"))
row("use_after_free", "use after free or move",
    "C: ASan, clearing pointers after free. Rust: the borrow checker. C#: `using` scopes and "
    "ObjectDisposedException. JavaScript: not touching a buffer after transferring it "
    "(`byteLength` becomes 0).",
    vow=ce("E2501"), c=wrong("mallory mallory"), san=stop(ASAN + "heap-use-after-free"),
    rust=ce("E0382"), cs=stop(CS + "ObjectDisposedException"), js=wrong("undefined"))
row("double_free", "double free",
    "C: one owner per pointer, ASan. Rust: the borrow checker. C#, JavaScript: nothing needed.",
    vow=ce("E2502"), c=stop(r"SIGABRT \| free\(\): double free"),
    san=stop(ASAN + "attempting double-free"), rust=ce("E0382"), cs=ne(NO_FREE), js=ne(NO_FREE))
row("leak", "memory leak",
    "C: LeakSanitizer or Valgrind. Rust: `Weak` to break cycles, heap profilers. "
    "C#: bounded or weak caches, a memory profiler. JavaScript: WeakMap, heap snapshots.",
    vow=ce("E2503"), c=leaks(), san=stop("LeakSanitizer: detected memory leaks"), rust=leaks(),
    cs=leaks(), js=leaks())
row("null", "missing (null) value used",
    "C: a NULL check, -fsanitize=null. Rust: `match` or `?` instead of `unwrap`. "
    "C#: nullable reference types with warnings as errors. JavaScript: TypeScript `strictNullChecks`.",
    vow=ce("E2017"), c=wrong("31"), san=stop("member access within null pointer"),
    rust=stop(PANIC + r"Option::unwrap\(\)"), cs=stop(CS + "NullReferenceException"),
    js=stop(r"exit 1 \| TypeError"))
row("div_zero", "division by zero",
    "C: a test before dividing, UBSan. Rust: `checked_div`. C#: a test or the exception. "
    "JavaScript: a test, `Number.isFinite`.",
    vow=ce("E2035"), c=stop("SIGFPE"), san=stop("division by zero"),
    rust=stop(PANIC + "divide by zero"), cs=stop(CS + "DivideByZeroException"),
    js=wrong("Infinity"))
row("overflow_index", "integer overflow leading to a wrong index",
    "C: UBSan, __builtin_mul_overflow, unsigned arithmetic. Rust: `rem_euclid`, `wrapping_mul` on "
    "unsigned types, debug builds. C#: `checked`, unsigned types. JavaScript: `>>> 0`.",
    vow=ce("E2035"), c=wrong("81"), san=stop("signed integer overflow"), rust=BOUNDS, cs=INDEX,
    js=wrong("undefined"))
# the true product is 12000000007000000001
row("overflow_value", "integer overflow giving a wrong number",
    "C: __builtin_mul_overflow, UBSan. Rust: `checked_mul`, `overflow-checks = true`. "
    "C#: `checked` or CheckForOverflowUnderflow. JavaScript: BigInt.",
    vow=stop("the product does not fit into an `i64`"), c=wrong("-6446744066709551615"),
    san=(REPORT, "signed integer overflow"), rust=wrong("-6446744066709551615"),
    cs=wrong("-6446744066709551615"), js=wrong("12000000007000000000"))
row("missing_case", "forgotten case in a match or switch",
    "C: -Wall -Werror (-Wswitch). Rust: exhaustiveness is checked. C#: CS8509 as an error. "
    "JavaScript: a throwing `default`, TypeScript `never` checks.",
    vow=ce("E2017"), c=wrong("0"), san=wrong("0"), rust=ce("E0004"),
    cs=stop(CS + r"Runtime\.CompilerServices\.SwitchExpressionException"), js=wrong("undefined"))
# C and Rust release print a number: LLVM turns this recursion into a loop, and that into a
# formula. Vow keeps it, because a sum of numbers of both signs may fit in one order and not
# in another. `deep.vow` is a recursion that no compiler here can turn into a loop.
row("recursion", "infinite recursion",
    "All four: review and tests for the base case; a loop or a depth limit for deep data.",
    vow=stop(r"SIGSEGV \| stack overflow: the recursion is too deep"), c=wrong("-9223372036854775808"), san=stop(ASAN + "stack-overflow"),
    rust=wrong("-9223372036854775808"), cs=stop(r"SIGABRT \| Stack overflow"),
    js=stop("RangeError: Maximum call stack size exceeded"))
# C: clang may assume that this loop ends (its counter would overflow) and removes it.
row("loop", "infinite loop",
    "All four: test with a timeout; write the condition as `<` instead of `!=`.",
    vow=hang(), c=wrong("4"), san=hang(), rust=hang(), cs=hang(), js=hang())
row("data_race", "data race",
    "C: a mutex or atomics, ThreadSanitizer. Rust: the borrow checker, then atomics or a mutex. "
    "C#: `lock` or Interlocked. JavaScript: Atomics, or message passing.",
    vow=ce("E2502"),
    c=wrong(r"\d{7,8}"), san=wrong(r"\d{7,8}"), rust=ce("E0499"), cs=wrong(r"\d{7,8}"),
    js=wrong(r"\d{7,8}"))
row("wrong_algorithm", "clamp that breaks its specification",
    "C: assert and tests. Rust: assert!, tests, proptest. C#: tests; Debug.Assert only in debug "
    "builds. JavaScript: node:assert and tests.",
    vow=ce("E2035"), c=stop(r"SIGABRT \| .*Assertion"), san=stop(r"SIGABRT \| .*Assertion"),
    rust=stop(PANIC + "assertion failed"), cs=wrong("4"), js=stop("AssertionError"))

EXTRA += [
    ("recursion", "Vow", "deep.vow", stop(r"SIGSEGV \| stack overflow: the recursion is too deep")),
    ("oob_read", "Vow", "fixed.vow", runs("-1")),
    ("oob_write", "Vow", "fixed.vow", runs("0")),
    ("oob_write", "C", "heap.c", wrong("first 0")),
    ("oob_write", "C+san", "heap.c", stop(ASAN + "heap-buffer-overflow")),
    ("use_after_free", "Vow", "fixed.vow", runs("alice")),
    ("double_free", "Vow", "fixed.vow", runs("")),
    ("leak", "Vow", "fixed.vow", runs("200")),
    ("null", "Vow", "fixed.vow", runs("0")),
    ("null", "C", "library.c", stop("SIGSEGV")),
    ("div_zero", "Vow", "fixed.vow", runs("0")),
    ("overflow_index", "Vow", "fixed.vow", runs("-1")),
    ("overflow_value", "Vow", "spec.vow", ce("E2035")),
    ("overflow_value", "Vow", "spec_fixed.vow", runs("4000000005000000001")),
    ("missing_case", "Vow", "fixed.vow", runs("12")),
    ("recursion", "Vow", "total.vow", ce("E2011")),
    ("recursion", "Vow", "total_fixed.vow", runs("0")),
    ("loop", "Vow", "total.vow", ce("E2037")),
    ("loop", "Vow", "total_fixed.vow", runs("6")),
    ("data_race", "Vow", "fixed.vow", runs("40000000")),
    ("wrong_algorithm", "Vow", "fixed.vow", runs("3")),
    ("wrong_algorithm", "Vow", "nospec.vow", wrong("4")),
]

RUST_DEBUG.update({
    ("oob_read", "main.rs"): BOUNDS,
    ("oob_write", "main.rs"): BOUNDS,
    ("use_after_free", "main.rs"): ce("E0382"),
    ("double_free", "main.rs"): ce("E0382"),
    ("leak", "main.rs"): leaks(),
    ("null", "main.rs"): stop(PANIC + r"Option::unwrap\(\)"),
    ("div_zero", "main.rs"): stop(PANIC + "divide by zero"),
    ("overflow_index", "main.rs"): stop(PANIC + "multiply with overflow"),
    ("overflow_value", "main.rs"): stop(PANIC + "multiply with overflow"),
    ("missing_case", "main.rs"): ce("E0004"),
    ("recursion", "main.rs"): stop(r"SIGABRT \| .*overflowed its stack"),
    ("loop", "main.rs"): hang(),
    ("data_race", "main.rs"): ce("E0499"),
    ("wrong_algorithm", "main.rs"): stop(PANIC + "assertion failed"),
})

if __name__ == "__main__":
    sys.exit(main())
