#!/usr/bin/env python3
"""Runs the tests of the workspace one test target at a time, all of them or one share.

    python3 ci/test.py                      every test target
    python3 ci/test.py --shard 2/5          the second of five shares of about equal time
    python3 ci/test.py --plan 5             what each of five shares holds, without running
    python3 ci/test.py --require node,strace,browser
                                            fail at once if one of these tools is missing

The shares are made from the seconds in ci/test-times.tsv, on Linux on x86-64 and elsewhere;
a target that is not listed there counts as 30 seconds, so a new one runs without anyone
listing it, and one with a single number takes that everywhere. Skipped tests
are listed at the end, and in the summary of a GitHub Actions job. The tests start native
programs, so they need a system that Vow has a native target for. Standard library only."""

import argparse
import glob
import json
import os
import platform
import re
import shutil
import subprocess
import sys
import time

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
TIMES = os.path.join(ROOT, "ci", "test-times.tsv")
UNKNOWN_SECONDS = 30.0
# What CI builds and packs in the first share of a system beside Linux on x86-64.
PACKING_SECONDS = 600.0

# The tools that some tests use beside Cargo, and what happens without them.
TOOLS = {
    "node": "the tests that run WebAssembly fail; those of the web layer skip",
    "git": "the tests of git packages fail",
    "openssl": "the tests of TLS and certificates fail; those of TLS need version 3",
    "strace": "the tests that count system calls do not count them",
    "taskset": "the tests of threads fail",
    "readelf": "the headers of executables are not checked with readelf",
    "Xvfb": "the tests that open windows skip",
    "weston": "windows by Wayland are tried only with the compositor of the tests",
    "browser": "the parts of the web tests that need a browser are skipped",
    "jq": "`vjq` is not compared with it on random work",
    "gawk": "`vawk` is not compared with it on random work",
    "peers": "the modules of the library that `python3 ci/data_test.py --peers` names are not compared with another program",
}
LINUX_ONLY_TOOLS = ("strace", "taskset", "readelf", "Xvfb", "weston", "jq", "gawk")


def targets():
    """Every test target as `package:kind:name`, in a fixed order."""
    meta = json.loads(subprocess.check_output(
        ["cargo", "metadata", "--no-deps", "--format-version", "1"], cwd=ROOT))
    found = []
    for package in meta["packages"]:
        for target in package["targets"]:
            kind = target["kind"][0]
            if kind in ("lib", "bin", "test") and target.get("test", True):
                found.append(f"{package['name']}:{kind}:{target['name']}")
            if kind == "lib" and target.get("doctest", True):
                found.append(f"{package['name']}:doc:{target['name']}")
    return sorted(found)


def read_table(path):
    """Lines of `key<whitespace>rest`; `#` starts a comment line."""
    table = {}
    if os.path.exists(path):
        with open(path, encoding="utf-8") as f:
            for line in f:
                line = line.strip()
                if line and not line.startswith("#"):
                    key, rest = line.split(None, 1)
                    table[key] = rest
    return table


def shares(names, count, seconds, first=0.0):
    """The longest targets first, each to the share that has least so far. The first share has other
    work of `first` seconds."""
    result = [[] for _ in range(count)]
    load = [first] + [0.0] * (count - 1)
    for name in sorted(names, key=lambda n: (-seconds.get(n, UNKNOWN_SECONDS), n)):
        i = load.index(min(load))
        result[i].append(name)
        load[i] += seconds.get(name, UNKNOWN_SECONDS)
    return result, load


def browser():
    """As crates/cli/tests/browser/cdp.mjs finds one: $VOW_BROWSER or Playwright's cache."""
    if "VOW_BROWSER" in os.environ:
        return os.path.exists(os.environ["VOW_BROWSER"])
    cache = os.path.join(os.path.expanduser("~"), ".cache", "ms-playwright")
    return os.path.isdir(cache) and any(d.startswith("chromium") for d in os.listdir(cache))


def native():
    """Whether this system runs the native executables that the tests build."""
    return (platform.system(), platform.machine()) in (("Linux", "x86_64"), ("Linux", "aarch64"), ("Darwin", "arm64"), ("Darwin", "x86_64"),
                                                          ("Windows", "AMD64"), ("Windows", "ARM64"))


def peers():
    """Whether everything that `ci/data_test.py` compares with works here."""
    return subprocess.run([sys.executable, os.path.join(ROOT, "ci", "data_test.py"), "--peers"]).returncode == 0


def main_system():
    """Whether this is Linux on x86-64, whose jobs only run tests."""
    return (platform.system(), platform.machine()) == ("Linux", "x86_64")


def missing_tools():
    linux = platform.system() == "Linux"
    missing = []
    for tool in TOOLS:
        if not linux and tool in LINUX_ONLY_TOOLS:
            continue
        if not (browser() if tool == "browser" else peers() if tool == "peers" else shutil.which(tool)):
            missing.append(tool)
    return missing


def cargo_command(target):
    package, kind, name = target.split(":")
    select = {"lib": ["--lib"], "doc": ["--doc"], "bin": ["--bin", name], "test": ["--test", name]}[kind]
    return ["cargo", "test", "-p", package, *select, "--", "--show-output"]


def crash_report(program, folder="~/Library/Logs/DiagnosticReports", wait=30):
    """What macOS wrote about `program`, which a signal ended: its threads and what each was doing.
    The system writes it some seconds later. `None` elsewhere, and if there is none."""
    end = time.monotonic() + wait
    while platform.system() == "Darwin":
        found = glob.glob(os.path.join(os.path.expanduser(folder), f"{program}*.ips"))
        if found:
            with open(max(found, key=os.path.getmtime), encoding="utf-8", errors="replace") as f:
                return f.read(100_000)
        if time.monotonic() >= end:
            break
        time.sleep(1)
    return None


def run(target):
    """Runs one target, passing its output on. Returns a record of what happened."""
    print(f"::group::{target}" if "GITHUB_ACTIONS" in os.environ else f"==== {target}", flush=True)
    start = time.monotonic()
    process = subprocess.Popen(cargo_command(target), cwd=ROOT, stdout=subprocess.PIPE,
                               stderr=subprocess.STDOUT, text=True, encoding="utf-8", errors="replace")
    record = {"target": target, "passed": 0, "failed": 0, "ignored": 0, "messages": []}
    test = killed = None
    for line in process.stdout:
        sys.stdout.write(line)
        sys.stdout.flush()
        killed = re.match(r"  process didn't exit successfully: `([^` ]+).*\(signal: ", line) or killed
        header = re.match(r"---- (\S+) stdout ----", line)
        if header:
            test = header.group(1)
        if re.match(r"(skipping|skipped|no strace)\b", line):
            record["messages"].append(f"{test or '?'}: {line.strip()}")
        result = re.match(r"test result: \w+\. (\d+) passed; (\d+) failed; (\d+) ignored", line)
        if result:
            for key, value in zip(("passed", "failed", "ignored"), result.groups()):
                record[key] += int(value)
    record["status"] = process.wait()
    if killed:
        print(crash_report(os.path.basename(killed.group(1))) or "no report of the crash", flush=True)
    record["seconds"] = time.monotonic() - start
    if platform.system() == "Windows" and not record["passed"] + record["failed"] + record["ignored"] and ":doc:" not in target:
        record["messages"].append("skipped: the whole file, whose first lines say why it needs Unix")
    if "GITHUB_ACTIONS" in os.environ:
        print("::endgroup::", flush=True)
    return record


def summary(records, missing, title):
    total = {k: sum(r[k] for r in records) for k in ("passed", "failed", "ignored", "seconds")}
    failed = [r["target"] for r in records if r["status"] != 0]
    lines = [f"## {title}", "",
             f"{total['passed']} passed, {total['failed']} failed, {total['ignored']} ignored "
             f"(`#[ignore]`: long or measuring tests) in {len(records)} targets, {total['seconds']:.0f} s", ""]
    if failed:
        lines += ["**Failed targets:**", ""] + [f"- `{t}`" for t in failed] + [""]
    skipped = [f"`{name}` is missing: {TOOLS[name]}" for name in missing]
    skipped += [f"`{r['target']}` {m}" for r in records for m in r["messages"]]
    lines += ["**Skipped:**", ""] + ([f"- {s}" for s in skipped] or ["- nothing"]) + [""]
    lines += ["| Target | Seconds | Passed | Ignored |", "|---|---:|---:|---:|"]
    lines += [f"| `{r['target']}` | {r['seconds']:.1f} | {r['passed']} | {r['ignored']} |"
              for r in sorted(records, key=lambda r: -r["seconds"])]
    return "\n".join(lines) + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--shard", help="K/N: run the Kth of N shares")
    parser.add_argument("--plan", type=int, metavar="N", help="print N shares and their estimated seconds")
    parser.add_argument("--require", default="", help=f"comma separated, of: {', '.join(TOOLS)}")
    parser.add_argument("--only", help="run only the targets whose name contains this")
    args = parser.parse_args()
    # Elsewhere it is, and what Windows takes instead has not all letters.
    sys.stdout.reconfigure(encoding="utf-8", errors="replace")

    column, first = (0, 0.0) if main_system() else (-1, PACKING_SECONDS)
    seconds = {k: float(v.split()[column]) for k, v in read_table(TIMES).items()}
    names = targets()
    if args.plan:
        for i, (share, load) in enumerate(zip(*shares(names, args.plan, seconds, first)), 1):
            print(f"share {i}/{args.plan}: {load:.0f} s")
            for name in share:
                print(f"  {seconds.get(name, UNKNOWN_SECONDS):7.1f}  {name}")
        return 0

    if platform.system() == "Darwin":
        # The allocator of macOS 15 for small blocks can give one block to two owners (CONTRIBUTING.md): without it.
        os.environ.setdefault("MallocNanoZone", "0")
    if not native():
        sys.exit("the tests need Linux or macOS on x86-64 or ARM64, or Windows on x86-64 or ARM64")
    required = [t for t in args.require.split(",") if t]
    unknown = [t for t in required if t not in TOOLS]
    if unknown:
        parser.error(f"unknown tool {unknown[0]}")
    missing = missing_tools()
    absent = [t for t in required if t in missing]
    if absent:
        print(f"required and missing: {', '.join(absent)}", file=sys.stderr)
        return 2

    title = "Tests"
    if args.shard:
        match = re.fullmatch(r"(\d+)/(\d+)", args.shard)
        if not match or not 1 <= int(match[1]) <= int(match[2]):
            parser.error("--shard wants K/N with 1 <= K <= N")
        names = shares(names, int(match[2]), seconds, first)[0][int(match[1]) - 1]
        title = f"Tests, share {args.shard}"
    if args.only:
        names = [n for n in names if args.only in n]

    for tool in missing:
        print(f"MISSING {tool}: {TOOLS[tool]}")

    records = [run(name) for name in names]
    text = summary(records, missing, title)
    print(text)
    if os.environ.get("GITHUB_STEP_SUMMARY"):
        with open(os.environ["GITHUB_STEP_SUMMARY"], "a", encoding="utf-8") as f:
            f.write(text)
    return 1 if any(r["status"] != 0 for r in records) else 0


if __name__ == "__main__":
    sys.exit(main())
