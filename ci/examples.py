#!/usr/bin/env python3
"""Checks every program under examples/ with the `vow` command, and runs those with an
expected output: as WebAssembly under Node, and as a native executable where the system
can run one. A program that calls C is for the systems its package names, and must be refused
for the others. The rejected programs must fail with the code they name.

    cargo build --release -p vow-cli && python3 ci/examples.py
    VOW=/path/to/vow python3 ci/examples.py

Standard library only."""

import json
import os
import platform
import re
import shutil
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
EXAMPLES = os.path.join(ROOT, "examples")
EXE = ".exe" if os.name == "nt" else ""
VOW = os.path.abspath(os.environ.get("VOW", os.path.join(ROOT, "target", "release", "vow" + EXE)))
RUNNER = os.path.join(ROOT, "crates", "cli", "tests", "run_wasm.mjs")
TARGETS = {("Linux", "x86_64"): "linux-x86_64", ("Linux", "aarch64"): "linux-arm64", ("Darwin", "arm64"): "macos-arm64",
           ("Darwin", "x86_64"): "macos-x86_64", ("Windows", "AMD64"): "windows-x86_64",
           ("Windows", "ARM64"): "windows-arm64",
           ("FreeBSD", "amd64"): "freebsd-x86_64"}
NATIVE = TARGETS.get((platform.system(), platform.machine()))

failures = []


def command(args, env, cwd=ROOT):
    return subprocess.run(args, cwd=cwd, env=env, capture_output=True, timeout=600)


def expect(ok, what, done=None):
    if ok:
        return True
    failures.append(what)
    print(f"FAIL {what}")
    if done is not None:
        print(done.stdout.decode(errors="replace")[-2000:])
        print(done.stderr.decode(errors="replace")[-2000:])
    return False


def programs():
    """Single files and the roots of the multi-file examples."""
    found = []
    for entry in sorted(os.listdir(EXAMPLES)):
        path = os.path.join(EXAMPLES, entry)
        if entry.endswith(".vow"):
            found.append(path)
        elif os.path.isfile(os.path.join(path, "main.vow")):
            found.append(os.path.join(path, "main.vow"))
    return found


def meant_for(path):
    """The targets of a program. With C libraries (`link NAME macos "FILE" linux "FILE"` in its
    `vow.pkg`) these are the systems on which it has all of them, and never WebAssembly."""
    targets = {"wasm", *TARGETS.values()}
    package = os.path.join(os.path.dirname(path), "vow.pkg")
    if os.path.isfile(package):
        with open(package, encoding="utf-8") as f:
            for line in re.findall(r"^link .*", f.read(), re.M):
                systems = re.findall(r'(\w+) "', line)
                targets = {t for t in targets if t.split("-")[0] in systems}
    return targets


def refused(path, target, out, env):
    """Whether the program does not build for a target it is not meant for, with an error that says so."""
    done = command([VOW, "build", path, "--target", target, "-o", out, "--json"], env)
    codes = {d["code"] for d in json.loads(done.stdout)["diagnostics"]} if done.returncode == 1 else set()
    name = os.path.relpath(path, EXAMPLES)
    # A call of C in WebAssembly, and a library that the system does not have. On Windows any library may be there, but no Objective-C.
    # A program for FreeBSD cannot call C yet.
    code = "E3900" if target == "wasm" or target.startswith(("windows-", "freebsd-")) else "E4046"
    expect(codes == {code}, f"{name}: must be refused for {target}, has {codes}", done)


def try_program(path, env):
    """Checks, builds and runs one program. Whether it checks and whether it has an expected output."""
    name = os.path.relpath(path, EXAMPLES)
    done = command([VOW, "check", path], env)
    if not expect(done.returncode == 0, f"{name}: check", done):
        return False, False
    expected = path[: -len(".vow")] + ".expected"
    want = None
    if os.path.exists(expected):
        with open(expected, "rb") as f:
            want = f.read()
    meant = meant_for(path)
    with tempfile.TemporaryDirectory() as tmp:
        wasm = os.path.join(tmp, "program.wasm")
        done = command([VOW, "build", path, "--target", "wasm", "-o", wasm], env) if "wasm" in meant else None
        if done is None:
            refused(path, "wasm", wasm, env)
        elif expect(done.returncode == 0, f"{name}: build wasm", done) and want is not None:
            done = command(["node", RUNNER, wasm], env)
            expect(done.returncode == 0 and done.stdout == want, f"{name}: wasm output", done)
        # The other native targets build here too; the last one is the one that runs here.
        exe = os.path.join(tmp, "program" + EXE)
        here = NATIVE or "linux-x86_64"
        targets = [t for t in TARGETS.values() if t != here] + [here]
        built = here in meant
        for target in targets:
            if target not in meant:
                refused(path, target, exe, env)
                continue
            done = command([VOW, "build", path, "--target", target, "-o", exe], env)
            built = expect(done.returncode == 0, f"{name}: build {target}", done) and built
        if built and want is not None and NATIVE:
            *printed, last = want.splitlines(keepends=True)
            status = int(re.fullmatch(rb"main: (-?\d+)\n?", last)[1]) % 256
            done = command([exe], env)
            expect(done.returncode == status and done.stdout == b"".join(printed), f"{name}: native output", done)
    print(f"done {name}", flush=True)
    return True, want is not None


def main():
    sys.stdout.reconfigure(encoding="utf-8", errors="replace")
    if not os.path.isfile(VOW):
        sys.exit(f"no compiler at {VOW}: cargo build --release -p vow-cli, or set VOW")
    if not shutil.which("node"):
        sys.exit("node is needed to run the WebAssembly builds")
    if not NATIVE:
        print("SKIPPED native executables: there is no native target for this system")
    with tempfile.TemporaryDirectory() as tmp:
        env = dict(os.environ, VOW_CACHE_DIR=os.path.join(tmp, "cache"))
        with ThreadPoolExecutor(min(4, os.cpu_count() or 1)) as pool:
            tried = list(pool.map(lambda path: try_program(path, env), programs()))
        checked, run = (sum(column) for column in zip(*tried))

        # A library for C has no `main`; `crates/cli/tests/library.rs` builds it and calls it.
        done = command([VOW, "check", os.path.join(EXAMPLES, "library", "series.vow")], env)
        expect(done.returncode == 0, "library/series.vow: check", done)

        rejected = os.path.join(EXAMPLES, "rejected")
        for entry in sorted(os.listdir(rejected)):
            path = os.path.join(rejected, entry)
            with open(path, encoding="utf-8") as f:
                code = re.search(r"^// expect: (\S+)", f.read(), re.M)
            done = command([VOW, "check", path, "--json"], env)
            if not expect(done.returncode == 1, f"rejected/{entry}: must fail with status 1", done):
                continue
            codes = [d["code"] for d in json.loads(done.stdout)["diagnostics"]]
            if code:
                expect(codes == [code[1]], f"rejected/{entry}: wants {code[1]}, has {codes}")
            print(f"ok   rejected/{entry}")

        app = os.path.join(EXAMPLES, "webapp", "browser.vow")
        done = command([VOW, "build", app, "--target", "web", "-o", os.path.join(tmp, "site"), "--base", "/",
                        "--style", os.path.join(EXAMPLES, "webapp", "style.css")], env)
        expect(done.returncode == 0, "webapp: build --target web", done)
        # `vow test` writes nothing in a package whose lock is up to date; work on a copy anyway.
        work = os.path.join(tmp, "workspace")
        shutil.copytree(os.path.join(EXAMPLES, "workspace"), work)
        done = command([VOW, "test"], env, cwd=work)
        if NATIVE:
            expect(done.returncode == 0, "workspace: vow test", done)
        else:
            print("SKIPPED workspace: `vow test` runs native executables")

    print(f"{checked} programs checked, {run} with expected output, {len(failures)} failures")
    return 1 if failures or not checked or not run else 0


if __name__ == "__main__":
    sys.exit(main())
