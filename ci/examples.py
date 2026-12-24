#!/usr/bin/env python3
"""Checks every program under examples/ with the `vow` command, and runs those with an
expected output: as WebAssembly under Node, and as a native executable where the system
can run one (x86-64 Linux). The rejected programs must fail with the code they name.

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

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
EXAMPLES = os.path.join(ROOT, "examples")
VOW = os.path.abspath(os.environ.get("VOW", os.path.join(ROOT, "target", "release", "vow")))
RUNNER = os.path.join(ROOT, "crates", "cli", "tests", "run_wasm.mjs")
NATIVE = platform.system() == "Linux" and platform.machine() == "x86_64"
# Threads do not exist in WebAssembly.
NO_WASM = {"http_server.vow", "https_server.vow", "workers.vow"}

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


def main():
    if not os.path.isfile(VOW):
        sys.exit(f"no compiler at {VOW}: cargo build --release -p vow-cli, or set VOW")
    if not shutil.which("node"):
        sys.exit("node is needed to run the WebAssembly builds")
    if not NATIVE:
        print("SKIPPED native executables: vow builds them for x86-64 Linux, and this system cannot run them")
    with tempfile.TemporaryDirectory() as tmp:
        env = dict(os.environ, VOW_CACHE_DIR=os.path.join(tmp, "cache"))
        checked = run = 0
        for path in programs():
            name = os.path.relpath(path, EXAMPLES)
            done = command([VOW, "check", path], env)
            if not expect(done.returncode == 0, f"{name}: check", done):
                continue
            checked += 1
            expected = path[: -len(".vow")] + ".expected"
            want = None
            if os.path.exists(expected):
                with open(expected, "rb") as f:
                    want = f.read()
            if name not in NO_WASM and not name.startswith("webapp"):
                wasm = os.path.join(tmp, "program.wasm")
                done = command([VOW, "build", path, "--target", "wasm", "-o", wasm], env)
                if expect(done.returncode == 0, f"{name}: build wasm", done) and want is not None:
                    done = command(["node", RUNNER, wasm], env)
                    expect(done.returncode == 0 and done.stdout == want, f"{name}: wasm output", done)
            exe = os.path.join(tmp, "program")
            done = command([VOW, "build", path, "--target", "linux-x86_64", "-o", exe], env)
            if expect(done.returncode == 0, f"{name}: build linux-x86_64", done) and want is not None and NATIVE:
                *printed, last = want.splitlines(keepends=True)
                status = int(re.fullmatch(rb"main: (-?\d+)\n?", last)[1]) % 256
                done = command([exe], env)
                expect(done.returncode == status and done.stdout == b"".join(printed), f"{name}: native output", done)
            run += want is not None
            print(f"ok   {name}", flush=True)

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
