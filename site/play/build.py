#!/usr/bin/env python3
"""Builds what a page needs to check and run Vow programs into site/play/dist/ (or the directory
given): the compiler as a WebAssembly module, the proofs of the standard library, and the scripts.

    site/play/build.py [OUT]

The proofs are made here, from nothing, by both checkers built from the same source, and the module is
then built with their SHA-256 in it: it takes no others. Standard library only; needs Rust with the target
wasm32-unknown-unknown."""

import gzip
import os
import shutil
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
TARGET = os.path.join(ROOT, "target")
WEB = ["vow.js", "vow-ui.js", "vow-threads.js", "vow-worker.js"]
OWN = ["play.js", "play.d.ts", "play-worker.js", "play-run.js"]
# The stack that the compiler has in the memory of the module. The one of the engine, which nothing here can
# make larger, has to be the first that is too small, so that the error says what it was.
STACK = 16 << 20


def cargo(*args, env=None):
    subprocess.run(["cargo", *args], cwd=ROOT, check=True, env={**os.environ, **(env or {})})


def write(path, data):
    """In one step, so that a server never sends half a file."""
    with open(path + ".new", "wb") as f:
        f.write(data)
    os.replace(path + ".new", path)


def main():
    out = os.path.abspath(sys.argv[1]) if len(sys.argv) > 1 else os.path.join(HERE, "dist")
    jobs = ["-j", os.environ.get("JOBS", "4")]
    cargo("build", "--release", *jobs, "-p", "vow-play", "--bin", "make-proofs")
    os.makedirs(out, exist_ok=True)
    pack = os.path.join(out, "vow.proofs")
    made = subprocess.run([os.path.join(TARGET, "release", "make-proofs"), pack], check=True, stdout=subprocess.PIPE, text=True)
    with open(pack, "rb") as f:
        proofs = f.read()
    # Compressed in the file: servers compress what they know, and this is not a kind that they know.
    write(pack, gzip.compress(proofs, 9, mtime=0))
    cargo(
        "rustc", "--profile", "play", *jobs, "-p", "vow-play", "--lib", "--crate-type", "cdylib", "--target", "wasm32-unknown-unknown",
        "--", "-C", f"link-arg=-zstack-size={STACK}",
        env={"VOW_PLAY_PROOFS": made.stdout.strip()},
    )
    built = os.path.join(TARGET, "wasm32-unknown-unknown", "play", "vow_play.wasm")
    shutil.copyfile(built, os.path.join(out, "vow.wasm.new"))
    os.replace(os.path.join(out, "vow.wasm.new"), os.path.join(out, "vow.wasm"))
    for name, source in [(n, os.path.join(HERE, n)) for n in OWN] + [(n, os.path.join(ROOT, "web", n)) for n in WEB]:
        if os.path.exists(source):
            with open(source, "rb") as f:
                write(os.path.join(out, name), f.read())
    for name in sorted(os.listdir(out)):
        path = os.path.join(out, name)
        with open(path, "rb") as f:
            data = f.read()
        print(f"{os.path.relpath(path, ROOT)}: {len(data)} bytes, {len(gzip.compress(data, 6))} with gzip")


if __name__ == "__main__":
    main()
