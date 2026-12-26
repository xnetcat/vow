#!/usr/bin/env python3
"""Builds what a page needs to check and run Vow programs into site/play/dist/ (or the directory
given): the compiler as a WebAssembly module, the proofs of the standard library, and the scripts.

    site/play/build.py [OUT]

The proofs are made here, from nothing, by both checkers built from the same source: a file for each module of
the library. The compiler is then built with their SHA-256 in it, and takes no others.
Python's standard library only; needs Rust with the target wasm32-unknown-unknown."""

import gzip
import os
import re
import shutil
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
TARGET = os.path.join(ROOT, "target")
WEB = ["vow.js", "vow-ui.js", "vow-threads.js", "vow-worker.js", "vow-net.js"]
OWN = ["play.js", "play.d.ts", "play-worker.js", "play-run.js", "test.html"]
# The stack that the compiler has in the memory of the module. The one of the engine, which nothing here can
# make larger, has to be the first that is too small, so that the error says what it was.
STACK = 16 << 20


def cargo(*args, env=None):
    subprocess.run(["cargo", *args], cwd=ROOT, check=True, env={**os.environ, **(env or {})})


def scripts():
    """The files that are copied as they are, by name. An error if one of them loads a script that is not among them."""
    found = {name: os.path.join(HERE, name) for name in OWN} | {name: os.path.join(ROOT, "web", name) for name in WEB}
    for name, path in found.items():
        with open(path, encoding="utf-8") as f:
            lines = [line for line in f if not line.lstrip().startswith(("//", "*", "/*"))]
        for other in re.findall(r"""["'](?:\./)?([\w-]+\.js)["']""", "".join(lines)):
            if other not in found:
                sys.exit(f"site/play/build.py: {name} loads {other}, which is in neither WEB nor OWN")
    return found


def write(path, data):
    """In one step, so that a server never sends half a file."""
    with open(path + ".new", "wb") as f:
        f.write(data)
    os.replace(path + ".new", path)


def main():
    out = os.path.abspath(sys.argv[1]) if len(sys.argv) > 1 else os.path.join(HERE, "dist")
    copied = scripts()
    jobs = ["-j", os.environ.get("JOBS", "4")]
    cargo("build", "--release", *jobs, "-p", "vow-play", "--bin", "make-proofs")
    made = os.path.join(TARGET, "play-proofs")
    shutil.rmtree(made, ignore_errors=True)
    run = subprocess.run([os.path.join(TARGET, "release", "make-proofs"), made], check=True, stdout=subprocess.PIPE, text=True)
    packs = dict(line.split(" ") for line in run.stdout.splitlines())
    cargo(
        "rustc", "--profile", "play", *jobs, "-p", "vow-play", "--lib", "--crate-type", "cdylib", "--target", "wasm32-unknown-unknown",
        "--", "-C", f"link-arg=-zstack-size={STACK}",
        env={"VOW_PLAY_PROOFS": ",".join(f"{name}={digest}" for name, digest in packs.items())},
    )
    os.makedirs(out, exist_ok=True)
    # Compressed in the files: servers compress what they know, and this is not a kind that they know.
    shutil.rmtree(os.path.join(out, "proofs"), ignore_errors=True)
    for name in packs:
        with open(os.path.join(made, name + ".proofs"), "rb") as f:
            data = gzip.compress(f.read(), 9, mtime=0)
        os.makedirs(os.path.dirname(os.path.join(out, "proofs", name)), exist_ok=True)
        write(os.path.join(out, "proofs", name + ".proofs"), data)
    built = os.path.join(TARGET, "wasm32-unknown-unknown", "play", "vow_play.wasm")
    shutil.copyfile(built, os.path.join(out, "vow.wasm.new"))
    os.replace(os.path.join(out, "vow.wasm.new"), os.path.join(out, "vow.wasm"))
    for name, source in copied.items():
        with open(source, "rb") as f:
            write(os.path.join(out, name), f.read())
    # The words of brotli are in the module, and their licence wants to be with them.
    with open(os.path.join(ROOT, "std", "LICENSE-brotli"), "rb") as f:
        write(os.path.join(out, "LICENSE-brotli"), f.read())
    sizes = {}
    for directory, _, names in os.walk(out):
        for name in names:
            path = os.path.join(directory, name)
            with open(path, "rb") as f:
                data = f.read()
            sizes[os.path.relpath(path, out)] = (len(data), len(data) if name.endswith(".proofs") else len(gzip.compress(data, 6)))
    proofs = [size for name, (size, _) in sizes.items() if name.endswith(".proofs")]
    for name, (size, small) in sorted(sizes.items()):
        if not name.startswith("proofs") or name.endswith("prelude.proofs"):
            print(f"{name}: {size} bytes, {small} with gzip")
    print(f"proofs/: {len(proofs)} files, {sum(proofs)} bytes")


if __name__ == "__main__":
    main()
