#!/usr/bin/env python3
"""Requests per second of the HTTP server in Vow and of one in C with the same work for each
request, on one thread and over 127.0.0.1. Standard library only."""

import argparse
import os
import resource
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
VOW = os.path.abspath(os.environ.get("VOW", os.path.join(ROOT, "target", "release", "vow")))

# What is measured: connections, requests on each, requests sent at once.
CASES = {
    "one request at a time": (1, 60000, 1),
    "16 requests at a time": (1, 320000, 16),
    "a connection for each": (6000, 1, 1),
}


def server(command, connections, requests, depth, load):
    """Returns the seconds, and the user and system CPU seconds of the server."""
    process = subprocess.Popen([command, str(connections)], stdout=subprocess.PIPE, text=True)
    port = process.stdout.readline().strip()
    done = subprocess.run([load, port, str(connections), str(requests), str(depth)], capture_output=True, text=True, timeout=300)
    if done.returncode != 0:
        process.kill()
        sys.exit(f"{command}: {done.stderr}")
    before = resource.getrusage(resource.RUSAGE_CHILDREN)
    if process.wait(timeout=30) != 0:
        sys.exit(f"{command} ended with {process.returncode}")
    after = resource.getrusage(resource.RUSAGE_CHILDREN)
    return float(done.stdout), after.ru_utime - before.ru_utime, after.ru_stime - before.ru_stime


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--runs", type=int, default=5)
    parser.add_argument("--out", default=os.path.join(ROOT, "target", "bench", "http"))
    args = parser.parse_args()
    os.makedirs(args.out, exist_ok=True)
    path = lambda name: os.path.join(args.out, name)
    subprocess.run([VOW, "build", os.path.join(HERE, "server.vow"), "--target", "linux-x86_64", "-o", path("vow")],
                   check=True, stdout=subprocess.DEVNULL)
    for name in ("server", "load"):
        subprocess.run(["clang", "-O2", "-D_GNU_SOURCE", "-Wno-macro-redefined", os.path.join(HERE, f"{name}.c"), "-o",
                        path("c" if name == "server" else name)], check=True)
    print(f"{'':24}{'':5}{'requests/s':>12}{'user us':>10}{'system us':>11}   (best of {args.runs}; CPU of the server per request)")
    for case, (connections, requests, depth) in CASES.items():
        total = connections * requests
        runs = {name: [] for name in ("vow", "c")}
        for _ in range(args.runs):
            for name in runs:
                runs[name].append(server(path(name), connections, requests, depth, path("load")))
        for name, samples in runs.items():
            wall, user, system = (min(s[i] for s in samples) / total for i in range(3))
            print(f"{case:24}{name:5}{1 / wall:12.0f}{user * 1e6:10.2f}{system * 1e6:11.2f}")


if __name__ == "__main__":
    main()
