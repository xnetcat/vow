#!/usr/bin/env python3
"""Requests per second of the HTTP server in Vow and of one in C with the same work for each
request, on one thread and over 127.0.0.1. With --many: many connections at once, to the server
in Vow on several threads and to one in Node. Standard library only."""

import argparse
import os
import resource
import signal
import socket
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


# With --many: connections that ask without a pause, and others that are open and ask only at the beginning and the end.
MANY = [(1, 0), (16, 0), (64, 0), (1000, 0), (64, 2000)]


def free_port():
    with socket.socket() as s:
        s.bind(("127.0.0.1", 0))
        return s.getsockname()[1]


def processes(pid):
    with open(f"/proc/{pid}/task/{pid}/children") as f:
        return [pid] + [p for child in f.read().split() for p in processes(int(child))]


def memory(pid):
    """The largest resident memory of a process and those it has started, in MB."""
    total = 0
    for p in processes(pid):
        with open(f"/proc/{p}/status") as f:
            total += next(int(line.split()[1]) for line in f if line.startswith("VmHWM"))
    return total / 1024


def used(pid):
    """The CPU time of a process and those it has started, in microseconds."""
    total = 0
    for p in processes(pid):
        with open(f"/proc/{p}/stat") as f:
            total += sum(int(x) for x in f.read().rsplit(")", 1)[1].split()[11:13])
    return total * 1e6 / os.sysconf("SC_CLK_TCK")


def many(path, seconds, threads, runs):
    subprocess.run([VOW, "build", os.path.join(HERE, "many.vow"), "-o", path("many-vow")], check=True, stdout=subprocess.DEVNULL)
    subprocess.run(["clang", "-O2", os.path.join(HERE, "many.c"), "-o", path("many")], check=True)
    commands = {"vow": [path("many-vow")], "node": ["node", os.path.join(HERE, "many.mjs")]}
    print(f"{'connections':>12}{'idle':>7}{'':6}{'requests/s':>11}{'half us':>9}{'99 % us':>9}{'silent':>8}{'CPU us':>8}{'MB':>6}"
          f"   (middle of {runs} runs of {seconds} s, {threads} threads or processes)")
    for connections, idle in MANY:
        got = {name: [] for name in commands}
        for _ in range(runs):
            for name, command in commands.items():
                port = str(free_port())
                process = subprocess.Popen(command + [port, str(threads)], stdout=subprocess.PIPE, text=True)
                try:
                    if process.stdout.readline().strip() != "ready":
                        sys.exit(f"{name} did not start")
                    before = used(process.pid)
                    done = subprocess.run([path("many"), port, str(connections), str(seconds), str(idle)],
                                          capture_output=True, text=True, timeout=seconds + 60)
                    if done.returncode != 0:
                        sys.exit(f"{name}: {done.stderr}")
                    rate, half, most, _, _, silent = (float(x) for x in done.stdout.split())
                    got[name].append((rate, half, most, silent, (used(process.pid) - before) / (rate * seconds), memory(process.pid)))
                finally:
                    process.send_signal(signal.SIGTERM)
                    process.wait(timeout=30)
        for name, samples in got.items():
            rate, half, most, silent, cpu, mb = sorted(samples)[len(samples) // 2]
            print(f"{connections:12}{idle:7}  {name:4}{rate:11.0f}{half:9.0f}{most:9.0f}{silent:8.0f}{cpu:8.0f}{mb:6.0f}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--runs", type=int, default=5)
    parser.add_argument("--many", action="store_true", help="many connections at once; needs Linux and node")
    parser.add_argument("--seconds", type=int, default=2, help="of each run with --many")
    parser.add_argument("--threads", type=int, default=8, help="of the servers with --many")
    parser.add_argument("--out", default=os.path.join(ROOT, "target", "bench", "http"))
    args = parser.parse_args()
    os.makedirs(args.out, exist_ok=True)
    path = lambda name: os.path.join(args.out, name)
    if args.many:
        return many(path, args.seconds, args.threads, args.runs)
    subprocess.run([VOW, "build", os.path.join(HERE, "server.vow"), "-o", path("vow")],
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
