"""What the parts of the comparison have in common: the tools, how a program is built and measured, how results are kept.
Standard library only."""

import datetime
import hashlib
import json
import os
import shutil
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
BENCH = os.path.dirname(HERE)
ROOT = os.path.dirname(BENCH)
RESULTS = os.path.join(HERE, "results")
sys.path.insert(0, BENCH)
import run as bench  # noqa: E402

VOW, BLOOD, ENV = bench.VOW, bench.BLOOD, bench.ENV
# A checkout of Blood's repository at the tag of the compiler, for its tools and packages.
BLOOD_SRC = os.environ.get("BLOOD_SRC")


def call(command, cwd=None, timeout=600, env=None, stdin=None):
    """Runs a command that has to succeed and returns what it printed."""
    done = subprocess.run(command, cwd=cwd, env=env or ENV, capture_output=True, timeout=timeout, stdin=stdin or subprocess.DEVNULL)
    if done.returncode != 0:
        text = (done.stdout + done.stderr).decode(errors="replace")
        raise RuntimeError(f"{' '.join(command)[:300]} exited {done.returncode}:\n{text[-3000:]}")
    return done.stdout


def fresh(path):
    shutil.rmtree(path, ignore_errors=True)
    os.makedirs(path)
    return path


def write(path, text):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, "w", encoding="utf-8") as f:
        f.write(text)


def manifest(directory, name, more=""):
    """The manifest of a package of Blood."""
    write(os.path.join(directory, "package.blood"), f'Package {{ name: "{name}", version: "0.1.0"{more} }}\n')


def least(command, runs, scratch, lang="native", accept=(0,)):
    """The least of several runs: instructions and cycles of the program, user seconds, memory; and its output."""
    samples, outputs = [], set()
    for _ in range(runs):
        sample, output = bench.measure(lang, command, scratch, accept)
        samples.append(sample)
        outputs.add(output)
    if len(outputs) != 1:
        raise RuntimeError(f"{command[0]}: the output differs between runs")
    return {k: min(s[k] for s in samples) for k in samples[0]}, outputs.pop()


def tool_versions():
    found = bench.versions(["vow"] + (["blood"] if BLOOD else []))
    for name, command in (("cargo", ["cargo", "--version"]), ("rg", ["rg", "--version"]), ("jq", ["jq", "--version"]), ("fd", ["fd", "--version"])):
        if shutil.which(command[0]):
            found[name] = subprocess.run(command, capture_output=True, text=True).stdout.split("\n")[0].strip()
    commit = subprocess.run(["git", "rev-parse", "--short=10", "HEAD"], cwd=ROOT, capture_output=True, text=True).stdout.strip()
    found["vow"]["commit"] = commit
    return {k: found[k] for k in found if k not in ("gcc", "dotnet", "bun", "deno")}


def keep(part, provisional, data):
    """Writes results/PART.json."""
    os.makedirs(RESULTS, exist_ok=True)
    document = {"part": part, "date": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%d"), "provisional": provisional,
                "machine": bench.machine(), "versions": tool_versions()} | data
    text = json.dumps(document, indent=1, ensure_ascii=False)
    # Where things lie on this machine is nobody's business.
    for place in sorted({ROOT, BLOOD_SRC, os.path.dirname(BLOOD or ""), tempfile.gettempdir(), os.path.expanduser("~")} - {None, "", "/"}, key=len, reverse=True):
        text = text.replace(place, "..")
    write(os.path.join(RESULTS, part + ".json"), text + "\n")


def load(part):
    path = os.path.join(RESULTS, part + ".json")
    if not os.path.exists(path):
        return None
    with open(path, encoding="utf-8") as f:
        return json.load(f)


def digest(data):
    return hashlib.sha256(data).hexdigest()[:16]
