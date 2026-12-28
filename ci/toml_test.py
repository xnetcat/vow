#!/usr/bin/env python3
"""Runs std/toml.vow over the test suite of TOML (github.com/toml-lang/toml-test), the files for TOML 1.1.

    python3 ci/toml_test.py PROGRAM [--show N]

PROGRAM is crates/cli/tests/std/peer/toml.vow, built. The suite (MIT licence) is fetched once into target/spec/. Three things are
compared: what a valid file has in it with the answer of the suite; that an invalid file is refused; and, with Python's `tomllib`,
which reads TOML 1.0 up to Python 3.14, that what std/toml.vow writes for a valid file is 1.0 and has the answer of the suite in it."""
import datetime
import io
import json
import os
import subprocess
import sys
import tarfile
import tomllib
import urllib.request

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
KEEP = os.path.join(ROOT, "target", "spec", "toml-test-2.2.0.tar.gz")
SOURCE = "https://github.com/toml-lang/toml-test/archive/refs/tags/v2.2.0.tar.gz"


def suite():
    """The files of the suite for TOML 1.1, by name."""
    if not os.path.exists(KEEP):
        os.makedirs(os.path.dirname(KEEP), exist_ok=True)
        with urllib.request.urlopen(SOURCE, timeout=60) as r:
            data = r.read()
        with open(KEEP, "wb") as f:
            f.write(data)
    with tarfile.open(KEEP) as t:
        files = {m.name.split("/tests/", 1)[1]: t.extractfile(m).read() for m in t if m.isfile() and "/tests/" in m.name}
    return {name: files[name] for name in files["files-toml-1.1.0"].decode().split("\n") if name}


def value(v):
    """A value of the suite's JSON in a form that can be compared."""
    if isinstance(v, list):
        return [value(x) for x in v]
    if not ("type" in v and "value" in v and isinstance(v["type"], str)):
        return {k: value(x) for k, x in v.items()}
    kind, text = v["type"], v["value"]
    if kind == "float":
        x = float(text)
        return kind, "nan" if x != x else x
    if kind == "integer":
        return kind, int(text)
    if kind in ("datetime", "datetime-local"):
        return kind, datetime.datetime.fromisoformat(text.upper())
    if kind == "time-local":
        return kind, datetime.time.fromisoformat(text)
    return kind, text


def typed(v):
    """What `tomllib` read, in the form that `value` gives."""
    if isinstance(v, dict):
        return {k: typed(x) for k, x in v.items()}
    if isinstance(v, list):
        return [typed(x) for x in v]
    if isinstance(v, bool):
        return "bool", str(v).lower()
    if isinstance(v, int):
        return "integer", v
    if isinstance(v, float):
        return "float", "nan" if v != v else v
    if isinstance(v, str):
        return "string", v
    if isinstance(v, datetime.datetime):
        return "datetime" if v.tzinfo else "datetime-local", v
    if isinstance(v, datetime.date):
        return "date-local", v.isoformat()
    return "time-local", v


def main():
    show = int(sys.argv[3]) if len(sys.argv) > 3 else 5
    files = suite()
    names = [n for n in files if n.endswith(".toml")]
    lines = "".join(f"{op} {files[n].hex() or '-'} -\n" for op in ("read", "write") for n in names)
    run = subprocess.run([sys.argv[1]], input=lines, capture_output=True, text=True, timeout=60, check=True)
    got = [bytes.fromhex(line).decode() for line in run.stdout.split("\n")]
    wrong = []
    valid = 0
    for i, name in enumerate(names):
        read, written = got[i], got[len(names) + i]
        if name.startswith("invalid/"):
            if not read.startswith("error: "):
                wrong.append((name, "refused", read))
            continue
        valid += 1
        want = json.loads(files[name[:-5] + ".json"])
        if read.startswith("error: ") or value(json.loads(read)) != value(want):
            wrong.append((name, want, read))
            continue
        try:
            if typed(tomllib.loads(written)) != value(want):
                wrong.append((name, "the same when written", written))
        except ValueError as e:
            wrong.append((name, f"written so that tomllib reads it ({e})", written))
    print(f"{valid} valid files, {len(names) - valid} invalid ones; {len(wrong)} wrong")
    for name, want, read in wrong[:show]:
        print(f"  {name}:\n    want {want}\n    got  {read}")
    sys.exit(1 if wrong else 0)


main()
