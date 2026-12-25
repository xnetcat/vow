#!/usr/bin/env python3
"""Runs std/yaml.vow over the test suite of YAML (github.com/yaml/yaml-test-suite).

    python3 ci/yaml_test.py PROGRAM [--show ID]

PROGRAM is crates/cli/tests/std/peer/yaml.vow, built. The suite (MIT licence) is fetched once into target/spec/. Compared are what a valid
text has in it with the answer of the suite, and that an invalid one is refused. OTHER says where std/yaml.vow differs on purpose. If PyYAML is
there, it also has to read what std/yaml.vow writes."""
import io
import json
import os
import random
import subprocess
import sys
import tarfile
import urllib.request

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
KEEP = os.path.join(ROOT, "target", "spec", "yaml-test-suite-2022-01-17.tar.gz")
SOURCE = "https://github.com/yaml/yaml-test-suite/archive/refs/tags/data-2022-01-17.tar.gz"
OTHER = {
    "2JQS": "two names that are left out are the same name twice",
    "P76L": "`%TAG` does not change what `!!` stands for",
    "QLJ7": "tags are kept as they are written, so none has to be declared",
}
# The suite has no JSON for a text with such a name, and std/yaml.vow no value.
NO_NAME = "a list or an object cannot be a name"


def suite():
    """The cases: name -> {file: bytes}."""
    if not os.path.exists(KEEP):
        os.makedirs(os.path.dirname(KEEP), exist_ok=True)
        with urllib.request.urlopen(SOURCE, timeout=60) as r:
            data = r.read()
        with open(KEEP, "wb") as f:
            f.write(data)
    cases = {}
    with tarfile.open(KEEP) as t:
        for m in t:
            parts = m.name.split("/")[1:]
            if m.isfile() and parts and parts[0] not in ("name", "tags") and len(parts) > 1:
                cases.setdefault("/".join(parts[:-1]), {})[parts[-1]] = t.extractfile(m).read()
    return {name: c for name, c in cases.items() if "in.yaml" in c}


def untagged(v):
    """A value without the objects that std/yaml.vow makes of tags."""
    if isinstance(v, list):
        return [untagged(x) for x in v]
    if isinstance(v, dict):
        if len(v) == 1 and next(iter(v)).startswith("!"):
            return untagged(next(iter(v.values())))
        return {k: untagged(x) for k, x in v.items()}
    return v


def ask(program, lines):
    """The answers of `program` to pairs of an operation and a text."""
    text = "".join(f"{op} {a.hex() or '-'} -\n" for op, a in lines)
    return subprocess.run([program], input=text.encode(), stdout=subprocess.PIPE, timeout=120, check=True).stdout


def answers(program, lines):
    # Answers have several lines, so each is asked for with a line after it that no answer has.
    out, end = ask(program, [x for line in lines for x in (line, ("all", b"'end of the answer'"))]), b'"end of the answer"\n\n'
    parts = out.split(end)
    assert len(parts) == len(lines) + 1, (len(parts), len(lines))
    return [p.decode()[:-1] for p in parts[:-1]]


def values(text):
    """All JSON values in a text."""
    out, i, d = [], 0, json.JSONDecoder()
    while text[i:].strip():
        i += len(text[i:]) - len(text[i:].lstrip())
        v, i = d.raw_decode(text, i)
        out.append(v)
    return out


def main():
    program, show = sys.argv[1], sys.argv[3] if len(sys.argv) > 3 else None
    cases = suite()
    names = sorted(cases)
    wrong = left = 0
    for name, got in zip(names, answers(program, [("all", cases[name]["in.yaml"]) for name in names])):
        c = cases[name]
        if "error" in c:
            good, want = got.startswith("error:"), "an error"
        elif "in.json" in c:
            want = values(c["in.json"].decode())
            good = not got.startswith("error:") and untagged(values(got)) == want
        else:
            # A text whose values JSON does not have.
            good, want = not got.startswith("error:") or got.endswith(NO_NAME), "no error"
        if name in OTHER:
            left += 1
        elif not good:
            wrong += 1
        if show == name or (not good and name not in OTHER and show is None):
            print(f"== {name} {c.get('===', b'').decode().strip()}\n{c['in.yaml'].decode()}\n-- {want}\n-- {got}")
    print(f"{len(names)} texts of the suite, {wrong} wrong, {left} different on purpose")
    try:
        import yaml
    except ImportError:
        return 1 if wrong else 0
    rnd, bad = random.Random(1), 0
    texts = [json.dumps(value(rnd, 4), ensure_ascii=rnd.random() < 0.5).encode() for _ in range(5000)]
    written = answers(program, [("write", t) for t in texts])
    for t, w, again in zip(texts, written, answers(program, [("all", w.encode()) for w in written])):
        try:
            theirs = yaml.load(w, Loader=getattr(yaml, "CSafeLoader", yaml.SafeLoader))
        except yaml.YAMLError as e:
            theirs = str(e)
        want = json.loads(t)
        if theirs != want or again.startswith("error:") or json.loads(again) != want:
            bad += 1
            if bad < 6:
                print(f"== written\n{w}\n-- {want}\n-- PyYAML {theirs}\n-- {again}")
    print(f"{len(texts)} texts written, {bad} not read as the same")
    return 1 if wrong or bad else 0


WORDS = ["", "a", "yes", "No", "null", "~", "1", "-1.5", "0x1f", "1e3", "2001-01-01", "1:30", "a: b", "a #b", "#a", "- a", "-", "?", "a:", " a", "a ", "&a", "*a", "!a", "%a", "@a", "`a", "|", ">",
         "[a]", "{a", "a, b", "'", '"', "a'b", "\\", "\n", "a\n", "a\nb", "a\n\nb\n\n", "\ta", "a\tb", " a\nb", "a\n b\n", "a\n ", "a \nb", "---", "...", "--- a", "a\n---\n", "\u00e4", "\u0085", "\u2028x",
         "\ufeff", "\x7f", "\x00", "\r\n", "x\r", "=", "<<", "\U0001f600", "a\u00a0b", "true", "TRUE", "on", ".inf", ".5", "+1", "1_000", "0b1", "a" * 300, "a b " * 60, "\u0080", "\ud7ff"]


def value(rnd, depth):
    k = rnd.randrange(10 if depth else 6)
    if k < 3:
        return "".join(rnd.choice(WORDS) for _ in range(rnd.choice([1, 1, 1, 2, 3])))
    if k == 3:
        return rnd.choice([None, True, False])
    if k == 4:
        return rnd.choice([0, -1, 2**63 - 1, -2**63, rnd.randrange(10**9)])
    if k == 5:
        return rnd.choice([0.5, -1.25e30, 5e-324, 1e22, 1.5e300, rnd.random(), rnd.random() * 1e-9])
    if k < 8:
        return [value(rnd, depth - 1) for _ in range(rnd.randrange(4))]
    return {rnd.choice(WORDS): value(rnd, depth - 1) for _ in range(rnd.randrange(4))}


if __name__ == "__main__":
    sys.exit(main())
