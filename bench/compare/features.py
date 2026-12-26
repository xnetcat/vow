"""The part of the comparison about features: checks every cell of features.toml and tries what Vow has.

A quotation of Blood or Rattle has to be found in the file that the cell names, in a checkout at the commit that features.toml names
(BLOOD_SRC, RATTLE_SRC). A program in the cell of Vow has to be accepted, or refused with the code that is expected."""

import concurrent.futures
import glob
import os
import re
import shutil
import subprocess
import tempfile
import tomllib

import common

FILE = os.path.join(common.HERE, "features.toml")
LANGUAGES = ["vow", "blood", "rust", "c", "python", "rattle"]
ANSWERS = ("yes", "part", "package", "no")
CHECKOUTS = {"blood": common.BLOOD_SRC, "rattle": os.environ.get("RATTLE_SRC")}


def table():
    with open(FILE, "rb") as f:
        return tomllib.load(f)


def link(data, language, source):
    """The address of a source."""
    if language in CHECKOUTS:
        return f"{data[language]['repository']}/blob/{data[language]['commit']}/{source}"
    return source


def errors_in(data):
    """What is wrong with the table itself, without running Vow."""
    found, names = [], set()
    for row in data["row"]:
        name = row["name"]
        if name in names:
            found.append(f"{name}: twice")
        names.add(name)
        if row.get("weight", 0) not in (0, 1, 2, 3):
            found.append(f"{name}: weight {row['weight']}")
        doc = row["vow"].get("doc", "")
        if not os.path.exists(os.path.join(common.ROOT, doc.split("#")[0])) or not doc:
            found.append(f"{name}: Vow has no document {doc!r}")
        if not row["vow"].get("any") and not row["vow"].get("all"):
            found.append(f"{name}: nothing to try with Vow")
        for language in LANGUAGES[1:]:
            cell = row.get(language)
            if not cell or cell[0] not in ANSWERS or len(cell) < 2 or not cell[1]:
                found.append(f"{name}: {language} needs an answer and a source")
                continue
            if language in CHECKOUTS:
                if len(cell) < 3 or not cell[2]:
                    found.append(f"{name}: {language} needs a quotation")
                elif CHECKOUTS[language]:
                    path = os.path.join(CHECKOUTS[language], cell[1])
                    if not os.path.isfile(path):
                        found.append(f"{name}: {language} has no file {cell[1]}")
                    elif cell[2] not in open(path, encoding="utf-8").read():
                        found.append(f"{name}: {cell[1]} of {language} does not say {cell[2]!r}")
            elif not re.match(r"https?://", cell[1]):
                found.append(f"{name}: the source for {language} is not an address")
    return found


def commit_errors(data):
    """A checkout at another commit proves nothing about the one that the page names."""
    found = []
    for language, path in CHECKOUTS.items():
        if path:
            def rev(name):
                return subprocess.run(["git", "-C", path, "rev-parse", name + "^{commit}"], capture_output=True, text=True).stdout.strip()
            if rev("HEAD") != rev(data[language]["commit"]):
                found.append(f"the checkout of {language} is not at {data[language]['commit']}")
    return found


def attempt(probe, work, help_text):
    """Whether Vow can do it."""
    kind, _, rest = probe.partition(":")
    if kind == "file":
        return bool(glob.glob(os.path.join(common.ROOT, rest)))
    if kind == "help":
        return rest in help_text
    directory = tempfile.mkdtemp(dir=work)
    source = os.path.join(directory, "probe.vow")
    if kind == "build":
        common.write(source, "proc main() { io.print_i64(7); }\n")
        done = subprocess.run([common.VOW, "build", source, "--target", rest, "-o", os.path.join(directory, "out")], cwd=directory, capture_output=True, text=True, timeout=120)
        return done.returncode == 0
    code = None
    if kind == "refuse":
        code, _, rest = rest.partition(":")
    elif kind != "check":
        raise RuntimeError(f"unknown probe {probe!r}")
    common.write(source, rest + "\n")
    done = subprocess.run([common.VOW, "check", source], cwd=directory, capture_output=True, text=True, timeout=120)
    if done.returncode not in (0, 1):
        raise RuntimeError(f"vow check exited {done.returncode} for {rest!r}: {done.stderr[-500:]}")
    if kind == "check":
        return done.returncode == 0
    return done.returncode == 1 and code in done.stdout + done.stderr


def features(a):
    data = table()
    problems = errors_in(data) + commit_errors(data)
    if problems:
        raise RuntimeError("\n".join(problems))
    work = tempfile.mkdtemp(prefix="vow-compare-")
    done = subprocess.run([common.VOW, "--help"], capture_output=True, text=True)
    help_text = done.stdout + done.stderr

    def one(row):
        vow = row["vow"]
        tried = {p: attempt(p, work, help_text) for p in vow.get("all", []) + vow.get("any", []) + vow.get("full", [])}
        has = all(tried[p] for p in vow.get("all", [])) and (not vow.get("any") or any(tried[p] for p in vow["any"]))
        if has and vow.get("full") and all(tried[p] for p in vow["full"]):
            return {"answer": "yes", "note": ""}
        return {"answer": vow.get("yes", "yes") if has else "no", "note": vow.get("note" if has else "without", "")}

    try:
        with concurrent.futures.ThreadPoolExecutor(a.jobs) as pool:
            answers = dict(zip((r["name"] for r in data["row"]), pool.map(one, data["row"])))
    finally:
        shutil.rmtree(work, ignore_errors=True)
    # A row of Vow is only seen to change if its probe asks for what was built, so what is still "no" is worth a look.
    print(f"  Vow has {sum(v['answer'] != 'no' for v in answers.values())} of {len(answers)}; not: " + "; ".join(n for n, v in answers.items() if v["answer"] == "no"))
    common.keep("features", a.provisional, {"vow": answers, "quotations_checked": [l for l, p in CHECKOUTS.items() if p]})
