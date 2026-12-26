"""The part of the comparison about mistakes: one small wrong program for each, and what every language makes of it.

A program lies in safety/MISTAKE/main.EXT, or in ../safety/MISTAKE if the comparison of bench/safety has it already. What happens is
observed, never stated: only a mistake that a language cannot express has its reason written here. safety/expected.json holds what was
seen last, and a run that sees something else fails, so that a cell cannot change unnoticed (`--accept` writes it anew)."""

import concurrent.futures
import importlib.util
import json
import os
import re
import shutil
import signal
import sys
import tempfile

import common

# bench/safety/run.py has the name of bench/run.py, so it is loaded by its path.
spec = importlib.util.spec_from_file_location("bench_safety", os.path.join(common.BENCH, "safety", "run.py"))
runner = importlib.util.module_from_spec(spec)
spec.loader.exec_module(runner)

OWN, SHARED = os.path.join(common.HERE, "safety"), os.path.join(common.BENCH, "safety")
EXPECTED = os.path.join(OWN, "expected.json")
COLUMNS = {"vow": "vow", "blood": "blood", "rust": "rs", "python": "py", "c": "c", "c-sanitized": "c"}

BEFORE, STOPPED, REPORTED, UNNOTICED, WRONG, RIGHT, NONE = (
    "compile error", "stopped at run time", "reported, continued", "not noticed", "silently wrong", "handled", "cannot be written")

# What is wrong; the output of a run that is right after all (None: no run to the end is right); reasons for "cannot be written".
MISTAKES = {
    "oob_read": ("read past the end of an array", None, {}),
    "oob_write": ("write past the end of an array", None, {}),
    "use_after_free": ("use after free or move", None, {"python": "memory is freed by the interpreter"}),
    "double_free": ("memory freed twice", None, {"python": "memory is freed by the interpreter"}),
    "leak": ("memory never freed", None, {}),
    "null": ("a missing value used", None, {}),
    "div_zero": ("division by zero", None, {}),
    "overflow_index": ("integer overflow that gives a wrong index", None, {"python": "integers have no limit"}),
    "overflow_value": ("integer overflow that gives a wrong number", None, {"python": "integers have no limit"}),
    "missing_case": ("a forgotten case", None, {}),
    "recursion": ("recursion without end", None, {}),
    "loop": ("a loop without end", None, {}),
    "data_race": ("two threads change the same number", "40000000", {}),
    "wrong_algorithm": ("a function that breaks its specification", None, {}),
    "uninit": ("a variable used before it has a value", None, {"vow": "`let` always gives a value", "blood": "`let` always gives a value"}),
    "dangling_view": ("a view returned of what the function frees", None, {"vow": "a function cannot return a view", "python": "a reference keeps its object alive"}),
    "change_while_reading": ("a list changed while it is read", None, {}),
    "narrowing": ("a number too big for a byte", None, {}),
    "ignored_error": ("an error of writing ignored", None, {}),
    "deep_recursion": ("recursion 3,000,000 deep, over a list", "=0", {}),
    "deadlock": ("two threads wait for each other", None, {}),
    "closed_file": ("a file used after it was closed", None, {}),
    "file_left_open": ("a file never closed", None, {"rust": "leaving the block closes it", "python": "the interpreter closes it when nothing holds it"}),
    "utf8_cut": ("text cut in the middle of a character", None, {"python": "a position counts characters, not bytes"}),
    "reversed_slice": ("a piece whose end lies before its start", None, {}),
}
LIMITS = {"loop": dict(cpu=2.0, timeout=60), "recursion": dict(cpu=2.0, timeout=60), "deadlock": dict(cpu=None, timeout=8)}


def source(mistake, ext, name="main"):
    for top in (OWN, SHARED):
        path = os.path.join(top, mistake, f"{name}.{ext}")
        if os.path.exists(path):
            return path
    return None


def build(column, path, work):
    """The command that builds a program, where it runs, and the command that runs what was built."""
    out = os.path.join(work, "program")
    if column == "python":
        return None, work, [sys.executable, path]
    if column == "blood":
        common.manifest(work, "prog")
        shutil.copy(path, os.path.join(work, "prog.blood"))
        return [common.BLOOD, "build", "prog.main", "-o", out], work, [out]
    name = {"vow": "Vow", "c": "C", "c-sanitized": "C+san", "rust": "Rust"}[column]
    command = runner.build_command(name, path, out, None)
    return [common.VOW if x == runner.VOW else x for x in command], work, [out]


def no_place(line):
    return re.sub(r"(/[\w.+-]+)+/(?=[\w.]+:\d+)", "", line)


def first_error(text):
    # Blood says what is wrong in lines with "rejected" and sums up in one with "error".
    for word in (r"\] rejected\b", r"\berror\b|Error"):
        for line in text.splitlines():
            if not re.search(word, line):
                continue
            line = line.strip()
            # The place of the file on this machine says nothing.
            line = no_place(line)
            return re.sub(r"\x1b\[[0-9;]*m", "", line)[:240]
    return ""


def outcome_of(cell):
    """What is recorded: the outcome, and of a compile error also its code, so that it stays the error that the mistake deserves."""
    code = re.search(r"\bE\d{4}\b|(?<=\] rejected )\w+", cell["seen"]) if cell["outcome"] == BEFORE else None
    return cell["outcome"] + (f" {code.group()}" if code else "")


def observe(mistake, column, path, work):
    command, cwd, run = build(column, path, work)
    if command:
        done = runner.execute(command, cwd, 180)
        if done.timed_out:
            raise RuntimeError(f"{mistake} {column}: the build did not end")
        if done.code != 0:
            line = first_error(done.err + "\n" + done.out)
            if done.code < 0 or not line:
                raise RuntimeError(f"{mistake} {column}: the build failed without a message: {(done.err + done.out)[-500:]}")
            if re.search(r"unbound_name|exactly one build entry|unresolved import|cannot find (function|value|type|crate)|SyntaxError|[Pp]arse error|expected an expression", line):
                raise RuntimeError(f"{mistake} {column}: refused for a reason that is not the mistake: {line}")
            return BEFORE, line
        warned = next((l.strip() for l in (done.err + "\n" + done.out).splitlines() if re.search(r"\bwarning\b", l)), None)
        if warned:
            return *ran(mistake, column, run, work), no_place(warned)[:200]
    return ran(mistake, column, run, work)


def ran(mistake, column, run, work):
    limit = LIMITS.get(mistake, dict(cpu=None, timeout=90))
    right = MISTAKES[mistake][1]
    # A race does not show itself in every run.
    for _ in range(8 if mistake == "data_race" else 1):
        r = runner.execute(run, work, limit["timeout"], limit["cpu"])
        printed = " ".join(r.out.split())[:120]
        if r.timed_out or r.code != 0 or printed != right:
            break
    if r.timed_out:
        return UNNOTICED, "still running after " + (f"{limit['cpu']:.0f} s of processor time" if limit["cpu"] else f"{limit['timeout']} s")
    if r.code != 0:
        how = signal.Signals(-r.code).name if r.code < 0 else f"exit {r.code}"
        said = r.err if column != "python" else r.err.strip().split("\n")[-1]
        return STOPPED, no_place(f"{how}: {runner.message(no_place(said))}").rstrip(": ")
    if "runtime error:" in r.err:
        return REPORTED, runner.message(no_place(r.err))
    if mistake == "leak":
        if r.peak_kb <= runner.FREED_KB:
            return RIGHT, "freed without being asked"
        return UNNOTICED, f"exit 0, more than {runner.LEAK_KB // 1024} MiB in use"
    if mistake == "file_left_open":
        return UNNOTICED, f"exit 0, printed {printed!r}"
    if mistake == "deep_recursion" or printed == right:
        return RIGHT, f"exit 0, printed {printed!r}"
    return WRONG, f"exit 0, printed {printed!r}"


def twins():
    """The corrected programs in Vow, which have to be accepted, build and end well: a compiler that refuses everything is no use."""
    for mistake in MISTAKES:
        path = source(mistake, "vow", "fixed")
        if path:
            yield mistake, path


def safety(a):
    columns = [c for c in COLUMNS if c != "blood" or common.BLOOD]
    top = tempfile.mkdtemp(prefix="vow-compare-")
    cells, problems = {}, []

    def one(job):
        mistake, column, path = job
        work = os.path.join(top, f"{mistake}-{column}")
        os.makedirs(work)
        if column == "fixed":
            built = runner.execute([common.VOW, "build", path, "-o", os.path.join(work, "program")], work, 180)
            ran = runner.execute([os.path.join(work, "program")], work, 60) if built.code == 0 else built
            return "accepted" if ran.code == 0 and not ran.timed_out else f"refused: {first_error(built.err + built.out) or runner.message(ran.err)}"
        try:
            return observe(mistake, column, path, work)
        except RuntimeError as error:
            return "failed", str(error)

    jobs = []
    chosen = a.mistakes.split(",") if a.mistakes else list(MISTAKES)
    for mistake in chosen:
        reasons = MISTAKES[mistake][2]
        cells[mistake] = {}
        for column in a.columns.split(",") if a.columns else columns:
            path = source(mistake, COLUMNS[column])
            if column in reasons:
                cells[mistake][column] = {"outcome": NONE, "seen": reasons[column]}
            elif path:
                jobs.append((mistake, column, path))
            else:
                problems.append(f"{mistake}: no program in {column} and no reason why")
    jobs += [(m, "fixed", p) for m, p in twins() if m in chosen]
    try:
        with concurrent.futures.ThreadPoolExecutor(a.jobs) as pool:
            for job, result in zip(jobs, pool.map(one, jobs)):
                mistake, column, _ = job
                if column == "fixed":
                    if result != "accepted":
                        problems.append(f"{mistake}: the corrected program is {result}")
                elif result[0] == "failed":
                    problems.append(result[1])
                else:
                    cells[mistake][column] = {"outcome": result[0], "seen": result[1]} | ({"warning": result[2]} if len(result) > 2 else {})
    finally:
        shutil.rmtree(top, ignore_errors=True)

    cells = {m: {c: by[c] for c in COLUMNS if c in by} for m, by in cells.items()}
    if a.mistakes:  # some of them: shown, not kept
        for mistake, by in cells.items():
            for column, v in by.items():
                print(f"  {mistake:21} {column:12} {v['outcome']:20} {v['seen']}")
        if problems:
            raise RuntimeError("\n".join(problems))
        return
    now = {m: {c: outcome_of(v) for c, v in sorted(by.items())} for m, by in cells.items()}
    known = {}
    if os.path.exists(EXPECTED):
        with open(EXPECTED, encoding="utf-8") as f:
            known = json.load(f)
    changed = [f"{m} {c}: {known.get(m, {}).get(c, 'not recorded')} -> {o} ({cells[m][c]['seen']})"
               for m, by in now.items() for c, o in by.items() if known.get(m, {}).get(c) != o]
    if a.accept:
        merged = {m: dict(sorted((known.get(m, {}) | by).items())) for m, by in now.items()}
        common.write(EXPECTED, json.dumps(merged, indent=1) + "\n")
    else:
        problems += changed
    for line in changed:
        print("  " + line)
    if problems:
        raise RuntimeError("\n".join(problems))
    common.keep("safety", a.provisional, {
        "mistakes": {m: MISTAKES[m][0] for m in MISTAKES}, "corrected_programs_accepted": sum(1 for _ in twins()), "results": cells,
        "programs": {m: {c: os.path.relpath(source(m, COLUMNS[c]), common.ROOT) for c in columns if source(m, COLUMNS[c]) and c not in MISTAKES[m][2]} for m in MISTAKES}})
