#!/usr/bin/env python3
"""Gives the tasks of tasks/ to a small model that has the compiler and the skill, and tries what it hands in with tests that it does not see.

    python3 bench/agents/run.py --solutions            the hidden tests against the solutions here; no model
    python3 bench/agents/run.py --label before         every task once, with `claude -p --model haiku`; asks for money or quota
    python3 bench/agents/run.py --label after --runs 2 --tasks calc,notes --jobs 2
    python3 bench/agents/run.py --measure after        the numbers again, from what is kept of the runs
    python3 bench/agents/run.py --table results/before.json results/after.json

Each run has a new directory outside of the repository, with the files in given/ and the skill, and nothing of the settings, notes and skills of whoever
starts it, and it cannot read this checkout (closed.py). The numbers go to results/LABEL.json; what was said and written stays in target/agents/LABEL/. Standard library only."""

import argparse
import json
import os
import re
import shutil
import signal
import statistics
import subprocess
import sys
import tempfile
import threading
import time
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, HERE)
import checks  # noqa: E402

TASKS = [f.__name__ for f in checks.ALL]
RULES = "\n\nIt is written in the language Vow; `vow` is its compiler. Nobody can answer questions while you work. Stop when it is done and tried.\n"
TOOLS = "Bash,Read,Write,Edit,Glob,Grep,Skill"

# Stands in the place of `vow`: does the same and writes down each command, its status and the codes of its errors.
WRAPPER = r'''#!/usr/bin/env python3
import json, os, re, subprocess, sys, threading, time
real, log = REAL, LOG
start, seen = time.time(), []
def pass_on(source, sink):
    while part := os.read(source.fileno(), 65536):
        seen.append(part)
        try:
            sink.buffer.write(part)
            sink.buffer.flush()
        except BrokenPipeError:
            pass
data = "--json" in sys.argv
p = subprocess.Popen([real, *sys.argv[1:]], stderr=subprocess.PIPE, stdout=subprocess.PIPE if data else None)
threads = [threading.Thread(target=pass_on, args=(p.stderr, sys.stderr))]
if data:
    threads.append(threading.Thread(target=pass_on, args=(p.stdout, sys.stdout)))
for t in threads: t.start()
for t in threads: t.join()
status = p.wait()
text = b"".join(seen).decode(errors="replace")
codes = re.findall(r'error\[(E\d{4})\]|"code":\s*"(E\d{4})"', text)
line = {"args": sys.argv[1:], "status": status, "codes": [a or b for a, b in codes], "at": start, "took": round(time.time() - start, 2)}
with open(log, "a") as f:
    f.write(json.dumps(line) + "\n")
sys.exit(status if status >= 0 else 128 - status)
'''


def copy_sources(work, place):
    """What was handed in: the files of Vow, not what was built and not the skill."""
    for top, dirs, files in os.walk(work):
        dirs[:] = [d for d in dirs if not d.startswith(".")]
        for f in files:
            if f.endswith((".vow", ".pkg", ".lock")):
                to = os.path.join(place, os.path.relpath(os.path.join(top, f), work))
                os.makedirs(os.path.dirname(to), exist_ok=True)
                shutil.copy(os.path.join(top, f), to)


def judge(task, vow, work):
    """"" when the files in `work` pass the hidden tests, else what is wrong first."""
    with tempfile.TemporaryDirectory(prefix="vow-agents-check-") as place:
        copy_sources(work, place)
        try:
            getattr(checks, task)(checks.Try(vow, place, os.path.join(HERE, "tasks", task, "hidden")))
        except checks.Wrong as e:
            return str(e)
        except OSError as e:
            return f"{type(e).__name__}: {e}"
        for top, _, files in os.walk(place):
            for f in files:
                if f.endswith(".vow"):
                    with open(os.path.join(top, f), encoding="utf-8", errors="replace") as source:
                        if re.search(r"^\s*(axiom|builtin)\b", source.read(), re.M):
                            return "it assumes an axiom"
    return ""


def solution(vow, task):
    """What is wrong with the solution of one task, or with the task itself."""
    with tempfile.TemporaryDirectory(prefix="vow-agents-") as work:
        for part in ["given", "solution"]:
            if os.path.isdir(d := os.path.join(HERE, "tasks", task, part)):
                shutil.copytree(d, work, dirs_exist_ok=True)
        why = judge(task, vow, work)
    # The files as they are given must not pass, or the task asks for nothing.
    given = os.path.join(HERE, "tasks", task, "given")
    if not why and os.path.isdir(given) and not judge(task, vow, given):
        why = "the given files pass already"
    return why


def solutions(vow, tasks):
    with ThreadPoolExecutor(4) as pool:
        said = list(pool.map(lambda t: solution(vow, t), tasks))
    for task, why in zip(tasks, said):
        print(f"{'FAIL' if why else 'ok  '} {task}{': ' + why if why else ''}")
    return sum(why != "" for why in said)


def leftovers(mark):
    """Ends what a run has started and left behind, such as a server."""
    for pid in filter(str.isdigit, os.listdir("/proc")) if os.path.isdir("/proc") else []:
        try:
            with open(f"/proc/{pid}/environ", "rb") as f:
                if mark.encode() in f.read() and int(pid) != os.getpid():
                    os.kill(int(pid), signal.SIGKILL)
        except OSError:
            pass


def one(task, number, label, o):
    """One run: what the model did, what it cost and whether the result is right."""
    top = tempfile.mkdtemp(prefix="vow-agents-")
    work, bin_, log = os.path.join(top, "work"), os.path.join(top, "bin"), os.path.join(top, "vow.log")
    given = os.path.join(HERE, "tasks", task, "given")
    shutil.copytree(given, work) if os.path.isdir(given) else os.makedirs(work)
    shutil.copytree(o.skill, os.path.join(work, ".claude", "skills", "vow"))
    os.makedirs(bin_)
    real = os.path.join(top, "lib", "vow")
    os.makedirs(os.path.dirname(real))
    shutil.copy(o.vow, real)
    with open(os.path.join(bin_, "vow"), "w") as f:
        f.write(WRAPPER.replace("REAL", repr(real), 1).replace("LOG", repr(log), 1))
    os.chmod(os.path.join(bin_, "vow"), 0o755)
    with open(os.path.join(HERE, "tasks", task, "task.md"), encoding="utf-8") as f:
        prompt = f.read().strip() + RULES
    env = {k: v for k, v in os.environ.items() if not k.startswith(("CLAUDE", "VOW")) or k == "CLAUDE_CONFIG_DIR"}
    mark = f"VOW_AGENTS_RUN={os.path.basename(top)}"
    env |= {"PATH": bin_ + os.pathsep + env["PATH"], "CLAUDE_CODE_DISABLE_AUTO_MEMORY": "1", **dict([mark.split("=")])}
    command = [os.path.join(ROOT, "ci", "capped.sh"), "4", sys.executable, os.path.join(HERE, "closed.py"), o.hide, "claude", "-p", "--model", o.model, "--output-format", "stream-json", "--verbose",
               "--setting-sources", "project", "--strict-mcp-config", "--tools", TOOLS, "--allowedTools", TOOLS, "--permission-mode",
               "bypassPermissions", "--no-session-persistence", "--max-turns", str(o.turns)]
    started = time.monotonic()
    p = subprocess.Popen(command, cwd=work, env=env, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE, start_new_session=True)
    try:
        out, err = p.communicate(prompt.encode(), timeout=o.minutes * 60)
        ended = ""
    except subprocess.TimeoutExpired:
        os.killpg(p.pid, signal.SIGKILL)
        leftovers(mark)
        out, err = p.communicate()
        ended = f"stopped after {o.minutes} minutes"
    seconds = round(time.monotonic() - started)
    leftovers(mark)
    keep = os.path.join(ROOT, "target", "agents", label, f"{task}-{number}")
    shutil.rmtree(keep, ignore_errors=True)
    os.makedirs(keep)
    with open(os.path.join(keep, "said.jsonl"), "wb") as f:
        f.write(out)
    with open(os.path.join(keep, "stderr.txt"), "wb") as f:
        f.write(err)
    if os.path.exists(log):
        shutil.copy(log, os.path.join(keep, "vow.log"))
    copy_sources(work, os.path.join(keep, "files"))
    why = judge(task, o.vow, work)
    shutil.rmtree(top, ignore_errors=True)
    r = {"task": task, "run": number, "ok": why == "", "why": why, "ended": ended, "seconds": seconds, **measure(keep)}
    print(f"{'ok  ' if r['ok'] else 'FAIL'} {label} {task} {number}: {r['turns']} turns, {r['read']} tokens, {r['failed']} failed checks {r['codes']}, {seconds} s {why} {ended}", flush=True)
    return r


def measure(keep):
    """The numbers of one run, from what the model said and what `vow` was asked."""
    lines = []
    with open(os.path.join(keep, "said.jsonl"), encoding="utf-8", errors="replace") as f:
        for line in f:
            try:
                lines.append(json.loads(line))
            except ValueError:
                pass
    # There is more than one answer if a command in the background ended after the first; the last has the sum of what was read and written.
    ends = [l for l in lines if l.get("type") == "result"]
    end = ends[-1] if ends else {}
    model, usage = next(iter(end.get("modelUsage", {}).items()), ("", {}))
    uses = [c for l in lines if l.get("type") == "assistant" for c in l["message"].get("content", []) if c.get("type") == "tool_use"]
    log = []
    if os.path.exists(path := os.path.join(keep, "vow.log")):
        with open(path) as f:
            log = [json.loads(l) for l in f]
    log.sort(key=lambda l: l["at"])
    asked = [l["args"] for l in log if l["args"]]
    refused = [l for l in log if l["codes"]]
    text = json.dumps([u.get("input") for u in uses])
    return {
        "model": model,
        "turns": sum(e.get("num_turns", 0) for e in ends),
        "tools": len(uses),
        "read": sum(usage.get(k, 0) for k in ["inputTokens", "cacheReadInputTokens", "cacheCreationInputTokens"]),
        "written": usage.get("outputTokens", 0),
        "dollars": round(end.get("total_cost_usd", 0), 4),
        "skill": any(u["name"] == "Skill" for u in uses) or "skills/vow/SKILL.md" in text,
        "references": sorted(set(re.findall(r"references/(\w+)\.md", text))),
        "guide": [" ".join(a[1:]) or "all" for a in asked if a[0] == "guide"],
        "queries": sum(a[0] == "query" for a in asked),
        "failed": len(refused),
        "codes": [l["codes"][0] for l in refused],
        "all_codes": [sorted(set(l["codes"])) for l in refused],
        # Whether it looked at a copy of the compiler's sources on this machine, which would spoil the run.
        "outside": bool(re.search(r"(?<![\w*.])/(?!tmp/vow-agents-)(?:[\w.-]+/)+(?:std|crates)\b(?!/?\*)", text)),
    }


def table(files):
    """The runs of some results side by side, a line for each task."""
    sets = []
    for f in files:
        with open(f if os.path.exists(f) else os.path.join(HERE, f), encoding="utf-8") as g:
            sets.append(json.load(g))
    mean = lambda rs, k: statistics.mean(r[k] for r in rs) if rs else float("nan")
    cells = lambda rs: [f"{sum(r['ok'] for r in rs)}/{len(rs)}", f"{mean(rs, 'turns'):.0f}", f"{mean(rs, 'failed'):.1f}", f"{mean(rs, 'read') / 1000:.0f}"]
    names = ["right", "turns", "failed checks", "read, thousands"]
    print("| Task | " + " | ".join(f"{s['label']}: {n}" for s in sets for n in names) + " |")
    print("|---|" + "---:|" * (len(names) * len(sets)))
    for task in [*TASKS, None]:
        groups = [[r for r in s["runs"] if task in (r["task"], None)] for s in sets]
        if any(groups):
            print(f"| {task or 'all'} | " + " | ".join(c for g in groups for c in (cells(g) if g else ["-"] * len(names))) + " |")


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("--solutions", action="store_true")
    p.add_argument("--table", nargs="+", metavar="JSON")
    p.add_argument("--label")
    p.add_argument("--measure", metavar="LABEL")
    p.add_argument("--tasks", default=",".join(TASKS))
    p.add_argument("--runs", type=int, default=1)
    p.add_argument("--first", type=int, default=1, help="the number of the first run, to add to what is there")
    p.add_argument("--jobs", type=int, default=2)
    p.add_argument("--model", default="haiku")
    p.add_argument("--turns", type=int, default=80, help="a run ends after so many")
    p.add_argument("--minutes", type=int, default=25)
    p.add_argument("--hide", default=ROOT, metavar="DIR[:DIR..]", help="what a run cannot read, on Linux: this checkout, and others if there are any")
    p.add_argument("--skill", default=os.path.join(ROOT, "skills", "vow"))
    p.add_argument("--vow", default=os.environ.get("VOW", os.path.join(ROOT, "target", "release", "vow")))
    o = p.parse_args()
    o.vow, o.skill = os.path.abspath(o.vow), os.path.abspath(o.skill)
    tasks = o.tasks.split(",")
    if unknown := [t for t in tasks if t not in TASKS]:
        p.error(f"there is no task {unknown[0]}; there are {', '.join(TASKS)}")
    if o.table:
        return table(o.table)
    if o.solutions:
        return sys.exit(1 if solutions(o.vow, tasks) else 0)
    if o.measure:
        path = os.path.join(HERE, "results", o.measure + ".json")
        with open(path, encoding="utf-8") as f:
            data = json.load(f)
        for r in data["runs"]:
            r |= measure(os.path.join(ROOT, "target", "agents", o.measure, f"{r['task']}-{r['run']}"))
        with open(path, "w", encoding="utf-8") as f:
            f.write(json.dumps(data, indent=1) + "\n")
        return None
    if not o.label or not re.fullmatch(r"[\w-]+", o.label):
        p.error("--label NAME, --solutions, --measure LABEL or --table FILES")
    jobs = [(t, n) for n in range(o.first, o.first + o.runs) for t in tasks]
    path = os.path.join(HERE, "results", o.label + ".json")
    os.makedirs(os.path.dirname(path), exist_ok=True)
    version = subprocess.run([o.vow, "--version"], capture_output=True, text=True).stdout.strip()
    done, writing = [], threading.Lock()

    def job(j):
        """One run, which is written down at once: they cost too much to lose them when a later one is stopped."""
        r = one(*j, o.label, o)
        with writing:
            done.append(r)
            old = []
            if os.path.exists(path):
                with open(path, encoding="utf-8") as f:
                    old = [r for r in json.load(f)["runs"] if (r["task"], r["run"]) != j]
            runs = sorted([*old, r], key=lambda r: (TASKS.index(r["task"]), r["run"]))
            with open(path, "w", encoding="utf-8") as f:
                f.write(json.dumps({"label": o.label, "date": time.strftime("%Y-%m-%d"), "vow": version, "runs": runs}, indent=1) + "\n")

    with ThreadPoolExecutor(o.jobs) as pool:
        list(pool.map(job, jobs))
    print(f"{sum(r['ok'] for r in done)} of {len(done)} right; {os.path.relpath(path, ROOT)}")


if __name__ == "__main__":
    main()
