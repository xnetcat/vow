"""The part of the comparison that measures compilers: a program of many functions (generate.py) checked and built from
nothing, again with nothing changed, and after a change of one number."""

import os
import resource
import tempfile
import subprocess
import time

import generate
from common import BLOOD, ENV, VOW, call, fresh, keep


def timed(command, cwd, env):
    """Seconds of the clock and of all processors, and the peak of memory of one process in KB."""
    before = resource.getrusage(resource.RUSAGE_CHILDREN)
    start = time.monotonic()
    done = subprocess.run(command, cwd=cwd, env=env, stdin=subprocess.DEVNULL, capture_output=True, timeout=900)
    wall = time.monotonic() - start
    after = resource.getrusage(resource.RUSAGE_CHILDREN)
    if done.returncode != 0:
        raise RuntimeError(f"{' '.join(command)[:200]} exited {done.returncode}: {(done.stdout + done.stderr).decode(errors='replace')[-2000:]}")
    return {"wall_s": wall, "cpu_s": after.ru_utime + after.ru_stime - before.ru_utime - before.ru_stime}


def least(runs):
    return {k: min(r[k] for r in runs) for k in runs[0]}


def commands(lang, directory, modules, home):
    """What is done in the directory of a language: {what: (command, whether it leaves `program`)}."""
    env = dict(ENV)
    if lang == "vow":
        # Each step has a cache of its own that is empty at first.
        env["VOW_CACHE_DIR"] = home
        return {"check": [VOW, "check", "main.vow"], "build": [VOW, "build", "main.vow", "-o", "program"]}, env
    if lang == "blood":
        env.pop("BLOOD_OBJ_CACHE", None)
        env["BLOOD_CACHE_DIR"] = home
        return {"check": [BLOOD, "check"], "build": [BLOOD, "build", "big.main", "-o", "program"], "build, not optimised": [BLOOD, "build", "big.main", "--dev", "-o", "program"]}, env
    if lang == "rust":
        inc = lambda x: ["-C", "incremental=" + os.path.join(home, x)]
        head = ["rustc", "--edition", "2021", "--crate-name", "big", "main.rs"]
        return {"check": head + ["--emit=metadata"] + inc("check"), "build": head + ["-C", "opt-level=3", "-o", "program"] + inc("release"),
                "build, not optimised": head + ["-o", "program"] + inc("debug")}, env
    if lang == "c":
        # As `make -j3` does it: each file for itself, those only that are newer than what was made of them.
        def make(flags, kind):
            os.makedirs(os.path.join(directory, kind), exist_ok=True)
            compiled = f'[ {kind}/$0.o -nt $0 ] || clang {flags} -c $0 -o {kind}/$0.o && touch {kind}/$0.o'
            link = f" && clang {kind}/*.o -o program" if kind != "check" else ""
            return ["sh", "-c", f"ls *.c | xargs -P 3 -I NAME sh -c '{compiled}' NAME{link}"]
        return {"check": make("-fsyntax-only", "check"), "build": make("-O2", "release"), "build, not optimised": make("-O0", "debug")}, env
    env["PYTHONPYCACHEPREFIX"] = home
    return {"check": ["python3", "-m", "compileall", "-q", "."]}, env


def compiling(a):
    # Not in the checkout: Blood wants its cache outside of the one that it works in.
    with tempfile.TemporaryDirectory(prefix="vow-compare-") as top:
        measure(a, top)


def measure(a, top):
    modules, count = a.size
    first = generate.program(modules, count, 0)
    # Another number each time, so that no cache has seen the program before.
    changed = [generate.program(modules, count, 5 + n) for n in range(a.runs)]
    results, outputs = {}, {}
    for lang in ("vow", "blood", "rust", "c", "python"):
        if lang == "blood" and not BLOOD:
            continue
        directory = os.path.join(top, lang)
        generate.put(directory, first[lang])
        lines = sum(t.count("\n") for t in first[lang].values())
        entry = results[lang] = {"lines": lines, "steps": {}}
        kinds = commands(lang, directory, modules, os.path.join(top, "home-" + lang))[0]
        for kind in kinds:
            generate.put(directory, first[lang])
            home = fresh(os.path.join(top, f"home-{lang}", kind.replace(", ", "-").replace(" ", "-")))
            os.chmod(home, 0o700)  # Blood refuses one that the group may write
            command, env = commands(lang, directory, modules, home)
            step = entry["steps"][kind] = {}
            time.sleep(0.02)
            step["from nothing"] = timed(command[kind], directory, env)
            # The short steps are taken several times, and the least counts.
            step["nothing changed"] = least([timed(command[kind], directory, env) for _ in range(a.runs)])
            again = []
            for program in changed:
                generate.put(directory, program[lang])
                again.append(timed(command[kind], directory, env))
            step["one number changed"] = least(again)
            if kind.startswith("build"):
                outputs[(lang, kind)] = call([os.path.join(directory, "program")])
        if lang == "python":
            outputs[(lang, "run")] = call(["python3", "main.py"], cwd=directory)
        print(lang, {k: {w: round(t["wall_s"], 2) for w, t in s.items()} for k, s in entry["steps"].items()}, flush=True)
    if len(set(outputs.values())) != 1:
        raise RuntimeError(f"compiling: the programs do not print the same: {outputs}")
    keep("compiling", a.provisional, {"runs": a.runs, "modules": modules, "functions": modules * count, "results": results})
