# Tries on Windows: `drive.py PART ..`. Each part ends within about a minute.
import ctypes, itertools, json, os, random, shutil, sqlite3, subprocess, sys, tempfile, threading, time
from pathlib import Path

HERE = Path(__file__).resolve().parent
RUN = str(HERE / "bin" / "run.exe")
SH = str(HERE / "bin" / "sh.exe")
VOW = str(HERE / "bin" / "vow.exe")
WORK = Path(tempfile.mkdtemp(prefix="vowtry"))
sys.stdout.reconfigure(encoding="utf-8", errors="backslashreplace")


def raw(s):
    return s if isinstance(s, bytes) else s.encode("utf-8", "surrogatepass")


def start(jobs, cwd=None, env=None, timeout=120):
    """Each job is (program, dir, args): what `run each` says of it, as (end, out, errors)."""
    text = "".join(" ".join("." + raw(x).hex() for x in [p, d, *a]) + "\n" for p, d, a in jobs)
    r = subprocess.run([RUN, "each"], input=text.encode(), capture_output=True, cwd=cwd or WORK, env=env, timeout=timeout)
    out = []
    for l in r.stdout.decode("ascii", "replace").splitlines():
        w = l.split(" ")
        out.append((w[0], bytes.fromhex(w[1][1:]), bytes.fromhex(w[2][1:])) if len(w) == 3 and w[1][:1] == "." else (l, b"", b""))
    if len(out) != len(jobs):
        print("!! lines", len(out), "of", len(jobs), r.returncode, r.stderr[:300])
    return out


ARGV = HERE / "argv.py"
CHARS = list("ab \"\\\\\\\"\"''&|<>^()%!*?;,=@#$~`/-+[]{}.:\t\n\r\v\f\x01\x1a\x1b\x7f") + [
    "\u00a0", "\u0085", "\u2028", "\u3000", "\ufeff", "\uff02", "\uff3c", "\u00a5", "\u201d", "\ufffe", "\uffff", "ü", "😀", "\U0010ffff", "\ud800", "\udfff"]


def text(r, n=8):
    while True:
        s = "".join(r.choice(CHARS) for _ in range(r.randint(0, n)))
        if not any(0xD800 <= ord(a) < 0xDC00 <= ord(b) < 0xE000 for a, b in zip(s, s[1:])):
            return s


def args():
    r = random.Random(7)
    jobs = [(sys.executable, "", [str(ARGV)] + [text(r) for _ in range(150)]) for _ in range(60)]
    jobs += [(RUN, "", ["echo"] + [text(r) for _ in range(150)]) for _ in range(300)]
    bad = good = 0
    for (p, _, a), (end, out, err) in zip(jobs, start(jobs)):
        want = a[1:]
        got = out.decode().strip("\r\n").split(" ")
        if end == "exited(0)" and got == [raw(x).hex() for x in want]:
            good += len(want)
        else:
            bad += 1
            if bad < 5:
                print("changed", p, end, [(x, y) for x, y in zip(want, got) if raw(x).hex() != y][:4], err[:200])
    print(f"args: {good} arrived, {bad} of {len(jobs)} programs got others")


def ansi():
    c = WORK / "a.c"
    c.write_text('#include <stdio.h>\nint main(int n, char **v) { for (int i = 1; i < n; i++) { printf("[%s]", v[i]); } return 0; }\n')
    d = WORK / "ansi"
    d.mkdir()
    for n in ("one.txt", "two.txt"):
        (d / n).write_text("")
    some = [["*.txt"], ["?ne.txt"], ["a b*.txt"], ["foo\uff02 --evil \uff02"], ["x\uff3c", "\uff02 --evil"], ["it's", "a'b c'd"], ["~"], ["{a,b}"], ["[ot]*"]]
    exes = []
    for cc, line in [("gcc", ["gcc", str(c), "-o", str(WORK / "a_gcc.exe")]), ("clang", ["clang", str(c), "-o", str(WORK / "a_clang.exe")])]:
        try:
            r = subprocess.run(line, capture_output=True, text=True, timeout=60)
            print(cc, r.returncode, r.stderr[:200])
            exes.append(line[-1])
        except Exception as e:
            print(cc, e)
    p = r"C:\Program Files\Git\usr\bin\printf.exe"
    for exe in exes:
        for a, o in zip(some, start([(exe, "", a) for a in some], cwd=d)):
            print(Path(exe).name, a, "->", o)
    for a, o in zip(some, start([(p, "", ["[%s]", *a]) for a in some], cwd=d)):
        print("git printf", a, "->", o)


def batch():
    d = WORK / "batch"
    d.mkdir()
    shutil.copy(RUN, d / "echo.exe")
    b = d / "all.bat"
    b.write_bytes(b'@"%~dp0echo.exe" echo %*\r\n')
    (d / "one.cmd").write_bytes(b'@"%~dp0echo.exe" echo %1 %2 %3\r\n')
    r = random.Random(11)
    singles = [[chr(c)] for c in range(1, 256)] + [["x" + chr(c) + "echo wrong"] for c in range(1, 256)]
    more = [[chr(r.randint(256, 0xD7FF)) for _ in range(20)] for _ in range(60)]
    fuzz = [[text(r, 6) for _ in range(r.randint(1, 3))] for _ in range(1500)]
    clean = [[x for x in a if not set(x) & set('"%\r\n')] or ["-"] for a in fuzz]
    all_ = singles + more + clean + fuzz[:200]
    jobs = [(str(b), "", a) for a in all_]
    parts = [jobs[k::8] for k in range(8)]
    got = [None] * 8

    def one(k):
        got[k] = start(parts[k])

    ts = [threading.Thread(target=one, args=(k,)) for k in range(8)]
    [t.start() for t in ts]
    [t.join() for t in ts]
    good = refused = bad = 0
    for part, rs in zip(parts, got):
        for (_, _, a), (end, out, err) in zip(part, rs):
            if end == "error" or end.startswith("error"):
                refused += 1
                marks = any(set(x) & set('"%\r\n') or x.endswith("\\") for x in a) or any(raw(x) == b"" and False for x in a)
                if not marks:
                    print("refused", a, end)
            elif end == "exited(0)" and out.decode("utf8", "replace").strip("\r\n").split(" ") == [raw(x).hex() for x in a]:
                good += 1
            else:
                bad += 1
                if bad < 12:
                    print("changed", a, end, out[:200], err[:200])
    print(f"batch: {good} the same, {refused} refused, {bad} changed")
    # Names of files and directories.
    names = ["a b", "a&echo wrong&b", "a^b", "a!b", "a(b)", "a;b", "a,b", "a=b", "a'b", "a`b", "@a", "ü😀", "\u00a0x", "a%b", "%PATH%", "-x", "a..b", "a~1"]
    jobs = []
    for n in names:
        q = d / n
        q.mkdir()
        for m in ("x.bat", n + ".cmd"):
            (q / m).write_bytes(b'@echo got %1 %2\r\n')
            jobs.append((str(q / m), "", ["a b", "c&echo wrong"]))
            jobs.append(("./" + m, str(q), ["a b", "c&echo wrong"]))
    for (p, w, a), o in zip(jobs, start(jobs)):
        if o != ("exited(0)", b'got "a b" "c&echo wrong"\r\n', b""):
            print("name", repr(p.replace(str(d), "")), bool(w), o)
    # Long ones.
    head = len(f'"C:\\Windows\\system32\\cmd.exe" /e:ON /v:OFF /d /s /c ""{b}" "')
    (d / "len.bat").write_bytes(b'@echo off\r\n"%~dp0echo.exe" echo %*\r\n')
    for n in (7000, 8190 - head - 1, 8190 - head, 8191 - head, 8192 - head):
        o = start([(str(b), "", ["a" * n])])[0]
        print("batch line with", n, "of", 8190 - head, "->", o[0], len(o[1]), o[1][-20:], o[2][:80])
    for n in (32000, 32766 - len(RUN) - 8, 32767 - len(RUN) - 8, 32768 - len(RUN) - 8):
        o = start([(RUN, "", ["echo", "a" * n])])[0]
        print("line of", n, "->", o[0], len(o[1]))


def names():
    d = WORK / "names"
    d.mkdir()
    bad = b'@echo batch %1\r\n'
    for n in ("x.bat", "y.batch", "plain", "tool.bat", "both.exe.bat", "evil.cmdx", "z.bat.exe"):
        (d / n).write_bytes(bad)
    for a, b_ in [("link.exe", "x.bat"), ("link", "x.bat"), ("link.bat", str(RUN)), ("link2.bat", "x.bat")]:
        os.symlink(b_, d / a)
    subprocess.run(["fsutil", "file", "setshortname", str(d / "y.batch"), "Y.BAT"], capture_output=True)
    subprocess.run(["fsutil", "file", "setshortname", str(d / "x.bat"), "XSHORT.TXT"], capture_output=True)
    print(subprocess.run(["cmd", "/c", "dir", "/x", str(d)], capture_output=True, text=True, errors="replace").stdout)
    inj = '"&echo wrong&"'
    for n in ["x.bat", "X.BAT", "x.bat.", "x.bat ", "x.bat. .", "x.bat::$DATA", "x.bat:", "x.bat/", "x.bat/.", "x.bat/../x.bat", "y.batch", "y.bat", "xshort.txt",
              "plain", "tool", "both.exe", "both", "evil.cmdx", "z.bat", "link.exe", "link", "link.bat", "link2.bat", "x.bat\u200b", "x\u00a0.bat"]:
        full = str(d) + "\\" + n
        for p, a in [(full, "a&echo wrong"), (full, inj), ("\\\\?\\" + full, inj), ("\\\\.\\" + full, inj), ("\\\\localhost\\" + full.replace(":", "$", 1), "a&echo wrong"), ("\\\\localhost\\" + full.replace(":", "$", 1), inj)]:
            o = start([(p, "", [a])])[0]
            if o[0] not in ("error 22", "error 2", "error 20", "error 8", "error 36") or b"wrong" in o[1]:
                print("name", repr(p.replace(str(d), "~")), repr(a), "->", o)
    env = dict(os.environ, PATH=str(d) + os.pathsep + os.environ["PATH"])
    for n, w in [("tool", ""), ("x", ""), ("plain", ""), ("both.exe", ""), ("both", ""), ("link", ""), ("TOOL.BAT", ""), ("z.bat", "")]:
        for a in ("a&echo wrong", inj):
            print("PATH", n, repr(a), "->", start([(n, w, [a])], env=env)[0])
    # The current directory is not searched.
    (d / "whoami.exe").write_bytes(Path(RUN).read_bytes())
    (d / "cmd.exe").write_bytes(Path(RUN).read_bytes())
    print("here:", start([("whoami", "", []), ("whoami", str(d), []), ("x.bat", str(d), ["1"]), ("./x.bat", str(d), ["1"])], cwd=d))
    # Working directories.
    long = d / ("l" * 100) / ("m" * 100)
    for extra in (30, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 60):
        base = len(str(d)) + 202
        q = Path("\\\\?\\" + str(long)) / ("n" * max(1, 200 + extra - base))
        os.makedirs(q, exist_ok=True)
        s = str(q)[4:]
        print("dir of", len(s), "->", [o[0] for o in start([(RUN, s, ["echo", "a"]), (str(d / "x.bat"), s, ["1"])])])
    for w in [str(d) + "\\", str(d) + "/.", "C:", "C:/", "\\\\?\\" + str(d), "\\\\localhost\\C$\\Windows", "C:/Windows/."]:
        print("dir", repr(w), "->", [(o[0], o[1][:60]) for o in start([(r"C:\Windows\System32\cmd.exe", w, ["/d", "/c", "cd"]), (str(d / "x.bat"), w, ["1"])])])


def variables():
    env = dict(os.environ)
    env.update({"Ünï_Secret": "one", "Plain_Secret": "two", "straße": "three", "ПРИВЕТ": "four", "=weird": "x"} if False else {"Ünï_Secret": "one", "Plain_Secret": "two", "straße": "three", "Привет": "four"})
    for take in (["Plain_Secret"], ["plain_secret"], ["Ünï_Secret"], ["ÜNÏ_SECRET"], ["straße"], ["STRAßE"], ["Привет"]):
        r = subprocess.run([RUN, "without", RUN, *take], capture_output=True, env=env, cwd=WORK)
        w = r.stdout.decode().split(" ")
        out = bytes.fromhex(w[1][1:]).decode("utf8") if len(w) > 2 else str(w)
        left = [l for l in out.splitlines() if l.endswith(("=one", "=two", "=three", "=four"))]
        print("without", take, "->", left)
    env = dict(os.environ, BIG="b" * 32000, BIG2="c" * 32000)
    r = subprocess.run([RUN, "without", RUN, "x"], capture_output=True, env=env, cwd=WORK)
    print("a large environment:", r.stdout[:12], len(r.stdout))


def handles():
    k = ctypes.windll.kernel32
    k.GetProcessHandleCount.argtypes = [ctypes.c_void_p, ctypes.c_void_p]

    def count(p):
        n = ctypes.c_uint32()
        k.GetProcessHandleCount(int(p._handle), ctypes.byref(n))
        return n.value

    for what, n in (("children", 60), ("terminals", 20), ("closed", 20)):
        p = subprocess.Popen([RUN, what, RUN, str(n)], stdin=subprocess.PIPE, stdout=subprocess.PIPE, cwd=WORK)
        begin = time.time()
        seen = []
        for _ in range(2):
            said = []
            while True:
                l = p.stdout.readline()
                if not l or l.strip() == b"ready":
                    break
                said.append(l.decode("utf8", "replace").strip()[:300])
            time.sleep(1)
            seen.append(count(p))
            print(what, said[:6], f"{time.time() - begin:.1f} s")
            p.stdin.write(b"x")
            p.stdin.flush()
        print(what, "handles after", n, "and", 2 * n, "rounds:", seen, "end", p.wait(20))
    for _ in range(3):
        r = subprocess.run([RUN, "threads", RUN, "400"], capture_output=True, text=True, cwd=WORK, timeout=100)
        print(r.stdout[:500].strip(), r.stderr[:200])


def sql(db, text, **k):
    r = subprocess.run([SH, db], input=text.encode(), capture_output=True, cwd=WORK, timeout=60, **k)
    return r.returncode, r.stdout.decode("utf8", "replace").replace("\r", "").strip()


def persist():
    for mode in ("delete", "truncate", "persist", "wal"):
        db = str(WORK / f"p_{mode}.db")
        c = sqlite3.connect(db, timeout=1, isolation_level=None)
        c.execute(f"pragma journal_mode={mode}")
        c.execute("create table t(x)")
        c.execute("insert into t values(1)")
        a = sql(db, "pragma busy_timeout=500; insert into t values(2); select count(*) from t;")
        try:
            other = sqlite3.connect(db, timeout=1, isolation_level=None)
            other.execute("insert into t values(3)")
            o = "fine"
        except Exception as e:
            o = repr(e)
        try:
            left = c.execute("select group_concat(x) from t").fetchone(), c.execute("pragma integrity_check").fetchone()
            c.execute("insert into t values(4)")
        except Exception as e:
            left = repr(e)
        b = sql(db, "pragma busy_timeout=500; select group_concat(x) from t; pragma integrity_check;")
        print(mode, "| vow:", a, "| a second C library:", o, "| first C library:", left, "| vow again:", b, "| files:", [f for f in os.listdir(WORK) if f.startswith(f"p_{mode}")])
        c.close()


WRITER = """
import sqlite3, sys, time, random
db, mode, who, n = sys.argv[1:]
c = sqlite3.connect(db, timeout=5, isolation_level=None)
if mode != 'wal': c.execute('pragma journal_mode=' + mode)
def stale(when):
    # In a transaction that has written, the index in `-shm` and the head of the log have the same salts.
    try:
        with open(db + '-shm', 'rb') as f: i = f.read(48)
        with open(db + '-wal', 'rb') as f: w = f.read(32)
        if i[32:40] != w[16:24]:
            print('error STALE', when, 'index: frames', int.from_bytes(i[16:20], 'little'), 'salt', i[32:40].hex(), 'log: head', w.hex() or 'none', flush=True)
    except OSError as e: print('error stale?', e, flush=True)
for k in range(int(n)):
    try:
        c.execute('begin immediate')
        a, b = random.sample(range(1, 9), 2)
        c.execute('update a set n = n - 1 where id = ?', (a,))
        c.execute('update a set n = n + 1 where id = ?', (b,))
        c.execute('insert into log values(?, zeroblob(3000))', (who + '-' + str(k),))
        c.execute('commit')
        if mode == 'wal' and k in (0, 5, 20): stale(k)
        print(who + '-' + str(k), flush=True)
    except sqlite3.DatabaseError as e:
        print('error', e, flush=True)
        if 'malformed' in str(e): break
        try: c.execute('rollback')
        except Exception: pass
"""


def mix(name, mode, c_mode, vows, cs, kill_vow, kill_c, seconds=9):
    """Several write one database. What was committed must be there, the sum stays 800, and the file is whole."""
    script = WORK / "w.py"
    script.write_text(WRITER)
    db = str(WORK / f"{name}.db")
    c = sqlite3.connect(db, isolation_level=None)
    c.execute(f"pragma journal_mode={mode}")
    c.execute("create table a(id integer primary key, n)")
    c.execute("create table log(k text primary key, b)")
    c.executemany("insert into a values(?, 100)", [(i,) for i in range(1, 9)])
    c.close()
    begin = time.time()
    stop = threading.Event()
    done, said, wrong, killed, events = set(), {}, [], [0, 0], []
    lock = threading.Lock()

    def tell(what):
        with lock:
            if not stop.is_set():
                events.append((round((time.time() - begin) * 1000), what))
            if "malformed" in what or "damaged" in what or "STALE" in what:
                stop.set()

    def going():
        return time.time() - begin < seconds and not stop.is_set()

    def vow(who):
        r = random.Random(f"{db}{who}")
        k = 0
        while going():
            name = f"v{who}-{k}"
            k += 1
            a, b = r.sample(range(1, 9), 2)
            tell(f"vow {name} starts")
            p = subprocess.Popen([SH, db], stdin=subprocess.PIPE, stdout=subprocess.PIPE, cwd=WORK)
            p.stdin.write(f"pragma busy_timeout=5000; begin immediate; update a set n=n-1 where id={a}; update a set n=n+1 where id={b}; insert into log values('{name}', zeroblob(3000)); commit;".encode())
            p.stdin.close()
            kill = r.random() < kill_vow
            if kill:
                time.sleep(r.random() * 0.05)
                p.kill()
                tell(f"vow {name} killed")
            out = p.stdout.read().decode("utf8", "replace").replace("\r", "").strip()
            code = p.wait()
            tell(f"vow {name} ended {code} {out!r}")
            with lock:
                killed[0] += kill and code != 0
                if code == 0 and out == "5000":
                    done.add(name)
                elif not kill:
                    said[out[:100]] = said.get(out[:100], 0) + 1

    def python(who):
        r = random.Random(f"{db}{who}c")
        k = 0
        while going():
            tell(f"C p{who}x{k} starts")
            p = subprocess.Popen([sys.executable, str(script), db, c_mode, f"p{who}x{k}", "30"], stdout=subprocess.PIPE, stderr=subprocess.STDOUT, cwd=WORK)
            if r.random() < kill_c:
                time.sleep(0.1 + r.random() * 0.5)
                p.kill()
                killed[1] += 1
                tell(f"C p{who}x{k} killed")
            for l in p.stdout.read().decode().splitlines():
                l = l.strip()
                if l.startswith(f"p{who}x"):
                    with lock:
                        done.add(l)
                else:
                    tell("C " + l)
                    with lock:
                        said["C: " + l] = said.get("C: " + l, 0) + 1
            p.wait()
            tell(f"C p{who}x{k} ended")
            k += 1

    def reader():
        while going():
            code, out = sql(db, "pragma busy_timeout=5000; select sum(n) from a;")
            if out.replace("\r", "") != "5000\n800":
                wrong.append(out[:200])
                tell("reader " + out[:200])
            time.sleep(0.05)

    ts = [threading.Thread(target=vow, args=(i,)) for i in range(vows)] + [threading.Thread(target=python, args=(i,)) for i in range(cs)]
    if vows:
        ts.append(threading.Thread(target=reader))
    [t.start() for t in ts]
    [t.join() for t in ts]
    first = sql(db, "pragma busy_timeout=5000; pragma integrity_check; select sum(n) from a;")
    try:
        c = sqlite3.connect(db, timeout=5)
        have = {k for k, in c.execute("select k from log")}
        end = c.execute("pragma integrity_check").fetchall()[:3], c.execute("select sum(n) from a").fetchone(), "lost", len(done - have)
        c.close()
    except Exception as e:
        end = repr(e)
    good = first[1].endswith("ok\n800") and end == ([("ok",)], (800,), "lost", 0)
    print(("fine" if good else "DAMAGE"), name, "| committed", len(done), "| killed vow, C", killed, "| vow:", first, "| C:", end, "| readers", wrong[:2], len(wrong), "| said", {k[:90]: v for k, v in list(said.items())[:5]}, flush=True)
    if not good:
        for end_ in ("", "-wal", "-shm", "-journal"):
            try:
                b = Path(db + end_).read_bytes()
                print("   ", repr(end_), len(b), b[:136].hex() if end_ != "" else b[16:40].hex())
            except Exception as e:
                print("   ", repr(end_), e)
        for e in events[-40:]:
            print("   ", *e)


def journal():
    mix("both_delete", "delete", "delete", 3, 2, 0.4, 0.5)
    mix("both_persist", "delete", "persist", 3, 2, 0.4, 0.5)
    mix("both_persist_no_kill", "delete", "persist", 3, 2, 0, 0)


def wal():
    mix("wal_C_alone", "wal", "wal", 0, 4, 0, 0.6)
    mix("wal_vow_alone", "wal", "wal", 5, 0, 0.4, 0)
    mix("wal_no_kill", "wal", "wal", 3, 2, 0, 0)
    mix("wal_kill_vow", "wal", "wal", 3, 2, 0.4, 0)
    for k in range(3):
        mix(f"wal_kill_C{k}", "wal", "wal", 3, 2, 0, 0.6)


def rounds(name, *how):
    for k in range(7):
        mix(f"{name}{k}", "wal", "wal", *how, 10)


def kills_both():
    rounds("both", 3, 2, 0.4, 0.5)


def kills_c():
    rounds("only_C", 3, 2, 0, 0.5)


def kills_vow():
    rounds("only_vow", 3, 2, 0.8, 0)


def c_alone():
    rounds("C_alone", 0, 5, 0, 0.5)


def kills_both_shm():
    global SH
    SH = str(HERE / "bin" / "sh_shm.exe")
    rounds("both_shm", 3, 2, 0.4, 0.5)


def pty_control():
    """The same as `run terminals`, with the functions of Windows alone: does each console leave a handle?"""
    import ctypes.wintypes as w
    k = ctypes.WinDLL("kernel32", use_last_error=True)
    k.GetCurrentProcess.restype = ctypes.c_void_p
    k.CreatePseudoConsole.argtypes = [ctypes.c_uint32, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_uint32, ctypes.POINTER(ctypes.c_void_p)]
    k.ClosePseudoConsole.argtypes = [ctypes.c_void_p]
    k.CloseHandle.argtypes = [ctypes.c_void_p]
    k.ReadFile.argtypes = [ctypes.c_void_p, ctypes.c_void_p, ctypes.c_uint32, ctypes.c_void_p, ctypes.c_void_p]
    k.GetProcessHandleCount.argtypes = [ctypes.c_void_p, ctypes.c_void_p]

    def count():
        n = ctypes.c_uint32()
        k.GetProcessHandleCount(k.GetCurrentProcess(), ctypes.byref(n))
        return n.value

    seen = []
    for i in range(41):
        a, b, c, d, con = (ctypes.c_void_p() for _ in range(5))
        k.CreatePipe(ctypes.byref(a), ctypes.byref(b), None, 0)
        k.CreatePipe(ctypes.byref(c), ctypes.byref(d), None, 0)
        k.CreatePseudoConsole(80 | 25 << 16, a, d, 0, ctypes.byref(con))
        k.CloseHandle(a)
        k.CloseHandle(d)
        t = threading.Thread(target=k.ClosePseudoConsole, args=(con,))
        t.start()
        buf, n = ctypes.create_string_buffer(4096), ctypes.c_uint32()
        while k.ReadFile(c, buf, 4096, ctypes.byref(n), None) and n.value:
            pass
        t.join()
        k.CloseHandle(b)
        k.CloseHandle(c)
        if i in (0, 20, 40):
            seen.append(count())
    print("handles of Python after 1, 21 and 41 consoles without a program:", seen)


def key():
    me = os.environ["USERNAME"]
    base = WORK / "key"
    base.mkdir()
    (base / "p").mkdir()
    (base / "p" / "main.vow").write_text("proc main() { print(1 + 1); }\n")

    def vow(home, cwd=None, more=None, times=2):
        env = {k: v for k, v in os.environ.items() if k not in ("LOCALAPPDATA", "XDG_STATE_HOME", "HOME", "VOW_CACHE_KEY")}
        if home is not None:
            env["LOCALAPPDATA"] = str(home)
        env.update(more or {})
        for _ in range(times):
            r = subprocess.run([VOW, "check", "main.vow"], capture_output=True, text=True, encoding="utf8", errors="replace", cwd=cwd or base / "p", env=env, timeout=60)
        return r.returncode, r.stdout.strip()[:90], r.stderr.strip()[:330]

    def acl(p):
        return subprocess.run(["icacls", str(p)], capture_output=True, text=True).stdout.strip().replace("\n", " | ")

    def fresh(n):
        d = base / n
        d.mkdir()
        return d

    def clean():
        shutil.rmtree(base / "p" / ".vow-cache", ignore_errors=True)

    h = fresh("usual")
    print("usual", vow(h), os.listdir(h))
    k = h / "vow-key" / "key"
    print(" key", acl(k), "| dir", acl(k.parent))
    good = k.read_bytes()
    h = fresh("open")
    subprocess.run(["icacls", str(h), "/grant", "*S-1-5-32-545:(OI)(CI)F"], capture_output=True)
    print("a home that all may write", vow(h), acl(h / "vow-key" / "key"))
    h = fresh("inherited")
    subprocess.run(["icacls", str(h), "/grant", "*S-1-5-32-545:(OI)(CI)R"], capture_output=True)
    (h / "vow-key").mkdir()
    print("vow-key was there and others may read", vow(h), os.listdir(h / "vow-key"))
    (h / "vow-key" / "key").write_bytes(good)
    print("and a key", vow(h))
    h = fresh("owner")
    vow(h)
    print("owner", subprocess.run(["icacls", str(h / "vow-key" / "key"), "/setowner", "*S-1-5-32-546"], capture_output=True, text=True).stdout.strip(), vow(h))
    h = fresh("conditional")
    vow(h)
    ps = f"""$p='{h / 'vow-key' / 'key'}'; $s=(Get-Acl $p).Sddl; $n=$s + '(XA;;FR;;;WD;(1 == 1))'; $n
$f=New-Object System.Security.AccessControl.RawSecurityDescriptor($n); $b=New-Object byte[] $f.BinaryLength; $f.GetBinaryForm($b,0)
Add-Type -Namespace W -Name A -MemberDefinition '[DllImport("advapi32.dll",CharSet=CharSet.Unicode,SetLastError=true)] public static extern bool SetFileSecurityW(string p, int i, byte[] d);'
[W.A]::SetFileSecurityW($p,4,$b)"""
    print("conditional", subprocess.run(["powershell", "-NoProfile", "-Command", ps], capture_output=True, text=True).stdout.strip()[-120:], vow(h))
    h = fresh("null")
    vow(h)
    ps = f"""$p='{h / 'vow-key' / 'key'}'
Add-Type -Namespace W -Name B -MemberDefinition '[DllImport("advapi32.dll",CharSet=CharSet.Unicode)] public static extern int SetNamedSecurityInfoW(string p, int t, int i, IntPtr o, IntPtr g, IntPtr d, IntPtr s);'
[W.B]::SetNamedSecurityInfoW($p,1,4,[IntPtr]::Zero,[IntPtr]::Zero,[IntPtr]::Zero,[IntPtr]::Zero)"""
    print("no list", subprocess.run(["powershell", "-NoProfile", "-Command", ps], capture_output=True, text=True).stdout.strip(), vow(h))
    h = fresh("real")
    subprocess.run(["cmd", "/c", "mklink", "/J", str(base / "junction"), str(h)], capture_output=True)
    print("junction", vow(base / "junction"), os.listdir(h))
    h = fresh("inside")
    (h / "vow-key").parent.mkdir(exist_ok=True)
    subprocess.run(["cmd", "/c", "mklink", "/J", str(h / "vow-key"), str(base / "p")], capture_output=True)
    print("vow-key leads into the program", vow(h), os.listdir(base / "p"))
    h = fresh("linked")
    (h / "vow-key").mkdir()
    os.symlink(k, h / "vow-key" / "key")
    print("the key is a link", vow(h))
    for name, home in [("none", None), ("relative", "state"), ("network", "\\\\localhost\\" + str(fresh("net")).replace(":", "$", 1)), ("prefix", "\\\\?\\" + str(fresh("prefix"))),
                       ("Public", "C:\\Users\\Public"), ("root", "C:\\vowstate"), ("no disk", "Q:\\x"), ("a file", str(k))]:
        print(name, vow(home))
    clean()
    net = "\\\\localhost\\" + str(base / "p").replace(":", "$", 1)
    try:
        print("the program in the network", vow(fresh("net2"), cwd=net))
    except Exception as e:
        print("the program in the network", e)
    s = WORK / "disk.txt"
    for fs, letter in (("exfat", "V"), ("fat32", "W")):
        s.write_text(f"create vdisk file={WORK}\\{fs}.vhd maximum=100 type=expandable\nattach vdisk\ncreate partition primary\nformat fs={fs} quick\nassign letter={letter}\n")
        r = subprocess.run(["diskpart", "/s", str(s)], capture_output=True, text=True)
        root = Path(f"{letter}:\\")
        if not root.exists():
            print(fs, r.stdout[-300:])
            continue
        (root / "p").mkdir()
        (root / "p" / "main.vow").write_text("proc main() { print(1 + 1); }\n")
        print("the program on", fs, vow(fresh("on" + fs), cwd=root / "p"))
        (root / "home").mkdir()
        clean()
        print("the key on", fs, vow(root / "home"))


def group():
    w = Path(sys.executable).with_name("pythonw.exe")
    deaf = "import ctypes,time; ctypes.windll.kernel32.FreeConsole(); time.sleep(20)"
    gone = f"import subprocess,sys; subprocess.Popen([{RUN!r}, 'sleep'])"
    for what, more in [("a program that waits", ["300", "15", RUN, "sleep"]), ("one that has ended", ["1500", "15", RUN, "echo"]), ("ended, and one that it started goes on", ["1500", "15", sys.executable, "-c", gone]),
                       ("one without a console", ["1500", "15", str(w), "-c", "import time; time.sleep(20)"]), ("one that left the console", ["1500", "15", sys.executable, "-c", deaf]), ("at once", ["0", "15", RUN, "sleep"]),
                       ("9 for one without a console", ["500", "9", str(w), "-c", "import time; time.sleep(20)"])]:
        f = WORK / "heard.txt"
        f.unlink(missing_ok=True)
        subprocess.run([sys.executable, str(HERE / "console.py"), str(f), RUN, "group", "x", *more], creationflags=0x10, timeout=60)
        print("group:", what, "->", f.read_text() if f.exists() else "nothing: the console was ended")


if __name__ == "__main__":
    for part in sys.argv[1:]:
        print("=====", part, flush=True)
        begin = time.time()
        try:
            globals()[part]()
        except Exception as e:
            import traceback
            traceback.print_exc(file=sys.stdout)
        print(f"----- {part}: {time.time() - begin:.0f} s", flush=True)
