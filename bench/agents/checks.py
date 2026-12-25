"""The hidden tests of the tasks: one function for each directory of tasks/, called with a `Try`, which has the files that were
handed in. The first thing that is wrong is raised as `Wrong`. No agent sees this file or the directories `hidden/`."""

import http.client
import json
import os
import re
import shutil
import socket
import subprocess
import time


class Wrong(Exception):
    pass


class Try:
    """The files that somebody made for a task, in a directory of their own, and the compiler that tries them."""

    def __init__(self, vow, place, hidden):
        self.vow, self.place, self.hidden = vow, place, hidden

    def path(self, name):
        return os.path.join(self.place, name)

    def run(self, command, stdin=b"", timeout=60):
        try:
            done = subprocess.run(command, cwd=self.place, input=stdin, capture_output=True, timeout=timeout)
        except subprocess.TimeoutExpired:
            raise Wrong(f"{os.path.basename(command[0])} {' '.join(command[1:3])} did not end")
        return done.returncode, done.stdout, done.stderr

    def compiles(self, *args):
        status, _, err = self.run([self.vow, *args], timeout=180)
        if status != 0:
            raise Wrong(f"vow {args[0]}: {first_line(err)}")

    def tests(self):
        """`hidden.vow` beside the files."""
        shutil.copy(os.path.join(self.hidden, "hidden.vow"), self.path("hidden.vow"))
        status, out, err = self.run([self.vow, "test", "hidden.vow", "--rerun"], timeout=180)
        if status != 0:
            failed = re.findall(rb"^FAIL .*?: (test\.\w+)", out + err, re.M)
            raise Wrong(", ".join(f.decode() for f in failed) + " failed" if failed else f"vow test: {first_line(err)}")

    def program(self, name):
        self.compiles("build", name + ".vow", "-o", name)
        return self.path(name)

    def prints(self, program, args, stdin, out, status, talks=False):
        """What it prints and its exit status; with `talks` it has to say something on standard error, too."""
        got = self.run([program, *args], stdin.encode())
        what = f"{os.path.basename(program)} {' '.join(args)}" + (f" < {stdin[:40]!r}" if stdin else "")
        if out is not None and got[1].decode(errors="replace") != out:
            raise Wrong(f"{what} prints {got[1].decode(errors='replace')[:120]!r}, not {out[:120]!r}")
        if got[0] != status:
            raise Wrong(f"{what} ends with {got[0]}, not {status}")
        if talks and not got[2].strip():
            raise Wrong(f"{what} says nothing on standard error")


def first_line(err):
    return err.decode(errors="replace").strip().split("\n")[0][:200]


def digits(t):
    t.tests()


def rle(t):
    t.tests()


def repair(t):
    t.prints(t.program("stock"), [], "", "total 12\nleast 2\n", 0)
    t.tests()


def brackets(t):
    p = t.program("brackets")
    for text, out in [
        ("", "ok"), ("fn f(a: [i64]) { g(a) }\n", "ok"), ("(", "open 1"), ("([{", "open 3"), (")", "wrong at 0"),
        ("(]", "wrong at 1"), ("a(b)c}", "wrong at 5"), ("([)]", "wrong at 2"), ("()(", "open 1"),
        ("(" * 5000 + ")" * 5000, "ok"), ("é)", "wrong at 2"),
    ]:
        t.prints(p, [], text, out + "\n", 0 if out == "ok" else 1)


def lower(t):
    with open(os.path.join(os.path.dirname(t.hidden), "given", "main.vow"), "rb") as f, open(t.path("main.vow"), "rb") as g:
        if f.read() != g.read():
            raise Wrong("main.vow was changed")
    t.prints(t.program("main"), [], "", "1: 2 after 0\n2: 2 after 0\n3: 5 after 6\n13: 13 after 19\n14: none after 32\n", 0)
    t.tests()


def words(t):
    p = t.program("words")
    with open(t.path("a.txt"), "w", encoding="utf-8") as f:
        f.write("The cat and the dog, and THE bird.\nIt's a dog's life; 3 cats\n")
    open(t.path("empty.txt"), "w").close()
    t.prints(p, ["a.txt", "3"], "", "3 the\n2 and\n2 dog\n", 0)
    t.prints(p, ["a.txt", "100"], "", "3 the\n2 and\n2 dog\n2 s\n1 a\n1 bird\n1 cat\n1 cats\n1 it\n1 life\n", 0)
    t.prints(p, ["a.txt", "0"], "", "", 0)
    t.prints(p, ["empty.txt", "5"], "", "", 0)
    t.prints(p, ["none.txt", "5"], "", "", 1, talks=True)
    for args in [[], ["a.txt"], ["a.txt", "x"], ["a.txt", "-1"], ["a.txt", "1", "2"]]:
        t.prints(p, args, "", "", 2, talks=True)


def adults(t):
    p = t.program("adults")
    person = lambda name, age, *tags: {"name": name, "age": age, "tags": list(tags)}
    line = lambda people: json.dumps(people, separators=(",", ":"), ensure_ascii=False) + "\n"
    a, b, c, d = person("Ada", 36, "math", "é"), person('Bo "b"', 17), person("Cy", 18), person("Di", 36, "x")
    t.prints(p, [], json.dumps([a, b, c, d]), line([c, a, d]), 0)
    t.prints(p, [], "[]", "[]\n", 0)
    t.prints(p, [], json.dumps([b], indent=2), "[]\n", 0)
    for wrong in ["", "{}", "[1]", '[{"name": "A", "tags": []}]', '[{"name": "A", "age": "9", "tags": []}]', "[" + json.dumps(a)]:
        t.prints(p, [], wrong, "", 1, talks=True)


def cache(t):
    t.tests()
    with open(t.path("cache.vow"), encoding="utf-8") as f:
        source = re.sub(r"//.*", "", f.read())
    if len(re.findall(r"\bneeds\b", source)) < 2 or "time.now()" in source:
        raise Wrong("the clock is not asked as a service")
    if not os.path.exists(t.path("tests.vow")):
        raise Wrong("there is no tests.vow")
    t.compiles("test", "tests.vow", "--rerun")


def sums(t):
    p = t.program("sums")
    names, out = [], ""
    for i in range(23):
        numbers = [k * (i - 5) for k in range(i * 40)]
        with open(t.path(f"n{i}.txt"), "w") as f:
            f.write("".join(f"{n}\n" for n in numbers) + ("\n" if i % 2 else ""))
        names.append(f"n{i}.txt")
        out += f"n{i}.txt: {sum(numbers)}\n"
    with open(t.path("bad.txt"), "w") as f:
        f.write("1\ntwo\n3\n")
    t.prints(p, names, "", out, 0)
    t.prints(p, ["bad.txt", "n6.txt", "none.txt"], "", f"bad.txt: error\nn6.txt: {sum(range(240))}\nnone.txt: error\n", 1)
    t.prints(p, [], "", "", 0)
    with open(t.path("sums.vow"), encoding="utf-8") as f:
        if not re.search(r"\b(spawn|par let|task\.\w+|par\.\w+)", re.sub(r"//.*", "", f.read())):
            raise Wrong("there are no threads")


def counter(t):
    t.compiles("build", "counter.vow", "--target", "web", "-o", "out")
    t.tests()


def notes(t):
    p = t.program("notes")
    with socket.socket() as s:
        s.bind(("127.0.0.1", 0))
        port = s.getsockname()[1]
    server = subprocess.Popen([p, str(port)], cwd=t.place, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    try:
        for _ in range(100):
            try:
                socket.create_connection(("127.0.0.1", port), 1).close()
                break
            except OSError:
                time.sleep(0.05)

        def ask(method, path, status, body=None, wanted=None):
            c = http.client.HTTPConnection("127.0.0.1", port, timeout=5)
            try:
                c.request(method, path, body)
                r = c.getresponse()
                text = r.read().decode(errors="replace")
            except (OSError, http.client.HTTPException) as e:
                raise Wrong(f"{method} {path}: {type(e).__name__}")
            finally:
                c.close()
            if r.status != status:
                raise Wrong(f"{method} {path} gives {r.status}, not {status}")
            if wanted is not None and text != wanted:
                raise Wrong(f"{method} {path} gives {text[:80]!r}, not {wanted!r}")

        ask("GET", "/notes", 200, wanted="")
        ask("GET", "/notes/tea", 404)
        ask("PUT", "/notes/tea", 201, "Earl Grey\n")
        ask("PUT", "/notes/tea", 200, "Assam")
        ask("PUT", "/notes/bread", 201, "")
        ask("GET", "/notes/tea", 200, wanted="Assam")
        ask("GET", "/notes/bread", 200, wanted="")
        ask("GET", "/notes", 200, wanted="bread\ntea\n")
        ask("DELETE", "/notes/tea", 204)
        ask("DELETE", "/notes/tea", 404)
        ask("GET", "/notes", 200, wanted="bread\n")
        ask("POST", "/notes/bread", 405, "x")
        ask("PUT", "/notes", 405, "x")
        ask("GET", "/", 404)
        ask("GET", "/other/tea", 404)
        if server.poll() is not None:
            raise Wrong("the server ended")
    finally:
        server.kill()
        server.wait()


def calc(t):
    p = t.program("calc")
    cases = [
        ("1 + 2 * 3", "7"), ("(1+2)*3", "9"), ("10 - 4 - 3", "3"), ("100 / 5 / 2", "10"), ("-7 / 2", "-3"), ("7 / -2", "-3"),
        ("-(2 + 3) * 2", "-10"), ("2 * -3", "-6"), ("8 / (4 - 4)", "error: division by zero"), ("1 / 0 +", "error: syntax"),
        ("", None), ("   ", None), ("42", "42"), ("  ( ( 5 ) ) ", "5"), ("(1", "error: syntax"), ("1 2", "error: syntax"),
        ("1 + * 2", "error: syntax"), ("abc", "error: syntax"), ("()", "error: syntax"), ("1)", "error: syntax"), ("0 / 5", "0"),
        ("9223372036854775807 - 1", "9223372036854775806"), ("2 - 3 * 4 + 6 / 4", "-9"),
    ]
    t.prints(p, [], "".join(c + "\n" for c, _ in cases), "".join(o + "\n" for _, o in cases if o is not None), 0)
    t.prints(p, [], "6 * 7", "42\n", 0)
    t.prints(p, [], "", "", 0)
    t.prints(p, [], "(" * 300 + "1" + ")" * 300 + "\n", "1\n", 0)


ALL = [digits, rle, repair, brackets, lower, words, adults, cache, sums, counter, notes, calc]
