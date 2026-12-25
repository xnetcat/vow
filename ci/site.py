#!/usr/bin/env python3
"""Builds the site twice, by two versions of its own generator, and checks what comes out: the same bytes both
times, every link and anchor leads somewhere, the HTML is well formed, each page is there as Markdown, the colours of the
programs are those of `vow lsp`, and, with a browser, that no page is wider than the screen, writes an error to
the console, or has text that is hard to read.

    cargo build --release -p vow-cli && python3 ci/site.py
    python3 ci/site.py --update       write site/messages.json and skills/vow/references/ again
    python3 ci/site.py --keep DIR     leave the finished site in DIR (it must not exist, or be a site)
    python3 ci/site.py --require node,browser   fail if the pages cannot be opened
    VOW=/path/to/vow python3 ci/site.py

Standard library only; Node and a Chromium (as crates/cli/tests/browser/cdp.mjs finds one) for the pages."""

import argparse
import contextlib
import functools
import html.parser
import http.server
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import threading
import time
import urllib.parse
from concurrent.futures import ThreadPoolExecutor

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
VOW = os.path.abspath(os.environ.get("VOW", os.path.join(ROOT, "target", "release", "vow")))
BUILD = os.path.join("site", "build.vow")
MESSAGES = os.path.join(ROOT, "site", "messages.json")
REFERENCES = os.path.join(ROOT, "skills", "vow", "references")
SAFETY = os.path.join(ROOT, "bench", "safety")
BASE = "https://xnetcat.github.io/vow/"
CODE = "https://github.com/xnetcat/vow/"
# Files of the site that are there only when site/play/build.py has put them there.
COMPILER = "compiler/"

failures = []


def fail(what):
    failures.append(what)
    print(f"FAIL {what}")


def read(*parts):
    with open(os.path.join(*parts), encoding="utf-8") as f:
        return f.read()


def files_of(top):
    """The files under `top`, by their paths from there."""
    return sorted(os.path.relpath(os.path.join(d, f), top).replace(os.sep, "/") for d, _, fs in os.walk(top) for f in fs)


# ----- What the generator cannot make itself: it starts no other programs -----


def documents():
    """The Markdown files that pages are made of."""
    return sorted(set(re.findall(r'"([^"#\s]+\.md)[#"]', read(ROOT, "site", "pages.toml"))))


def blocks(text, tag):
    found = re.findall(rf"^( *)```{tag}\n(.*?)^\1```", text, re.M | re.S)
    return [re.sub(rf"^{deep}", "", body, flags=re.M) for deep, body in found]


def shown(program):
    """A program as its page shows it: `press.shown` of site/press/body.vow."""
    lines = [l for l in program.split("\n") if not l.startswith(("// expect: ", "// prints: ", "// fails: "))]
    return "\n".join(lines).strip()


def message_of(program):
    """What `vow check` says about it, without the count at the end."""
    with tempfile.TemporaryDirectory(dir=scratch()) as d:
        with open(os.path.join(d, "prog.vow"), "w", encoding="utf-8") as f:
            f.write(program + "\n")
        done = subprocess.run([VOW, "check", "prog.vow"], cwd=d, capture_output=True, text=True, timeout=120)
    if done.returncode != 1:
        raise SystemExit(f"a wrong program of the documents is not wrong:\n{program}\n{done.stderr}")
    return re.sub(r"\n(more: .*\n)*\d+ error\(s\)\n(more: .*\n)*$", "", done.stderr).rstrip()


def scratch():
    d = os.path.join(ROOT, "target", "tmp")
    os.makedirs(d, exist_ok=True)
    return d


def safety():
    """The README of the safety comparison, with the table that its last results make."""
    results = json.loads(read(SAFETY, "results.json"))
    cases = [c for c in results["cases"] if c["kind"] == "table"]
    columns = list(dict.fromkeys(c["language"] for c in cases))
    lines = [["Mistake", *columns], ["---"] * (len(columns) + 1)]
    for name, mistake in results["mistakes"].items():
        found = {c["language"]: c["outcome"] for c in cases if c["mistake"] == name}
        lines.append([mistake["title"], *(found[c] for c in columns)])
    table = "".join(f"| {' | '.join(line)} |\n" for line in lines)
    return re.sub(r"(?m)(?:^\|.*\n)+", lambda _: table, read(SAFETY, "README.md"), count=1)


def messages():
    programs = dict.fromkeys(shown(p) for d in documents() for p in blocks(read(ROOT, d), "vow-error"))
    with ThreadPoolExecutor(3) as pool:
        said = list(pool.map(message_of, programs))
    return json.dumps([{"program": p, "message": m} for p, m in zip(programs, said)], indent=1, ensure_ascii=False) + "\n"


# ----- Building -----


def build(out, *options):
    started = time.monotonic()
    done = subprocess.run([VOW, "run", *options, BUILD, "--", out], cwd=ROOT, capture_output=True, text=True, timeout=600)
    took = time.monotonic() - started
    if done.returncode != 0:
        sys.stderr.write(done.stderr)
        fail(f"{BUILD} ended with {done.returncode}")
        return None
    if "axioms used" in done.stderr:
        fail(f"{BUILD} uses an axiom")
    print(f"built {' '.join(options) or 'optimised'} in {took:.1f} s: {done.stdout.strip().splitlines()[-1]}")
    return took


def compare(a, b, what):
    left, right = ([f for f in files_of(d) if not f.startswith(COMPILER)] for d in (a, b))
    for f in sorted(set(left) ^ set(right)):
        fail(f"{what}: only one of them has {f}")
    for f in sorted(set(left) & set(right)):
        with open(os.path.join(a, f), "rb") as x, open(os.path.join(b, f), "rb") as y:
            if x.read() != y.read():
                fail(f"{what}: {f} differs")


# ----- HTML, links, anchors -----

VOID = {"meta", "link", "br", "img", "input", "hr", "wbr", "source", "col"}
# What the browser closes by itself, and what therefore must not stand in it.
INLINE = {"p", "h1", "h2", "h3", "h4", "h5", "h6"}
BLOCK = INLINE | {"div", "ul", "ol", "table", "pre", "blockquote", "section", "article", "nav"}


class Page(html.parser.HTMLParser):
    """The links and anchors of a page, and what is wrong with its elements."""

    def __init__(self, text):
        super().__init__(convert_charrefs=True)
        self.open, self.wrong, self.ids, self.links, self.titles = [], [], [], [], 0
        self.feed(text)
        self.close()
        if self.open:
            self.wrong.append(f"`{self.open[-1]}` is not closed")
        for twice in sorted({i for i in self.ids if self.ids.count(i) > 1}):
            self.wrong.append(f"two elements have the id `{twice}`")

    def handle_starttag(self, tag, attributes):
        values = dict(attributes)
        if len(values) != len(attributes):
            self.wrong.append(f"an attribute of `{tag}` is there twice")
        if tag in BLOCK and self.open and self.open[-1] in INLINE:
            self.wrong.append(f"line {self.getpos()[0]}: `{tag}` in `{self.open[-1]}`")
        if tag == "a" and "a" in self.open:
            self.wrong.append(f"line {self.getpos()[0]}: a link in a link")
        self.titles += tag == "h1"
        self.ids += [values["id"]] if "id" in values else []
        self.links += [values[n] for n in ("href", "src") if values.get(n) is not None]
        if tag not in VOID:
            self.open.append(tag)

    def handle_startendtag(self, tag, attributes):
        self.handle_starttag(tag, attributes)
        if tag not in VOID:
            self.open.pop()

    def handle_endtag(self, tag):
        if not self.open or self.open[-1] != tag:
            self.wrong.append(f"line {self.getpos()[0]}: `</{tag}>` ends `{self.open[-1] if self.open else 'nothing'}`")
        if tag in self.open:
            while self.open.pop() != tag:
                pass


def prose(text):
    return re.sub(r"^ {0,3}(`{3,})[^\n]*\n.*?^ {0,3}\1`*[ \t]*$", "", text, flags=re.M | re.S)


def markdown_anchors(text):
    """As GitHub makes them, and the code where a heading begins with one."""
    found, seen = set(), {}
    for title in re.findall(r"^#{1,6} (.*)$", prose(text), re.M):
        code = re.match(r"E\d{4}\b", title)
        plain = re.sub(r"\[([^\]]*)\]\([^)]*\)", r"\1", title).replace("`", "").lower()
        slug = code[0] if code else re.sub(r"[^\w\- ]", "", plain).replace(" ", "-")
        n = seen.get(slug, 0)
        seen[slug] = n + 1
        found.add(f"{slug}-{n}" if n else slug)
    return found | set(re.findall(r"^\| `(E\d{4})`", text, re.M))


def markdown_links(text):
    text = re.sub(r"(`+)(?:.|\n)*?\1", "``", prose(text))
    return re.findall(r"\]\(<?([^)\s>]+)", text)


class Links:
    """Follows links between the files of the site, and into the repository."""

    def __init__(self, top):
        self.top, self.files = top, set(files_of(top))
        self.anchors = {}
        self.count = 0

    def learn(self, name, anchors):
        self.anchors[name] = set(anchors)

    def follow(self, here, link):
        """What is wrong with a link of the file `here`, or None."""
        self.count += 1
        if link.startswith("/"):
            return "begins with `/`, and the site is in a subdirectory"
        if link.startswith(CODE):
            place = re.fullmatch(r"(?:blob|tree)/main/([^#]*)(?:#.*)?", link[len(CODE):])
            if place and not os.path.exists(os.path.join(ROOT, urllib.parse.unquote(place[1]))):
                return "is not in the repository"
            return None
        if link.startswith(BASE):
            link = link[len(BASE):] or "./"
            here = "index.html"
        if re.match(r"[a-z][a-z0-9+.-]*:", link):
            return None
        path, _, anchor = link.partition("#")
        to = os.path.normpath(os.path.join(os.path.dirname(here), urllib.parse.unquote(path))) if path else here
        to = "" if to == "." else to
        if to.startswith(".."):
            return "leaves the site"
        if path.endswith("/") or os.path.isdir(os.path.join(self.top, to)):
            to = os.path.join(to, "index.html")
        if to.startswith(COMPILER):
            return None
        if to not in self.files:
            return "leads nowhere"
        if anchor and urllib.parse.unquote(anchor) not in self.anchors.get(to, ()):
            return "names an anchor that is not there"
        return None


def check_files(top):
    links = Links(top)
    pages, texts = {}, {}
    for f in links.files:
        if f.endswith(".html"):
            pages[f] = Page(read(top, f))
            links.learn(f, pages[f].ids)
        elif f.endswith((".md", ".txt")):
            texts[f] = read(top, f)
            links.learn(f, markdown_anchors(texts[f]))
    # Each example of the playground has an address there.
    links.learn("play/index.html", {*pages["play/index.html"].ids, *(f"x={e['id']}" for e in json.loads(read(top, "data/examples.json")))})
    for f, page in sorted(pages.items()):
        for why in page.wrong:
            fail(f"{f}: {why}")
        if "og:image" not in read(top, f) and f != "404.html" and not f.startswith(COMPILER):
            fail(f"{f}: has no picture for links from elsewhere")
        if page.titles != 1 and f.startswith("docs/"):
            fail(f"{f}: {page.titles} elements `h1`")
        # The text itself may be about `{{`, which is a brace in a `$"..{e}.."`.
        if re.search(r"\{\{\w+\}\}", re.sub(r"<pre>.*?</pre>", "", read(top, f), flags=re.S)):
            fail(f"{f}: a place of the template is not filled in")
        for link in page.links:
            if why := links.follow(f, link):
                fail(f"{f}: the link {link} {why}")
        if f.startswith("docs/") and f[:-5] + ".md" not in links.files:
            fail(f"{f}: the page is not there as Markdown")
    for f, text in sorted(texts.items()):
        # What llms-full.txt has are the pages, whose links are relative to docs/.
        here = "docs/index.md" if f == "llms-full.txt" else f
        for link in markdown_links(text):
            if link.startswith("#") and f == "llms-full.txt":
                continue
            if why := links.follow(here, link):
                fail(f"{f}: the link {link} {why}")
    # What a script loads is next to it, or it finds it by its own address.
    for f in sorted(f for f in links.files if f.endswith(".js") and not f.startswith(COMPILER)):
        for link in re.findall(r"""(?:\bfrom |^import |\bimport\(|\bnew URL\()"(\.[^"]*)\"""", read(top, f), re.M):
            if why := links.follow(f, link):
                fail(f"{f}: loads {link}, which {why}")
    for entry in json.loads(read(top, "docs/index.json")):
        if why := links.follow("docs/index.html", entry["url"]):
            fail(f"docs/index.json: {entry['name']}: {entry['url']} {why}")
    places = re.findall(r"<loc>(.*?)</loc>", read(top, "sitemap.xml"))
    for place in places:
        if why := links.follow("index.html", place):
            fail(f"sitemap.xml: {place} {why}")
    listed = {p[len(BASE):] for p in places}
    for f in pages:
        if f.startswith("docs/") and f != "docs/index.html" and f not in listed:
            fail(f"sitemap.xml: {f} is missing")
    skill = texts["skills/vow/SKILL.md"]
    for f in links.files:
        if f.startswith("skills/vow/references/") and f"({f[len('skills/vow/'):]})" not in skill:
            fail(f"skills/vow/SKILL.md does not say when to read {f}")
    # Its program is wrong as it says, and right with the repair that it names.
    program, said = re.search(r"```vow-error\n(.*?)```\s+```\n(.*?)```", texts["llms.txt"], re.S).groups()
    if message_of(program) != said.strip():
        fail(f"llms.txt does not show what `vow check` says:\n{message_of(program)}")
    with tempfile.TemporaryDirectory(dir=scratch()) as d:
        with open(os.path.join(d, "prog.vow"), "w", encoding="utf-8") as f:
            f.write(program.replace("i <= 8", "i < 8"))
        if subprocess.run([VOW, "check", "prog.vow"], cwd=d, capture_output=True, timeout=120).returncode != 0:
            fail("llms.txt: the repaired program does not compile")
    if (size := len(texts["llms.txt"].encode())) >= 4096:
        fail(f"llms.txt has {size} bytes; it is meant to be read at once")
    print(f"{len(pages)} pages, {len(texts)} texts, {links.count} links")


# ----- Colours of programs -----

KINDS = {"comment": "c", "string": "s", "keyword": "k", "type": "t", "enumMember": "t", "number": "n", "function": "p"}


def real_colours(programs):
    """What `vow lsp` says about each program: `{place: (kind, word)}`."""
    p = subprocess.Popen([VOW, "lsp"], stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL)

    def send(**m):
        body = json.dumps({"jsonrpc": "2.0", **m}).encode()
        p.stdin.write(b"Content-Length: %d\r\n\r\n" % len(body) + body)
        p.stdin.flush()

    def answer(number):
        while True:
            size = 0
            while line := p.stdout.readline().strip():
                if line.lower().startswith(b"content-length:"):
                    size = int(line.split(b":")[1])
            if not size:
                raise SystemExit("vow lsp ended early")
            m = json.loads(p.stdout.read(size))
            if m.get("id") == number and "method" not in m:
                return m["result"]
            if "id" in m and "method" in m:
                send(id=m["id"], result=None)

    where = "file://" + scratch()
    tokens = {"requests": {"full": True}, "tokenTypes": [], "tokenModifiers": [], "formats": ["relative"]}
    send(id=1, method="initialize", params={"processId": None, "rootUri": where, "capabilities": {"textDocument": {"semanticTokens": tokens}}})
    legend = answer(1)["capabilities"]["semanticTokensProvider"]["legend"]["tokenTypes"]
    send(method="initialized", params={})
    found = []
    for i, text in enumerate(programs):
        uri = f"{where}/shown{i}.vow"
        send(method="textDocument/didOpen", params={"textDocument": {"uri": uri, "languageId": "vow", "version": 1, "text": text}})
        send(id=2 + i, method="textDocument/semanticTokens/full", params={"textDocument": {"uri": uri}})
        data = answer(2 + i)["data"]
        send(method="textDocument/didClose", params={"textDocument": {"uri": uri}})
        starts = [0]
        for line in text.split("\n"):
            starts.append(starts[-1] + len(line.encode("utf-16-le")) // 2 + 1)
        wide, line, col, all_of = text.encode("utf-16-le"), 0, 0, {}
        for k in range(0, len(data), 5):
            down, right, size, kind, _ = data[k:k + 5]
            line, col = line + down, right if down else col + right
            at = starts[line] + col
            if legend[kind] in KINDS:
                all_of[at] = (KINDS[legend[kind]], wide[2 * at:2 * (at + size)].decode("utf-16-le"))
        found.append(all_of)
    p.kill()
    return found


def check_colours(top):
    """The painter of the site only looks at the words. It must agree with the compiler on nearly all of them."""
    shown_in, programs, painted = [], [], []
    for f in files_of(top):
        if not (f.startswith("docs/") and f.endswith(".html")):
            continue
        # What is there to copy is for a shell, not Vow.
        for block in re.findall(r'<div class="program" data-use="(?!copy")[^>]*><pre>(.*?)</pre>', read(top, f), re.S):
            text, words = "", {}
            for kind, word, plain in re.findall(r'<span class="t-(.)">(.*?)</span>|([^<]+)', block, re.S):
                word = html.unescape(word or plain)
                if kind:
                    words[len(text.encode("utf-16-le")) // 2] = (kind, word)
                text += word
            shown_in.append(f)
            programs.append(text)
            painted.append(words)
    wrong = total = 0
    for f, text, mine, real in zip(shown_in, programs, painted, real_colours(programs)):
        total += len(real)
        for at, word in real.items():
            if mine.get(at) != word:
                wrong += 1
                if os.environ.get("SITE_COLOURS"):
                    line = text.encode("utf-16-le")[:2 * at].decode("utf-16-le").count("\n")
                    print(f"{f}: {word} is painted as {mine.get(at)} in: {text.split(chr(10))[line].strip()}")
    print(f"{len(programs)} programs, {total} coloured words, {wrong} coloured differently by `vow lsp`")
    if wrong * 100 > total:
        fail("site/press/paint.vow disagrees with `vow lsp` about more than one word in a hundred; SITE_COLOURS=1 shows them")


# ----- The pages in a browser -----


class Server(http.server.SimpleHTTPRequestHandler):
    """Serves the site as GitHub Pages does: under /vow/, with 404.html for what is not there."""

    def log_message(self, *args):
        pass

    def copyfile(self, source, outputfile):
        # A page that is left does not wait for the rest of its files.
        with contextlib.suppress(BrokenPipeError, ConnectionResetError):
            super().copyfile(source, outputfile)

    def translate_path(self, path):
        return super().translate_path(path[4:] if path.startswith("/vow/") else "/not-in-the-site")

    def send_error(self, code, message=None, explain=None):
        # Its links are whole addresses, which here mean this server.
        here = "http://127.0.0.1:%d/vow/" % self.server.server_address[1]
        body = read(self.directory, "404.html").replace(BASE, here).encode()
        self.send_response(code)
        self.send_header("Content-Type", "text/html; charset=utf-8")
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()
        self.wfile.write(body)


def check_in_browser(top, server, shots):
    pages = ["", "play/"] + ["docs/"] + [f for f in files_of(top) if f.startswith("docs/") and f.endswith(".html") and f != "docs/index.html"]
    address = f"http://127.0.0.1:{server.server_address[1]}/vow/"
    command = ["node", os.path.join(ROOT, "ci", "site.mjs"), address, *(["--shots", shots] if shots else [])]
    # Each thing that is wrong is written at once to its standard error, so that there is something to see if it does not end.
    live = {**os.environ, "SITE_LIVE": "1"}
    try:
        done = subprocess.run(command, input=json.dumps(pages + ["docs/no/such/page.html"]), capture_output=True, text=True, timeout=900, env=live)
    except subprocess.TimeoutExpired as e:
        sys.stderr.write((e.stderr or b"").decode(errors="replace"))
        fail("ci/site.mjs did not end")
        return
    sys.stdout.write(done.stdout)
    if done.returncode not in (0, 1):
        sys.stderr.write(done.stderr)
        fail("ci/site.mjs did not get through")
    failures.extend(l[5:] for l in done.stdout.splitlines() if l.startswith("FAIL "))


def has_browser():
    find = "import { findBrowser } from './crates/cli/tests/browser/cdp.mjs'; process.exit(findBrowser() ? 0 : 1)"
    return subprocess.run(["node", "--input-type=module", "-e", find], cwd=ROOT, capture_output=True).returncode == 0


def check_pages(top, needed, shots):
    if shutil.which("node") and has_browser():
        with http.server.ThreadingHTTPServer(("127.0.0.1", 0), functools.partial(Server, directory=top)) as server:
            threading.Thread(target=server.serve_forever, daemon=True).start()
            check_in_browser(top, server, shots)
            server.shutdown()
    elif needed:
        fail("no Node, or no browser: the pages were not opened")
    else:
        print("no Node, or no browser: the pages were not opened")


# ----- All of it -----


def update():
    safety_text = safety()
    with open(MESSAGES, "w", encoding="utf-8") as f:
        f.write(messages())
    with open(os.path.join(SAFETY, "README.md"), "w", encoding="utf-8") as f:
        f.write(safety_text)
    with tempfile.TemporaryDirectory(dir=scratch()) as d:
        out = os.path.join(d, "site")
        if build(out, "--no-opt") is None:
            return 1
        shutil.rmtree(REFERENCES, ignore_errors=True)
        shutil.copytree(os.path.join(out, "skills", "vow", "references"), REFERENCES)
    print("wrote site/messages.json, skills/vow/references/ and the table in bench/safety/README.md")
    return 0


def main():
    p = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    p.add_argument("--update", action="store_true", help="write what is made from the documents and kept in the repository")
    p.add_argument("--keep", metavar="DIR", help="build into DIR and leave it there")
    p.add_argument("--require", default="", help="tools without which the check fails: node, browser")
    p.add_argument("--shots", metavar="DIR", help="write a picture of each page into DIR")
    a = p.parse_args()
    if not os.path.exists(VOW):
        raise SystemExit(f"{VOW} is not there: cargo build --release -p vow-cli")
    if a.update:
        return update()
    needed = [t for t in a.require.split(",") if t]
    with tempfile.TemporaryDirectory(dir=scratch()) as d, ThreadPoolExecutor(4) as pool:
        top, second = os.path.abspath(a.keep) if a.keep else os.path.join(d, "vow"), os.path.join(d, "second")
        if os.path.isdir(top) and os.listdir(top) not in ([], ["compiler"]) and not os.path.exists(os.path.join(top, "docs", "index.json")):
            raise SystemExit(f"{top} is there and not a site")
        # The pages differ when programs can be run on them, which the generator sees by this file.
        play = os.path.join("compiler", "play.js")
        if os.path.exists(os.path.join(top, play)):
            os.makedirs(os.path.join(second, "compiler"))
            shutil.copy(os.path.join(top, play), os.path.join(second, play))
        fresh = pool.submit(messages)
        tests = pool.submit(subprocess.run, [VOW, "test", os.path.join("site", "tests.vow")], cwd=ROOT, capture_output=True, text=True, timeout=600)
        # By optimised code, and by code that is not.
        built = [pool.submit(build, top), pool.submit(build, second, "--no-opt")]
        if None in [b.result() for b in built]:
            return 1
        if tests.result().returncode != 0:
            print(tests.result().stdout + tests.result().stderr)
            fail("site/tests.vow")
        if fresh.result() != read(MESSAGES):
            fail("site/messages.json is out of date: python3 ci/site.py --update")
        if safety() != read(SAFETY, "README.md"):
            fail("the table in bench/safety/README.md is out of date: python3 ci/site.py --update")
        compare(top, second, "two builds")
        compare(os.path.join(top, "skills", "vow", "references"), REFERENCES, "skills/vow/references/ is out of date (--update)")
        for check in [pool.submit(check_files, top), pool.submit(check_colours, top), pool.submit(check_pages, top, needed, a.shots)]:
            check.result()
    print(f"{len(failures)} failures" if failures else "the site is right")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
