#!/usr/bin/env python3
"""Runs std/md.vow over the examples of CommonMark 0.31.2 and of GitHub's dialect.

    python3 ci/md_spec.py PROGRAM [--show N]

PROGRAM is crates/cli/tests/std/peer/md.vow, built. The specifications are fetched once into target/spec/ and not kept in the
repository: they are under CC-BY-SA 4.0 (John MacFarlane, CommonMark; GitHub, for its additions), other than the code here.
Every example that comes out in another way has to be in KNOWN, with the reason."""
import json
import os
import re
import subprocess
import sys
import urllib.request

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
KEEP = os.path.join(ROOT, "target", "spec")
GFM = "https://raw.githubusercontent.com/github/cmark-gfm/7fe8904ee31fa24b772ae565c4908b1394850de6/test/"
SOURCES = {
    "commonmark.json": "https://spec.commonmark.org/0.31.2/spec.json",
    "gfm.txt": GFM + "spec.txt",
    "extensions.txt": GFM + "extensions.txt",
}
BOXES = "cmark-gfm writes `<input type=\"checkbox\" ..>`; this example has the attributes in another order and no `/`"
STRONG = "cmark-gfm drops a `<strong>` inside of another; CommonMark, which has the same example, keeps it"
FILTER = "std/md.vow lets all HTML through or none, not all but nine elements"
NOTES = "footnotes are not read"
KNOWN = {
    "gfm": {279: BOXES, 280: BOXES, **{n: STRONG for n in (398, 426, 434, 435, 436, 473, 474, 475, 477)}, 652: FILTER},
    "extensions": {
        19: "addresses with `xmpp:` are not found",
        20: "the example has no answer, it must only not crash",
        22: FILTER, 23: NOTES, 24: NOTES, 25: NOTES,
    },
}


def fetched(name):
    path = os.path.join(KEEP, name)
    if not os.path.exists(path):
        os.makedirs(KEEP, exist_ok=True)
        with urllib.request.urlopen(SOURCES[name], timeout=60) as r:
            data = r.read()
        with open(path, "wb") as f:
            f.write(data)
    with open(path, encoding="utf-8") as f:
        return f.read()


def examples(text):
    """(markdown, html, words after `example`, section) of a specification as text."""
    section = ""
    out = []
    for m in re.finditer(r"^`{32} example([^\n]*)\n(.*?)^\.\n(.*?)^`{32}$|^#{1,6} +([^\n]*)$", text, re.M | re.S):
        if m[4]:
            section = m[4]
        else:
            out.append((m[2].replace("→", "\t"), m[3].replace("→", "\t"), m[1].split(), section))
    return out


def main():
    show = int(sys.argv[3]) if len(sys.argv) > 3 else 5
    suites = {"commonmark": [("plain", e["markdown"], e["html"], e["section"]) for e in json.loads(fetched("commonmark.json"))]}
    for name in ("gfm", "extensions"):
        suites[name] = [("github" if words or name == "extensions" else "plain", md, html, section)
                        for md, html, words, section in examples(fetched(name + ".txt"))]
    failed = False
    for name, cases in suites.items():
        lines = "".join(f"{op} {md.encode().hex() or '-'} -\n" for op, md, _, _ in cases)
        got = subprocess.run([sys.argv[1]], input=lines, capture_output=True, text=True, timeout=60, check=True).stdout.split("\n")
        wrong = [i for i, c in enumerate(cases) if bytes.fromhex(got[i]).decode() != c[2]]
        known = KNOWN.get(name, {})
        print(f"{name}: {len(cases) - len(wrong)} of {len(cases)} as written; {sum(i + 1 in known for i in wrong)} known differences")
        new = [i for i in wrong if i + 1 not in known]
        for i in new[:show]:
            _, md, html, section = cases[i]
            print(f"  {name} {i + 1} ({section}): {md!r}\n    want {html!r}\n    got  {bytes.fromhex(got[i]).decode()!r}")
        gone = [i for i in known if i - 1 not in wrong]
        if gone:
            print(f"  as written, though KNOWN has them: {gone}")
        failed |= bool(new or gone)
    sys.exit(1 if failed else 0)


main()
