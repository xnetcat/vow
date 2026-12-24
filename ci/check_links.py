#!/usr/bin/env python3
"""Checks the relative links of every Markdown file that Git tracks or would add: the file
must be there, and the anchor must be a heading of it, named as GitHub names headings.
Addresses with a scheme (https:, mailto:) are not opened. Standard library only.

    python3 ci/check_links.py             check the repository
    python3 ci/check_links.py --self-test check the checker"""

import os
import re
import subprocess
import sys
import tempfile
import urllib.parse

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def prose(text):
    """The text without fenced code blocks, so that what stands in them is not a link."""
    out, fence = [], None
    for line in text.split("\n"):
        mark = re.match(r" {0,3}(`{3,}|~{3,})", line)
        if fence:
            if mark and mark[1][0] == fence[0] and len(mark[1]) >= len(fence):
                fence = None
            out.append("")
        elif mark:
            fence = mark[1]
            out.append("")
        else:
            out.append(line)
    return out


def anchors(text):
    """The anchors of the headings, as GitHub makes them, and of explicit `<a name>`s."""
    found, seen = set(), {}
    for line in prose(text):
        heading = re.match(r" {0,3}#{1,6}\s+(.*?)\s*#*\s*$", line)
        if heading:
            title = re.sub(r"!?\[([^\]]*)\]\([^)]*\)", r"\1", heading[1])
            title = title.replace("`", "")
            slug = re.sub(r"[^\w\- ]", "", title.strip().lower()).replace(" ", "-")
            count = seen.get(slug, 0)
            seen[slug] = count + 1
            found.add(slug if count == 0 else f"{slug}-{count}")
        found.update(re.findall(r"<a\s+(?:name|id)=[\"']([^\"']+)", line))
    return found


def links(text):
    """(line, target) of every inline link, image and reference definition."""
    for number, line in enumerate(prose(text), 1):
        line = re.sub(r"(`+).*?\1", "code", line)
        for match in re.finditer(r"\]\(\s*<?([^()<>\s]*(?:\([^()]*\)[^()<>\s]*)*)>?(?:\s+\"[^\"]*\")?\s*\)", line):
            yield number, match[1]
        definition = re.match(r" {0,3}\[[^\]]+\]:\s+<?([^\s>]+)", line)
        if definition:
            yield number, definition[1]


def read(path):
    with open(path, encoding="utf-8") as f:
        return f.read()


def check(root, files):
    broken, count = [], 0
    for name in files:
        path = os.path.join(root, name)
        for line, target in links(read(path)):
            if re.match(r"[a-zA-Z][a-zA-Z0-9+.\-]*:|//", target):
                continue
            count += 1
            where, _, anchor = target.partition("#")
            where = urllib.parse.unquote(where)
            if where.startswith("/"):
                broken.append(f"{name}:{line}: {target}: a link that starts with / does not work in a repository")
                continue
            to = os.path.normpath(os.path.join(os.path.dirname(path), where)) if where else path
            if not (to + os.sep).startswith(os.path.normpath(root) + os.sep):
                broken.append(f"{name}:{line}: {target}: points outside the repository")
            elif not os.path.exists(to):
                broken.append(f"{name}:{line}: {target}: no such file")
            elif anchor and to.endswith(".md") and urllib.parse.unquote(anchor) not in anchors(read(to)):
                broken.append(f"{name}:{line}: {target}: no heading with this anchor")
    return broken, count


def markdown_files(root):
    out = subprocess.check_output(
        ["git", "ls-files", "-z", "--cached", "--others", "--exclude-standard", "--", "*.md"], cwd=root)
    return sorted(f for f in out.decode().split("\0") if f and os.path.exists(os.path.join(root, f)))


def self_test():
    with tempfile.TemporaryDirectory() as tmp:
        with open(os.path.join(tmp, "a.md"), "w") as f:
            f.write("# The `x.y` of it: 2, again\n## Twice\n## Twice\n")
        with open(os.path.join(tmp, "b.md"), "w") as f:
            f.write("[ok](a.md#the-xy-of-it-2-again) [ok](a.md#twice-1) [ok](<a.md>) [web](https://example.invalid/x)\n"
                    "`[not](a.link)`\n```\n[not](one/either)\n```\n"
                    "[bad](a.md#twice-2) [bad](c.md) [bad](../x.md) [bad](/a.md)\n[ref]: missing.md\n")
        broken, count = check(tmp, ["b.md"])
        assert count == 8, (count, broken)
        assert [b.split(": ")[1] for b in broken] == ["a.md#twice-2", "c.md", "../x.md", "/a.md", "missing.md"], broken
    print("self-test passed")


def main():
    if sys.argv[1:] == ["--self-test"]:
        self_test()
        return 0
    files = markdown_files(ROOT)
    broken, count = check(ROOT, files)
    for line in broken:
        print(line)
    print(f"{count} relative links in {len(files)} Markdown files, {len(broken)} broken")
    return 1 if broken else 0


if __name__ == "__main__":
    sys.exit(main())
