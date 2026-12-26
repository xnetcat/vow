"""vmd against markdown-it-py and pandoc: the documents of this repository, one after the other, again and again. glow and cmark are not on this machine."""
import glob
import os


def tables(b):
    root = os.path.join(os.path.dirname(os.path.abspath(__file__)), "../..")

    def make(path):
        text = "\n\n".join(open(p, encoding="utf-8").read() for p in sorted(glob.glob(root + "/docs/*.md")))
        times = max(b.bytes(40_000_000) // len(text.encode()), 1)
        with open(path, "w", encoding="utf-8") as f:
            f.write((text + "\n\n") * times)

    doc = b.data("documents.md", make)
    render = "import sys\nfrom markdown_it import MarkdownIt\nsys.stdout.write(MarkdownIt('commonmark').enable(['table', 'strikethrough']).render(open(sys.argv[1], encoding='utf-8').read()))"
    yield f"A document of {os.path.getsize(doc) / 1e6:.1f} MB", [
        ("to HTML", {
            "vmd": [b.tool("vmd"), "--html", "--raw", doc],
            "pandoc": ["pandoc", "-f", "gfm", "-t", "html", "--no-highlight", doc],
            "markdown-it": ["python3", "-I", "-c", render, doc],
        }),
        ("for a terminal", {"vmd": [b.tool("vmd"), "--color=always", doc]}),
    ]
