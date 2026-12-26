"""Writes docs/COMPARE.md from results/*.json and features.toml. No number and no answer of the page is typed by hand; what is written
here are the sentences around them and the causes of losses, as far as somebody has found them."""

import json
import os

import common
import features
from mistakes import BEFORE, COLUMNS, NONE, REPORTED, RIGHT, STOPPED

PAGE = os.path.join(common.ROOT, "docs", "COMPARE.md")
NAMES = {"vow": "Vow", "blood": "Blood", "c": "C", "c-O3": "C", "c-O3-native": "C, this processor", "c-sanitized": "C, sanitizers", "rust": "Rust", "python": "Python", "rattle": "Rattle",
         "vgrep": "vgrep (Vow)", "bgrep": "bgrep (Blood)", "ripgrep": "ripgrep (Rust)", "vjq": "vjq (Vow)", "bjq": "bjq (Blood)", "jq": "jq (C)"}
LEAST = 1.10  # a difference below it is not called a loss

# Why Vow is behind, by the row's name or its first word. Only what somebody has seen in the code or measured.
CAUSES = {
    "sha256": "it does not use the SHA instructions of the processor",
    "base64": "`std/encoding.vow` uses no vector instructions",
    "numbers": "`sort.vec` compares and exchanges; Blood has a sort of its own for numbers",
    "regex": "each text is read twice, first from its end",
    "deque": "two vectors back to back, not a ring",
    "maps": "keys and values lie apart from the index, so a lookup reads memory twice",
    "saxpy": "four numbers at a time and only where AVX2 is found; the others build for the processor",
    "mandelbrot": "as `saxpy`",
    "nothing changed": "every declaration is read, elaborated and hashed again before its proof is found in the cache, and `build` writes the program again",
    "one number changed": "as when nothing changed",
}


def cause(*names):
    for name in names:
        for key in (name, name.split(" ")[0]):
            if key in CAUSES:
                return CAUSES[key]
    return ""


def times(x):
    return f"{x:.1f}" if x >= 9.95 else f"{x:.2f}"


def table(head, rows, left=1):
    lines = ["| " + " | ".join(head) + " |", "|" + "|".join(["---"] * left + ["---:"] * (len(head) - left)) + "|"]
    return "\n".join(lines + ["| " + " | ".join(r) + " |" for r in rows]) + "\n"


def size_of(n):
    for unit, scale in (("GB", 1e9), ("MB", 1e6), ("KB", 1e3)):
        if n >= scale:
            return f"{n / scale:.{0 if n / scale >= 100 else 1}f} {unit}"
    return f"{n} bytes"


def version(name, found):
    if name == "node":
        return "Node " + found.lstrip("v")
    # What stands in brackets are commits and packages of a distribution.
    return found.split(" (")[0].replace("Ubuntu clang version", "clang")


class Page:
    def __init__(self):
        self.data = {p: common.load(p) for p in ("programs", "library", "tools", "compiling", "size", "safety", "features")}
        self.losses = []  # (times the best, group, what, who is best, the ratio in instructions or None, cause)
        self.wins = 0
        self.compared = 0

    def compare(self, group, what, values, instructions=None, why=""):
        """Keeps what Vow loses by. `values`: {language: number}, less is better."""
        others = {k: v for k, v in values.items() if k not in ("vow", "vgrep", "vjq") and v}
        mine = next((v for k, v in values.items() if k in ("vow", "vgrep", "vjq")), None)
        if not others or not mine:
            return
        best = min(others, key=others.get)
        ratio = mine / others[best]
        self.compared += 1
        self.wins += ratio < 1 / 1.05
        if ratio >= LEAST:
            more = None
            if instructions:
                own = next(v for k, v in instructions.items() if k in ("vow", "vgrep", "vjq"))
                more = own / instructions[best]
            self.losses.append((ratio, group, what, best, more, why))

    # ----- Tables of numbers. In all of them Vow is 1 and the others are in relation to it.

    def measured(self, rows, columns, key):
        """rows: [(name, {language: sample})]."""
        out = []
        for name, by in rows:
            own = by[columns[0]][key]
            unit = f"{own / 1e9:.2f}" if key != "rss_kb" else f"{own / 1000:.1f}"
            out.append([name, unit] + [times(by[c][key] / own) if c in by and by[c].get(key) else "" for c in columns[1:]])
        return out

    def programs(self):
        d = self.data["programs"]
        if not d:
            return ""
        columns = ["vow", "blood", "c-O3", "c-O3-native", "rust", "python"]
        rows = [(f"`{app}`", by) for app, by in d["results"].items()]
        for app, by in d["results"].items():
            native = {k: v for k, v in by.items() if k != "python"}
            self.compare("Programs", f"`{app}`", {k: v["cycles"] for k, v in native.items()}, {k: v["instructions"] for k, v in native.items()}, cause(app))
            if by["vow"]["rss_kb"] > 4000:
                self.compare("Memory", f"`{app}`, peak of memory", {k: v["rss_kb"] for k, v in native.items()})
        head = lambda unit: ["Program", "Vow, " + unit] + [NAMES[c] for c in columns[1:]]
        out = ["## Programs\n", "The 17 programs of [bench/apps](../bench/README.md), each written by hand in every language, with the same output. Vow and Blood are built as their compilers do it",
               "by themselves (Blood for processors with AVX2, Vow for all, with a look at the start whether there is AVX2), C with `clang -O3`, Rust with `-C opt-level=3`.", "",
               "Processor cycles. The first column of numbers is Vow's in thousands of millions, the others are how many times as many the same program takes:", "",
               table(head("10⁹ cycles"), self.measured(rows, columns, "cycles")), "Instructions, which do not depend on what else the machine did:", "",
               table(head("10⁹ instructions"), self.measured(rows, columns, "instructions")), "Peak of memory:", "", table(head("MB"), self.measured(rows, columns, "rss_kb"))]
        built = [[f"`{app}`"] + [f"{by[c]['compile_cpu_s']:.2f} s, {size_of(by[c].get('stripped_bytes') or by[c].get('binary_bytes'))}" if c in by and by[c].get("compile_cpu_s") else "" for c in ("vow", "blood", "c-O3", "rust")]
                 for app, by in d["results"].items()]
        out += ["Processor time to compile, and the size of the program without symbols:", "", table(["Program", "Vow", "Blood", "C", "Rust"], built)]
        return "\n".join(out)

    def library(self):
        d = self.data["library"]
        if not d:
            return ""
        columns = ["vow", "blood", "rust", "c", "python"]
        for name, row in d["results"].items():
            by = {k: v for k, v in row["by"].items() if k != "python"}
            self.compare("Library", row["what"], {k: v["cycles"] for k, v in by.items()}, {k: v["instructions"] for k, v in by.items()}, cause(name))
        rows = [(row["what"].replace("|", "\\|"), row["by"]) for row in d["results"].values()]
        crates = ", ".join(f"`{k}` {v}" for k, v in d["crates"].items())
        return "\n".join(["## The library\n", "The same work with what comes with each language. Rust has little of it in its own library, so it uses what most programs take:", crates + ".", "",
                          "Cycles, as above:", "", table(["Work", "Vow, 10⁹ cycles"] + [NAMES[c] for c in columns[1:]], self.measured(rows, columns, "cycles"))])

    def tools(self):
        d = self.data["tools"]
        if not d:
            return ""
        out = ["## Tools\n", f"A search through the headers of Linux (`{d['tree']}`) and a filter for 30 MB of JSON, against the tools that everybody uses and those that Blood has. "
               "All print the same. Cycles of all threads together, as above, without what the system does to open and read the files:", ""]
        for kind, columns in (("grep", ["vgrep", "bgrep", "ripgrep"]), ("jq", ["vjq", "bjq", "jq"])):
            rows = []
            for r in d["results"]:
                if r["kind"] == kind:
                    self.compare("Tools", f"{columns[0]} `{r['what']}`", {k: v["cycles"] for k, v in r["by"].items()}, {k: v["instructions"] for k, v in r["by"].items()})
                    rows.append((f"`{r['what']}`".replace("|", "\\|"), r["by"]))
            out.append(table(["Arguments", f"{NAMES[columns[0]]}, 10⁹ cycles"] + [NAMES[c] for c in columns[1:]], self.measured(rows, columns, "cycles")))
        different = [f"{k} for `{r['what']}`" for r in d["results"] for k, v in r["by"].items() if not v["same_output"]]
        if different:
            out[1] = out[1].replace("All print the same. ", f"Something else is printed by {', '.join(different)}. ")
        return "\n".join(out)

    def compiling(self):
        d = self.data["compiling"]
        if not d:
            return ""
        rows = []
        for kind in ("check", "build", "build, not optimised"):
            for when in ("from nothing", "nothing changed", "one number changed"):
                by = {l: e["steps"][kind][when] for l, e in d["results"].items() if kind in e["steps"]}
                self.compare("Compiler", f"{kind}, {when}", {k: v["wall_s"] for k, v in by.items() if k != "python"}, None, cause(when))
                rows.append([f"{kind}, {when}"] + [f"{by[l]['wall_s']:.2f} ({by[l]['cpu_s']:.2f})" if l in by else "" for l in ("vow", "blood", "rust", "c")])
        lines = ", ".join(f"{NAMES[l]} {e['lines']:,}" for l, e in d["results"].items() if l != "python")
        return "\n".join(["## Compilers\n", f"One program of {d['modules']} files with {d['functions']:,} functions, written by a script in each language ({lines} lines). Seconds, and in brackets the time of all "
                          "processors together. A check of Vow includes the proofs and the second checker; a check of C is `-fsyntax-only`. Vow has no build without optimisation that is meant to be faster.", "",
                          table(["What", "Vow", "Blood", "Rust", "C"], rows)])

    def sizes(self):
        d = self.data["size"]
        if not d:
            return ""
        r = d["results"]
        self.compare("Size", "a program that says hello", {k: v["bytes"] for k, v in r["hello"].items()})
        self.compare("Size", "`sieve` as WebAssembly, packed", {k: v["gzip"] for k, v in r["wasm"].items() if "gzip" in v})
        self.compare("Size", "the compiler", {k: v["bytes"] for k, v in r["toolchain"].items()})
        rows = [["Hello, world"] + [f"{r['hello'][l]['bytes']:,}" if l in r["hello"] else "" for l in ("vow", "blood", "rust", "c")],
                ["`sieve` as WebAssembly"] + [f"{r['wasm'][l]['bytes']:,}" if "bytes" in r["wasm"].get(l, {}) else "" for l in ("vow", "blood", "rust", "c")],
                ["the same with gzip"] + [f"{r['wasm'][l]['gzip']:,}" if "gzip" in r["wasm"].get(l, {}) else "" for l in ("vow", "blood", "rust", "c")]]
        chain = "; ".join(f"{NAMES[l]} {size_of(v['bytes'])}, needs {v['needs']}" for l, v in r["toolchain"].items())
        return "\n".join(["## Size\n", "Bytes, without symbols:", "", table(["What", "Vow", "Blood", "Rust", "C"], rows), f"The compiler with its library: {chain}.\n"])

    # ----- Mistakes, features, agents

    def safety(self):
        d = self.data["safety"]
        if not d:
            return ""
        languages = [c for c in COLUMNS if any(c in by for by in d["results"].values())]
        rows = [[d["mistakes"][m]] + [by[c]["outcome"] + (", a warning" if by[c].get("warning") else "") if c in by else "" for c in languages] for m, by in d["results"].items()]
        counts = [["**refused before it runs**"] + [str(sum(by[c]["outcome"] in (BEFORE, NONE) for by in d["results"].values())) for c in languages],
                  ["**noticed at the latest while it runs**"] + [str(sum(by[c]["outcome"] in (BEFORE, NONE, STOPPED, REPORTED, RIGHT) for by in d["results"].values())) for c in languages]]
        return "\n".join(["## Mistakes\n", f"{len(rows)} small programs, each with one mistake, in the way it is usually made in that language. What happens is observed by a script: the compiler refuses it, the program "
                          f"stops, or nobody notices. *Cannot be written* counts as refused. {d['corrected_programs_accepted']} of them have a corrected twin in Vow, which is accepted. Rust and C are built "
                          "with optimisation; without it Rust stops at an overflow. The programs: "
                          "[bench/safety](../bench/safety/README.md) and [bench/compare/safety](../bench/compare/README.md).", "", table(["Mistake"] + [NAMES[c] for c in languages], rows + counts, len(languages) + 1)])

    def unnoticed(self):
        """Mistakes that Vow lets through and another language does not."""
        d = self.data["safety"]
        rows = []
        for m, by in (d["results"].items() if d else []):
            if by["vow"]["outcome"] in (BEFORE, NONE, STOPPED, RIGHT):
                continue
            better = [f"{NAMES[c]}: {v['outcome']}" for c, v in by.items() if c != "vow" and v["outcome"] in (BEFORE, NONE, STOPPED, REPORTED, RIGHT)]
            rows.append((-len(better), [d["mistakes"][m], by["vow"]["outcome"], "; ".join(better) or "no other language notices it"]))
        return [r for _, r in sorted(rows, key=lambda r: r[0])]

    def feature_rows(self):
        table_, d = features.table(), self.data["features"]
        for row in table_["row"]:
            mine = (d or {"vow": {}})["vow"].get(row["name"])
            if mine is None:
                raise RuntimeError(f"features.json has no {row['name']!r}: python3 bench/compare/run.py --parts features")
            cells = {"vow": (mine["answer"], mine["note"], row["vow"]["doc"])}
            for l in features.LANGUAGES[1:]:
                cell = row[l]
                cells[l] = (cell[0], cell[3] if len(cell) > 3 else "", features.link(table_, l, cell[1]))
            yield row, cells

    def features(self):
        groups = {}
        for row, cells in self.feature_rows():
            line = [row["name"]]
            for l in features.LANGUAGES:
                answer, note, source = cells[l]
                if l == "vow":
                    source = source[len("docs/"):] if source.startswith("docs/") else "../" + source
                line.append(f"[{answer}]({source})" + (f": {note}" if note else ""))
            groups.setdefault(row["group"], []).append([c.replace("|", "\\|") for c in line])
        t = features.table()
        out = ["## Features\n", "*yes*: with the language. *package*: not with it, but in a package that many use. *part*: with the limit that is named. Each answer links its source. "
               f"For Vow a script tries it. For Blood it is the repository at [{t['blood']['commit']}]({t['blood']['repository']}/tree/{t['blood']['commit']}) of {t['blood']['date']}, for Rattle at "
               f"[{t['rattle']['commit'][:10]}]({t['rattle']['repository']}/tree/{t['rattle']['commit']}) of {t['rattle']['date']}: a script finds the sentence that the answer rests on in the file that is linked. "
               "Rattle was not run, because building its compiler takes hours and more memory than was at hand.", ""]
        for group, rows in groups.items():
            out += [f"### {group}\n", table(["Feature"] + [NAMES[l] for l in features.LANGUAGES], rows, len(features.LANGUAGES) + 1)]
        return "\n".join(out)

    def missing(self):
        """What Vow lacks, the most needed first, then what most others have."""
        rows = []
        for row, cells in self.feature_rows():
            if cells["vow"][0] == "yes" or not row.get("weight"):
                continue
            having = [l for l in features.LANGUAGES[1:] if cells[l][0] == "yes"] + [l for l in features.LANGUAGES[1:] if cells[l][0] in ("package", "part")]
            count = sum({"yes": 1.0, "package": 0.7, "part": 0.5, "no": 0}[cells[l][0]] for l in features.LANGUAGES[1:])
            text = ", ".join(NAMES[l] + {"yes": "", "package": " (package)", "part": " (part)"}[cells[l][0]] for l in having)
            now = {"no": cells["vow"][1] or "nothing", "part": cells["vow"][1]}[cells["vow"][0]]
            rows.append((-row["weight"], -count, [row["name"].replace("|", "\\|"), now, text]))
        return [r for _, _, r in sorted(rows, key=lambda r: r[:2])]

    def agents(self):
        with open(os.path.join(common.BENCH, "agents", "results", "after.json"), encoding="utf-8") as f:
            d = json.load(f)
        runs = d["runs"]
        mean = lambda k: sum(r[k] for r in runs) / len(runs)
        models = sorted({r["model"] for r in runs})
        return "\n".join(["## Agents\n", f"Twelve tasks that a small model gets with the compiler and its guide alone ([bench/agents](../bench/agents/README.md)). In Vow {sum(r['ok'] for r in runs)} of {len(runs)} runs of "
                          f"`{', '.join(models)}` were right, with {mean('turns'):.0f} turns and {mean('read') / 1000:.0f} thousand tokens read on average ({d['date']}). The same tasks have not been given in the other languages yet, "
                          "so this says nothing about how Vow compares.\n"])

    def text(self):
        sections = [self.programs(), self.library(), self.tools(), self.compiling(), self.sizes(), self.safety(), self.features(), self.agents()]
        have = {p: d for p, d in self.data.items() if d}
        dates = sorted({d["date"] for d in have.values()})
        provisional = [p for p, d in have.items() if d["provisional"]]
        first = next(iter(have.values()))
        v = {k: x for d in have.values() for k, x in d["versions"].items()}
        out = ["<!-- Made by bench/compare/run.py --page. Change that, not this file. -->\n", "# Vow and other languages\n",
               "Vow next to Blood, Rust, C and Python, and in the features also Rattle: speed, size, compilers, mistakes and features. All of it is made by one command, "
               "[`bench/compare/run.py`](../bench/compare/README.md), which also checks that the programs of a row print the same. This page is written from its numbers.\n"]
        if provisional:
            out.append(f"**The times and cycles are provisional.** They were measured on {' and '.join(dates)} while other work kept the machine busy. Instructions, sizes, mistakes and features do not depend on that.\n")
        out.append("## Where Vow is behind\n")
        out.append("### Speed, memory and size\n")
        faster = f"In {self.wins} of {self.compared} comparisons Vow is ahead of all others, by 5 % or more. It is behind the best of them by 10 % or more in these {len(self.losses)}:"
        rows = [[f"{g}: {w}".replace("|", "\\|"), times(r), times(i) if i else "", NAMES[b], why] for r, g, w, b, i, why in sorted(self.losses, key=lambda x: -x[0])]
        lines = ["| What | Vow takes, times the best | in instructions | The best | Why, where it is known |", "|---|---:|---:|---|---|"] + ["| " + " | ".join(r) + " |" for r in rows]
        out += [faster, "", "\n".join(lines) + "\n"]
        out += ["### Mistakes that Vow does not notice\n", table(["Mistake", "In Vow", "Elsewhere"], self.unnoticed(), 3)]
        out += ["### Features that Vow does not have\n", "What whole kinds of programs need comes first, then what most of the others have. The first is our judgement.", "", table(["Feature", "Vow has", "Others that have it"], self.missing(), 3)]
        out += [s for s in sections if s]
        out += ["## How it was measured\n", f"On an {first['machine']['cpu']} with {first['machine']['logical_cpus']} logical processors, Linux {first['machine']['kernel'].split('-')[0]}, with "
                + ", ".join(version(k, x) for k, x in v.items() if k not in ("vow", "fd", "perf", "cargo"))
                + f", and Vow at commit {' and '.join(sorted({d['versions']['vow']['commit'] for d in have.values()}))}.\n",
                "User-mode cycles and instructions are counted with `perf stat`; of several runs the least counts. [bench/compare/README.md](../bench/compare/README.md) says how to run it, and what is not fair about it yet.\n"]
        return "\n".join(out).rstrip("\n") + "\n"


def write():
    common.write(PAGE, Page().text())


def outdated():
    with open(PAGE, encoding="utf-8") as f:
        return f.read() != Page().text()
