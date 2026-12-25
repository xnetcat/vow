#!/usr/bin/env python3
"""The sizes of what is trusted, in README.md and on the start page of the site.

    python3 ci/trusted.py            fails if a number in the two tables is not right
    python3 ci/trusted.py --update   writes the right numbers

Lines are those of Rust without blank lines, comment lines and test modules.
"""
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


# What is between a program and C, both ways.
TO_C = [
    *(f"backend/src/{name}.rs" for name in ("a64c", "cabi", "elfdyn", "foreign", "library", "object", "x86c")),
    *(f"lower/src/{name}.rs" for name in ("foreign", "host", "library")),
]


def lines(crate, only=None):
    """The lines of a crate, or of these files, that do something."""
    tests, count = set(), 0
    files = [ROOT / "crates" / name for name in only] if only else sorted((ROOT / "crates" / crate / "src").rglob("*.rs"))
    for path in files:
        # `#[cfg(test)] mod name;`: the file is a test module.
        for name in re.findall(r"#\[cfg\(test\)\]\s*mod (\w+);", path.read_text()):
            near = path.parent if path.name in ("lib.rs", "main.rs", "mod.rs") else path.with_suffix("")
            tests.update((near / f"{name}.rs", near / name))
    for path in files:
        if any(t == path or t in path.parents for t in tests):
            continue
        inside = None
        test = False
        for line in path.read_text().splitlines():
            text = line.strip()
            if inside is not None:
                # A module ends where a brace stands as far left as the module does.
                if line == inside + "}":
                    inside = None
                continue
            if test and re.match(r"(pub(\(\w+\))? )?mod \w+ \{", text):
                inside, test = line[: len(line) - len(line.lstrip())], False
                count -= 1
                continue
            test = text == "#[cfg(test)]"
            if text and not text.startswith("//"):
                count += 1
    return count


def declared(word):
    """What `std/` declares with a keyword: the declarations, each with its file."""
    found = []
    for path in sorted((ROOT / "std").rglob("*.vow")):
        found += [(path.name, line) for line in path.read_text().splitlines() if re.match(rf"(pub )?{word} ", line)]
    return found


def main():
    axioms = declared("axiom")
    types = [line for _, line in declared("builtin type")]
    builtins = declared("builtin")
    sizes = {crate: f"{lines(crate):,}" for crate in ("kernel", "recheck", "arith", "linear")}
    to_c = f"{lines(None, TO_C):,}"
    by_file = {}
    for name, _ in axioms:
        by_file[name] = by_file.get(name, 0) + 1
    print(f"lines: {sizes}, to C {to_c}")
    print(f"axioms: {len(axioms)} {by_file}")
    print(f"builtins: {len(builtins) - len(types)} functions, {len(types)} types")
    wanted = {
        "README.md": [(rf"(\| `crates/{crate}`[^|]*\| )[\d,]+( lines)", size) for crate, size in sizes.items()]
        + [(r"(\| the code between a program and C[^|]*\| )[\d,]+( lines)", to_c)]
        + [(r"(\| `axiom`s in `std/` \| )\d+( \|)", str(len(axioms)))]
        + [(r"(\| trusted `builtin`s in `std/` \| )\d+( functions)", str(len(builtins) - len(types)))]
        + [(r"(\| trusted `builtin`s in `std/` \| \d+ functions, )\d+( types)", str(len(types)))],
        "site/index.html": [
            (rf"(<tr><th scope=\"row\">{part}</th><td>)[\d,]+( lines)", sizes[crate])
            for part, crate in (("The checker", "kernel"), ("The second checker", "recheck"), ("The arithmetic solver", "arith"), ("The ownership checker", "linear"))
        ]
        + [(r"(<tr><th scope=\"row\">Laws of [^<]*</th><td>)\d+( axioms)", str(len(axioms)))],
    }
    wrong = 0
    for name, rules in wanted.items():
        path = ROOT / name
        text = path.read_text()
        for pattern, value in rules:
            if len(re.findall(pattern, text)) != 1:
                sys.exit(f"{name}: no single place for {pattern}")
            new = re.sub(pattern, lambda m: m[1] + value + m[2], text)
            if new != text:
                wrong += 1
                was = re.search(pattern, text)[0]
                print(f"{name}: {'now ' + value if '--update' in sys.argv else 'should be ' + value}: {was}")
            text = new
        if "--update" in sys.argv:
            path.write_text(text)
    if wrong and "--update" not in sys.argv:
        sys.exit("python3 ci/trusted.py --update writes them")


main()
