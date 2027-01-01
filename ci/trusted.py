#!/usr/bin/env python3
"""The sizes of what is trusted, in docs/TRUST.md, docs/IO.md and on the start page of the site.

    python3 ci/trusted.py            fails if a number there is not right
    python3 ci/trusted.py --update   writes the right numbers

Lines are those of Rust without blank lines, comment lines and test modules. Files of the kernel that only search for
proofs or write messages are counted apart (`SEARCH`), and so are those that only write out short forms (`FORMS`).
"""
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent

# Files of `crates/kernel/src` that decide nothing about what is accepted, each with the reason. What they find is a term,
# and `Checker::search_within` in `check.rs` checks it against the goal like one that is written in the program, with a
# checker of its own. A guessed measure is checked in `Env::check_proof`. A file with such a check in it does not belong here.
SEARCH = {
    "bound.rs": "says how deep a recursion goes, for the size of stacks, about functions that were accepted before",
    "search.rs": "looks for a proof and gives a term, or nothing",
    "closure.rs": "which terms are equal and why, for `search.rs` alone",
    "build.rs": "puts the terms of proofs together, for `search.rs` and `closure.rs`",
    "suggest.rs": "values and lemmas for the message when a proof fails; what it finds can only end a search sooner",
    "suggest/general.rs": "more general lemmas for the same message",
}

# What is between a program and C, both ways.
TO_C = [
    *(f"backend/src/{name}.rs" for name in ("a64c", "cabi", "elfdyn", "foreign", "library", "object", "x86c",
                                         "x86win/coff", "x86win/foreign", "x86win/library", "x86win/arm64/foreign")),
    *(f"lower/src/{name}.rs" for name in ("foreign", "host", "library", "side", "cross")),
]

# Files that write a short form out as the term it stands for, before anything is checked. The kernel then checks that term
# like a written one, and so does the second checker, so a mistake here lets no false proof through. It can make a program
# mean something else, such as `x with { .. }` that copies the wrong field of the same type, and neither checker notices.
# `refine.rs` and `short.rs` do not belong here: they put finished terms together and compare types themselves, and if they
# leave out such a comparison, only the second checker finds it.
FORMS = {
    "rest.rs": "the last arm `other => ..` and `match ref x`, as arms for each constructor",
    "update.rs": "`x with { f = e }`, as a `match` that builds the value again",
}

# Files of `crates/arith/src` that write down why something is proved. The second checker reads that with code of its own and believes nothing
# else, and whether the kernel accepts something does not depend on it.
CERTIFICATES = {
    "trace.rs": "what the solver notes while it works",
    "write.rs": "the steps of a proof out of these notes",
}

# Files of `crates/recheck/src` that read it.
READER = ("numbers.rs", "certificate.rs", "certificate/form.rs", "certificate/poly.rs", "certificate/rules.rs")

# Files of `crates/recheck/src` that decide nothing: they put a certificate into other words for `apps/vcheck`, which checks what it gets.
PLANS = ("question.rs", "certificate/plan.rs")

# Files of `crates/recheck/src` that check ownership a second time.
OWNERSHIP = ("own.rs", "hidden.rs", "kept.rs")

# The modules that docs/IO.md is about. `crates/cli/tests/guide.rs` counts them, too.
OUTSIDE = ("io", "fs", "env", "time", "random", "net", "http", "text")


def lines(crate, only=None, without=()):
    """The lines of a crate that do something: of the files `only` in its `src`, or of all but those in `without`.

    Without a crate the names in `only` begin with one."""
    tests, count = set(), 0
    src = ROOT / "crates" / crate / "src" if crate else ROOT / "crates"
    files = [src / name for name in only] if only else sorted(src.rglob("*.rs"))
    for path in files:
        # `#[cfg(test)] mod name;`: the file is a test module.
        for name in re.findall(r"#\[cfg\(test\)\]\s*mod (\w+);", path.read_text()):
            near = path.parent if path.name in ("lib.rs", "main.rs", "mod.rs") else path.with_suffix("")
            tests.update((near / f"{name}.rs", near / name))
    for path in files:
        name = path.relative_to(src).as_posix()
        if any(t == path or t in path.parents for t in tests) or name in without:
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
    apart = {"kernel": {**SEARCH, **FORMS}, "recheck": (*OWNERSHIP, *READER, *PLANS), "arith": CERTIFICATES}
    for crate, names in apart.items():
        for name in names:
            if not (ROOT / "crates" / crate / "src" / name).is_file():
                sys.exit(f"there is no crates/{crate}/src/{name}")
    sizes = {crate: f"{lines(crate, without=apart.get(crate, ())):,}" for crate in ("kernel", "recheck", "arith", "linear", "validate")}
    search, forms = (f"{lines('kernel', only=files):,}" for files in (SEARCH, FORMS))
    to_c = f"{lines('', only=TO_C):,}"
    ownership = f"{lines('recheck', only=OWNERSHIP):,}"
    reader = f"{lines('recheck', only=READER):,}"
    writer = f"{lines('arith', only=CERTIFICATES):,}"
    plans = f"{lines('recheck', only=PLANS):,}"
    windows, freebsd = (f"{lines('backend', only=[f'{system}/system.rt']):,}" for system in ("x86win", "x86bsd"))
    outside = sum(len(re.findall(r"^builtin (?!type )", (ROOT / f"std/{name}.vow").read_text(), re.M)) for name in OUTSIDE)
    by_file = {}
    for name, _ in axioms:
        by_file[name] = by_file.get(name, 0) + 1
    print(f"lines: {sizes}, and {search} in the kernel that search for proofs, {forms} that write out short forms, {ownership} in the second checker for ownership, {reader} there for certificates and {writer} that write them, {plans} that write plans, "
          f"and {to_c} between a program and C, {windows} of the runtime for Windows, {freebsd} of that for FreeBSD")
    print(f"axioms: {len(axioms)} {by_file}")
    print(f"builtins: {len(builtins) - len(types)} functions, {len(types)} types")
    table = (ROOT / "crates/lower/src/quick.rs").read_text().split("const TABLE: &[Quick] = &[\n")[1].split("\n];")[0]
    quick = len(re.findall(r'(?:Quick \{ name: |hash\()"[\w.]+"', table))
    # And the one that the backend knows by its name.
    quick += len(re.findall(r'^const \w+: &str = "u64\.\w+";', (ROOT / "crates/backend/src/wide.rs").read_text(), re.M))
    print(f"functions that run in another way on some processors: {quick}")
    wanted = {
        "docs/TRUST.md": [(rf"(\| `crates/{crate}`[^|]*\| )[\d,]+( lines)", size) for crate, size in sizes.items()]
        + [(r"(\| the search for proofs[^|]*\| )[\d,]+( lines)", search)]
        + [(r"(\| what writes out [^|]*\| )[\d,]+( lines)", forms)]
        + [(r"(\| the code between a program and C[^|]*\| )[\d,]+( lines)", to_c)]
        + [(r"(\| the second ownership checker[^|]*\| )[\d,]+( lines)", ownership)]
        + [(r"(\| the reader of certificates[^|]*\| )[\d,]+( lines)", reader)]
        + [(r"(\| what writes certificates[^|]*\| )[\d,]+( lines)", writer)]
        + [(r"(\| what writes plans[^|]*\| )[\d,]+( lines)", plans)]
        + [(r"(`system\.rt` in `crates/backend/src/x86win`: )[\d,]+( lines)", windows)]
        + [(r"(`system\.rt` in `crates/backend/src/x86bsd`: )[\d,]+( lines)", freebsd)]
        + [(r"(\| `axiom`s in `std/` \| )\d+( \|)", str(len(axioms)))]
        + [(r"(\| trusted `builtin`s in `std/` \| )\d+( functions)", str(len(builtins) - len(types)))]
        + [(r"(\| trusted `builtin`s in `std/` \| \d+ functions, )\d+( types)", str(len(types)))]
        + [(r"(\| functions that run in another way on some processors[^|]*\| )\d+( \|)", str(quick))],
        "docs/IO.md": [(r"(There are )\d+( and the type `io\.Handle`)", str(outside))],
        "site/index.html": [
            (rf"(<tr><th scope=\"row\">{part}</th><td>)[\d,]+( lines)", sizes[crate])
            for part, crate in (("The checker", "kernel"), ("The second checker", "recheck"), ("The arithmetic solver", "arith"), ("The ownership checker", "linear"))
        ]
        + [(r"(<tr><th scope=\"row\">The search for proofs</th><td>)[\d,]+( lines)", search)]
        + [(r"(<tr><th scope=\"row\">Short forms</th><td>)[\d,]+( lines)", forms)]
        + [(r"(<tr><th scope=\"row\">The second ownership checker</th><td>)[\d,]+( lines)", ownership)]
        + [(r"(<tr><th scope=\"row\">The second check of arithmetic</th><td>)[\d,]+( lines)", reader)]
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
