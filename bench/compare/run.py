#!/usr/bin/env python3
"""Compares Vow with Blood, Rust, C and Python, and writes bench/compare/results/PART.json and docs/COMPARE.md.

    cargo build --release -p vow-cli && python3 bench/compare/run.py          everything
    python3 bench/compare/run.py --parts programs,library --runs 5            some parts
    python3 bench/compare/run.py --page                                       the page from the numbers that are there

BLOOD=/path/to/blood names the compiler of Blood, BLOOD_DIR the directory it was unpacked into and BLOOD_SRC a checkout of its
repository at the same version; without them its columns stay empty. README.md says how to get them without installing anything."""

import argparse
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import common  # noqa: E402
import compiling  # noqa: E402
import features  # noqa: E402
import mistakes  # noqa: E402
import page  # noqa: E402
import speed  # noqa: E402

PARTS = {"programs": speed.programs, "library": speed.library, "tools": speed.tools, "compiling": compiling.compiling, "size": speed.size, "safety": mistakes.safety, "features": features.features}


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--parts", default=",".join(PARTS), help="comma separated: " + ", ".join(PARTS))
    parser.add_argument("--runs", type=int, default=3, help="runs of each program; the least counts")
    parser.add_argument("--jobs", type=int, default=3, choices=(1, 2, 3), help="programs built or measured at once")
    parser.add_argument("--apps", help="only these of the 17 programs")
    parser.add_argument("--tree", help="the directory that the greps search (default: the headers of Linux in /usr/src)")
    parser.add_argument("--size", default="50x40", help="modules x functions of the program that is compiled")
    parser.add_argument("--out", default=os.path.join(common.ROOT, "target", "bench", "compare"), help="where programs are built")
    parser.add_argument("--provisional", action="store_true", help="the machine is busy: the page says that times are not to be trusted")
    parser.add_argument("--mistakes", help="with the part `safety`: only these, shown and not kept")
    parser.add_argument("--columns", help="with --mistakes: only these languages")
    parser.add_argument("--accept", action="store_true", help="record what the wrong programs do now as what is expected")
    parser.add_argument("--page", action="store_true", help="measure nothing, only write docs/COMPARE.md from the results that are there")
    parser.add_argument("--check", action="store_true", help="measure nothing, only check features.toml and that docs/COMPARE.md is up to date")
    a = parser.parse_args()
    a.size = tuple(int(x) for x in a.size.split("x"))
    a.out = os.path.abspath(a.out)
    chosen = [] if a.page or a.check else a.parts.split(",")
    unknown = [p for p in chosen if p not in PARTS]
    if unknown:
        parser.error(f"unknown part {unknown[0]}")
    if chosen and not os.access(common.VOW, os.X_OK):
        sys.exit(f"no Vow compiler at {common.VOW}; set VOW")
    failed = []
    for part in chosen:
        print(f"== {part}", flush=True)
        try:
            PARTS[part](a)
        except Exception as error:
            failed.append(part)
            print(f"FAILED {part}: {error}", file=sys.stderr)
    if a.check:
        wrong = features.errors_in(features.table()) + (["docs/COMPARE.md is out of date: python3 bench/compare/run.py --page"] if page.outdated() else [])
        print("\n".join(wrong) or "the comparison is up to date")
        return 1 if wrong else 0
    if not failed and not a.mistakes:
        page.write()
        print("wrote docs/COMPARE.md")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
