#!/usr/bin/env python3
"""generate.py BYTES [--lines] > FILE: JSON with about so many bytes, the same in every run.

A list of records as a web service sends them: names, texts with escapes and letters beyond ASCII, numbers,
lists and objects inside. With --lines one record on each line and no list around them, else pretty-printed.
"""
import json
import random
import sys

size = int(sys.argv[1])
lines = "--lines" in sys.argv
rng = random.Random(7)
WORDS = "time year people way day man thing woman life child world school state family student group country problem hand part place case week company system program question work government number night point home water room mother area money story fact month lot right study book eye job word business issue side kind head house service friend father power hour game line end member law car city community name".split()
MORE = ["café", "naïve", "München", "数据", "Привет", "say \"hello\"", "C:\\dir\\file", "one\ntwo", "tab\there"]
KINDS = ["push", "pull", "issue", "comment", "release", "fork"]


def words(n):
    return " ".join(MORE[rng.randrange(len(MORE))] if rng.randrange(40) == 0 else WORDS[rng.randrange(len(WORDS))] for _ in range(n))


def record(k):
    return {
        "id": 10_000_000 + k * 7,
        "type": KINDS[rng.randrange(6)],
        "actor": {"login": WORDS[rng.randrange(len(WORDS))] + str(rng.randrange(1000)), "id": rng.randrange(10**6), "admin": rng.randrange(20) == 0},
        "title": words(rng.randrange(3, 9)),
        "body": None if rng.randrange(5) == 0 else words(rng.randrange(10, 60)),
        "score": round(rng.uniform(-100, 100), rng.randrange(1, 6)),
        "tags": [WORDS[rng.randrange(len(WORDS))] for _ in range(rng.randrange(5))],
        "public": rng.randrange(3) > 0,
        "stats": {"stars": rng.randrange(5000), "ratio": rng.random(), "days": [rng.randrange(100) for _ in range(rng.randrange(1, 6))]},
        "created_at": f"20{rng.randrange(10, 26)}-{rng.randrange(1, 13):02}-{rng.randrange(1, 29):02}T{rng.randrange(24):02}:{rng.randrange(60):02}:{rng.randrange(60):02}Z",
    }


out, done, k = sys.stdout, 0, 0
if not lines:
    out.write("[")
while done < size:
    r = record(k)
    s = json.dumps(r, ensure_ascii=False, separators=(",", ":")) + "\n" if lines else ("," if k else "") + "\n  " + json.dumps(r, ensure_ascii=False, indent=2).replace("\n", "\n  ")
    out.write(s)
    done += len(s.encode())
    k += 1
if not lines:
    out.write("\n]\n")
