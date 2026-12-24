#!/usr/bin/env python3
"""The platforms of ci/platforms.json as the matrix of a GitHub Actions job.

    python3 ci/platforms.py release    every platform that is enabled: it gets a release archive
    python3 ci/platforms.py ci         the shares of the tests of those that have jobs of their own

To switch a platform on or off, set its "enabled" there; that is the one place. "shards" is
into how many jobs its tests are divided: 0 where the main jobs of CI cover the platform (Linux
x86-64) or where there is only a release build. A platform that is switched on also belongs
into the text of README.md under "Install". Standard library only."""

import json
import os
import sys

with open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "platforms.json"), encoding="utf-8") as f:
    platforms = json.load(f)
if sys.argv[1:] not in (["ci"], ["release"]):
    sys.exit(__doc__)
chosen = [{k: p[k] for k in ("name", "target", "runner")} | {"shards": p["shards"]} for p in platforms if p["enabled"]]
if sys.argv[1] == "ci":
    chosen = [p | {"shard": i} for p in chosen for i in range(1, p["shards"] + 1)]
print("matrix=" + json.dumps(chosen))
