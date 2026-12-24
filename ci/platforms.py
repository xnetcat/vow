#!/usr/bin/env python3
"""The platforms of ci/platforms.json as the matrix of a GitHub Actions job.

    python3 ci/platforms.py release    every platform that is enabled: it gets a release archive
    python3 ci/platforms.py ci         those that also have a CI job of their own

To switch a platform on, set its "enabled" to true there; that is the one place. "ci" is false
where the main jobs of CI cover the platform (Linux x86-64) or where there is only a release
build. A platform that is switched on also belongs into the text of README.md under "Install".
Standard library only."""

import json
import os
import sys

with open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "platforms.json"), encoding="utf-8") as f:
    platforms = json.load(f)
if sys.argv[1:] not in (["ci"], ["release"]):
    sys.exit(__doc__)
chosen = [p for p in platforms if p["enabled"] and (sys.argv[1] == "release" or p["ci"])]
print("matrix=" + json.dumps([{k: p[k] for k in ("name", "target", "runner")} for p in chosen]))
