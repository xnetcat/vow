# The same with `json`, which is written in C.
import json
import sys

with open(sys.argv[1], encoding="utf-8") as f:
    s = f.read()
print(sum(r["id"] for _ in range(5) for r in json.loads(s)))
