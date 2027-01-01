"""Writes a right program in which both checkers compare many reasons with many others (docs/internals/hidden.md, "What a function keeps").
`python3 cost.py P C > cost.vow`: one function with P parameters that take P functions each, and C calls that are given what could be any of
them. P = 20, C = 200 is 30 KB. `vow check cost.vow`: 17 s and 4.2 GB with PR 144, 0.12 s and 25 MB with main (4d511c5d)."""
import sys
p, c = int(sys.argv[1]), int(sys.argv[2])
F = "(n: i64) -> i64"; K = f"(f: {F}) -> i64"
ty = "(" + ", ".join(f"a{j}: {K}" for j in range(p)) + ") -> i64"
T = f"(k: {K}, g: {F}) -> i64"
given = ", ".join(f"b{i}: {ty}" for i in range(p)); own = ", ".join(f"p{i}: {ty}" for i in range(p))
print(f"fn a(h: ({given}) -> {T}, u: (x: {T}, y: {T}) -> i64, {own}) -> i64 {{ let q = h({', '.join(f'p{i}' for i in range(p))}); {' + '.join(['u(q, q)'] * c)} }}\nproc main() -> i64 {{ 0 }}")
