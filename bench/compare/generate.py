"""A program of any size, the same one in Vow, Blood, Rust, C and Python, to measure how long checking and building take.

Each module has functions of four kinds, by turns: arithmetic with a branch, a loop, a vector that is filled and read by
its index, and a type with three cases. Every function calls the one before it. `main` prints the sum of the last of all modules.

    python3 bench/compare/generate.py MODULES FUNCTIONS DIRECTORY [CHANGED]   writes DIRECTORY/{vow,blood,rust,c,python}

CHANGED is a number in a function of the first module, so that two runs with different ones differ in one line.
"""

import os
import sys


def functions(m, count, changed):
    for i in range(count):
        n = m * 1000 + i
        yield i, n if (m, i) != (0, 0) else changed, f"m{m}_f{i}", f"m{m}_f{i - 1}" if i else None


def vow(m, count, changed):
    out = ['import "std/vec.vow";\n', f"type M{m}Shape {{ round(r: i64), box(w: i64, h: i64), empty }}\n"]
    for i, n, name, before in functions(m, count, changed):
        x = f"{before}(x)" if before else "x"
        if i % 4 == 0:
            out.append(f"""proc {name}(x: i64) -> i64 {{
  let y = i64.rem({x} * 1366 + {n}, 714025);
  if i64.rem(y, 2) == 0 {{ y + 3 }} else {{ y - 1 }}
}}
""")
        elif i % 4 == 1:
            out.append(f"""proc {name}(x: i64) -> i64 {{
  loop (i: i64 = 0, sum: i64 = {x}) -> i64 {{
    if i < 10 {{ continue(i + 1, i64.rem(sum * 31 + i + {n}, 1000003)) }} else {{ break(sum) }}
  }}
}}
""")
        elif i % 4 == 2:
            out.append(f"""proc {name}(x: i64) -> i64 {{
  let y = {x};
  let v = loop (i: i64 = 0, v: vec.Vec(i64) = vec.new()) -> vec.Vec(i64) {{
    if i < 8 {{ continue(i + 1, vec.push(v, y + i * {n})) }} else {{ break(v) }}
  }};
  let sum = loop (i: i64 = 0, sum: i64 = 0) -> i64 where 0 <= i {{
    if i < vec.len(v) {{ continue(i + 1, i64.rem(sum * 7 + v[i], 1000003)) }} else {{ break(sum) }}
  }};
  vec.drop(v);
  sum
}}
""")
        else:
            out.append(f"""proc {name}(x: i64) -> i64 {{
  let y = {x};
  let s = if i64.rem(y, 3) == 0 {{ M{m}Shape.round(y) }} else {{ if i64.rem(y, 3) == 1 {{ M{m}Shape.box(y, {n}) }} else {{ M{m}Shape.empty }} }};
  match s {{
    round(r) => i64.rem(r * 3 + {n}, 1000003),
    box(w, h) => i64.rem(w * h, 1000003),
    empty => {n},
  }}
}}
""")
    return "\n".join(out)


def blood(m, count, changed):
    out = [f"namespace big.m{m}\n", "@derive(Copy)\nenum Shape { Round { r: i64 }, Rect { w: i64, h: i64 }, Empty }\n"]
    for i, n, name, before in functions(m, count, changed):
        x = f"{before}(x)" if before else "x"
        if i % 4 == 0:
            out.append(f"""pub fn {name}(x: i64) -> i64 {{
    let y = ({x} * 1366 + {n}) % 714025
    if y % 2 == 0 {{ y + 3 }} else {{ y - 1 }}
}}
""")
        elif i % 4 == 1:
            out.append(f"""pub fn {name}(x: i64) -> i64 {{
    let sum = {x}
    for i in 0..10i64 {{ sum = (sum * 31 + i + {n}) % 1000003 }}
    sum
}}
""")
        elif i % 4 == 2:
            out.append(f"""pub fn {name}(x: i64) -> i64 {{
    let y = {x}
    let v: Vec<i64> = []
    for i in 0..8i64 {{ v.push(y + i * {n}) }}
    let sum: i64 = 0
    for i in 0..v.len() {{ sum = (sum * 7 + v[i]) % 1000003 }}
    sum
}}
""")
        else:
            out.append(f"""pub fn {name}(x: i64) -> i64 {{
    let y = {x}
    let s: Shape = if y % 3 == 0 {{ .Round {{ r: y }} }} else if y % 3 == 1 {{ .Rect {{ w: y, h: {n} }} }} else {{ .Empty }}
    match s {{
        .Round {{ r }} => (r * 3 + {n}) % 1000003
        .Rect {{ w, h }} => w * h % 1000003
        .Empty => {n}
    }}
}}
""")
    return "\n".join(out)


def rust(m, count, changed):
    out = ["enum Shape {\n    Round(i64),\n    Rect(i64, i64),\n    Empty,\n}\n"]
    for i, n, name, before in functions(m, count, changed):
        x = f"{before}(x)" if before else "x"
        if i % 4 == 0:
            out.append(f"""pub fn {name}(x: i64) -> i64 {{
    let y = ({x} * 1366 + {n}) % 714025;
    if y % 2 == 0 {{ y + 3 }} else {{ y - 1 }}
}}
""")
        elif i % 4 == 1:
            out.append(f"""pub fn {name}(x: i64) -> i64 {{
    let mut sum = {x};
    for i in 0..10 {{
        sum = (sum * 31 + i + {n}) % 1000003;
    }}
    sum
}}
""")
        elif i % 4 == 2:
            out.append(f"""pub fn {name}(x: i64) -> i64 {{
    let y = {x};
    let mut v: Vec<i64> = Vec::new();
    for i in 0..8 {{
        v.push(y + i * {n});
    }}
    let mut sum = 0;
    for i in 0..v.len() {{
        sum = (sum * 7 + v[i]) % 1000003;
    }}
    sum
}}
""")
        else:
            out.append(f"""pub fn {name}(x: i64) -> i64 {{
    let y = {x};
    let s = if y % 3 == 0 {{ Shape::Round(y) }} else if y % 3 == 1 {{ Shape::Rect(y, {n}) }} else {{ Shape::Empty }};
    match s {{
        Shape::Round(r) => (r * 3 + {n}) % 1000003,
        Shape::Rect(w, h) => w * h % 1000003,
        Shape::Empty => {n},
    }}
}}
""")
    return "\n".join(out)


C_VECTOR = """#include <stdint.h>
#include <stdlib.h>

typedef struct { int64_t *at; size_t len, cap; } Vec;

static inline void push(Vec *v, int64_t x) {
  if (v->len == v->cap) {
    v->cap = v->cap ? v->cap * 2 : 4;
    v->at = realloc(v->at, v->cap * sizeof *v->at);
    if (!v->at) abort();
  }
  v->at[v->len++] = x;
}
"""


def c(m, count, changed):
    out = ['#include "big.h"\n', "enum Kind { ROUND, RECT, EMPTY };\nstruct Shape { enum Kind kind; int64_t a, b; };\n"]
    for i, n, name, before in functions(m, count, changed):
        x = f"{before}(x)" if before else "x"
        if i % 4 == 0:
            out.append(f"""int64_t {name}(int64_t x) {{
  int64_t y = ({x} * 1366 + {n}) % 714025;
  return y % 2 == 0 ? y + 3 : y - 1;
}}
""")
        elif i % 4 == 1:
            out.append(f"""int64_t {name}(int64_t x) {{
  int64_t sum = {x};
  for (int i = 0; i < 10; i++) sum = (sum * 31 + i + {n}) % 1000003;
  return sum;
}}
""")
        elif i % 4 == 2:
            out.append(f"""int64_t {name}(int64_t x) {{
  int64_t y = {x}, sum = 0;
  Vec v = {{0}};
  for (int i = 0; i < 8; i++) push(&v, y + (int64_t)i * {n});
  for (size_t i = 0; i < v.len; i++) sum = (sum * 7 + v.at[i]) % 1000003;
  free(v.at);
  return sum;
}}
""")
        else:
            out.append(f"""int64_t {name}(int64_t x) {{
  int64_t y = {x};
  struct Shape s = {{EMPTY, 0, 0}};
  if (y % 3 == 0) s = (struct Shape){{ROUND, y, 0}};
  else if (y % 3 == 1) s = (struct Shape){{RECT, y, {n}}};
  switch (s.kind) {{
    case ROUND: return (s.a * 3 + {n}) % 1000003;
    case RECT: return s.a * s.b % 1000003;
    case EMPTY: break;
  }}
  return {n};
}}
""")
    return "\n".join(out)


def python(m, count, changed):
    out = []
    for i, n, name, before in functions(m, count, changed):
        x = f"{before}(x)" if before else "x"
        if i % 4 == 0:
            out.append(f"def {name}(x):\n    y = ({x} * 1366 + {n}) % 714025\n    return y + 3 if y % 2 == 0 else y - 1\n\n")
        elif i % 4 == 1:
            out.append(f"def {name}(x):\n    sum = {x}\n    for i in range(10):\n        sum = (sum * 31 + i + {n}) % 1000003\n    return sum\n\n")
        elif i % 4 == 2:
            out.append(f"def {name}(x):\n    y = {x}\n    v = []\n    for i in range(8):\n        v.append(y + i * {n})\n    sum = 0\n    for i in range(len(v)):\n        sum = (sum * 7 + v[i]) % 1000003\n    return sum\n\n")
        else:
            out.append(f"""def {name}(x):
    y = {x}
    s = ("round", y) if y % 3 == 0 else ("rect", y, {n}) if y % 3 == 1 else ("empty",)
    match s:
        case ("round", r):
            return (r * 3 + {n}) % 1000003
        case ("rect", w, h):
            return w * h % 1000003
        case _:
            return {n}

""")
    return "\n".join(out)


def program(modules, count, changed=0):
    """{language: {file: text}}"""
    last = count - 1
    files = {
        "vow": {f"m{m}.vow": vow(m, count, changed) for m in range(modules)},
        "blood": {f"m{m}.blood": blood(m, count, changed) for m in range(modules)},
        "rust": {f"m{m}.rs": rust(m, count, changed) for m in range(modules)},
        "c": {f"m{m}.c": c(m, count, changed) for m in range(modules)},
        "python": {f"m{m}.py": python(m, count, changed) for m in range(modules)},
    }
    each = range(modules)
    lines = lambda form: "".join(form.format(m=m, last=last) + "\n" for m in each)
    files["vow"]["main.vow"] = lines('import "m{m}.vow";') + "\nproc main() {\n  let s = 0;\n" + lines("  let s = s + m{m}_f{last}(s);") + "  io.print_i64(s);\n}\n"
    files["blood"]["main.blood"] = "namespace big\n\npub fn main() needs { std.sys.Stdio } fails { std.sys.IoError } {\n    let s: i64 = 0\n" + lines("    s += big.m{m}.m{m}_f{last}(s)") + '    std.sys.Stdio.write_out("$s\\n")?\n}\n'
    files["blood"]["package.blood"] = 'Package { name: "big", version: "0.1.0" }\n'
    files["rust"]["main.rs"] = lines("mod m{m};") + "\nfn main() {\n    let mut s: i64 = 0;\n" + lines("    s += m{m}::m{m}_f{last}(s);") + '    println!("{s}");\n}\n'
    files["c"]["big.h"] = C_VECTOR + "\n" + "".join(f"int64_t m{m}_f{i}(int64_t x);\n" for m in each for i in range(count))
    files["c"]["main.c"] = '#include <stdio.h>\n#include "big.h"\n\nint main(void) {\n  int64_t s = 0;\n' + lines("  s += m{m}_f{last}(s);") + '  printf("%lld\\n", (long long)s);\n}\n'
    files["python"]["main.py"] = lines("import m{m}") + "\ns = 0\n" + lines("s += m{m}.m{m}_f{last}(s)") + "print(s)\n"
    return files


def put(directory, files):
    """Writes what is not there yet as it should be, so that the other files keep their times."""
    os.makedirs(directory, exist_ok=True)
    for name, text in files.items():
        path = os.path.join(directory, name)
        if os.path.exists(path) and open(path, encoding="utf-8").read() == text:
            continue
        with open(path, "w", encoding="utf-8") as f:
            f.write(text)


if __name__ == "__main__":
    for language, files in program(int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[4]) if len(sys.argv) > 4 else 0).items():
        put(os.path.join(sys.argv[3], language), files)
