import os, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor
from common import *
K = [0, 1, -1, 2, -2, 3, -3, 7, 10, -10, 1 << 31, -(1 << 31), 1 << 32, -(1 << 32), 1 << 62, -(1 << 62), (1 << 63) - 1, MIN, MIN + 1, 3037000499, 3037000500]
WRAPS = [('a', lambda a: a), ('i64.and(a, 4611686018427387903)', lambda a: a & ((1 << 62) - 1)), ('i64.and(a, 2147483647)', lambda a: a & 0x7fffffff),
         ('std.min(a, -5)', lambda a: min(a, -5)), ('std.max(a, 5)', lambda a: max(a, 5)), ('i64.shr_s(a, 1)', lambda a: a >> 1)]
ops = {'+': lambda x, y: x + y, '-': lambda x, y: x - y, '*': lambda x, y: x * y}
cases = []
for w, (we, wf) in enumerate(WRAPS):
    for op in ops:
        for j, c in enumerate(K):
            if (w + j) % 2 and w: continue
            for side in (0, 1):
                e = '%s %s %s' % (we, op, lit(c)) if side == 0 else '%s %s %s' % (lit(c), op, we)
                f = (lambda a, wf=wf, c=c, op=op: ops[op](wf(a), c)) if side == 0 else (lambda a, wf=wf, c=c, op=op: ops[op](c, wf(a)))
                cases.append((e, f, c, op))
src = 'import "std/env.vow";\nimport "std/text.vow";\nimport "std/vec.vow";\n'
G = 40
for g in range(0, len(cases), G):
    src += 'proc g%d(k: i64, a: i64) {\n  match k {\n' % (g // G)
    for i in range(g, min(g + G, len(cases))):
        src += '    %d => print_line(%s),\n' % (i, cases[i][0])
    src += '    _ => print_line(-12345),\n  }\n}\n'
ng = (len(cases) + G - 1) // G
src += '''proc main() -> i64 {
  let ok(args) = env.args() else { error(code) => 2 };
  let w = text.to_vec(args);
  if 2 <= vec.len(w) {
    match text.parse_i64(w[0]) { some(k) => match text.parse_i64(w[1]) { some(a) => {
''' + ''.join('      if i64.div(k, %d) == %d { g%d(k, a) };\n' % (G, g, g) for g in range(ng)) + '''    }, none => {} }, none => {} };
  };
  vec.free_all(w, Str.drop);
  0
}
'''
os.makedirs('work', exist_ok=True)
open('work/edge.vow', 'w').write(src)
modes = ['native', 'noopt', 'wasm']
for m in modes:
    d = 'work/edge-' + m; os.makedirs(d, exist_ok=True)
    out = d + ('/p.wasm' if m == 'wasm' else '/p')
    rc, so, se = run([VOW, 'build', 'work/edge.vow', '-o', out] + MODES[m], 200)
    if rc != 0: print(so[-2000:], se[-2000:]); sys.exit(1)
    if m == 'wasm':
        open(d + '/run.mjs', 'w').write('import {loadVow} from "./vow.js"; import fs from "node:fs";\nconst app = await loadVow(fs.readFileSync(new URL("./p.wasm", import.meta.url)), {args: process.argv.slice(2)});\nprocess.exitCode = await app.main();\n')
todo = []
for i, (e, f, c, op) in enumerate(cases):
    vals = {0, -1, MIN, (1 << 63) - 1}
    for edge in (MIN, (1 << 63) - 1):
        for base in (edge - c, edge + c, c - edge, c + 0 if not c else edge // c, 0 if not c else -(-edge // c)):
            for d in (-1, 0, 1):
                v = base + d
                if MIN <= v < 1 << 63: vals.add(v)
    todo += [(i, a) for a in sorted(vals)]
import random
random.Random(1).shuffle(todo)
print(len(cases), 'cases', len(todo), 'runs per mode', flush=True)
t0 = time.time()
done = 0; bad = 0
def one(job):
    m, i, a = job
    d = 'work/edge-' + m
    cmd = ['node', d + '/run.mjs', str(i), str(a)] if m == 'wasm' else [d + '/p', str(i), str(a)]
    try:
        p = subprocess.run(cmd, capture_output=True, timeout=20)
    except subprocess.TimeoutExpired:
        return job, 'TIMEOUT', ''
    rc = 'ANOTHER STOP' if p.returncode == 134 and b'does not fit' not in p.stderr else p.returncode
    return job, rc, p.stdout.decode(errors='replace')
with ThreadPoolExecutor(2) as ex:
    for k in range(0, len(todo), 100):
        if time.time() - t0 > 150: break
        jobs = [(m, i, a) for i, a in todo[k:k + 100] for m in modes]
        for (m, i, a), rc, so in ex.map(one, jobs):
            v = cases[i][1](a); fits = MIN <= v < 1 << 63
            done += 1
            if (fits and (rc != 0 or so != '%d\n' % v)) or (not fits and (rc != 134 or so)):
                bad += 1
                if bad < 8: print('BAD', m, cases[i][0], 'a =', a, 'rc', rc, so, 'want', v if fits else 'stop')
print('done', done, 'bad', bad)
sys.exit(bad > 0)
