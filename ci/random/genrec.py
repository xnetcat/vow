"""Vectors of records, updated in place from their neighbours, with loops and straight-line code."""
import os, random, sys, time
from common import *
from genvec import const

def gen(seed):
    r = random.Random(seed)
    nf = r.randint(1, 8)
    fl = ['f%d' % k for k in range(nf)]
    offs = r.choice([[0], [0, 1], [-1, 0, 1], [0, 2], [-2, 0, 2], [-4, 0, 4]])
    lo, hi = -min(offs), max(offs)
    reads = [(o, f) for o in offs for f in fl]
    def ix(o): return 'i' if o == 0 else 'i %s %d' % ('+' if o > 0 else '-', abs(o))
    def expr(leaves, d):
        if d <= 0 or r.random() < 0.25:
            if r.random() < 0.9: return r.choice(leaves)
            k = const(r); return lit(k), lambda e, k=k: k
        a, fa = expr(leaves, d - 1)
        if r.random() < 0.12:
            k = r.choice([1, 8, 31, 63])
            return 'i64.shl(%s, %d)' % (a, k), lambda e: s64(fa(e) << k)
        b, fb = expr(leaves, d - 1)
        op = r.choice(['+%', '-%', 'xor', 'and', 'or', '*%', 'sel'])
        if op == 'sel':
            return '(if %s < %s { %s } else { %s })' % (a, b, b, a), lambda e: fb(e) if fa(e) < fb(e) else fa(e)
        if op in ('xor', 'and', 'or'):
            g = {'xor': lambda x, y: x ^ y, 'and': lambda x, y: x & y, 'or': lambda x, y: x | y}[op]
            return 'i64.%s(%s, %s)' % (op, a, b), lambda e: g(fa(e), fb(e))
        g = {'+%': lambda x, y: x + y, '-%': lambda x, y: x - y, '*%': lambda x, y: x * y}[op]
        return '(%s %s %s)' % (a, op, b), lambda e: s64(g(fa(e), fb(e)))
    def rd(o, f, pre):
        return '%s_%d.%s' % (pre, o + 8, f), lambda e, o=o, f=f: e[(o, f)]
    # statements in a turn: several updates of neighbours, each reading afresh
    steps = []
    for s in range(r.randint(1, 4)):
        target = r.choice(offs)
        leaves = [rd(o, f, 'r%d' % s) for o, f in reads] + [('i', lambda e: e['i']), ('p', lambda e: e['p'])]
        # often field by field the same operation, which makes pairs
        if r.random() < 0.6:
            op = r.choice(['+%', '-%', 'xor'])
            o1, o2 = r.choice(offs), r.choice(offs)
            perm = list(range(nf))
            if r.random() < 0.3: r.shuffle(perm)
            news = []
            for k, f in enumerate(fl):
                a, fa = rd(o1, f, 'r%d' % s); b, fb = rd(o2, fl[perm[k]], 'r%d' % s)
                g = {'+%': lambda x, y: s64(x + y), '-%': lambda x, y: s64(x - y), 'xor': lambda x, y: x ^ y}[op]
                t = 'i64.xor(%s, %s)' % (a, b) if op == 'xor' else '%s %s %s' % (a, op, b)
                news.append((t, lambda e, fa=fa, fb=fb, g=g: g(fa(e), fb(e))))
        else:
            news = [expr(leaves, r.randint(1, 3)) for f in fl]
        steps.append((target, news))
    out = 'import "std/vec.vow";\ntype P { p(%s) }\n' % ', '.join('%s: i64' % f for f in fl)
    out += 'proc kern(v: vec.Vec(P), p: i64) -> vec.Vec(P) {\n  let n = vec.len(v);\n  loop (i: i64 = %d, v: vec.Vec(P) = v) -> vec.Vec(P) where %d <= i, vec.len(v) == n {\n    if i < n - %d {\n' % (lo, lo, hi)
    cur = 'v'
    for s, (target, news) in enumerate(steps):
        for o in offs:
            out += '      let r%d_%d = %s[%s];\n' % (s, o + 8, cur, ix(o))
        out += '      let w%d = vec.set(%s, %s, P.p(%s));\n' % (s, cur, ix(target), ', '.join(t for t, f in news))
        out += '      ghost let _ = vec.len_set(%s, %s, P.p(%s));\n' % (cur, ix(target), ', '.join(t for t, f in news))
        cur = 'w%d' % s
    out += '      continue(i + 1, %s)\n    } else { break(v) }\n  }\n}\n' % cur
    main = '  let t = $"{123}"; let z = Str.len(t) - 3; Str.drop(t);\n'
    want = []
    for ci, n in enumerate(r.sample([0, 1, 3, 4, 5, 7, 8, 9, 16, 17, 33, 64], 3)):
        ks = [const(r) | 1 for _ in fl]
        p = const(r)
        main += '  let v%d = for i in 0..%d + z with v: vec.Vec(P) = vec.new(P) { vec.push(v, P.p(%s)) };\n' % (
            ci, n, ', '.join('i *%% %s +%% %d' % (lit(k), j) for j, k in enumerate(ks)))
        main += '  let w%d = kern(v%d, %s +%% z);\n' % (ci, ci, lit(p))
        main += '  let h%d = for i in 0..vec.len(w%d) with h: i64 = 0 { let x = w%d[i]; %s };\n' % (
            ci, ci, ci, 'h' + ''.join('' for f in fl)) if False else ''
        body = 'h'
        for f in fl: body = '(%s) *%% 1000003 +%% x.%s' % (body, f)
        main += '  let h%d = for i in 0..vec.len(w%d) with h: i64 = 0 { let x = w%d[i]; %s };\n  print_line(h%d);\n  vec.drop(w%d);\n' % (ci, ci, ci, body, ci, ci)
        v = [[s64(i * k + j) for j, k in enumerate(ks)] for i in range(n)]
        for i in range(lo, n - hi):
            for target, news in steps:
                e = {(o, f): v[i + o][k] for o in offs for k, f in enumerate(fl)}
                e['i'] = i; e['p'] = p
                v[i + target] = [g(e) for t, g in news]
        h = 0
        for x in v:
            for y in x: h = s64(h * 1000003 + y)
        want.append(str(h))
    return out + 'proc main() {\n' + main + '}\n', ''.join(x + '\n' for x in want)

if __name__ == '__main__':
    os.makedirs('work', exist_ok=True)
    seed, budget = int(sys.argv[1]), float(sys.argv[2])
    modes = sys.argv[3].split(',') if len(sys.argv) > 3 else ['native', 'noopt', 'avx2', 'wasm']
    t0 = time.time(); n = found = rejected = 0
    while time.time() - t0 < budget:
        src, want = gen(seed)
        path = 'work/r%d.vow' % seed
        open(path, 'w').write(src)
        rc, so, se = run([VOW, 'check', path], 60)
        if rc != 0:
            rejected += 1
            if rejected <= 2: print('rejected', seed, rc, so[-900:], se[-700:], flush=True)
            else: os.remove(path)
        else:
            res = build_run(path, 'work', 'r', modes)
            bad = judge(res, want); n += 1
            if bad:
                found += 1; open(path + '.want', 'w').write(want)
                print('BAD seed', seed, bad, [(m, res[m][0], res[m][1][-200:], res[m][2][-400:]) for m in bad][:3], flush=True)
                if found >= 4: break
            else: os.remove(path)
        seed += 1
    print('ran', n, 'found', found, 'rejected', rejected, 'last seed', seed)
