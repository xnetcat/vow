"""Calls and tail calls with many arguments of mixed classes (integers, floats, truth values, vectors), and records of them."""
import os, random, struct, sys, time
from common import *

TYPES = ['i64', 'f64', 'Bool', 'simd.u8x16', 'simd32.u8x32', 'simd.f64x2']
def fbits(x):
    return struct.unpack('<q', struct.pack('<d', x))[0]
def fl(x): 
    s = repr(float(x))
    return '(%s)' % s if s.startswith('-') else s

def lit_(t, r):
    if t == 'i64':
        v = r.choice([0, 1, -1, 1 << 40, MIN, (1 << 63) - 1, r.randint(-1000, 1000)]); return '(%s +%% z)' % lit(v), v
    if t == 'f64':
        v = r.choice([0.0, 1.0, -2.5, 100.25, 1e10]) ; return fl(v), v
    if t == 'Bool':
        v = r.random() < 0.5; return ('z == 0' if v else 'z != 0'), v
    if t == 'simd.f64x2':
        a, b = r.choice([0.0, 1.0, -3.5, 7.25]), r.choice([2.0, -1.0, 1024.0])
        return 'simd.f64x2.with_lane(simd.f64x2.splat(%s), 1, %s)' % (fl(a), fl(b)), [a, b]
    n = 16 if t == 'simd.u8x16' else 32
    a, k = r.randrange(256), r.randrange(n)
    b = r.randrange(256)
    base = [a] * n; base[k] = b
    m = t
    return '%s.with_lane(%s.splat(%d +%% z), %d, %d)' % (m, m, a, k, b), base

def expr(t, vars_, r, depth=2):
    names = [(n, i) for i, (n, tt) in enumerate(vars_) if tt == t]
    if not names or (depth <= 0) or r.random() < 0.3:
        if names:
            n, i = r.choice(names); return n, lambda e, n=n: e[n]
        s, v = lit_(t, r); s = s.replace(' +% z', '').replace('z == 0', '1 == 1').replace('z != 0', '1 != 1'); return s, lambda e, v=v: v
    a, fa = expr(t, vars_, r, depth - 1)
    b, fb = expr(t, vars_, r, depth - 1)
    if t == 'i64':
        op = r.choice(['+%', '-%', '*%', 'f', 'lane', 'bool'])
        if op == 'f':
            x, fx = expr('f64', vars_, r, depth - 1)
            return '(%s +%% f64.to_i64(%s))' % (a, x), lambda e: s64(fa(e) + to_i64(fx(e)))
        if op == 'lane':
            vt = r.choice(['simd.u8x16', 'simd32.u8x32'])
            v, fv = expr(vt, vars_, r, depth - 1)
            k = r.randrange(16 if vt == 'simd.u8x16' else 32)
            return '(%s *%% 31 +%% %s.lane(%s, %d))' % (a, vt, v, k), lambda e: s64(fa(e) * 31 + fv(e)[k])
        if op == 'bool':
            c, fc = expr('Bool', vars_, r, depth - 1)
            return '(if %s { %s } else { %s })' % (c, a, b), lambda e: fa(e) if fc(e) else fb(e)
        f = {'+%': lambda x, y: x + y, '-%': lambda x, y: x - y, '*%': lambda x, y: x * y}[op]
        return '(%s %s %s)' % (a, op, b), lambda e: s64(f(fa(e), fb(e)))
    if t == 'f64':
        op = r.choice(['+.', '-.', 'min', 'max', 'int', 'lane'])
        if op == 'int':
            x, fx = expr('i64', vars_, r, depth - 1)
            return 'f64.from_i64(i64.and(%s, 1023))' % x, lambda e: float(fx(e) & 1023)
        if op == 'lane':
            v, fv = expr('simd.f64x2', vars_, r, depth - 1)
            k = r.randrange(2)
            return '(%s +. simd.f64x2.lane(%s, %d))' % (a, v, k), lambda e: fa(e) + fv(e)[k]
        if op in ('min', 'max'):
            f = min if op == 'min' else max
            return 'f64.%s(%s, %s)' % (op, a, b), lambda e: f(fa(e) + 0.0, fb(e) + 0.0)
        return '(%s %s %s)' % (a, op, b), (lambda e: fa(e) + fb(e)) if op == '+.' else (lambda e: fa(e) - fb(e))
    if t == 'Bool':
        op = r.choice(['not', 'lt', 'flt'])
        if op == 'not':
            return '!(%s)' % a, lambda e: not fa(e)
        ty = 'i64' if op == 'lt' else 'f64'
        x, fx = expr(ty, vars_, r, depth - 1); y, fy = expr(ty, vars_, r, depth - 1)
        return '(%s %s %s)' % (x, '<' if op == 'lt' else '<.', y), lambda e: fx(e) < fy(e)
    if t == 'simd.f64x2':
        op = r.choice(['add', 'sub'])
        f = (lambda x, y: x + y) if op == 'add' else (lambda x, y: x - y)
        return 'simd.f64x2.%s(%s, %s)' % (op, a, b), lambda e: [f(x, y) for x, y in zip(fa(e), fb(e))]
    op = r.choice(['add', 'sub', 'xor', 'max', 'add_sat'])
    f = {'add': lambda x, y: (x + y) & 255, 'sub': lambda x, y: (x - y) & 255, 'xor': lambda x, y: x ^ y, 'max': max,
         'add_sat': lambda x, y: min(255, x + y)}[op]
    return '%s.%s(%s, %s)' % (t, op, a, b), lambda e: [f(x, y) for x, y in zip(fa(e), fb(e))]

def to_i64(x):
    if x != x: return 0
    if x >= 9.223372036854775807e18: return (1 << 63) - 1
    if x <= -9.223372036854775808e18: return MIN
    return int(x)

def checksum(vars_):
    parts, fs = [], []
    for n, t in vars_:
        if t == 'i64': parts.append(n); fs.append(lambda e, n=n: e[n])
        elif t == 'f64': parts.append('f64.to_i64(%s *. 16.0)' % n); fs.append(lambda e, n=n: to_i64(e[n] * 16.0))
        elif t == 'Bool': parts.append('(if %s { 1 } else { 2 })' % n); fs.append(lambda e, n=n: 1 if e[n] else 2)
        elif t == 'simd.f64x2':
            for k in range(2):
                parts.append('f64.to_i64(simd.f64x2.lane(%s, %d) *. 16.0)' % (n, k)); fs.append(lambda e, n=n, k=k: to_i64(e[n][k] * 16.0))
        else:
            for k in ([0, 7, 15] if t == 'simd.u8x16' else [0, 15, 16, 31]):
                parts.append('%s.lane(%s, %d)' % (t, n, k)); fs.append(lambda e, n=n, k=k: e[n][k])
    src = '0'
    for p in parts:
        src = '(%s) *%% 1000003 +%% %s' % (src, p)
    def f(e):
        h = 0
        for g in fs: h = s64(h * 1000003 + g(e))
        return h
    return src, f

def sig(vs): return ', '.join('%s: %s' % v for v in vs)

def gen(seed):
    r = random.Random(seed)
    kinds = r.sample(TYPES, r.randint(2, 6))
    def params(prefix, n): return [('%s%d' % (prefix, i), r.choice(kinds)) for i in range(n)]
    ps = params('a', r.randint(1, 6))
    qs = params('b', r.randint(6, 22))
    ms = params('m', r.randint(2, 18))
    fields = [r.choice(kinds) for _ in range(r.randint(1, 8))]
    out = 'import "std/simd.vow";\nimport "std/simd32.vow";\n'
    out += 'type Ret { ret(%s) }\n' % ', '.join('f%d: %s' % (i, t) for i, t in enumerate(fields))
    mf = [expr(t, ms, r, 3) for t in fields]
    out += 'fn mk(%s) -> Ret { Ret.ret(%s) }\n' % (sig(ms), ', '.join(s for s, f in mf))
    fvars = [('g%d' % i, t) for i, t in enumerate(fields)]
    pargs = [expr(t, ps, r) for _, t in ms]
    qp = qs + fvars
    to_q = [expr(t, ps + fvars, r) for _, t in qs]
    pm = [expr(t, qs, r) for _, t in ms]
    to_p = [expr(t, qp, r) for _, t in ps]
    self_q = [expr(t, qp, r) for _, t in qs]
    cond = expr('Bool', qp, r)
    pend, qend = checksum(ps), checksum(qs)
    unpack = 'let ret(%s) = mk(%%s);' % ', '.join(n for n, _ in fvars)
    out += 'rec {\n  proc tp(n: i64, %s) -> i64 {\n    if 0 < n {\n      %s\n      tq(n - 1, %s)\n    } else { %s }\n  }\n' % (
        sig(ps), unpack % ', '.join(s for s, f in pargs), ', '.join(s for s, f in to_q), pend[0])
    out += '  proc tq(n: i64, %s) -> i64 {\n    if 0 < n {\n      %s\n      if %s { tq(n - 1, %s) } else { tp(n - 1, %s) }\n    } else { %s }\n  }\n}\n' % (
        sig(qs), unpack % ', '.join(s for s, f in pm), cond[0], ', '.join(s for s, f in self_q), ', '.join(s for s, f in to_p), qend[0])

    def call_mk(args, e):
        env = {n: f(e) for (n, _), (s, f) in zip(ms, args)}
        for (g, _), (s, f) in zip(fvars, mf):
            e[g] = f(env)

    def run_(n, vals):
        which = 'p'
        while True:
            names = ps if which == 'p' else qs
            e = {nm: v for (nm, _), v in zip(names, vals)}
            if n <= 0:
                return (pend if which == 'p' else qend)[1](e)
            if which == 'p':
                call_mk(pargs, e)
                vals = [f(e) for s, f in to_q]; which = 'q'
            else:
                call_mk(pm, e)
                if cond[1](e):
                    vals = [f(e) for s, f in self_q]
                else:
                    vals = [f(e) for s, f in to_p]; which = 'p'
            n -= 1

    main = '  let t = $"{123}"; let z = Str.len(t) - 3; Str.drop(t);\n'
    want = []
    for ci, n in enumerate(r.sample([0, 1, 2, 3, 4, 7, 8, 12, 33], 4)):
        args = [lit_(t, r) for _, t in ps]
        main += '  let w%d = tp(%d +%% z, %s);\n  print_line(w%d);\n' % (ci, n, ', '.join(s for s, v in args), ci)
        want.append(str(run_(n, [v for s, v in args])))
    return out + 'proc main() {\n' + main + '}\n', ''.join(x + '\n' for x in want)

if __name__ == '__main__':
    os.makedirs('work', exist_ok=True)
    seed, budget = int(sys.argv[1]), float(sys.argv[2])
    modes = sys.argv[3].split(',') if len(sys.argv) > 3 else ['native', 'noopt', 'avx2', 'wasm', 'nosimd']
    t0 = time.time(); n = found = rejected = 0
    while time.time() - t0 < budget:
        src, want = gen(seed)
        path = 'work/g%d.vow' % seed
        open(path, 'w').write(src)
        rc, so, se = run([VOW, 'check', path], 60)
        if rc != 0:
            rejected += 1
            if rejected <= 2: print('rejected', seed, rc, so[-700:], se[-700:], flush=True)
            else: os.remove(path)
        else:
            res = build_run(path, 'work', 'g', modes)
            bad = judge(res, want); n += 1
            if bad:
                found += 1; open(path + '.want', 'w').write(want)
                print('BAD seed', seed, bad, [(m, res[m][0], res[m][1][-200:], res[m][2][-400:]) for m in bad][:3], flush=True)
                if found >= 4: break
            else: os.remove(path)
        seed += 1
    print('ran', n, 'found', found, 'rejected', rejected, 'last seed', seed)
