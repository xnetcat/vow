"""Random float loops and straight-line code, the answer computed in Python."""
import os, random, struct, math, sys, time
from common import *

NAN = float('nan'); INF = float('inf')
SPECIAL = [0.0, -0.0, 1.0, -1.0, 1.5, -2.5, 0.5, -0.5, 2.5, 3.5, 0.1, 1e-45, 1e-40, 1.17549435e-38, 5e-324, 2.2250738585072014e-308,
           3.4028234663852886e38, 3.4028235677973366e38, 1e39, -1e39, 1e300, 1.7976931348623157e308, 9007199254740993.0,
           9.223372036854775e18, -9.223372036854775808e18, 4503599627370495.5, 4503599627370497.0, 0.49999999999999994,
           16777217.0, 1.0000000596046448, -7.0, 100.0, 1/3, INF, -INF, NAN, 2147483648.5, -0.4]

def bits(x):
    return 0x7ff8000000000000 if x != x else struct.unpack('<q', struct.pack('<d', x))[0]
def f32(x):
    if x != x or math.isinf(x): return x
    try:
        return struct.unpack('<f', struct.pack('<f', x))[0]
    except OverflowError:
        return math.copysign(INF, x) if abs(x) >= float.fromhex('0x1.ffffffp127') else math.copysign(float.fromhex('0x1.fffffep127'), x)
def div(a, b):
    if a != a or b != b: return NAN
    if b == 0:
        if a == 0: return NAN
        return math.copysign(INF, a) * math.copysign(1, b)
    return a / b
def mul(a, b): return a * b
def fmin(a, b):
    if a != a or b != b: return NAN
    if a == b: return a if math.copysign(1, a) < 0 else b
    return a if a < b else b
def fmax(a, b):
    if a != a or b != b: return NAN
    if a == b: return b if math.copysign(1, a) < 0 else a
    return a if a > b else b
def rnd(f):
    def g(x):
        if x != x or math.isinf(x): return x
        return math.copysign(float(f(x)), x)
    return g
def sqrt(x):
    if x != x or x < 0: return NAN
    if x == 0 or x == INF: return x
    return math.sqrt(x)
def to_i64(x):
    if x != x: return 0
    if x >= 9.223372036854775807e18: return (1 << 63) - 1
    if x <= -9.223372036854775808e18: return MIN
    return int(x)

def flit(x):
    if x != x: return '(0.0 /. 0.0)'
    if math.isinf(x): return '(1.0 /. 0.0)' if x > 0 else '(-1.0 /. 0.0)'
    s = repr(x)
    if 'e' in s:
        m, e = s.split('e')
        if '.' not in m: m += '.0'
        s = m + 'e' + str(int(e))
    return '(%s)' % s if s.startswith('-') else s

class G:
    def __init__(s, r, leaves): s.r, s.leaves = r, leaves
    def expr(s, d):
        r = s.r
        if d <= 0 or r.random() < 0.2:
            if r.random() < 0.8: return r.choice(s.leaves)
            x = r.choice(SPECIAL); return flit(x), lambda e, x=x: x
        k = r.choice(['bin'] * 7 + ['un', 'un', 'minmax', 'minmax', 'sel', 'sel', 'int', 'f32'])
        a, fa = s.expr(d - 1)
        if k == 'un':
            op = r.choice(['neg', 'abs', 'sqrt', 'floor', 'ceil', 'trunc', 'round'])
            f = {'neg': lambda x: -x, 'abs': abs, 'sqrt': sqrt, 'floor': rnd(math.floor), 'ceil': rnd(math.ceil),
                 'trunc': rnd(math.trunc), 'round': rnd(round)}[op]
            return 'f64.%s(%s)' % (op, a), lambda e: f(fa(e))
        if k == 'int':
            m = r.choice([1, 3, 1 << 40, -1, (1 << 62) + 1, 1 << 53])
            return 'f64.from_i64(f64.to_i64(%s) *%% %d)' % (a, m) if m > 0 else 'f64.from_i64(f64.to_i64(%s) *%% (%d))' % (a, m), lambda e: float(s64(to_i64(fa(e)) * m))
        if k == 'f32':
            return 'F32s.round(%s)' % a, lambda e: f32(fa(e))
        b, fb = s.expr(d - 1)
        if k == 'bin':
            op = r.choice(['+.', '-.', '*.', '/.'])
            f = {'+.': lambda x, y: x + y, '-.': lambda x, y: x - y, '*.': mul, '/.': div}[op]
            return '(%s %s %s)' % (a, op, b), lambda e: f(fa(e), fb(e))
        if k == 'minmax':
            op = r.choice(['min', 'max']); f = fmin if op == 'min' else fmax
            return 'f64.%s(%s, %s)' % (op, a, b), lambda e: f(fa(e), fb(e))
        c, fc = s.cond(d - 1)
        return '(if %s { %s } else { %s })' % (c, a, b), lambda e: fa(e) if fc(e) else fb(e)
    def cond(s, d):
        r = s.r
        a, fa = s.expr(d); b, fb = s.expr(min(d, 1))
        op = r.choice(['<.', '<=.', '==.', '>.', '>=.'])
        f = {'<.': lambda x, y: x < y, '<=.': lambda x, y: x <= y, '==.': lambda x, y: x == y, '>.': lambda x, y: x > y, '>=.': lambda x, y: x >= y}[op]
        t, ft = '%s %s %s' % (a, op, b), lambda e: f(fa(e), fb(e))
        if r.random() < 0.25:
            return '!(%s)' % t, lambda e: not ft(e)
        if r.random() < 0.15:
            t2, f2 = s.cond(0); j = r.choice(['&&', '||'])
            return '(%s) %s (%s)' % (t, j, t2), (lambda e: ft(e) and f2(e)) if j == '&&' else (lambda e: ft(e) or f2(e))
        return t, ft

def data(n, k1, k2):
    out = []
    for i in range(n):
        j = (i * k1 + k2) % len(SPECIAL)
        out.append(SPECIAL[j] if (i + k2) % 3 else float(i * k1 % 1000 - 500) / 8.0)
    return out

def gen(seed):
    r = random.Random(seed)
    head = ''
    main = '  let t = $"{123}"; let z = Str.len(t) - 3; Str.drop(t);\n'
    want = []
    specials = 'fn sp(j: i64) -> f64 {\n  match j {\n' + ''.join('    %d => %s,\n' % (j, flit(x)) for j, x in enumerate(SPECIAL[:-1])) + '    _ => %s,\n  }\n}\n' % flit(SPECIAL[-1])
    head += specials
    for kn in range(2):
        nin = r.randint(1, 3)
        ins = [(chr(97 + j), r.choice(['f64', 'f32'])) for j in range(nin)]
        outt = r.choice(['f64', 'f32'])
        offs = r.choice([[0], [0], [0, 1], [-1, 0, 1], [0, 3], [-4, 0, 4], [-8, 0, 8]])
        lo, hi = -min(offs), max(offs)
        leaves = [('p', lambda e: e['p']), ('q', lambda e: e['q']), ('f64.from_i64(i)', lambda e: float(e['i']))]
        arrs = ins + ([('w', outt)] if r.random() < 0.4 else [])
        for nm, t in arrs:
            for o in offs:
                ix = 'i' if o == 0 else 'i %s %d' % ('+' if o > 0 else '-', abs(o))
                leaves += [('%s[%s]' % (nm, ix), lambda e, nm=nm, o=o: e[nm][e['i'] + o])] * 3
        g = G(r, leaves)
        ex, fx = g.expr(r.randint(1, 4))
        reds = []
        for k in range(r.choice([0, 1, 2, 3, 4])):
            kind = r.choice(['min', 'max', 'sum', 'prod', 'count'])
            t, f = g.expr(r.randint(0, 3))
            c = g.cond(1) if kind == 'count' else None
            init = r.choice(SPECIAL) if kind != 'count' else 0.0
            reds.append((kind, t, f, init, c))
        ty = {'f64': 'Array(f64, n)', 'f32': 'F32s(n)'}
        mod = {'f64': 'Array', 'f32': 'F32s'}
        fields = ''.join(', s%d: f64' % k for k in range(len(reds)))
        rt = 'R%d' % kn
        head += 'type %s(n: i64) : Own { r%d(w: %s%s) }\n' % (rt, kn, ty[outt], fields)
        head += 'proc k%d(n: i64%s, w: %s, p: f64, q: f64) -> %s(n) where 0 <= n {\n' % (kn, ''.join(', ref %s: %s' % (nm, ty[t]) for nm, t in ins), ty[outt], rt)
        lv = ''.join(', s%d: f64 = %s' % (k, flit(x[3])) for k, x in enumerate(reds))
        ks = ''.join(', s%d' % k for k in range(len(reds)))
        head += '  loop (i: i64 = %d, w: %s = w%s) -> %s(n) where %d <= i {\n    if i < n - %d {\n' % (lo, ty[outt], lv, rt, lo, hi)
        for k, (kind, t, f, init, c) in enumerate(reds):
            s = 's%d' % k
            u = {'min': 'f64.min(%s, %s)' % (s, t), 'max': 'f64.max(%s, %s)' % (s, t), 'sum': '%s +. %s' % (s, t), 'prod': '%s *. %s' % (s, t)}.get(kind)
            if kind == 'count':
                u = 'if %s { %s +. 1.0 } else { %s }' % (c[0], s, s)
            head += '      let n%d = %s;\n' % (k, u)
        head += '      let w2 = %s.set(w, i, %s);\n' % (mod[outt], ex)
        head += '      continue(i + 1, w2%s)\n    } else { break(%s.r%d(w%s)) }\n  }\n}\n' % (''.join(', n%d' % k for k in range(len(reds))), rt, kn, ks)
        ns = r.sample([0, 1, 2, 3, 4, 5, 7, 8, 9, 15, 16, 17, 31, 32, 33, 63, 64, 65, 100], 4)
        for ci, n in enumerate(ns):
            tag = '%d_%d' % (kn, ci)
            main += '  let n_%s = std.max(0, %d + z);\n' % (tag, n)
            d = {}
            for nm, t in ins + [('w', outt)]:
                k1, k2 = r.randint(1, 50), r.randint(0, 50)
                vals = data(n, k1, k2)
                if t == 'f32': vals = [f32(v) for v in vals]
                d[nm] = vals
                raw = 'if i64.rem(i + %d, 3) != 0 { sp(i64.rem(i * %d + %d, %d)) } else { f64.from_i64(i64.rem(i * %d, 1000) - 500) /. 8.0 }' % (k2, k1, k2, len(SPECIAL), k1)
                v = '%s_%s' % (nm, tag)
                main += '  let %s = for i in 0..n_%s with x: %s = %s.new(n_%s, 0.0) { if i < 1000 { %s.set(x, i, %s) } else { x } };\n' % (
                    v, tag, ty[t].replace('n)', 'n_%s)' % tag), mod[t], tag, mod[t], raw)
            p, q = r.choice(SPECIAL), r.choice(SPECIAL)
            main += '  let r%d(w2_%s%s) = k%d(n_%s%s, w_%s, %s, %s);\n' % (kn, tag, ''.join(', s%d_%s' % (k, tag) for k in range(len(reds))), kn, tag,
                    ''.join(', %s_%s' % (nm, tag) for nm, t in ins), tag, flit(p), flit(q))
            main += '  let h_%s = for i in 0..n_%s with h: i64 = 0 { h *%% 1000003 +%% f64.to_bits(w2_%s[i]) };\n' % (tag, tag, tag)
            main += '  print_line($"%s");\n' % ' '.join(['{h_%s}' % tag] + ['{f64.to_bits(s%d_%s)}' % (k, tag) for k in range(len(reds))])
            main += ''.join('  %s.drop(%s_%s);\n' % (mod[t], nm, tag) for nm, t in ins)
            main += '  %s.drop(w2_%s);\n' % (mod[outt], tag)
            w = d.pop('w')
            e = dict(d); e.update(p=p, q=q, w=w)
            s = [x[3] for x in reds]
            for i in range(lo, n - hi):
                e['i'] = i
                new = []
                for k, (kind, t, f, init, c) in enumerate(reds):
                    v = s[k]
                    if kind == 'count':
                        v = v + 1.0 if c[1](e) else v
                    else:
                        x = f(e)
                        v = {'min': fmin, 'max': fmax, 'sum': lambda a, b: a + b, 'prod': mul}[kind](v, x)
                    new.append(v)
                val = fx(e)
                w[i] = f32(val) if outt == 'f32' else val
                s = new
            h = 0
            for v in w: h = s64(h * 1000003 + bits(v))
            want.append(' '.join(map(str, [h] + [bits(v) for v in s])))
    return head + 'proc main() {\n' + main + '}\n', ''.join(x + '\n' for x in want)

if __name__ == '__main__':
    os.makedirs('work', exist_ok=True)
    seed, budget = int(sys.argv[1]), float(sys.argv[2])
    modes = sys.argv[3].split(',') if len(sys.argv) > 3 else ['native', 'noopt', 'avx2', 'wasm']
    t0 = time.time(); n = found = rejected = 0
    while time.time() - t0 < budget:
        src, want = gen(seed)
        path = 'work/f%d.vow' % seed
        open(path, 'w').write(src)
        rc, so, se = run([VOW, 'check', path], 60)
        if rc != 0:
            rejected += 1
            if rejected <= 2: print('rejected', seed, rc, so[-800:], se[-800:], flush=True)
            else: os.remove(path)
        else:
            res = build_run(path, 'work', 'f', modes)
            bad = judge(res, want)
            n += 1
            if bad:
                found += 1
                open(path + '.want', 'w').write(want)
                print('BAD seed', seed, bad, [(m, res[m][0], res[m][2][-600:]) for m in bad][:2], flush=True)
                if found >= 6: break
            else:
                os.remove(path)
        seed += 1
    print('ran', n, 'found', found, 'rejected', rejected, 'last seed', seed)
