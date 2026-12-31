"""Loops over arrays with `i64.div` and `i64.rem` by constants and by numbers that are not, and shifts by numbers that are not,
over the whole range of `i64`. Vectors divide through floats, which is exact only up to some size: the data sits around those sizes."""
import random
from common import *
from drive import main

SIZE = 512
DIVS = [1, -1, 2, -2, 3, -3, 5, 7, 8, -8, 10, 100, 1000, -1000, 1 << 10, 1 << 16, -(1 << 16), (1 << 21) - 1, 1 << 21,
        (1 << 24) + 1, (1 << 31) - 1, 1 << 31, (1 << 31) + 1, -(1 << 31), (1 << 32) - 1, 1 << 32, (1 << 32) + 1,
        (1 << 49) + 1, (1 << 50) - 1, 1 << 50, (1 << 50) + 1, -(1 << 50), 1 << 52, (1 << 53) + 1, 1 << 62, (1 << 63) - 1,
        MIN, MIN + 1, 641, 65535, 65537, 6700417]
EDGES = [1 << k for k in (7, 8, 15, 16, 20, 21, 22, 23, 24, 30, 31, 32, 33, 48, 49, 50, 51, 52, 53, 54, 61, 62)]
EDGES = EDGES + [e - 1 for e in EDGES] + [e + 1 for e in EDGES] + [(1 << 63) - 1, (1 << 63) - 2, MIN, MIN + 1, 0, 1, 2]
EDGES = EDGES + [s64(-e) for e in EDGES]
COUNTS = [0, 1, 2, 3, 7, 8, 9, 15, 16, 17, 31, 32, 33, 47, 48, 62, 63, 64, 65, 66, 95, 96, 127, 128, 129, 255, 256,
          -1, -2, -7, -8, -31, -32, -63, -64, -65, -128, -256, MIN, (1 << 63) - 1, (1 << 32), (1 << 32) + 1]


def tables(r):
    def small():
        return r.choice([0, 1, -1, 2, -2, 3, 5, 7, -7, 8, 10, 100, -100, 127, -128, 255, 1000, r.randint(-40, 40),
                         r.randint(-1 << 15, 1 << 15), r.randint(-1 << 31, (1 << 31) - 1)])

    def near():
        d = r.choice(DIVS)
        d = abs(d) or 1
        top = r.choice([1 << 21, 1 << 24, 1 << 31, 1 << 32, 1 << 50, 1 << 51, 1 << 52, 1 << 53, 1 << 62])
        top = max(top + r.randint(-3, 3), 0)
        q = top // d + r.choice([-1, 0, 0, 1])
        v = q * d + r.choice([-1, 0, 1, d - 1, d // 2])
        return s64(v if r.random() < 0.5 else -v)

    ts = {
        'small': [small() for _ in range(SIZE)],
        'edge': [r.choice(EDGES) for _ in range(SIZE)],
        'near': [near() for _ in range(SIZE)],
        'rare': [small() for _ in range(SIZE)],
        'count': [r.choice(COUNTS) if r.random() < 0.7 else r.randint(0, 63) for _ in range(SIZE)],
        'any': [s64(r.getrandbits(64)) if r.random() < 0.5 else small() for _ in range(SIZE)],
    }
    # A few numbers that are too large for floats among small ones, so that a vector loop begins and then gives up.
    for _ in range(r.randint(1, 4)):
        ts['rare'][r.randrange(SIZE)] = r.choice(EDGES)
    return ts


class G:
    def __init__(self, r, leaves, mean):
        self.r, self.leaves, self.mean = r, leaves, mean

    def leaf(self):
        r = self.r
        if r.random() < 0.9:
            return r.choice(self.leaves)
        k = r.choice(EDGES + DIVS + [r.randint(-9, 9)] * 20)
        return (lit(k), lambda e, k=k: k)

    def count(self, depth):
        r = self.r
        if r.random() < 0.6:
            return r.choice([x for x in self.leaves if x[0].startswith(('sh', 'm[i', 's[i', 'c[i', 'f[i'))] or self.leaves)
        return self.expr(depth - 1)

    def fits(self, depth):
        """An expression whose value has 32 bits or just more, as the compiler can see."""
        r = self.r
        if depth <= 0 or r.random() < 0.45:
            if r.random() < 0.85:
                return r.choice(self.small)
            k = r.choice([x for x in DIVS + [r.randint(-9, 9)] * 20 if -(1 << 31) <= x < (1 << 31)])
            return (lit(k), lambda e, k=k: k)
        kind = r.choice(['wrap', 'mask', 'sar', 'minmax', 'sel', 'sum', 'div'])
        if kind == 'wrap':
            a, fa = self.expr(depth - 1)
            w, bits = r.choice([('i32', 32), ('i16', 16)])
            return ('(%s.wrap(%s) +%% 0)' % (w, a), lambda e: wrapn(fa(e), bits))
        if kind == 'mask':
            a, fa = self.expr(depth - 1)
            k = (1 << r.choice([8, 15, 16, 20, 21, 22, 23, 24, 31, 32])) - 1
            return ('i64.and(%s, %d)' % (a, k), lambda e: s64(fa(e) & k))
        if kind == 'sar':
            a, fa = self.expr(depth - 1)
            n = r.choice([32, 33, 40, 43, 48, 56])
            return ('i64.shr_s(%s, %d)' % (a, n), lambda e: fa(e) >> n)
        a, fa = self.fits(depth - 1)
        b, fb = self.fits(depth - 1)
        if kind == 'minmax':
            op = r.choice(['min', 'max'])
            f = min if op == 'min' else max
            return ('std.%s(%s, %s)' % (op, a, b), lambda e: f(fa(e), fb(e)))
        if kind == 'sel':
            c, fc = self.cond(1)
            return ('(if %s { %s } else { %s })' % (c, a, b), lambda e: fa(e) if fc(e) else fb(e))
        if kind == 'sum':
            op = r.choice(['+%', '-%'])
            f = (lambda x, y: x + y) if op == '+%' else (lambda x, y: x - y)
            return ('(%s %s %s)' % (a, op, b), lambda e: s64(f(fa(e), fb(e))))
        op = r.choice(['div', 'rem'])
        f = cdiv if op == 'div' else crem
        k = r.choice([0, -1, 7])
        return ('g%s(%s, %s, %s)' % (op, a, b, lit(k)), lambda e: f(fa(e), fb(e)) if fb(e) != 0 else k)

    def divisor(self, depth):
        r = self.r
        x = r.random()
        if x < 0.35:
            k = r.choice(DIVS)
            return ('lit', k)
        if x < 0.65:
            return ('inv', r.choice([('dv', lambda e: e['dv']), ('du', lambda e: e['du'])]))
        if x < 0.85:
            mem = [l for l in self.leaves if '[i' in l[0]]
            return ('var', r.choice(mem))
        return ('var', self.expr(depth - 1))

    def expr(self, depth):
        r = self.r
        if depth <= 0 or r.random() < 0.18:
            return self.leaf()
        kind = r.choice(['div'] * 7 + ['shift'] * 5 + ['mask'] * 3 + ['bin'] * 4 + ['sel', 'wrap', 'minmax', 'shiftc'])
        if kind == 'div' and self.style == 'fits':
            op = r.choice(['div', 'rem'])
            f = cdiv if op == 'div' else crem
            a, fa = self.fits(depth - 1)
            x = r.random()
            if x < 0.15:
                d = r.choice(DIVS)
                return ('i64.%s(%s, %s)' % (op, a, lit(d)), lambda e: f(fa(e), d))
            if x < 0.55:
                b, fb = r.choice([('dv', lambda e: e['dv']), ('du', lambda e: e['du'])])
                return ('i64.%s(%s, %s)' % (op, a, b), lambda e: f(fa(e), fb(e)))
            b, fb = self.fits(1 if self.tiny else depth - 1)
            if x < 0.85:
                low = r.random() < 0.6
                return ('i64.%s(%s, std.%s(%d, %s))' % (op, a, 'max' if low else 'min', 1 if low else -1, b),
                        (lambda e: f(fa(e), max(1, fb(e)))) if low else (lambda e: f(fa(e), min(-1, fb(e)))))
            k = r.choice([0, -1, 7, MIN])
            return ('g%s(%s, %s, %s)' % (op, a, b, lit(k)), lambda e: f(fa(e), fb(e)) if fb(e) != 0 else k)
        a, fa = self.expr(depth - 1)
        if kind == 'div':
            op = r.choice(['div', 'rem'])
            f = cdiv if op == 'div' else crem
            how, d = self.divisor(depth)
            if how == 'lit':
                return ('i64.%s(%s, %s)' % (op, a, lit(d)), lambda e: f(fa(e), d))
            b, fb = d
            if how == 'var' and r.random() < 0.6:
                return ('i64.%s(%s, std.max(1, %s))' % (op, a, b), lambda e: f(fa(e), max(1, fb(e))))
            if how == 'inv':
                return ('i64.%s(%s, %s)' % (op, a, b), lambda e: f(fa(e), fb(e)))
            k = r.choice([0, -1, 7, MIN])
            return ('g%s(%s, %s, %s)' % (op, a, b, lit(k)), lambda e: f(fa(e), fb(e)) if fb(e) != 0 else k)
        if kind == 'shift':
            op = r.choice(['shl', 'shr_u', 'shr_s'])
            b, fb = self.count(depth)
            return ('i64.%s(%s, %s)' % (op, a, b), lambda e: shift(op, fa(e), fb(e)))
        if kind == 'shiftc':
            op = r.choice(['shl', 'shr_u', 'shr_s'])
            k = r.choice([0, 1, 7, 8, 13, 31, 32, 33, 43, 63, 64, -1])
            return ('i64.%s(%s, %s)' % (op, a, lit(k)), lambda e: shift(op, fa(e), k))
        if kind == 'mask':
            bits = r.choice([7, 8, 15, 16, 20, 21, 22, 23, 24, 31, 32, 33, 49, 50, 51, 53])
            how = r.choice(['and', 'sar', 'shr', 'low'])
            if how == 'and':
                k = (1 << bits) - 1
                return ('i64.and(%s, %d)' % (a, k), lambda e: s64(fa(e) & k))
            if how == 'low':
                k = -(1 << bits)
                return ('i64.or(%s, %s)' % (a, lit(k)), lambda e: s64(fa(e) | k))
            op = 'shr_s' if how == 'sar' else 'shr_u'
            n = 64 - bits - (1 if how == 'sar' else 0)
            return ('i64.%s(%s, %d)' % (op, a, n), lambda e: shift(op, fa(e), n))
        if kind == 'wrap':
            w, bits, signed = r.choice([('i32', 32, True), ('i16', 16, True), ('u8', 8, False)])
            return ('(%s.wrap(%s) +%% 0)' % (w, a), lambda e: wrapn(fa(e), bits) if signed else fa(e) & 255)
        b, fb = self.expr(depth - 1)
        if kind == 'bin':
            op = r.choice(['+%', '-%', '+%', '-%', 'and', 'or', 'xor'] + ([] if self.tiny or self.mean or self.style == 'fits' and r.random() < 0.9 else ['*%'] * 3))
            if op in ('+%', '-%', '*%'):
                f = {'+%': lambda x, y: x + y, '-%': lambda x, y: x - y, '*%': lambda x, y: x * y}[op]
                return ('(%s %s %s)' % (a, op, b), lambda e: s64(f(fa(e), fb(e))))
            f = {'and': lambda x, y: x & y, 'or': lambda x, y: x | y, 'xor': lambda x, y: x ^ y}[op]
            return ('i64.%s(%s, %s)' % (op, a, b), lambda e: s64(f(fa(e), fb(e))))
        if kind == 'minmax':
            op = r.choice(['min', 'max'])
            f = min if op == 'min' else max
            return ('std.%s(%s, %s)' % (op, a, b), lambda e: f(fa(e), fb(e)))
        c, fc = self.cond(depth - 1)
        return ('(if %s { %s } else { %s })' % (c, a, b), lambda e: fa(e) if fc(e) else fb(e))

    def cond(self, depth):
        r = self.r
        a, fa = self.expr(depth)
        b, fb = self.expr(min(depth, 1))
        op = r.choice(['<', '<=', '==', '!=', '>', '>='])
        f = {'<': lambda x, y: x < y, '<=': lambda x, y: x <= y, '==': lambda x, y: x == y,
             '!=': lambda x, y: x != y, '>': lambda x, y: x > y, '>=': lambda x, y: x >= y}[op]
        return ('%s %s %s' % (a, op, b), lambda e: f(fa(e), fb(e)))


def shift(op, x, k):
    k &= 63
    if op == 'shl':
        return s64(x << k)
    if op == 'shr_u':
        return s64((x & (M - 1)) >> k)
    return x >> k


TY = {'i64': 'Array(i64, n)', 'i32': 'I32s(n)', 'i16': 'I16s(n)', 'u8': 'Bytes(n)'}
MOD = {'i64': 'Array', 'i32': 'I32s', 'i16': 'I16s', 'u8': 'Bytes'}
BITS = {'i64': (64, True), 'i32': (32, True), 'i16': (16, True), 'u8': (8, False)}


def narrow(v, t):
    bits, signed = BITS[t]
    return wrapn(v, bits) if signed else v & 255


def kernel(r, name, mean):
    # a, b: the whole range; c, m: 32 bits; s, f: narrow. All of them may be divisors and shift counts.
    pool = [('a', 'i64'), ('b', 'i64'), ('c', 'i32'), ('m', 'i32'), ('s', 'i16'), ('f', 'u8')]
    inputs = sorted(r.sample(pool, r.randint(1, 4 if mean else 3)))
    if all(t == 'i64' for _, t in inputs):
        inputs.append(r.choice(pool[2:]))
    out = r.choice(['i64', 'i64', 'i32', 'i32', 'i16', 'u8'])
    leaves = [('i', lambda e: e['i']), ('dv', lambda e: e['dv']), ('du', lambda e: e['du']), ('sh', lambda e: e['sh'])]
    reads_w = r.random() < 0.3
    for nm, t in inputs + ([('w', out)] if reads_w else []):
        leaves += [('%s[i]' % nm, lambda e, nm=nm: e[nm][e['i']])] * 5
    g = G(r, leaves, mean)
    g.tiny = not mean and r.random() < 0.7
    g.style = 'fits' if mean else r.choice(['fits', 'fits', 'wide'])
    g.small = []
    for nm, t in inputs:
        if t in ('i32', 'i16', 'u8'):
            g.small += [('%s[i]' % nm, lambda e, nm=nm: e[nm][e['i']])] * 3
        else:
            g.small += [('i64.shr_s(%s[i], 32)' % nm, lambda e, nm=nm: e[nm][e['i']] >> 32),
                        ('i64.and(%s[i], 4294967295)' % nm, lambda e, nm=nm: e[nm][e['i']] & 0xffffffff)]
    lets = []
    # Most loops are small: vectors are made only where they pay, and one operation that has none keeps a loop scalar.
    tiny = g.tiny
    for k in range(r.choice([3, 6, 12, 24]) if mean else 0 if tiny else r.randint(0, 2)):
        t, f = g.fits(2) if mean else g.expr(r.randint(1, 3))
        lets.append(('t%d' % k, t, f))
        leaves += [('t%d' % k, lambda e, k=k: e['t%d' % k])] * (2 if mean else 4)
    ex, fx = g.expr(r.randint(1, 2 if tiny else 4))
    if mean:
        for nm, _, _ in r.sample(lets, min(len(lets), 6)):
            ex = '(i64.shl(%s, 1) +%% %s)' % (ex, nm)
            fx = lambda e, fx=fx, nm=nm: s64(fx(e) * 2 + e[nm])
    conv = r.choice(['wrap', 'wrap', 'clamp']) if out != 'i64' else 'none'
    if out == 'i64':
        cex, cf = ex, lambda v: v
    elif conv == 'wrap':
        cex, cf = '%s.wrap(%s)' % (out, ex), lambda v: narrow(v, out)
    else:
        lo, hi = {'i32': (-2147483648, 2147483647), 'i16': (-32768, 32767), 'u8': (0, 255)}[out]
        cex, cf = 'std.max(%s, std.min(%s, %d))' % (lit(lo), ex, hi), lambda v: max(lo, min(v, hi))
    reds = []
    for k in range(r.choice([0, 0, 1]) if tiny else r.choice([0, 1, 1, 2, 3]) + (2 if mean else 0)):
        kind = r.choice(['sum', 'sum', 'xor', 'max', 'min', 'count'])
        t, f = g.expr(1 if tiny else r.randint(1, 3))
        init = {'sum': r.choice(EDGES), 'xor': r.choice(EDGES), 'max': r.choice([MIN, 0]),
                'min': r.choice([(1 << 63) - 1, 0]), 'count': 0}[kind]
        c = fc = None
        if kind == 'count' or r.random() < 0.15:
            c, fc = g.cond(2)
        reds.append((kind, t, f, init, c, fc))
    rt = 'R_%s' % name
    fields = ''.join(', s%d: i64' % k for k in range(len(reds)))
    src = 'type %s(n: i64) : Own { %s(w: %s%s) }\n' % (rt, rt.lower(), TY[out], fields)
    params = ''.join(', ref %s: %s' % (nm, TY[t]) for nm, t in inputs)
    src += ('proc %s(n: i64%s, w: %s, dv: i64, du: i64, sh: i64) -> %s(n) where 0 <= n, dv != 0, du != 0 {\n'
            % (name, params, TY[out], rt))
    lv = ''.join(', s%d: i64 = %s' % (k, lit(x[3])) for k, x in enumerate(reds))
    ks = ''.join(', s%d' % k for k in range(len(reds)))
    src += '  loop (i: i64 = 0, w: %s = w%s) -> %s(n) where 0 <= i {\n' % (TY[out], lv, rt)
    src += '    if i < n {\n'
    for nm, t, f in lets:
        src += '      let %s = %s;\n' % (nm, t)
    for k, (kind, t, f, init, c, fc) in enumerate(reds):
        s = 's%d' % k
        u = {'sum': '%s +%% %s' % (s, t), 'xor': 'i64.xor(%s, %s)' % (s, t), 'max': 'std.max(%s, %s)' % (s, t),
             'min': 'std.min(%s, %s)' % (s, t), 'count': '%s +%% 1' % s}[kind]
        if c:
            u = 'if %s { %s } else { %s }' % (c, u, s)
        src += '      let n%d = %s;\n' % (k, u)
    nks = ''.join(', n%d' % k for k in range(len(reds)))
    src += '      let w2 = %s.set(w, i, %s);\n' % (MOD[out], cex)
    src += '      continue(i + 1, w2%s)\n' % nks
    src += '    } else { break(%s.%s(w%s)) }\n  }\n}\n' % (rt, rt.lower(), ks)

    def py(n, data, w, dv, du, sh):
        e = dict(data)
        e.update(dv=dv, du=du, sh=sh, w=w)
        s = [x[3] for x in reds]
        for i in range(n):
            e['i'] = i
            for nm, t, f in lets:
                e[nm] = f(e)
            new = []
            for k, (kind, t, f, init, c, fc) in enumerate(reds):
                v = s[k]
                if not fc or fc(e):
                    if kind == 'count':
                        v = s64(v + 1)
                    else:
                        x = f(e)
                        v = s64(v + x) if kind == 'sum' else v ^ x if kind == 'xor' else max(v, x) if kind == 'max' else min(v, x)
                new.append(v)
            w[i] = cf(fx(e))
            s = new
        return s

    return src, py, inputs, out, len(reds), rt


def gen(seed, mean):
    r = random.Random(seed)
    ts = tables(r)
    out = 'import "std/i32.vow";\nimport "std/i16.vow";\nimport "std/u8.vow";\nimport "std/vec.vow";\n'
    for nm, vals in ts.items():
        out += 'const T_%s: vec.Table(i64, _) = [%s];\n' % (nm, ', '.join(map(str, vals)))
    out += ('fn gdiv(a: i64, b: i64, k: i64) -> i64 { if b != 0 { i64.div(a, b) } else { k } }\n'
            'fn grem(a: i64, b: i64, k: i64) -> i64 { if b != 0 { i64.rem(a, b) } else { k } }\n')
    for t in TY:
        item = 'v' if t == 'i64' else '%s.wrap(v)' % t
        out += ('proc fill_%s(n: i64, ref t: vec.Vec(i64), off: i64, st: i64, z: i64) -> %s where 0 <= n {\n'
                '  for i in 0..n with x: %s = %s.new(n, 0) {\n'
                '    let j = i64.and(off +%% i *%% st, %d);\n'
                '    let v = if 0 <= j && j < vec.len(t) { t[j] +%% z } else { 0 };\n'
                '    %s.set(x, i, %s)\n'
                '  }\n}\n') % (t, TY[t], TY[t], MOD[t], SIZE - 1, MOD[t], item)
    main_ = '  let t = $"{123}"; let z = Str.len(t) - 3; Str.drop(t);\n'
    expect = []
    for kn in range(3):
        name = 'k%d' % kn
        src, py, inputs, ot, nred, rt = kernel(r, name, mean)
        out += src
        call, grow = name, r.choice([0, 1, 31, 49, 61])
        if mean:
            call = 'n_' + name
            params = ''.join(', ref %s: %s' % (nm, TY[t]) for nm, t in inputs)
            s_ = ''.join(', s%d' % k for k in range(nred))
            a_ = ''.join(', c%d' % k for k in range(nred))
            out += ('proc %s(n: i64%s, w: %s, dv: i64, du: i64, sh: i64) -> %s(n) where 0 <= n, dv != 0, du != 0 {\n'
                    '  loop (q: i64 = 0, w: %s = w%s) -> %s(n) where 0 <= q {\n    if q < 3 {\n'
                    '      let dq = dv +%% i64.shl(q, %d);\n      if dq != 0 {\n'
                    '        let %s(w2%s) = %s(n%s, w, dq, du, sh +%% q);\n        continue(q + 1, w2%s)\n'
                    '      } else { continue(q + 1, w%s) }\n    } else { break(%s.%s(w%s)) }\n  }\n}\n') % (
                call, params, TY[ot], rt, TY[ot], ''.join(', c%d: i64 = 0' % k for k in range(nred)), rt, grow,
                rt.lower(), s_, name, ''.join(', ' + nm for nm, _ in inputs),
                ''.join(', c%d *%% 31 +%% s%d' % (k, k) for k in range(nred)), a_, rt, rt.lower(), a_)
        ns = r.sample([0, 1, 2, 3, 4, 5, 7, 8, 9, 15, 16, 17, 31, 33, 64, 65, 100, 131, 200, 257, 300], 4) + [r.choice([100, 263, 400])]
        for ci, n in enumerate(ns):
            tag = '%s_%d' % (name, ci)
            main_ += '  let n_%s = std.max(0, %d +%% z);\n' % (tag, n)
            data = {}
            prof = r.choice(['small', 'small', 'rare', 'rare', 'near', 'edge', 'any'])
            for nm, t in inputs + [('w', ot)]:
                which = prof if r.random() < 0.75 else r.choice(sorted(ts))
                off, st = r.randrange(SIZE), r.choice([1, 1, 3, 5, 7, 11])
                data[nm] = [narrow(ts[which][(off + i * st) & (SIZE - 1)], t) for i in range(n)]
                main_ += '  let %s_%s = fill_%s(n_%s, T_%s, %d, %d, z);\n' % (nm, tag, t, tag, which, off, st)

            def runtime():
                x = r.choice(DIVS) if r.random() < 0.75 else (s64(r.getrandbits(r.choice([4, 16, 32, 50, 64]))) or 9)
                return x
            dv, du, sh = runtime(), runtime(), r.choice(COUNTS)
            main_ += '  let dv_%s = %s +%% z;\n  let du_%s = %s +%% z;\n' % (tag, lit(dv), tag, lit(du))
            args = ''.join(', %s_%s' % (nm, tag) for nm, t in inputs)
            rs = ''.join(', r%d_%s' % (k, tag) for k in range(nred))
            main_ += ('  if dv_%s != 0 && du_%s != 0 {\n    let %s(w2%s) = %s(n_%s%s, w_%s, dv_%s, du_%s, %s +%% z);\n'
                      % (tag, tag, rt.lower(), rs, call, tag, args, tag, tag, tag, lit(sh)))
            main_ += '    let h = for i in 0..n_%s with h: i64 = 0 { h *%% 1000003 +%% w2[i] };\n' % tag
            fmt = ' '.join(['{h}'] + ['{r%d_%s}' % (k, tag) for k in range(nred)])
            main_ += '    print_line($"%s");\n    %s.drop(w2);\n' % (fmt, MOD[ot])
            main_ += '  } else { %s.drop(w_%s); }\n' % (MOD[ot], tag)
            main_ += ''.join('  %s.drop(%s_%s);\n' % (MOD[t], nm, tag) for nm, t in inputs)
            w = data.pop('w')
            if mean:
                s = [0] * nred
                for q in range(3):
                    dq = s64(dv + (q << grow))
                    if dq != 0:
                        s = [s64(c * 31 + x) for c, x in zip(s, py(n, data, w, dq, du, s64(sh + q)))]
            else:
                s = py(n, data, w, dv, du, sh)
            h = 0
            for v in w:
                h = s64(h * 1000003 + v)
            expect.append(' '.join(map(str, [h] + s)))
    out += 'proc main() {\n' + main_ + '}\n'
    return out, ''.join(x + '\n' for x in expect)


if __name__ == '__main__':
    main(gen, 'd')
