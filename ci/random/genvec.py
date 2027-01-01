"""Random loops over narrow and wide arrays, the answer computed in Python."""
import os, random, sys, time
from common import *

ELEMS = {'i64': (64, True), 'i32': (32, True), 'i16': (16, True), 'u8': (8, False)}
TY = {'i64': 'Array(i64, n)', 'i32': 'I32s(n)', 'i16': 'I16s(n)', 'u8': 'Bytes(n)'}
MOD = {'i64': 'Array', 'i32': 'I32s', 'i16': 'I16s', 'u8': 'Bytes'}
INTERESTING = [0, 1, -1, 2, 3, 7, 8, 15, 16, 31, 32, 63, 127, 128, 255, 256, 257, 32767, 32768, -32768, 65535, 65536,
               2147483647, 2147483648, -2147483648, 4294967295, 4294967296, 1 << 40, (1 << 63) - 1, MIN, -255, -256,
               0x0101010101010101, 6148914691236517205, -7]


def const(r):
    if r.random() < 0.7:
        return r.choice(INTERESTING)
    if r.random() < 0.5:
        return r.randint(-40, 40)
    return s64(r.getrandbits(r.choice([8, 16, 32, 33, 48, 64])))


class G:
    def __init__(self, r, leaves):
        self.r, self.leaves = r, leaves

    def expr(self, depth):
        r = self.r
        if depth <= 0 or r.random() < 0.2:
            if r.random() < 0.85:
                return r.choice(self.leaves)
            k = const(r)
            return (lit(k), lambda env, k=k: k)
        kind = r.choice(['bin'] * 8 + ['shiftc'] * 4 + ['shiftv', 'div', 'div', 'sel', 'sel', 'wrap', 'wrap', 'minmax', 'chk', 'neg'])
        a, fa = self.expr(depth - 1)
        if kind == 'shiftc':
            op = r.choice(['shl', 'shr_u', 'shr_s'])
            k = r.choice([0, 1, 7, 8, 15, 16, 24, 31, 32, 33, 48, 63, 64, 65, r.randint(0, 63)])
            return ('i64.%s(%s, %d)' % (op, a, k), lambda e: shift(op, fa(e), k))
        if kind == 'div':
            op = r.choice(['div', 'rem'])
            k = const(r) or 7
            f = cdiv if op == 'div' else crem
            return ('i64.%s(%s, %s)' % (op, a, lit(k)), lambda e: f(fa(e), k))
        if kind == 'wrap':
            w = r.choice(['i32', 'i16', 'u8', 'and', 'sat'])
            if w == 'and':
                k = r.choice([1, 3, 255, 65535, 0xffffffff, 7, 1023, -256, const(r)])
                return ('i64.and(%s, %s)' % (a, lit(k)), lambda e: s64(fa(e) & k))
            if w == 'sat':
                return ('std.max(-32768, std.min(%s, 32767))' % a, lambda e: max(-32768, min(fa(e), 32767)))
            bits, signed = ELEMS[w]
            return ('%s.wrap(%s)' % (w, a), lambda e: wrapn(fa(e), bits) if signed else fa(e) & 255)
        if kind == 'neg':
            return ('(0 -%% %s)' % a, lambda e: s64(-fa(e)))
        b, fb = self.expr(depth - 1)
        if kind == 'shiftv':
            op = r.choice(['shl', 'shr_u', 'shr_s'])
            return ('i64.%s(%s, %s)' % (op, a, b), lambda e: shift(op, fa(e), fb(e)))
        if kind == 'bin':
            op = r.choice(['+%', '-%', '*%', 'and', 'or', 'xor'])
            if op in ('+%', '-%', '*%'):
                f = {'+%': lambda x, y: x + y, '-%': lambda x, y: x - y, '*%': lambda x, y: x * y}[op]
                return ('(%s %s %s)' % (a, op, b), lambda e: s64(f(fa(e), fb(e))))
            f = {'and': lambda x, y: x & y, 'or': lambda x, y: x | y, 'xor': lambda x, y: x ^ y}[op]
            return ('i64.%s(%s, %s)' % (op, a, b), lambda e: s64(f(fa(e), fb(e))))
        if kind == 'minmax':
            op = r.choice(['min', 'max'])
            f = min if op == 'min' else max
            return ('std.%s(%s, %s)' % (op, a, b), lambda e: f(fa(e), fb(e)))
        if kind == 'chk':
            m = r.choice([255, 4095, 65535, 0x7fffffff])
            op = r.choice(['+', '-', '*'])
            if op == '*' and m > 65535:
                m = 65535
            f = {'+': lambda x, y: x + y, '-': lambda x, y: x - y, '*': lambda x, y: x * y}[op]
            return ('(i64.and(%s, %d) %s i64.and(%s, %d))' % (a, m, op, b, m), lambda e: f(fa(e) & m, fb(e) & m))
        # select
        c, fc = self.cond(depth - 1)
        return ('(if %s { %s } else { %s })' % (c, a, b), lambda e: fa(e) if fc(e) else fb(e))

    def cond(self, depth):
        r = self.r
        a, fa = self.expr(depth)
        b, fb = self.expr(min(depth, 1))
        op = r.choice(['<', '<=', '==', '!=', '>', '>='])
        f = {'<': lambda x, y: x < y, '<=': lambda x, y: x <= y, '==': lambda x, y: x == y,
             '!=': lambda x, y: x != y, '>': lambda x, y: x > y, '>=': lambda x, y: x >= y}[op]
        base = ('%s %s %s' % (a, op, b), lambda e: f(fa(e), fb(e)))
        if r.random() < 0.15:
            c2, f2 = self.cond(0)
            j = r.choice(['&&', '||'])
            g = base[1]
            return ('(%s) %s (%s)' % (base[0], j, c2), (lambda e: g(e) and f2(e)) if j == '&&' else (lambda e: g(e) or f2(e)))
        return base


def shift(op, x, k):
    k &= 63
    if op == 'shl':
        return s64(x << k)
    if op == 'shr_u':
        return s64((x & (M - 1)) >> k)
    return x >> k


def kernel(r, name):
    """Returns (source of the data type and proc, python function(n, data, p, q) -> list)."""
    names = r.sample(['i64', 'i32', 'i16', 'u8'], r.randint(1, 3))
    inputs = [(chr(ord('a') + j), t) for j, t in enumerate(names)]
    if r.random() < 0.25:
        inputs.append(('d', inputs[0][1]))
    out = r.choice(['i64', 'i32', 'i16', 'u8'])
    step = r.choice([1, 1, 1, 1, 1, 2, 3])
    down = r.random() < 0.2
    offs = r.choice([[0], [0], [0, 1], [-1, 0, 1], [0, 2, 3], [-4, 0, 4], [-7, 0], [0, 15, 16, 17], [-33, 0, 33], [-2, 0, 2], [-8, 0, 8]])
    lo = -min(0, min(offs))
    hi = max(0, max(offs))
    leaves = [('i', lambda e: e['i']), ('p', lambda e: e['p']), ('q', lambda e: e['q'])]
    reads_w = r.random() < 0.4
    arrs = inputs + ([('w', out)] if reads_w else [])
    for (nm, t) in arrs:
        for o in offs:
            ix = 'i' if o == 0 else 'i %s %d' % ('+' if o > 0 else '-', abs(o))
            leaves += [('%s[%s]' % (nm, ix), lambda e, nm=nm, o=o: e[nm][e['i'] + o])] * 3
    g = G(r, leaves)
    body = []
    lets = []
    for k in range(r.randint(0, 2)):
        t, f = g.expr(r.randint(1, 3))
        lets.append(('t%d' % k, t, f))
        leaves += [('t%d' % k, lambda e, k=k: e['t%d' % k])] * 4
    ex, fx = g.expr(r.randint(1, 4))
    conv = r.choice(['wrap', 'clamp']) if out != 'i64' else 'none'
    if out == 'i64':
        cex, cf = ex, lambda v: v
    elif conv == 'wrap':
        bits, signed = ELEMS[out]
        cex = '%s.wrap(%s)' % (out, ex)
        cf = lambda v: wrapn(v, bits) if signed else v & 255
    else:
        lo_, hi_ = {'i32': (-2147483648, 2147483647), 'i16': (-32768, 32767), 'u8': (0, 255)}[out]
        cex = 'std.max(%s, std.min(%s, %d))' % (lit(lo_), ex, hi_)
        cf = lambda v: max(lo_, min(v, hi_))
    cond_store = None
    if r.random() < 0.2:
        c, fc = g.cond(1)
        cond_store = (c, fc)
    reds = []
    for k in range(r.choice([0, 1, 1, 2, 3, 4])):
        kind = r.choice(['sum', 'xor', 'or', 'and', 'max', 'min', 'count', 'csum'])
        t, f = g.expr(r.randint(0, 3))
        init = {'sum': const(r), 'xor': const(r), 'or': 0, 'and': -1, 'max': r.choice([MIN, 0, const(r)]),
                'min': r.choice([(1 << 63) - 1, 0, const(r)]), 'count': 0, 'csum': 0}[kind]
        c = fc = None
        if kind == 'count':
            c, fc = g.cond(2)
        elif r.random() < 0.2:
            c, fc = g.cond(1)
        reds.append((kind, t, f, init, c, fc))
    exit_ = None
    if r.random() < 0.12:
        c, fc = g.cond(1)
        exit_ = (c, fc)
    # source
    rt = 'R_%s' % name
    fields = ''.join(', s%d: i64' % k for k in range(len(reds)))
    src = 'type %s(n: i64) : Own { %s(w: %s, at: i64%s) }\n' % (rt, rt.lower(), TY[out], fields)
    params = ''.join(', ref %s: %s' % (nm, TY[t]) for nm, t in inputs)
    src += 'proc %s(n: i64%s, w: %s, p: i64, q: i64) -> %s(n) where 0 <= n {\n' % (name, params, TY[out], rt)
    lv = ''.join(', s%d: i64 = %s' % (k, lit(x[3])) for k, x in enumerate(reds))
    ks = ''.join(', s%d' % k for k in range(len(reds)))
    if down:
        start = 'n - %d' % (hi + 1)
        where = 'i <= n - %d' % (hi + 1)
        test = '%d <= i' % lo
        nxt = 'i - %d' % step
    else:
        start = str(lo)
        where = '%d <= i' % lo
        test = 'i < n - %d' % hi
        nxt = 'i + %d' % step
        if step > 1:
            where += ', i <= n + %d' % step
    start_ok = start
    if step > 1 and not down:
        where = '%d <= i' % lo
        test += ' && i <= 1000000'
    src += '  loop (i: i64 = %s, w: %s = w%s) -> %s(n) where %s {\n' % (start_ok, TY[out], lv, rt, where)
    src += '    if %s {\n' % test
    for nm, t, f in lets:
        src += '      let %s = %s;\n' % (nm, t)
    updates = []
    for k, (kind, t, f, init, c, fc) in enumerate(reds):
        s = 's%d' % k
        u = {'sum': '%s +%% %s' % (s, t), 'xor': 'i64.xor(%s, %s)' % (s, t), 'or': 'i64.or(%s, %s)' % (s, t),
             'and': 'i64.and(%s, %s)' % (s, t), 'max': 'std.max(%s, %s)' % (s, t), 'min': 'std.min(%s, %s)' % (s, t),
             'count': '%s +%% 1' % s, 'csum': '%s +%% i64.and(%s, 65535)' % (s, t)}[kind]
        if c:
            u = 'if %s { %s } else { %s }' % (c, u, s)
        src += '      let n%d = %s;\n' % (k, u)
    nks = ''.join(', n%d' % k for k in range(len(reds)))
    set_ = '%s.set(w, i, %s)' % (MOD[out], cex)
    if cond_store:
        set_ = 'if %s { %s } else { w }' % (cond_store[0], set_)
    if exit_:
        src += '      if %s { break(%s.%s(w, i%s)) } else {\n' % (exit_[0], rt, rt.lower(), ks)
    src += '      let w2 = %s;\n' % set_
    src += '      continue(%s, w2%s)\n' % (nxt, nks)
    if exit_:
        src += '      }\n'
    src += '    } else { break(%s.%s(w, -1%s)) }\n  }\n}\n' % (rt, rt.lower(), ks)

    def py(n, data, w, p, q):
        e = dict(data)
        e.update(p=p, q=q, w=w)
        s = [x[3] for x in reds]
        i = n - (hi + 1) if down else lo
        while (lo <= i) if down else (i < n - hi):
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
                        v = {'sum': lambda: s64(v + x), 'xor': lambda: v ^ x, 'or': lambda: v | x, 'and': lambda: v & x,
                             'max': lambda: max(v, x), 'min': lambda: min(v, x), 'csum': lambda: s64(v + (x & 65535))}[kind]()
                new.append(v)
            if exit_ and exit_[1](e):
                return i, s
            if not cond_store or cond_store[1](e):
                w[i] = cf(fx(e))
            s = new
            i = i - step if down else i + step
        return -1, s

    return src, py, inputs, out, len(reds), rt


def gen(seed):
    r = random.Random(seed)
    out = 'import "std/i32.vow";\nimport "std/i16.vow";\nimport "std/u8.vow";\n'
    main = '  let t = $"{123}"; let z = Str.len(t) - 3; Str.drop(t);\n'
    expect = []
    for kn in range(2):
        name = 'k%d' % kn
        src, py, inputs, ot, nred, rt = kernel(r, name)
        out += src
        ns = r.sample([0, 1, 3, 4, 5, 7, 8, 9, 15, 16, 17, 31, 32, 33, 63, 64, 65, 70, 100, 131, 257], 6)
        for ci, n in enumerate(ns):
            tag = '%s_%d' % (name, ci)
            literal = r.random() < 0.35
            nn = str(n) if literal else '(%d + z)' % n
            main += '  let n_%s = std.max(0, %s);\n' % (tag, nn) if not literal else '  let n_%s = %d;\n' % (tag, n)
            data = {}
            for j, (nm, t) in enumerate(inputs + [('w', ot)]):
                k1, k2, sh = const(r) | 1, const(r), r.choice([0, 3, 7, 13, 29])
                bits, signed = ELEMS[t]
                raw = 'i64.xor(i *%% %s, i64.shr_s(i *%% %s +%% %s, %d))' % (lit(k1), lit(k2), lit(k2), sh)
                if t == 'i64':
                    init = raw
                else:
                    init = '%s.wrap(%s)' % (t, raw)
                vals = []
                for i in range(n):
                    v = s64(s64(i * k1) ^ (s64(i * k2 + k2) >> sh))
                    vals.append(v if t == 'i64' else (wrapn(v, bits) if signed else v & 255))
                data[nm] = vals
                v = '%s_%s' % (nm, tag)
                main += ('  let %s = for i in 0..n_%s with x: %s = %s.new(n_%s, 0) { %s.set(x, i, %s) };\n'
                         % (v, tag, TY[t].replace('n)', 'n_%s)' % tag), MOD[t], tag, MOD[t], init))
            p, q = const(r), const(r)
            args = ''.join(', %s_%s' % (nm, tag) for nm, t in inputs)
            main += '  let %s(w2_%s, at_%s%s) = %s(n_%s%s, w_%s, %s +%% z, %s -%% z);\n' % (
                rt.lower(), tag, tag, ''.join(', r%d_%s' % (k, tag) for k in range(nred)), name, tag, args, tag, lit(p), lit(q))
            main += '  let h_%s = for i in 0..n_%s with h: i64 = 0 { h *%% 1000003 +%% w2_%s[i] };\n' % (tag, tag, tag)
            fmt = ' '.join(['{at_%s}' % tag, '{h_%s}' % tag] + ['{r%d_%s}' % (k, tag) for k in range(nred)])
            main += '  print_line($"%s");\n' % fmt
            main += ''.join('  %s.drop(%s_%s);\n' % (MOD[t], nm, tag) for nm, t in inputs)
            main += '  %s.drop(w2_%s);\n' % (MOD[ot], tag)
            w = data.pop('w')
            at, s = py(n, data, w, p, q)
            h = 0
            for v in w:
                h = s64(h * 1000003 + v)
            expect.append(' '.join(map(str, [at, h] + s)))
    out += 'proc main() {\n' + main + '}\n'
    return out, ''.join(x + '\n' for x in expect)


if __name__ == '__main__':
    work = 'work'
    os.makedirs(work, exist_ok=True)
    start, seed = float(sys.argv[2]), int(sys.argv[1])
    modes = sys.argv[3].split(',') if len(sys.argv) > 3 else ['native', 'noopt', 'avx2', 'wasm', 'nosimd']
    t0 = time.time()
    n = found = rejected = 0
    while time.time() - t0 < start:
        src, want = gen(seed)
        path = '%s/v%d.vow' % (work, seed)
        open(path, 'w').write(src)
        rc, so, se = run([VOW, 'check', path], 60)
        if rc != 0:
            rejected += 1
            if rejected <= 2:
                print('rejected', seed, so[-1500:], se[-1500:], flush=True)
            else:
                os.remove(path)
        else:
            res = build_run(path, work, 'v', modes)
            bad = judge(res, want)
            n += 1
            if bad:
                found += 1
                open(path + '.want', 'w').write(want)
                print('BAD seed', seed, bad, [(m, res[m][0], res[m][2][-300:]) for m in bad][:2], flush=True)
                if found >= 6:
                    break
            else:
                os.remove(path)
        seed += 1
    print('ran', n, 'found', found, 'rejected', rejected, 'last seed', seed)
