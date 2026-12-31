"""Sums, products, minima and maxima of floats in the order of the loop, `sum +. f(a[i])`: polynomials, roots, quotients and
comparisons, several at once, under conditions, on `f64` and on numbers rounded to 32 bits. The results are equal to the last bit."""
import math, random, struct
from common import *
from drive import main
from gensingle import NAN, INF, rnd, div, sqrt, whole, fmin, fmax

SIZE = 256


def bits(x):
    return 0x7ff8000000000000 if x != x else struct.unpack('<q', struct.pack('<d', x))[0]


def number(b):
    return struct.unpack('<d', struct.pack('<q', s64(b)))[0]


EDGE = [bits(x) for x in (0.0, -0.0, INF, -INF, NAN, 1.0, -1.0, 0.5, 3.0, 1e-308, 5e-324, -5e-324, 2.2250738585072014e-308,
                          1.7976931348623157e308, -1.7976931348623157e308, 1e154, 1e-154, 2.0 ** 52, 2.0 ** 53, 2.0 ** 63,
                          -(2.0 ** 63), 3.4028235677973366e38, 1e-45, 1.0 + 2.0 ** -52, 1.0 - 2.0 ** -53, 1.0 + 2.0 ** -24, 16777217.0)]


def table(r):
    calm = r.random() < 0.65

    def one():
        x = r.random()
        if calm and x < 0.985 or not calm and x < 0.4:
            return bits(r.choice([1, -1]) * r.randint(1, 100000) / r.choice([7, 997, 65536, 100000, 3]))
        if x < 0.995 or not calm:
            return r.choice(EDGE)
        return s64(r.getrandbits(64))
    return [one() for _ in range(SIZE)]


BIN = {'add': ('+.', lambda a, b: a + b), 'sub': ('-.', lambda a, b: a - b), 'mul': ('*.', lambda a, b: a * b), 'div': ('/.', None)}


def div64(a, b):
    if a != a or b != b or (a == 0 and b == 0):
        return NAN
    if b == 0:
        return math.copysign(INF, a) * math.copysign(1.0, b)
    return a / b


UN = {'sqrt': sqrt, 'abs': abs, 'neg': lambda a: -a, 'floor': whole(math.floor), 'ceil': whole(math.ceil), 'trunc': whole(math.trunc),
      'round': whole(round)}


class G:
    def __init__(self, r, leaves):
        self.r, self.leaves = r, leaves

    def const(self):
        r = self.r
        b = r.choice(EDGE) if r.random() < 0.25 else bits(r.choice([1, -1]) * r.randint(1, 200) / r.choice([1, 3, 10, 64]))
        return ('f64.from_bits(%s)' % lit(b), lambda e: number(b))

    def expr(self, d):
        r = self.r
        if d <= 0 or r.random() < 0.15:
            return r.choice(self.leaves) if r.random() < 0.82 else self.const()
        kind = r.choice(['bin'] * 8 + ['div', 'div', 'un', 'un', 'mm', 'sel', 'poly', 'poly', 'round32', 'int'])
        if kind == 'poly':
            x, fx = self.expr(d - 1)
            cs = [self.const() for _ in range(r.randint(3, 10))]
            t, f = cs[0]
            for c, fc in cs[1:]:
                t = '(%s *. %s +. %s)' % (t, x, c)
                f = lambda e, f=f, fc=fc: f(e) * fx(e) + fc(e)
            return t, f
        a, fa = self.expr(d - 1)
        if kind == 'un':
            op = r.choice(['sqrt', 'sqrt', 'abs', 'neg', 'floor', 'ceil', 'trunc', 'round'])
            return ('f64.%s(%s)' % (op, a), lambda e, g=UN[op]: g(fa(e)))
        if kind == 'round32':
            return ('F32s.round(%s)' % a, lambda e: rnd(fa(e)))
        if kind == 'int':
            return ('f64.from_i64(f64.to_i64(%s) +%% i)' % a, lambda e: float(s64(to_i64(fa(e)) + e['i'])))
        b, fb = self.expr(d - 1)
        if kind == 'bin':
            op = r.choice(['add', 'sub', 'mul'])
            sym, g = BIN[op]
            return ('(%s %s %s)' % (a, sym, b), lambda e, g=g: g(fa(e), fb(e)))
        if kind == 'div':
            return ('(%s /. %s)' % (a, b), lambda e: div64(fa(e), fb(e)))
        if kind == 'mm':
            op, g = r.choice([('min', fmin), ('max', fmax)])
            return ('f64.%s(%s, %s)' % (op, a, b), lambda e, g=g: g(fa(e), fb(e)))
        c, fc = self.cond(d - 1)
        return ('(if %s { %s } else { %s })' % (c, a, b), lambda e: fa(e) if fc(e) else fb(e))

    def heavy(self):
        """A term that takes long enough for a vector loop to pay: ARM64 wants a high degree, two roots or three quotients."""
        r = self.r
        x, fx = self.expr(r.choice([0, 0, 1, 2]))
        kind = r.choice(['poly', 'poly', 'roots', 'quot'])
        if kind == 'poly':
            t, f = self.const()
            for _ in range(r.randint(8, 14)):
                c, fc = self.const()
                t, f = '(%s *. %s +. %s)' % (t, x, c), (lambda e, f=f, fc=fc: f(e) * fx(e) + fc(e))
            return t, f
        y, fy = self.expr(r.choice([0, 1, 2]))
        if kind == 'roots':
            op = r.choice(['add', 'mul', 'div'])
            g = div64 if op == 'div' else BIN[op][1]
            return ('(f64.sqrt(%s) %s f64.sqrt(%s))' % (x, BIN[op][0], y), lambda e: g(sqrt(fx(e)), sqrt(fy(e))))
        c, fc = self.const()
        return ('(%s /. (%s +. %s) /. %s /. (%s -. %s))' % (x, y, c, y, x, c),
                lambda e: div64(div64(div64(fx(e), fy(e) + fc(e)), fy(e)), fx(e) - fc(e)))

    def cond(self, d):
        r = self.r
        a, fa = self.expr(d)
        b, fb = self.expr(min(d, 1))
        sym, g = r.choice([('<.', lambda x, y: x < y), ('<=.', lambda x, y: x <= y), ('==.', lambda x, y: x == y),
                           ('>.', lambda x, y: x > y), ('>=.', lambda x, y: x >= y)])
        t, f = '%s %s %s' % (a, sym, b), lambda e, g=g: g(fa(e), fb(e))
        if r.random() < 0.15:
            return '!(%s)' % t, lambda e: not f(e)
        return t, f


def to_i64(a):
    if a != a:
        return 0
    if a >= 2.0 ** 63:
        return (1 << 63) - 1
    if a <= -2.0 ** 63:
        return MIN
    return int(a)


def step(r, g, name, single):
    """One step of a running value: (text, function(env, value) -> value)."""
    op = r.choice(['add'] * 6 + ['sub', 'mul', 'mul', 'div', 'min', 'max', 'rsub'])
    t, f = g.heavy() if r.random() < 0.75 else g.expr(r.choice([1, 2, 2, 3]))
    apply_ = {'add': lambda v, x: v + x, 'sub': lambda v, x: v - x, 'mul': lambda v, x: v * x, 'div': div64, 'min': fmin, 'max': fmax,
              'rsub': lambda v, x: x - v}[op]
    wrap = {'add': '%s +. %s', 'sub': '%s -. %s', 'mul': '%s *. %s', 'div': '%s /. %s', 'min': 'f64.min(%s, %s)',
            'max': 'f64.max(%s, %s)'}
    text_ = '(%s -. %s)' % (t, name) if op == 'rsub' else wrap[op] % (name, t)
    fun = lambda e, v: apply_(v, f(e))
    if single == 'always' or single == 'some' and r.random() < 0.6:
        text_ = 'F32s.round(%s)' % text_
        fun = lambda e, v, fun=fun: rnd(fun(e, v))
    return text_, fun


def kernel(r, name, mean):
    kinds = [r.choice(['f64', 'f64', 'f64', 'f32', 'i64']) for _ in range(2)]
    read = {'f64': '%s[i]', 'f32': '%s[i]', 'i64': 'f64.from_i64(%s[i])'}
    leaves = []
    for nm, k in zip('ab', kinds):
        leaves += [(read[k] % nm, lambda e, nm=nm, k=k: float(e[nm][e['i']]) if k == 'i64' else e[nm][e['i']])] * 5
    leaves += [('s0', lambda e: e['s0']), ('s1', lambda e: e['s1']), ('f64.from_i64(i)', lambda e: float(e['i']))]
    reads_w = r.random() < 0.25
    if reads_w:
        leaves += [('w[i]', lambda e: e['w'][e['i']])] * 3
    g = G(r, leaves)
    lets = []
    for k in range(r.randint(6, 18) if mean else r.choice([0, 0, 1, 2])):
        t, f = g.expr(r.randint(1, 2))
        lets.append(('t%d' % k, t, f))
        leaves += [('t%d' % k, lambda e, k=k: e['t%d' % k])] * 3
    carried = []
    for k in range(r.randint(3, 8) if mean else r.choice([1, 1, 1, 2, 3])):
        c = 'c%d' % k
        single = r.choice(['', '', '', 'always', 'some'])
        init = r.choice([bits(0.0), bits(-0.0), bits(1.0), r.choice(EDGE), bits(0.1), bits(16777217.0)])
        t, f = step(r, g, c, single)
        if r.random() < 0.25:
            t2, f2 = step(r, g, '(%s)' % t, single)
            t, f = t2, (lambda e, v, f=f, f2=f2: f2(e, f(e, v)))
        x = r.random()
        if x < 0.2:
            cond, fc = g.cond(1)
            t = 'if %s { %s } else { %s }' % (cond, t, c)
            f = lambda e, v, f=f, fc=fc: f(e, v) if fc(e) else v
        elif x < 0.3:
            cond, fc = g.cond(1)
            t2, f2 = step(r, g, c, single)
            t = 'if %s { %s } else { %s }' % (cond, t, t2)
            f = lambda e, v, f=f, f2=f2, fc=fc: f(e, v) if fc(e) else f2(e, v)
        carried.append((c, init, t, f))
    out_ex, out_f = g.expr(r.randint(1, 3))
    if r.random() < 0.08:
        # the running value is read in its own turn
        out_ex, out_f = '(c0 +. %s)' % out_ex, (lambda e, h=out_f: e['c0'] + h(e))
    writes = r.random() < 0.5 or reads_w
    stride = r.choice([1] * 9 + [2, 3])
    rt = 'R_%s' % name
    src = 'type %s(n: i64) : Own { %s(w: Array(f64, n)%s) }\n' % (rt, rt.lower(), ''.join(', %s: f64' % c[0] for c in carried))
    ty = {'f64': 'Array(f64, n)', 'f32': 'F32s(n)', 'i64': 'Array(i64, n)'}
    src += 'proc %s(n: i64, ref a: %s, ref b: %s, w: Array(f64, n), s0: f64, s1: f64) -> %s(n) where 0 <= n {\n' % (
        name, ty[kinds[0]], ty[kinds[1]], rt)
    src += '  loop (i: i64 = 0, w: Array(f64, n) = w%s) -> %s(n) where 0 <= i {\n    if i < n {\n' % (
        ''.join(', %s: f64 = f64.from_bits(%s)' % (c[0], lit(c[1])) for c in carried), rt)
    for nm, t, f in lets:
        src += '      let %s = %s;\n' % (nm, t)
    for c, init, t, f in carried:
        src += '      let n%s = %s;\n' % (c, t)
    if writes:
        src += '      let w = Array.set(w, i, %s);\n' % out_ex
    nexts = ''.join(', n%s' % c[0] for c in carried)
    if stride == 1:
        src += '      continue(i + 1, w%s)\n' % nexts
    else:
        src += '      if i <= 1000000 { continue(i + %d, w%s) } else { break(%s.%s(w%s)) }\n' % (stride, nexts, rt, rt.lower(), nexts)
    src += '    } else { break(%s.%s(w%s)) }\n  }\n}\n' % (rt, rt.lower(), ''.join(', %s' % c[0] for c in carried))

    def py(n, a, b, w, s0, s1):
        e = {'a': a, 'b': b, 'w': w, 's0': s0, 's1': s1}
        v = [number(c[1]) for c in carried]
        for i in range(0, n, stride):
            e['i'] = i
            for k, c in enumerate(carried):
                e[c[0]] = v[k]
            for nm, t, f in lets:
                e[nm] = f(e)
            new = [c[3](e, v[k]) for k, c in enumerate(carried)]
            if writes:
                w[i] = out_f(e)
            v = new
        return v

    return src, py, kinds, len(carried), rt


def gen(seed, mean):
    r = random.Random(seed)
    t = table(r)
    out = 'import "std/float.vow";\nimport "std/vec.vow";\n'
    out += 'const BITS: vec.Table(i64, _) = [%s];\n' % ', '.join(map(str, t))
    out += ('fn bits_at(ref t: vec.Vec(i64), j: i64, z: i64) -> i64 {\n'
            '  let k = i64.and(j, %d);\n  if 0 <= k && k < vec.len(t) { t[k] +%% z } else { z }\n}\n') % (SIZE - 1)
    fills = {'f64': ('Array(f64, n)', 'Array.new(n, 0.0)', 'Array.set(x, i, f64.from_bits(bits_at(t, j, z)))'),
             'f32': ('F32s(n)', 'F32s.new(n, 0.0)', 'F32s.set(x, i, f64.from_bits(bits_at(t, j, z)))'),
             'i64': ('Array(i64, n)', 'Array.new(n, 0)', 'Array.set(x, i, bits_at(t, j, z))')}
    for k, (ty, new, set_) in fills.items():
        out += ('proc fill_%s(n: i64, ref t: vec.Vec(i64), off: i64, st: i64, z: i64) -> %s where 0 <= n {\n'
                '  for i in 0..n with x: %s = %s {\n    let j = off +%% i *%% st;\n    %s\n  }\n}\n') % (k, ty, ty, new, set_)
    main_ = '  let t = $"{123}"; let z = Str.len(t) - 3; Str.drop(t);\n'
    expect = []
    at = lambda off, st, i: t[(off + i * st) & (SIZE - 1)]
    for kn in range(3):
        name = 'k%d' % kn
        src, py, kinds, nc, rt = kernel(r, name, mean)
        out += src
        call = name
        if mean:
            call = 'n_' + name
            tys = {'f64': 'Array(f64, n)', 'f32': 'F32s(n)', 'i64': 'Array(i64, n)'}
            cs = ''.join(', c%d' % k for k in range(nc))
            out += ('proc %s(n: i64, ref a: %s, ref b: %s, w: Array(f64, n), s0: f64, s1: f64) -> %s(n) where 0 <= n {\n'
                    '  loop (q: i64 = 0, w: Array(f64, n) = w, s0: f64 = s0%s) -> %s(n) where 0 <= q {\n    if q < 3 {\n'
                    '      let %s(w2%s) = %s(n, a, b, w, s0, s1);\n      continue(q + 1, w2, c0%s)\n'
                    '    } else { break(%s.%s(w%s)) }\n  }\n}\n') % (
                call, tys[kinds[0]], tys[kinds[1]], rt, ''.join(', d%d: f64 = 0.0' % k for k in range(nc)), rt,
                rt.lower(), cs, name, cs, rt, rt.lower(), ''.join(', d%d' % k for k in range(nc)))
        for ci in range(4):
            tag = '%s_%d' % (name, ci)
            n = r.choice([0, 1, 2, 3, 4, 5, 7, 8, 9, 15, 16, 17, 31, 33, 64, 100, 200]) if ci else r.choice([200, 333, 100])
            main_ += '  let n_%s = std.max(0, %d +%% z);\n' % (tag, n)
            data = []
            for nm, k in zip('abw', kinds + ['f64']):
                off, st = r.randrange(SIZE), r.choice([1, 3, 5, 7])
                raw = [at(off, st, i) for i in range(n)]
                data.append(raw if k == 'i64' else [number(x) if k == 'f64' else rnd(number(x)) for x in raw])
                main_ += '  let %s_%s = fill_%s(n_%s, BITS, %d, %d, z);\n' % (nm, tag, k, tag, off, st)
            s0, s1 = r.randrange(SIZE), r.randrange(SIZE)
            rs = ''.join(', r%d_%s' % (k, tag) for k in range(nc))
            main_ += ('  let %s(w2%s) = %s(n_%s, a_%s, b_%s, w_%s, f64.from_bits(bits_at(BITS, %d, z)), f64.from_bits(bits_at(BITS, %d, z)));\n'
                      % (rt.lower(), rs, call, tag, tag, tag, tag, s0, s1))
            main_ += '  let h = for i in 0..n_%s with h: i64 = 0 { h *%% 1000003 +%% f64.to_bits(w2[i]) };\n' % tag
            fmt = ' '.join(['{h}'] + ['{f64.to_bits(r%d_%s)}' % (k, tag) for k in range(nc)])
            main_ += '  print_line($"%s");\n  Array.drop(w2);\n' % fmt
            for nm, k in zip('ab', kinds):
                main_ += '  %s.drop(%s_%s);\n' % ('F32s' if k == 'f32' else 'Array', nm, tag)
            a, b, w = data
            start = number(t[s0])
            for q in range(3 if mean else 1):
                v = py(n, a, b, w, start, number(t[s1]))
                start = v[0]
            h = 0
            for x in w:
                h = s64(h * 1000003 + bits(x))
            expect.append(' '.join(map(str, [h] + [bits(x) for x in v])))
    out += 'proc main() {\n' + main_ + '}\n'
    return out, ''.join(x + '\n' for x in expect)


if __name__ == '__main__':
    main(gen, 'f')
