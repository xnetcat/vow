"""`f32` of `std/f32.vow`, in loops and outside: four that are computed alike side by side (records of four, stores next to each other in
`F32s` that also reads what was written, 4x4 products, four sums), with NaN, both zeros, infinities and denormals in the data."""
import math, random, struct
from common import *
from drive import main

NAN, INF = float('nan'), float('inf')
SIZE = 256


def rnd(x):
    if x != x:
        return NAN
    if abs(x) >= 3.4028235677973366e38:
        return math.copysign(INF, x)
    return struct.unpack('<f', struct.pack('<f', x))[0]


def to_bits(x):
    return 0x7fc00000 if x != x else struct.unpack('<I', struct.pack('<f', x))[0]


def from_bits(b):
    return rnd(struct.unpack('<f', struct.pack('<I', b & 0xffffffff))[0])


def div(a, b):
    if a != a or b != b or (a == 0 and b == 0):
        return NAN
    if b == 0:
        return math.copysign(INF, a) * math.copysign(1.0, b)
    return rnd(a / b)


def sqrt(a):
    return NAN if a != a or a < 0 else math.sqrt(a) if a != 0 else a


def whole(f):
    def g(a):
        if a != a or abs(a) == INF:
            return a
        v = float(f(a))
        return math.copysign(0.0, a) if v == 0 else v
    return g


def fmin(a, b):
    if a != a or b != b:
        return NAN
    if a == b:
        return a if math.copysign(1.0, a) < 0 else b
    return min(a, b)


def fmax(a, b):
    if a != a or b != b:
        return NAN
    if a == b:
        return b if math.copysign(1.0, a) < 0 else a
    return max(a, b)


def from_i64(n):
    m = abs(n)
    if m.bit_length() > 24:
        s = m.bit_length() - 24
        q, rest, half = m >> s, m & ((1 << s) - 1), 1 << (s - 1)
        if rest > half or (rest == half and q & 1):
            q += 1
        m = q << s
    return float(-m if n < 0 else m)


def to_i64(a):
    if a != a:
        return 0
    if a >= 2.0 ** 63:
        return (1 << 63) - 1
    if a <= -2.0 ** 63:
        return MIN
    return int(a)


BIN = {'add': lambda a, b: rnd(a + b), 'sub': lambda a, b: rnd(a - b), 'mul': lambda a, b: rnd(a * b), 'div': div,
       'min': fmin, 'max': fmax}
UN = {'sqrt': lambda a: rnd(sqrt(a)), 'neg': lambda a: -a, 'abs': abs, 'floor': whole(math.floor), 'ceil': whole(math.ceil),
      'trunc': whole(math.trunc), 'round': whole(round)}
EDGE = [0, 0x80000000, 1, 2, 0x80000001, 0x007fffff, 0x00800000, 0x00800001, 0x7f7fffff, 0xff7fffff, 0x7f800000, 0xff800000,
        0x7fc00000, 0x7fa00000, 0xffc00001, 0x3f800000, 0x3f800001, 0x3f7fffff, 0xbf800000, 0x40000000, 0x3f000000, 0xbf000000,
        0x4b000000, 0x4b800000, 0x4b800001, 0x5f000000, 0xdf000000, 0x4f000000, 0x33800000, 0x1a000000, 0x20000000, 0x60000000,
        0x3eaaaaab, 0x40400000, 0x41200000, 0xc0200000, 0x3fc00000, 0x40200000]


def table(r):
    def one():
        x = r.random()
        if x < 0.3:
            return r.choice(EDGE)
        if x < 0.75:
            return to_bits(rnd(r.choice([1, -1]) * r.randint(1, 4000) / r.choice([1, 2, 3, 7, 10, 16, 1000])))
        if x < 0.82:
            return r.randint(0, 0x00ffffff) | r.choice([0, 0x80000000])
        return r.getrandbits(32)
    calm = r.random() < 0.5
    if calm:
        return [to_bits(rnd(r.choice([1, -1]) * r.randint(1, 900) / r.choice([3, 7, 10, 16]))) if r.random() < 0.93
                else one() for _ in range(SIZE)]
    return [one() for _ in range(SIZE)]


# A tree: ('leaf', kind, ..) or (operation, child, ..). `at(tree, k)` is what lane `k` computes, so that the four are alike
# but for the odd lane that `odd` changes.
class Trees:
    def __init__(self, r, leaves, mean):
        self.r, self.leaves, self.mean = r, leaves, mean

    def make(self, depth):
        r = self.r
        if depth <= 0 or r.random() < 0.15:
            return ('leaf', r.choice(self.leaves)())
        kind = r.choice(['bin'] * 10 + ['un'] * 3 + ['sel', 'conv', 'cast'])
        if kind == 'bin':
            return (r.choice(['add', 'sub', 'mul', 'add', 'mul', 'div', 'min', 'max']), self.make(depth - 1), self.make(depth - 1))
        if kind == 'un':
            return (r.choice(list(UN)), self.make(depth - 1))
        if kind == 'sel':
            return ('sel', r.choice(['lt', 'le', 'eq', 'is_nan', 'is_negative', 'is_finite']),
                    self.make(depth - 1), self.make(depth - 1), self.make(depth - 1), self.make(depth - 1))
        if kind == 'conv':
            return ('conv', self.make(depth - 1))
        return ('cast', r.choice(['f64', 'bits']), self.make(depth - 1))

    def lanes(self, tree):
        """Four trees that are alike; sometimes one of them is not."""
        out = [tree] * 4
        if self.r.random() < 0.3:
            out[self.r.randrange(4)] = self.odd(tree)
        return out

    def odd(self, t):
        r = self.r
        if t[0] == 'leaf':
            return ('leaf', r.choice(self.leaves)())
        if t[0] in BIN and r.random() < 0.5:
            return (r.choice(list(BIN)), t[1], t[2]) if r.random() < 0.6 else (t[0], t[2], t[1])
        k = r.choice([i for i, c in enumerate(t) if isinstance(c, tuple) and i > 0])
        return t[:k] + (self.odd(t[k]),) + t[k + 1:]


def text(t, k):
    """The `f32` expression of the tree in lane `k`. A leaf is `(text of lane k, function(env, k))`."""
    if t[0] == 'leaf':
        return t[1][0](k)
    if t[0] in BIN or t[0] in UN:
        return 'f32.%s(%s)' % (t[0], ', '.join(text(c, k) for c in t[1:]))
    if t[0] == 'sel':
        a, b, x, y = [text(c, k) for c in t[2:]]
        test = 'f32.%s(%s, %s)' % (t[1], a, b) if t[1] in ('lt', 'le', 'eq') else 'f32.%s(%s)' % (t[1], a)
        return '(if %s { %s } else { %s })' % (test, x, y)
    if t[0] == 'conv':
        return 'f32.from_i64(f32.to_i64(%s))' % text(t[1], k)
    if t[1] == 'f64':
        return 'f32.of(f32.to_f64(%s))' % text(t[2], k)
    return 'f32.from_bits(f32.to_bits(%s))' % text(t[2], k)


def value(t, k, env):
    op = t[0]
    if op == 'leaf':
        return t[1][1](env, k)
    if op in BIN:
        return BIN[op](value(t[1], k, env), value(t[2], k, env))
    if op in UN:
        return UN[op](value(t[1], k, env))
    if op == 'sel':
        a, b = value(t[2], k, env), value(t[3], k, env)
        yes = {'lt': lambda: a < b, 'le': lambda: a <= b, 'eq': lambda: a == b, 'is_nan': lambda: a != a,
               'is_negative': lambda: a == a and math.copysign(1.0, a) < 0, 'is_finite': lambda: a == a and abs(a) != INF}[t[1]]()
        return value(t[4] if yes else t[5], k, env)
    if op == 'conv':
        return from_i64(to_i64(value(t[1], k, env)))
    return value(t[2], k, env)


def lane_leaf(r, name, read, shape):
    """A leaf that reads lane `shape(k)` of `name`."""
    return (lambda k: read[0](name, shape[k]), lambda e, k: read[1](e, name, shape[k]))


def shape(r):
    x = r.random()
    if x < 0.65:
        return [0, 1, 2, 3]
    if x < 0.75:
        return [r.randrange(4)] * 4
    if x < 0.9:
        return r.sample(range(4), 4)
    return [r.randrange(4) for _ in range(4)]


def scalar_leaf(name):
    return (lambda k: name, lambda e, k: e[name])


def const_leaf(r):
    bits = r.choice(EDGE)
    return (lambda k: 'f32.from_bits(%d)' % bits, lambda e, k: from_bits(bits))


FIELD = 'xyzw'


def records(r, name, mean):
    """`Array(V4, n)`: each element from the same element of two others, the loop variable and two numbers."""
    shapes = [shape(r) for _ in range(3)]
    read = (lambda nm, j: '%s.%s' % (nm, FIELD[j]), lambda e, nm, j: e[nm][j])
    leaves = ([lambda: lane_leaf(r, r.choice('pq'), read, shapes[0])] * 6 + [lambda: lane_leaf(r, r.choice('pqo'), read, r.choice(shapes))] * 3
              + [lambda: scalar_leaf(r.choice(['s0', 's1'])), lambda: const_leaf(r)])
    g = Trees(r, leaves, mean)
    lets = []
    for k in range(r.randint(6, 14) if mean else r.choice([0, 0, 1])):
        lets.append(('t%d' % k, g.make(2)))
        leaves += [lambda k=k: scalar_leaf('t%d' % k)]
    trees = g.lanes(g.make(r.randint(1, 4)))
    src = ('proc %s(n: i64, ref a: Array(V4, n), ref b: Array(V4, n), w: Array(V4, n), s0: f32, s1: f32) -> Array(V4, n) where 0 <= n {\n'
           '  for i in 0..n with w: Array(V4, n) = w {\n    let p = a[i];\n    let q = b[i];\n    let o = w[i];\n') % name
    for nm, t in lets:
        src += '    let %s = %s;\n' % (nm, text(t, 0))
    src += '    Array.set(w, i, V4.v4(%s))\n  }\n}\n' % ', '.join(text(trees[k], k) for k in range(4))

    def py(n, a, b, w, s0, s1):
        for i in range(n):
            e = {'p': a[i], 'q': b[i], 'o': w[i], 's0': s0, 's1': s1}
            for nm, t in lets:
                e[nm] = value(t, 0, e)
            w[i] = [value(trees[k], k, e) for k in range(4)]
    return src, py


def stores(r, name, mean):
    """Groups of four stores next to each other in `F32s`, with reads of the same array between and around them."""
    step = r.choice([1, 2, 3, 4, 4, 4, 8])
    groups = []
    body = []  # ('set', at, tree, lane, style) | ('let', name, tree)
    nlet = 0
    for _ in range(r.randint(2, 4) if mean else r.choice([1, 1, 2])):
        base = r.choice([0, 0, 1, 2, 3, 4, 5, 8])
        offs = {nm: r.choice([0, 0, 1, 2, 3, 4, 5, 8, 11]) for nm in 'abw'}
        offs2 = r.choice([0, 1, 3, 4, 7, 8])
        read = (lambda nm, j, offs=offs: 'f32.of(%s[i + %d])' % (nm[0], offs[nm[0]] + j),
                lambda e, nm, j, offs=offs: e[nm[0]][e['i'] + offs[nm[0]] + j])
        sh = shape(r) if r.random() < 0.3 else [0, 1, 2, 3]
        leaves = ([lambda read=read, sh=sh: lane_leaf(r, r.choice('ab'), read, sh)] * 6 + [lambda read=read, sh=sh: lane_leaf(r, 'w', read, sh)] * 3
                  + [lambda: scalar_leaf(r.choice(['s0', 's1'])), lambda: const_leaf(r),
                     lambda offs2=offs2: (lambda k, o=offs2: 'f32.of(w[i + %d])' % o, lambda e, k, o=offs2: e['w'][e['i'] + o])])
        leaves += [lambda k=k: scalar_leaf('t%d' % k) for k in range(nlet)]
        g = Trees(r, leaves, mean)
        trees = g.lanes(g.make(r.randint(1, 3)))
        style = r.choice(['value', 'value', 'round'])
        order = [0, 1, 2, 3] if r.random() < 0.6 else r.sample(range(4), 4)
        for k in order:
            body.append(('set', base + k, trees[k], k, style))
            if r.random() < 0.08:
                # something between the four that reads or writes the same array
                if r.random() < 0.5:
                    body.append(('let', 't%d' % nlet, g.make(1)))
                    leaves.append(lambda j=nlet: scalar_leaf('t%d' % j))
                    nlet += 1
                else:
                    body.append(('set', r.randrange(12), g.make(1), r.randrange(4), 'value'))
    src = ('proc %s(n: i64, ref a: F32s(n), ref b: F32s(n), w: F32s(n), s0: f32, s1: f32) -> F32s(n) where 0 <= n {\n'
           '  loop (i: i64 = 0, w: F32s(n) = w) -> F32s(n) where 0 <= i {\n    if i < n - 24 {\n') % name
    for x in body:
        if x[0] == 'let':
            src += '      let %s = %s;\n' % (x[1], text(x[2], 0))
        else:
            _, at, t, k, style = x
            if style == 'value':
                ex = 'f32.to_f64(%s)' % text(t, k)
            elif t[0] in ('add', 'sub', 'mul', 'div'):
                op = {'add': '+.', 'sub': '-.', 'mul': '*.', 'div': '/.'}[t[0]]
                ex = 'F32s.round(f32.to_f64(%s) %s f32.to_f64(%s))' % (text(t[1], k), op, text(t[2], k))
            else:
                ex = 'f32.to_f64(%s)' % text(t, k)
            src += '      let w = F32s.set(w, i + %d, %s);\n' % (at, ex)
    src += '      continue(i + %d, w)\n    } else { break(w) }\n  }\n}\n' % step

    def py(n, a, b, w, s0, s1):
        i = 0
        while i < n - 24:
            e = {'i': i, 'a': a, 'b': b, 'w': w, 's0': s0, 's1': s1}
            for x in body:
                if x[0] == 'let':
                    e[x[1]] = value(x[2], 0, e)
                else:
                    _, at, t, k, style = x
                    w[i + at] = value(t, k, e)
            i += step
    return src, py


def product(r, name, mean):
    """4x4 by 4x4, or by a vector, written as loops of a known number of turns, many times over."""
    a_t = r.random() < 0.3
    start = r.choice(['zero', 'first'])
    aix = 'k * 4 + i' if a_t else 'i * 4 + k'
    term = lambda k: 'f32.mul(f32.of(a[m + %s]), f32.of(b[m + %s]))' % (aix.replace('k', str(k)), '%d + j' % (4 * k))
    if start == 'zero':
        sum_ = 'f32.from_i64(0)'
        ks = range(4)
    else:
        sum_ = term(0)
        ks = range(1, 4)
    for k in ks:
        sum_ = 'f32.add(%s, %s)' % (sum_, term(k))
    src = ('proc %s(n: i64, ref a: F32s(n), ref b: F32s(n), w: F32s(n), s0: f32, s1: f32) -> F32s(n) where 0 <= n {\n'
           '  loop (m: i64 = 0, w: F32s(n) = w) -> F32s(n) where 0 <= m {\n    if m < n - 24 {\n'
           '      let w = for i in 0..4 with w: F32s(n) = w where m < n - 24, 0 <= m {\n'
           '        for j in 0..4 with w: F32s(n) = w where m < n - 24, 0 <= m, 0 <= i, i < 4 { F32s.set(w, m + i * 4 + j, f32.to_f64(%s)) }\n'
           '      };\n      continue(m + 16, w)\n    } else { break(w) }\n  }\n}\n') % (name, sum_)

    def py(n, a, b, w, s0, s1):
        m = 0
        while m < n - 24:
            for i in range(4):
                for j in range(4):
                    ts = [rnd(a[m + (k * 4 + i if a_t else i * 4 + k)] * b[m + 4 * k + j]) for k in range(4)]
                    s = 0.0 if start == 'zero' else ts[0]
                    for t in ts[0 if start == 'zero' else 1:]:
                        s = rnd(s + t)
                    w[m + i * 4 + j] = s
            m += 16
    return src, py


def sums(r, name, mean):
    """Four values that a loop carries along, computed alike, and used behind it."""
    read = (lambda nm, j: 'f32.of(%s[i + %d])' % (nm, j), lambda e, nm, j: e[nm][e['i'] + j])
    carry = (lambda nm, j: 'c%d' % j, lambda e, nm, j: e['c'][j])
    sh = shape(r)
    leaves = ([lambda: lane_leaf(r, r.choice('abw'), read, sh)] * 5 + [lambda: lane_leaf(r, 'c', carry, [0, 1, 2, 3])] * 2
              + [lambda: scalar_leaf(r.choice(['s0', 's1'])), lambda: const_leaf(r)])
    g = Trees(r, leaves, mean)
    op = r.choice(['add', 'add', 'mul', 'min', 'max', 'sub'])
    if r.random() < 0.7:
        trees = g.lanes((op, ('leaf', lane_leaf(r, 'c', carry, [0, 1, 2, 3])), g.make(r.randint(1, 3))))
    else:
        trees = g.lanes(g.make(r.randint(2, 4)))
    step = r.choice([1, 4, 4, 3])
    src = ('proc %s(n: i64, ref a: F32s(n), ref b: F32s(n), w: F32s(n), s0: f32, s1: f32) -> F32s(n) where 0 <= n {\n'
           '  if 8 <= n {\n'
           '    loop (i: i64 = 0, w: F32s(n) = w, c0: f32 = s0, c1: f32 = s1, c2: f32 = f32.from_i64(1), c3: f32 = f32.from_i64(-2)) -> F32s(n) where 0 <= i {\n'
           '      if i < n - 8 {\n') % name
    for k in range(4):
        src += '        let n%d = %s;\n' % (k, text(trees[k], k))
    src += ('        continue(i + %d, w, n0, n1, n2, n3)\n      } else {\n'
            '        let w = F32s.set(w, 0, f32.to_f64(c0));\n        let w = F32s.set(w, 1, f32.to_f64(c1));\n'
            '        let w = F32s.set(w, 2, f32.to_f64(c2));\n        let w = F32s.set(w, 3, f32.to_f64(c3));\n'
            '        break(w)\n      }\n    }\n  } else { w }\n}\n') % step

    def py(n, a, b, w, s0, s1):
        if n < 8:
            return
        c = [s0, s1, 1.0, -2.0]
        i = 0
        while i < n - 8:
            e = {'i': i, 'a': a, 'b': b, 'w': w, 's0': s0, 's1': s1, 'c': c}
            c = [value(trees[k], k, e) for k in range(4)]
            i += step
        w[0:4] = c
    return src, py


def gen(seed, mean):
    r = random.Random(seed)
    t = table(r)
    out = 'import "std/f32.vow";\nimport "std/vec.vow";\ntype V4 { v4(x: f32, y: f32, z: f32, w: f32) }\n'
    out += 'const BITS: vec.Table(i64, _) = [%s];\n' % ', '.join(map(str, t))
    out += ('fn bits_at(ref t: vec.Vec(i64), j: i64, z: i64) -> f32 {\n'
            '  let k = i64.and(j, %d);\n  if 0 <= k && k < vec.len(t) { f32.from_bits(t[k] +%% z) } else { f32.from_i64(z) }\n}\n') % (SIZE - 1)
    out += ('proc fill(n: i64, ref t: vec.Vec(i64), off: i64, st: i64, z: i64) -> F32s(n) where 0 <= n {\n'
            '  for i in 0..n with x: F32s(n) = F32s.new(n, 0.0) { F32s.set(x, i, f32.to_f64(bits_at(t, off +% i *% st, z))) }\n}\n')
    out += ('proc fours(n: i64, ref t: vec.Vec(i64), off: i64, st: i64, z: i64) -> Array(V4, n) where 0 <= n {\n'
            '  let zero = f32.from_i64(z);\n'
            '  for i in 0..n with x: Array(V4, n) = Array.new(n, V4.v4(zero, zero, zero, zero)) {\n'
            '    let j = off +% i *% st;\n'
            '    Array.set(x, i, V4.v4(bits_at(t, j, z), bits_at(t, j +% 1, z), bits_at(t, j +% 2, z), bits_at(t, j +% 3, z)))\n  }\n}\n')
    main_ = '  let t = $"{123}"; let z = Str.len(t) - 3; Str.drop(t);\n'
    expect = []

    def get(off, st, i):
        return from_bits(t[(off + i * st) & (SIZE - 1)])

    for kn in range(4):
        name = 'k%d' % kn
        kind = r.choice(['records'] * 3 + ['stores'] * 4 + ['product', 'sums', 'sums'])
        src, py = {'records': records, 'stores': stores, 'product': product, 'sums': sums}[kind](r, name, mean)
        out += src
        for ci in range(3):
            tag = '%s_%d' % (name, ci)
            n = r.choice([1, 2, 3, 5, 9, 17]) if kind == 'records' else r.choice([3, 25, 26, 33, 40, 57, 64, 100])
            if ci == 0:
                n = r.choice([17, 40]) if kind == 'records' else 90
            main_ += '  let n_%s = std.max(0, %d +%% z);\n' % (tag, n)
            data = []
            same = r.random() < 0.2
            fill_ = 'fours' if kind == 'records' else 'fill'
            for nm in ['a', 'b', 'w']:
                off, st = r.randrange(SIZE), r.choice([1, 3, 5, 7])
                if kind == 'records':
                    data.append([[get(off + i * st, 1, j) for j in range(4)] for i in range(n)])
                else:
                    data.append([get(off, st, i) for i in range(n)])
                main_ += '  let %s_%s = %s(n_%s, BITS, %d, %d, z);\n' % (nm, tag, fill_, tag, off, st)
            s0, s1 = r.choice([r.randrange(SIZE), r.randrange(SIZE)]), r.randrange(SIZE)
            second = 'a' if same else 'b'
            call_ = '%s(n_%s, a_%s, %s_%s, WW, bits_at(BITS, %d +%% z, z), bits_at(BITS, %d +%% z, z))' % (name, tag, tag, second, tag, s0, s1)
            if mean:
                ty_ = 'Array(V4, n_%s)' % tag if kind == 'records' else 'F32s(n_%s)' % tag
                main_ += '  let w2 = for q in 0..3 with w: %s = w_%s { %s };\n' % (ty_, tag, call_.replace('WW', 'w'))
            else:
                main_ += '  let w2 = %s;\n' % call_.replace('WW', 'w_' + tag)
            a, b, w = data
            for q in range(3 if mean else 1):
                py(n, a, a if same else b, w, get(s0, 0, 0), get(s1, 0, 0))
            if kind == 'records':
                main_ += ('  let h = for i in 0..n_%s with h: i64 = 0 { let v = w2[i];\n'
                          '    (((h *%% 1000003 +%% f32.to_bits(v.x)) *%% 1000003 +%% f32.to_bits(v.y)) *%% 1000003 +%% f32.to_bits(v.z)) *%% 1000003 +%% f32.to_bits(v.w) };\n') % tag
                main_ += '  print_line($"{h}");\n  Array.drop(w2); Array.drop(a_%s); Array.drop(b_%s);\n' % (tag, tag)
                flat = [x for v in w for x in v]
            else:
                main_ += '  let h = for i in 0..n_%s with h: i64 = 0 { h *%% 1000003 +%% f32.to_bits(f32.of(w2[i])) };\n' % tag
                main_ += '  print_line($"{h}");\n  F32s.drop(w2); F32s.drop(a_%s); F32s.drop(b_%s);\n' % (tag, tag)
                flat = w
            h = 0
            for x in flat:
                h = s64(h * 1000003 + to_bits(x))
            expect.append(str(h))
    out += 'proc main() {\n' + main_ + '}\n'
    return out, ''.join(x + '\n' for x in expect)


if __name__ == '__main__':
    main(gen, 's')
