"""Fields of one, two and four bytes: numbers in types with conditions, arrays and vectors of them, records that hold several,
several constructors and a list of blocks, with values at both ends of each range."""
import random
from common import *
from drive import main

# name, condition, lowest, highest
TYPES = [('Digit', 'self - 48 in 0..10', 48, 57), ('Pct', 'self in 0..=100', 0, 100), ('Byte', 'self in 0..256', 0, 255),
         ('Tiny', 'self in -128..128', -128, 127), ('Short', 'self in -32768..32768', -32768, 32767),
         ('Ushort', '0 <= self && self < 65536', 0, 65535), ('Wide', 'self in -2147483648..=2147483647', -(1 << 31), (1 << 31) - 1),
         ('Uwide', 'self in 0..=4294967295', 0, (1 << 32) - 1), ('Twice', '0 <= self && self * 2 in 0..256', 0, 127),
         ('Around', 'self + 100 in 0..200', -100, 99), ('Off', 'self + 1000 in 0..65536', -1000, 64535),
         ('One', 'self in 7..=7', 7, 7), ('Bit', 'self == 0 || self == 1', 0, 1), ('Neg', 'self in -70000..-3', -70000, -4),
         ('Big', 'self in 0..=4294967296', 0, 1 << 32)]


def ends(r, lo, hi):
    return r.choice([lo, lo, hi, hi, min(lo + 1, hi), max(hi - 1, lo), r.randint(lo, hi), r.randint(lo, hi),
                     min(max(0, lo), hi), min(max(-1, lo), hi), min(max(127, lo), hi), min(max(128, lo), hi),
                     min(max(255, lo), hi), min(max(256, lo), hi)])


class E:
    """Expressions over values that are read."""

    def __init__(self, r, leaves):
        self.r, self.leaves = r, leaves

    def expr(self, d):
        r = self.r
        if d <= 0 or r.random() < 0.3:
            if r.random() < 0.88:
                return r.choice(self.leaves)
            k = r.choice([0, 1, -1, 2, 127, 128, 255, 256, 32767, 32768, 65535, 65536, 2147483647, 2147483648, 4294967295,
                          -128, -129, -32768, -2147483648, 48, 57, 100])
            return (lit(k), lambda e, k=k: k)
        kind = r.choice(['bin'] * 6 + ['mm', 'div', 'shift', 'sel'])
        a, fa = self.expr(d - 1)
        if kind == 'div':
            op = r.choice(['div', 'rem'])
            f = cdiv if op == 'div' else crem
            k = r.choice([2, 3, 7, 10, -1, 255, 256, 65536])
            return ('i64.%s(%s, %s)' % (op, a, lit(k)), lambda e: f(fa(e), k))
        if kind == 'shift':
            op = r.choice(['shl', 'shr_u', 'shr_s'])
            k = r.choice([1, 7, 8, 15, 16, 24, 31, 32, 63])
            f = {'shl': lambda x: s64(x << k), 'shr_u': lambda x: s64((x & (M - 1)) >> k), 'shr_s': lambda x: x >> k}[op]
            return ('i64.%s(%s, %d)' % (op, a, k), lambda e, f=f: f(fa(e)))
        b, fb = self.expr(d - 1)
        if kind == 'bin':
            op = r.choice(['+%', '-%', '*%', 'xor', 'and', 'or'])
            f = {'+%': lambda x, y: x + y, '-%': lambda x, y: x - y, '*%': lambda x, y: x * y, 'xor': lambda x, y: x ^ y,
                 'and': lambda x, y: x & y, 'or': lambda x, y: x | y}[op]
            t = '(%s %s %s)' % (a, op, b) if '%' in op else 'i64.%s(%s, %s)' % (op, a, b)
            return (t, lambda e, f=f: s64(f(fa(e), fb(e))))
        if kind == 'mm':
            op, f = r.choice([('min', min), ('max', max)])
            return ('std.%s(%s, %s)' % (op, a, b), lambda e, f=f: f(fa(e), fb(e)))
        op, f = r.choice([('<', lambda x, y: x < y), ('==', lambda x, y: x == y), ('<=', lambda x, y: x <= y)])
        c, fc = self.expr(d - 1)
        x, fx = self.expr(d - 1)
        return ('(if %s %s %s { %s } else { %s })' % (a, op, b, c, x), lambda e, f=f: fc(e) if f(fa(e), fb(e)) else fx(e))


def into(r, ty, ex, f, lo, hi, plain):
    """Makes a value of type `ty` of any number: clamped to the range, or wrapped into it. `plain` is the same field of the
    element that is read, for the ways that only move values."""
    how = r.choice(['clamp', 'wrap', 'wrap', 'copy'])
    if how == 'copy' and plain:
        return plain
    if how == 'clamp' or how == 'copy':
        return ('to_%s(std.max(%s, std.min(%s, %s)))' % (ty, lit(lo), ex, lit(hi)), lambda e: max(lo, min(f(e), hi)))
    span = hi - lo + 1
    # `rem` keeps the sign
    return ('to_%s(wrap_into(%s, %s, %d))' % (ty, ex, lit(lo), span), lambda e: lo + (f(e) % span))


def gen(seed, mean):
    r = random.Random(seed)
    used = r.sample(TYPES, r.randint(3, 7))
    out = 'import "std/option.vow";\nimport "std/vec.vow";\n'
    for name, cond, lo, hi in used:
        out += 'type %s = i64 where %s\n' % (name, cond)
        out += 'fn to_%s(x: i64) -> %s { option.or(%s.check(x), %s) }\n' % (name, name, name, lit(hi))
    out += ('fn wrap_into(x: i64, lo: i64, span: i64) -> i64 {\n'
            '  if 0 < span { let q = i64.rem(x, span); lo +% (if q < 0 { q +% span } else { q }) } else { lo }\n}\n')
    # the record
    nf = r.randint(2, 9)
    fields = []
    for k in range(nf):
        if r.random() < 0.8:
            name, cond, lo, hi = r.choice(used)
            fields.append(('f%d' % k, name, lo, hi))
        else:
            ty = r.choice(['i64', 'Bool'])
            fields.append(('f%d' % k, ty, None, None))
    out += 'type P { p(%s) }\n' % ', '.join('%s: %s' % (f, t) for f, t, _, _ in fields)
    main_ = '  let t = $"{123}"; let z = Str.len(t) - 3; Str.drop(t);\n'
    expect = []

    def start(t, lo, hi):
        """(source of a value from the number `j`, the same in Python)"""
        if t == 'i64':
            k = r.choice([1000003, -7, 4294967297, 255, 1 << 31, 1])
            return 'j *%% %s' % lit(k), lambda j: s64(j * k)
        if t == 'Bool':
            return 'i64.and(j, 5) == 1', lambda j: int(j & 5 == 1)
        table = [ends(r, lo, hi) for _ in range(8)]
        text = 'to_%s(%s)' % (t, lit(table[7]))
        for k in range(6, -1, -1):
            text = 'if i64.and(j, 7) == %d { to_%s(%s +%% z) } else { %s }' % (k, t, lit(table[k]), text)
        return text, lambda j, table=table: table[j & 7]

    starts = [start(t, lo, hi) for _, t, lo, hi in fields]
    # a fn for each field, and one that builds the record
    for (f, t, lo, hi), (s, _) in zip(fields, starts):
        out += 'fn start_%s(j: i64, z: i64) -> %s { %s }\n' % (f, t, s)
    out += 'fn start(j: i64, z: i64) -> P { P.p(%s) }\n' % ', '.join(
        'start_%s(j *%% %d +%% %d, z)' % (f, 2 * k + 1, k) for k, (f, _, _, _) in enumerate(fields))
    first = lambda j: [starts[k][1](s64(j * (2 * k + 1) + k)) for k in range(nf)]

    def read(var, key):
        out_ = []
        for k, (f, t, lo, hi) in enumerate(fields):
            if t == 'Bool':
                out_.append(('(if %s.%s { 1 } else { 0 })' % (var, f), lambda e, k=k: e[key][k]))
            else:
                out_.append(('%s.%s' % (var, f), lambda e, k=k: e[key][k]))
        return out_

    index = ('i', lambda e: e['i'])
    for kn in range(r.randint(2, 3)):
        name = 'k%d' % kn
        kind = r.choice(['map', 'map', 'reduce', 'narrow', 'narrow', 'vec', 'list'])
        ns = [r.choice([1, 2, 3, 7, 8, 9, 15, 16, 17, 31, 33]), r.choice([64, 100, 257]), r.choice([0, 1, 16, 65, 128])]
        if kind == 'map':
            g = E(r, read('x', 'x') * 2 + read('y', 'y') + read('o', 'o') + [index])
            news = []
            for k, (f, t, lo, hi) in enumerate(fields):
                ex, fx = g.expr(r.randint(0, 3 if mean else 2))
                plain = ('y.%s' % f, lambda e, k=k: e['y'][k])
                if t == 'i64':
                    news.append((ex, fx))
                elif t == 'Bool':
                    k2 = r.choice([0, 1, 48, 127, 255])
                    news.append(('%s < %s' % (ex, lit(k2)), lambda e, fx=fx, k2=k2: int(fx(e) < k2)))
                else:
                    news.append(into(r, t, ex, fx, lo, hi, plain))
            off = r.choice([0, 1, 3, 7])
            with_ = r.random() < 0.4
            picked = sorted(r.sample(range(nf), r.randint(1, nf))) if with_ else []
            out += ('proc %s(n: i64, ref a: Array(P, n), w: Array(P, n)) -> Array(P, n) where 0 <= n {\n'
                    '  for i in 0..n with w: Array(P, n) = w {\n    let x = a[i];\n    let y = if i < n - %d { a[i + %d] } else { x };\n'
                    '    let o = w[i];\n') % (name, off, off)
            if with_:
                out += '    Array.set(w, i, x with { %s })\n  }\n}\n' % ', '.join('%s = %s' % (fields[k][0], news[k][0]) for k in picked)
            else:
                out += '    Array.set(w, i, P.p(%s))\n  }\n}\n' % ', '.join(x[0] for x in news)
            for ci, n in enumerate(ns):
                tag = '%s_%d' % (name, ci)
                j0, j1 = r.randrange(100), r.randrange(100)
                main_ += '  let n_%s = std.max(0, %d +%% z);\n' % (tag, n)
                for nm, j in [('a', j0), ('w', j1)]:
                    main_ += ('  let %s_%s = for i in 0..n_%s with x: Array(P, n_%s) = Array.new(n_%s, start(0, z)) '
                              '{ Array.set(x, i, start(i +%% %d, z)) };\n') % (nm, tag, tag, tag, tag, j)
                rounds = r.choice([1, 1, 2, 3])
                main_ += '  let w_%s = for q in 0..%d with w: Array(P, n_%s) = w_%s { %s(n_%s, a_%s, w) };\n' % (
                    tag, rounds, tag, tag, name, tag, tag)
                a = [first(i + j0) for i in range(n)]
                w = [first(i + j1) for i in range(n)]
                for q in range(rounds):
                    for i in range(n):
                        x = a[i]
                        y = a[i + off] if i < n - off else x
                        e = {'x': x, 'y': y, 'o': w[i], 'i': i}
                        if with_:
                            w[i] = [news[k][1](e) if k in picked else x[k] for k in range(nf)]
                        else:
                            w[i] = [news[k][1](e) for k in range(nf)]
                for k, (f, t, lo, hi) in enumerate(fields):
                    val = read('w_%s[i]' % tag, 'x')[k][0]
                    main_ += '  let h_%s_%s = for i in 0..n_%s with h: i64 = 0 { h *%% 1000003 +%% %s };\n' % (tag, f, tag, val)
                main_ += '  print_line($"%s");\n' % ' '.join('{h_%s_%s}' % (tag, f) for f, _, _, _ in fields)
                main_ += '  Array.drop(a_%s); Array.drop(w_%s);\n' % (tag, tag)
                hs = []
                for k in range(nf):
                    h = 0
                    for v in w:
                        h = s64(h * 1000003 + v[k])
                    hs.append(h)
                expect.append(' '.join(map(str, hs)))
        elif kind == 'reduce':
            g = E(r, read('x', 'x') * 2 + [index])
            reds = []
            for k in range(r.randint(2, 8 if mean else 4)):
                op = r.choice(['sum', 'sum', 'max', 'min', 'xor', 'count'])
                ex, fx = g.expr(r.choice([0, 0, 1, 2]))
                reds.append((op, ex, fx, {'sum': 0, 'max': MIN, 'min': -(MIN + 1), 'xor': 0, 'count': 0}[op]))
            rt = 'R_%s' % name
            out += 'type %s { %s(%s) }\n' % (rt, rt.lower(), ', '.join('s%d: i64' % k for k in range(len(reds))))
            out += 'proc %s(n: i64, ref a: Array(P, n)) -> %s where 0 <= n {\n  loop (i: i64 = 0%s) -> %s where 0 <= i {\n    if i < n {\n      let x = a[i];\n' % (
                name, rt, ''.join(', s%d: i64 = %s' % (k, lit(x[3])) for k, x in enumerate(reds)), rt)
            ups = []
            for k, (op, ex, fx, init) in enumerate(reds):
                s = 's%d' % k
                ups.append({'sum': '%s +%% %s' % (s, ex), 'max': 'std.max(%s, %s)' % (s, ex), 'min': 'std.min(%s, %s)' % (s, ex),
                            'xor': 'i64.xor(%s, %s)' % (s, ex), 'count': 'if %s < 50 { %s +%% 1 } else { %s }' % (ex, s, s)}[op])
            out += '      continue(i + 1, %s)\n    } else { break(%s.%s(%s)) }\n  }\n}\n' % (
                ', '.join(ups), rt, rt.lower(), ', '.join('s%d' % k for k in range(len(reds))))
            for ci, n in enumerate(ns):
                tag = '%s_%d' % (name, ci)
                j0 = r.randrange(100)
                main_ += '  let n_%s = std.max(0, %d +%% z);\n' % (tag, n)
                main_ += ('  let a_%s = for i in 0..n_%s with x: Array(P, n_%s) = Array.new(n_%s, start(0, z)) '
                          '{ Array.set(x, i, start(i +%% %d, z)) };\n') % (tag, tag, tag, tag, j0)
                main_ += '  let %s(%s) = %s(n_%s, a_%s);\n' % (
                    rt.lower(), ', '.join('r%d_%s' % (k, tag) for k in range(len(reds))), name, tag, tag)
                main_ += '  print_line($"%s");\n  Array.drop(a_%s);\n' % (' '.join('{r%d_%s}' % (k, tag) for k in range(len(reds))), tag)
                s = [x[3] for x in reds]
                for i in range(n):
                    e = {'x': first(i + j0), 'i': i}
                    for k, (op, ex, fx, init) in enumerate(reds):
                        v = fx(e)
                        s[k] = {'sum': lambda: s64(s[k] + v), 'max': lambda: max(s[k], v), 'min': lambda: min(s[k], v),
                                'xor': lambda: s[k] ^ v, 'count': lambda: s[k] + 1 if v < 50 else s[k]}[op]()
                expect.append(' '.join(map(str, s)))
        elif kind == 'narrow':
            src_t = r.choice(used)
            dst_t = r.choice(used)
            off = r.choice([0, 0, 1, 2, 8, 15])
            leaves = [('a[i]', lambda e: e['a'][e['i']]), ('a[i + %d]' % off, lambda e: e['a'][e['i'] + off]),
                      ('b[i]', lambda e: e['b'][e['i']]), ('w[i]', lambda e: e['w'][e['i']])] * 3 + [index]
            g = E(r, leaves)
            ex, fx = g.expr(r.randint(0, 3))
            plain = ('a[i]' if src_t[0] == dst_t[0] else None)
            _, _, lo, hi = dst_t
            val = into(r, dst_t[0], ex, fx, lo, hi, (plain, lambda e: e['a'][e['i']]) if plain else None)
            back = r.random() < 0.3
            tys, tyd = 'Array(%s, n)' % src_t[0], 'Array(%s, n)' % dst_t[0]
            out += ('proc %s(n: i64, ref a: %s, ref b: %s, w: %s) -> %s where 0 <= n {\n') % (name, tys, tys, tyd, tyd)
            sx, fsx = E(r, [('a[i]', lambda e: e['a'][e['i']]), ('w[i]', lambda e: e['w'][e['i']])]).expr(2)
            if back:
                out += ('  loop (k: i64 = n - %d, w: %s = w) -> %s where k <= n - %d {\n'
                        '    if 0 <= k { let i = k; continue(k - 1, Array.set(w, i, %s)) } else { break(w) }\n  }\n}\n') % (
                    off + 1, tyd, tyd, off + 1, val[0])
            else:
                out += '  for i in 0..n - %d with w: %s = w { Array.set(w, i, %s) }\n}\n' % (off, tyd, val[0])
            out += 'proc %s_sum(n: i64, ref w: %s, ref a: %s) -> i64 where 0 <= n {\n  for i in 0..n with s: i64 = 0 { s +%% %s }\n}\n' % (
                name, tyd, tys, sx)
            for ci, n in enumerate(ns):
                tag = '%s_%d' % (name, ci)
                main_ += '  let n_%s = std.max(0, %d +%% z);\n' % (tag, n)
                arrays = {}
                for nm, (tn, _, l, h_) in [('a', src_t), ('b', src_t), ('w', dst_t)]:
                    table = [ends(r, l, h_) for _ in range(16)]
                    step = r.choice([1, 3, 5])
                    arrays[nm] = [table[(i * step) & 15] for i in range(n)]
                    main_ += '  let %s_%s = Array.new(n_%s, to_%s(%s));\n' % (nm, tag, tag, tn, lit(table[0]))
                    pick = 'to_%s(%s)' % (tn, lit(table[15]))
                    for k in range(14, -1, -1):
                        pick = 'if j == %d { to_%s(%s +%% z) } else { %s }' % (k, tn, lit(table[k]), pick)
                    main_ += '  let %s_%s = for i in 0..n_%s with x: Array(%s, n_%s) = %s_%s { let j = i64.and(i *%% %d, 15); Array.set(x, i, %s) };\n' % (
                        nm, tag, tag, tn, tag, nm, tag, step, pick)
                main_ += '  let w_%s = %s(n_%s, a_%s, b_%s, w_%s);\n' % (tag, name, tag, tag, tag, tag)
                main_ += '  let h_%s = for i in 0..n_%s with h: i64 = 0 { h *%% 1000003 +%% w_%s[i] };\n' % (tag, tag, tag)
                main_ += '  let s_%s = %s_sum(n_%s, w_%s, a_%s);\n' % (tag, name, tag, tag, tag)
                main_ += '  print_line($"{h_%s} {s_%s}");\n  Array.drop(a_%s); Array.drop(b_%s); Array.drop(w_%s);\n' % ((tag,) * 5)
                a, b, w = arrays['a'], arrays['b'], arrays['w']
                order = range(n - off - 1, -1, -1) if back else range(n - off)
                for i in order:
                    w[i] = val[1]({'a': a, 'b': b, 'w': w, 'i': i})
                h = 0
                for v in w:
                    h = s64(h * 1000003 + v)
                s = 0
                for i in range(n):
                    s = s64(s + fsx({'a': a, 'w': w, 'i': i}))
                expect.append('%d %d' % (h, s))
        elif kind == 'vec':
            tn, _, lo, hi = r.choice(used)
            g = E(r, [('x', lambda e: e['x']), ('i', lambda e: e['i']), ('y', lambda e: e['y'])])
            ex, fx = g.expr(2)
            val = into(r, tn, ex, fx, lo, hi, ('to_%s(x)' % tn, lambda e: e['x']))
            out += ('proc %s(rounds: i64, z: i64) -> i64 where 0 <= rounds {\n'
                    '  let v = for i in 0..rounds with v: vec.Vec(%s) = vec.new(%s) { vec.push(v, to_%s(wrap_into(i *%% 40503 +%% z, %s, %d))) };\n'
                    '  let ps = for i in 0..rounds with ps: vec.Vec(P) = vec.new(P) { vec.push(ps, start(i, z)) };\n'
                    '  let m = vec.len(v);\n'
                    '  let v = for i in 0..m with v: vec.Vec(%s) = v where vec.len(v) == m {\n'
                    '    let x = v[i];\n    let y = if 0 < i { v[i - 1] } else { x };\n    vec.set(v, i, %s)\n  };\n') % (
                name, tn, tn, tn, lit(lo), hi - lo + 1, tn, val[0])
            out += ('  let h = for x in v with h: i64 = 0 { h *%% 1000003 +%% x };\n'
                    '  let h = for p in ps with h: i64 = h { h *%% 31 +%% %s };\n'
                    '  vec.drop(v);\n  vec.drop(ps);\n  h\n}\n') % ' +% '.join(
                '%s *%% %d' % (read('p', 'p')[k][0], 2 * k + 3) for k in range(nf))
            for ci, n in enumerate(ns):
                main_ += '  print_line(%s(std.max(0, %d +%% z), z));\n' % (name, n)
                v = [lo + (s64(i * 40503) % (hi - lo + 1)) for i in range(n)]
                for i in range(n):
                    v[i] = val[1]({'x': v[i], 'y': v[i - 1] if i else v[i], 'i': i})
                h = 0
                for x in v:
                    h = s64(h * 1000003 + x)
                for i in range(n):
                    p = first(i)
                    h = s64(h * 31 + sum(p[k] * (2 * k + 3) for k in range(nf)))
                expect.append(str(h))
        else:
            a_, b_ = r.choice(used), r.choice(used)
            out += 'type L_%s : Own { nil_%s, one_%s(a: %s, rest: L_%s), two_%s(b: %s, c: %s, p: P, rest: L_%s) }\n' % (
                name, name, name, a_[0], name, name, b_[0], a_[0], name)
            out += ('fn walk_%s(ref l: L_%s, h: i64) -> i64 {\n  match l {\n    nil_%s => h,\n'
                    '    one_%s(a, rest) => walk_%s(rest, h *%% 1000003 +%% a),\n'
                    '    two_%s(b, c, p, rest) => walk_%s(rest, ((h *%% 1000003 +%% b) *%% 31 +%% c) *%% 31 +%% %s),\n  }\n}\n') % (
                name, name, name, name, name, name, name, ' +% '.join(
                    '%s *%% %d' % (read('p', 'p')[k][0], 2 * k + 3) for k in range(nf)))
            out += 'fn drop_%s(l: L_%s) -> Unit {\n  match l { nil_%s => Unit.unit, one_%s(a, rest) => drop_%s(rest), two_%s(b, c, p, rest) => drop_%s(rest) }\n}\n' % ((name,) * 7)
            out += ('proc %s(n: i64, z: i64) -> i64 where 0 <= n {\n'
                    '  let l = for i in 0..n with l: L_%s = L_%s.nil_%s {\n'
                    '    if i64.and(i, 2) == 0 { L_%s.one_%s(to_%s(wrap_into(i *%% 40503 +%% z, %s, %d)), l) }\n'
                    '    else { L_%s.two_%s(to_%s(wrap_into(i *%% -977 +%% z, %s, %d)), to_%s(wrap_into(i *%% 65537, %s, %d)), start(i, z), l) }\n  };\n'
                    '  let h = walk_%s(l, 0);\n  drop_%s(l);\n  h\n}\n') % (
                name, name, name, name, name, name, a_[0], lit(a_[2]), a_[3] - a_[2] + 1, name, name, b_[0], lit(b_[2]),
                b_[3] - b_[2] + 1, a_[0], lit(a_[2]), a_[3] - a_[2] + 1, name, name)
            for ci, n in enumerate(ns):
                main_ += '  print_line(%s(std.max(0, %d +%% z), z));\n' % (name, n)
                h = 0
                for i in range(n - 1, -1, -1):
                    if i & 2 == 0:
                        h = s64(h * 1000003 + a_[2] + s64(i * 40503) % (a_[3] - a_[2] + 1))
                    else:
                        b = b_[2] + s64(i * -977) % (b_[3] - b_[2] + 1)
                        c = a_[2] + s64(i * 65537) % (a_[3] - a_[2] + 1)
                        p = first(i)
                        h = s64((s64(h * 1000003 + b) * 31 + c) * 31 + sum(p[k] * (2 * k + 3) for k in range(nf)))
                expect.append(str(h))
    out += 'proc main() {\n' + main_ + '}\n'
    return out, ''.join(x + '\n' for x in expect)


if __name__ == '__main__':
    main(gen, 'w')
