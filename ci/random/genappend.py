"""Loops that append to a text or a vector, with room that is just used up; `min(a, min(b, old) + 1)` and its relatives; numbers
to text and back, and the wide divisions of `u64` and `i128`, at every edge."""
import random, re
from common import *
from drive import main

ROUNDS = [0, 1, 2, 3, 7, 8, 9, 15, 16, 17, 23, 24, 25, 31, 32, 33, 63, 64, 65, 127, 128, 129, 255, 256, 257, 1000]
I64S = [0, 1, -1, 2, 5, 9, 10, 11, 99, 100, 101, 999, 1000, 10 ** 4 - 1, 10 ** 4, 10 ** 8 - 1, 10 ** 8, 10 ** 9, 2 ** 31 - 1, 2 ** 31,
        -(2 ** 31), 2 ** 32 - 1, 2 ** 32, 2 ** 32 + 1, 10 ** 15, 10 ** 16 - 1, 10 ** 16, 10 ** 17, 10 ** 18 - 1, 10 ** 18,
        10 ** 18 + 1, 2 ** 53, 2 ** 62, 2 ** 63 - 1, 2 ** 63 - 2, -(2 ** 63), -(2 ** 63) + 1, -10, -99, -100, -(10 ** 18), -9,
        922337203685477580, 922337203685477581, -922337203685477580, -922337203685477581]


def number(r):
    x = r.random()
    if x < 0.45:
        return r.choice(I64S)
    if x < 0.6:
        return s64(10 ** r.randint(0, 18) * r.choice([1, -1]) + r.randint(-2, 2))
    return s64(r.getrandbits(r.choice([4, 8, 16, 31, 32, 33, 52, 63, 64, 64])))


def quoted(b):
    return '"' + ''.join(c if c.isalnum() or c in ' +-.' else '\\x%02x' % ord(c) for c in b) + '"'


def parsed(t, lo, hi, signed=True):
    if not re.fullmatch('-?[0-9]+' if signed else '[0-9]+', t):
        return None
    v = int(t)
    return v if lo <= v <= hi else None


def texts(r, name, mean):
    """Loops that build one or two texts, reading them on the way."""
    start = ''.join(r.choice('abcxyz01') for _ in range(r.choice([0, 0, 1, 7, 8, 9, 15, 16, 17, 31, 32, 64])))
    two = r.random() < 0.3 or mean
    steps = []
    for k in range(r.randint(1, 4 if mean else 2)):
        kind = r.choice(['push'] * 5 + ['back', 'first', 'num', 'concat', 'cond', 'numi'])
        steps.append((kind, r.randrange(1, 200), r.randrange(256), r.choice([1, 2, 3, 8, 9]), r.randrange(2 if two else 1)))
    body = ''
    for k, (kind, a, b, m, to) in enumerate(steps):
        s = 's%d' % to
        if kind == 'push':
            body += '      let %s = Str.push(%s, i64.and(i *%% %d +%% %d, 255));\n' % (s, s, a, b)
        elif kind == 'back':
            body += ('      let at%d = Str.len(%s) - %d;\n'
                     '      let c%d = if 0 <= at%d && at%d < Str.len(%s) { %s[at%d] } else { %d };\n'
                     '      let %s = Str.push(%s, i64.and(c%d, 255));\n') % (k, s, m, k, k, k, s, s, k, b, s, s, k)
        elif kind == 'first':
            body += ('      let j%d = i64.and(i *%% %d, 15);\n'
                     '      let c%d = if j%d < Str.len(%s) && 0 <= j%d { %s[j%d] } else { %d };\n'
                     '      let %s = Str.push(%s, i64.and(c%d, 255));\n') % (k, a, k, k, s, k, s, k, b, s, s, k)
        elif kind == 'num':
            body += '      let %s = if i64.rem(i, %d) == 0 { std.push_i64(%s, i *%% %d -%% %d) } else { %s };\n' % (s, m, s, a * 1000003, b, s)
        elif kind == 'numi':
            body += '      let q%d = $"{i *%% %d}"; let %s = Str.concat(%s, q%d); Str.drop(q%d);\n' % (k, a, s, s, k, k)
        elif kind == 'concat':
            body += '      let u%d = "%s"; let %s = if i64.rem(i, %d) == 0 { Str.concat(%s, u%d) } else { %s }; Str.drop(u%d);\n' % (
                k, 'qrstuvwxyz0123456789'[:m + 3], s, m, s, k, s, k)
        else:
            body += '      let %s = if i64.and(i, %d) == 0 { %s } else { Str.push(%s, %d) };\n' % (s, m, s, s, b)
    names = ['s0', 's1'] if two else ['s0']
    src = 'proc %s(rounds: i64, start: Str) -> Str where 0 <= rounds {\n' % name
    if two:
        src += ('  let p = loop (i: i64 = 0, s0: Str = start, s1: Str = "") -> Pair where 0 <= i {\n'
                '    if i < rounds {\n%s      continue(i + 1, s0, s1)\n    } else { break(Pair.pair(s0, s1)) }\n  };\n'
                '  match p { pair(a, b) => { let r = Str.concat(a, b); Str.drop(b); r } }\n}\n') % body
    else:
        src += ('  loop (i: i64 = 0, s0: Str = start) -> Str where 0 <= i {\n'
                '    if i < rounds {\n%s      continue(i + 1, s0)\n    } else { break(s0) }\n  }\n}\n') % body

    def py(rounds):
        ss = [bytearray(start.encode()), bytearray()]
        for i in range(rounds):
            for kind, a, b, m, to in steps:
                s = ss[to]
                if kind == 'push':
                    s.append((i * a + b) & 255)
                elif kind == 'back':
                    at = len(s) - m
                    s.append(s[at] if 0 <= at < len(s) else b)
                elif kind == 'first':
                    j = (i * a) & 15
                    s.append(s[j] if j < len(s) else b)
                elif kind == 'num':
                    if i % m == 0:
                        s += str(i * a * 1000003 - b).encode()
                elif kind == 'numi':
                    s += str(i * a).encode()
                elif kind == 'concat':
                    if i % m == 0:
                        s += 'qrstuvwxyz0123456789'[:m + 3].encode()
                elif i & m != 0:
                    s.append(b)
        return ss[0] + ss[1]

    main_ = ''
    expect = []
    for ci, n in enumerate(r.sample(ROUNDS, 7)):
        tag = '%s_%d' % (name, ci)
        main_ += '  let r_%s = %s(std.max(0, %d +%% z), Str.clone("%s"));\n' % (tag, name, n, start)
        main_ += '  print_line($"{Str.len(r_%s)} {hash_str(r_%s)}");\n  Str.drop(r_%s);\n' % (tag, tag, tag)
        out = py(n)
        h = 0
        for c in out:
            h = s64(h * 1000003 + c)
        expect.append('%d %d' % (len(out), h))
    return src, main_, expect


def vectors(r, name, mean):
    """Loops that push to vectors, some of them made with just enough room, or one place too few."""
    a, b, c = r.randrange(1, 1000), r.randrange(-50, 50), r.choice([1, 3, 7, 8, 0x7fffffff])
    etype = r.choice(['i64', 'i64', 'u8', 'P', 'i32'])
    pops = r.random() < 0.3
    every = r.choice([1, 1, 2, 3, 8])
    two = r.random() < 0.3 or mean
    exact = r.choice(['exact', 'exact', 'less', 'more', 'none'])
    val = 'i *%% %d +%% %d' % (a, b)
    make = {'i64': val, 'u8': 'u8.wrap(%s)' % val, 'i32': 'i32.wrap(%s)' % val, 'P': 'P.p(%s, u8.wrap(i), i *%% %d)' % (val, a)}[etype]
    read = {'i64': 'x', 'u8': 'x', 'i32': 'x', 'P': 'x.a *% 7 +% x.b *% 3 +% x.c'}[etype]
    src = 'proc %s(rounds: i64, cap: i64) -> i64 where 0 <= rounds, 0 <= cap {\n' % name
    body = ''
    if every == 1:
        body += '      let v = vec.push(v, %s);\n' % make
    else:
        body += '      let v = if i64.rem(i, %d) == 0 { vec.push(v, %s) } else { v };\n' % (every, make)
    body += ('      let at = vec.len(v) - %d;\n'
             '      let s = if 0 <= at && at < vec.len(v) { let x = v[at]; s *%% 31 +%% %s } else { s };\n') % (c if c < 1000 else 1, read)
    if two:
        body += '      let w = vec.push(w, s);\n'
    if pops:
        body += ('      let v = if i64.and(i, %d) == %d && 0 < vec.len(v) { match vec.pop(v) { taken(rest, x) => rest } } else { v };\n') % (c & 15, c & 3)
    src += ('  let p = loop (i: i64 = 0, v: vec.Vec(%s) = vec.with_capacity(cap), w: vec.Vec(i64) = vec.new(i64), s: i64 = 0) -> W where 0 <= i {\n'
            '    if i < rounds {\n%s      continue(i + 1, v, %s, s)\n    } else {\n'
            '      let h = for x in v with h: i64 = s { h *%% 1000003 +%% %s };\n'
            '      let h = for y in w with h: i64 = h { h *%% 131 +%% y };\n'
            '      let h = h *%% 31 +%% vec.len(v);\n'
            '      vec.drop(v);\n      break(W.w(w, h))\n    }\n  };\n'
            '  match p { w(w, h) => { vec.drop(w); h } }\n}\n') % (etype, body, 'w', read)

    def py(rounds):
        v, w, s = [], [], 0
        for i in range(rounds):
            raw = s64(i * a + b)
            item = {'i64': raw, 'u8': raw & 255, 'i32': wrapn(raw, 32), 'P': (raw, i & 255, s64(i * a))}[etype]
            key = lambda x: x if etype != 'P' else s64(x[0] * 7 + x[1] * 3 + x[2])
            if every == 1 or i % every == 0:
                v.append(item)
            at = len(v) - (c if c < 1000 else 1)
            if 0 <= at < len(v):
                s = s64(s * 31 + key(v[at]))
            if two:
                w.append(s)
            if pops and i & (c & 15) == c & 3 and v:
                v.pop()
        key = lambda x: x if etype != 'P' else s64(x[0] * 7 + x[1] * 3 + x[2])
        h = s
        for x in v:
            h = s64(h * 1000003 + key(x))
        for y in w:
            h = s64(h * 131 + y)
        return s64(h * 31 + len(v))

    main_ = ''
    expect = []
    for ci, n in enumerate(r.sample(ROUNDS, 7)):
        kept = len(range(0, n, every))
        cap = {'exact': kept, 'less': max(0, kept - 1), 'more': kept + 1, 'none': 0}[exact]
        main_ += '  print_line(%s(std.max(0, %d +%% z), std.max(0, %d +%% z)));\n' % (name, n, cap)
        expect.append(str(py(n)))
    return src, main_, expect


def minima(r, name, mean):
    """`min(a, min(b, old) + 1)`, `max(a, max(b, old) - 3)` and the other orders of the arguments, along an array."""
    lets = []
    rows = r.randint(2, 6) if mean else r.choice([1, 1, 2])
    body = ''
    for k in range(rows):
        op = r.choice(['min', 'max'])
        add = r.choice(['+', '+', '+%', '-', '-%'])
        by = r.choice([1, 1, 3, 3, -1, -3, 0, 2, 5])
        pick = lambda: r.choice(['x', 'y', 'old%d' % k, 'w[i]', 'p', 'q'] + ['old%d' % j for j in range(rows)] + ['n%d' % j for j in range(k)])
        u, v, t = pick(), pick(), pick()
        inner = r.choice(['std.%s(%s, %s)' % (op, v, t), 'std.%s(%s, std.%s(%s, %s))' % (op, v, op, t, pick()),
                          'std.%s(std.%s(%s, %s), %s)' % (op, op, v, t, pick()), v])
        step = '%s %s %s' % (inner, add, lit(by))
        other = r.choice([op, op, op, 'min', 'max'])
        ex = r.choice(['std.%s(%s, %s)' % (other, u, step), 'std.%s(%s, %s)' % (other, step, u),
                       'std.%s(std.%s(%s, %s), %s)' % (other, other, u, step, pick())])
        lets.append(('n%d' % k, ex))
    src = ('proc %s(n: i64, ref a: Array(i64, n), ref b: Array(i64, n), w: Array(i64, n), p: i64, q: i64) -> Array(i64, n) where 0 <= n {\n'
           '  loop (i: i64 = 0, w: Array(i64, n) = w%s) -> Array(i64, n) where 0 <= i {\n    if i < n {\n      let x = a[i];\n      let y = b[i];\n') % (
        name, ''.join(', old%d: i64 = %s' % (k, ['p', 'q'][k % 2]) for k in range(rows)))
    for nm, ex in lets:
        src += '      let %s = %s;\n' % (nm, ex)
    res = ' +% '.join('%s *%% %d' % (nm, 2 * k + 1) for k, (nm, _) in enumerate(lets))
    last = lets[-1][0]
    store = r.choice([last, res])
    src += '      continue(i + 1, Array.set(w, i, %s)%s)\n    } else { break(w) }\n  }\n}\n' % (
        store, ''.join(', n%d' % k for k in range(rows)))

    def ev(ex, e):
        # the expression is a Python expression too, but for the names of the functions and the wrapping sums
        t = ex.replace('std.min(', 'min(').replace('std.max(', 'max(').replace('w[i]', 'wi')
        t = t.replace('+%', '+W').replace('-%', '-W')
        return parse(t, e)

    def parse(t, e):
        toks = re.findall(r'min|max|\+W|-W|\+|-|\(|\)|,|\d+|[a-z]+\d*', t)
        at = [0]

        def take():
            at[0] += 1
            return toks[at[0] - 1]

        def peek():
            return toks[at[0]] if at[0] < len(toks) else None

        def term():
            x = take()
            if x in ('min', 'max'):
                take()
                l = sum_()
                take()
                rr = sum_()
                take()
                return min(l, rr) if x == 'min' else max(l, rr)
            if x == '(':
                v = sum_()
                take()
                return v
            if x == '-':
                return -term()
            return int(x) if x[0].isdigit() else e[x]

        def sum_():
            v = term()
            while peek() in ('+', '-', '+W', '-W'):
                op = take()
                rr = term()
                v = v + rr if op[0] == '+' else v - rr
                if op.endswith('W'):
                    v = s64(v)
                elif not MIN <= v <= -(MIN + 1):
                    raise OverflowError
            return v
        return sum_()

    def py(n, a, b, w, p, q):
        old = [[p, q][k % 2] for k in range(rows)]
        for i in range(n):
            e = {'x': a[i], 'y': b[i], 'wi': w[i], 'p': p, 'q': q}
            e.update({'old%d' % k: old[k] for k in range(rows)})
            for nm, ex in lets:
                e[nm] = ev(ex, e)
            w[i] = e[store] if store in e else s64(sum(e[nm] * (2 * k + 1) for k, (nm, _) in enumerate(lets)))
            old = [e['n%d' % k] for k in range(rows)]

    main_ = ''
    expect = []
    for ci, n in enumerate(r.sample(ROUNDS[:-1], 6)):
        tag = '%s_%d' % (name, ci)
        for attempt in range(20):
            edge = attempt < 8
            data = []
            params = []
            for _ in range(3):
                k1, k2 = r.randrange(1, 10 ** 6), r.randrange(-1000, 1000)
                sh = r.choice([0, 0, 40, 54, 58]) if edge else r.choice([44, 54, 58])
                base = r.choice([0, 0, 0, MIN + 5000, -(MIN + 1) - 5000]) if edge else 0
                params.append((k1, k2, sh, base))
                data.append([s64(base + (s64(i * k1 + k2) >> sh if sh else (i * k1 + k2) % 2000 - 1000)) for i in range(n)])
            p, q = [number(r) if edge else r.randrange(-100, 100) for _ in range(2)]
            w = list(data[2])
            try:
                py(n, data[0], data[1], w, p, q)
                break
            except OverflowError:
                continue
        else:
            continue
        for nm, (k1, k2, sh, base) in zip('abw', params):
            if not sh:
                # Python's `%` has the sign of the divisor, `i64.rem` that of the number
                data['abw'.index(nm)][:] = [s64(base + crem(s64(i * k1 + k2), 2000) - 1000) for i in range(n)]
        w = list(data[2])
        try:
            py(n, data[0], data[1], w, p, q)
        except OverflowError:
            continue
        main_ += '  let n_%s = std.max(0, %d +%% z);\n' % (tag, n)
        for nm, (k1, k2, sh, base) in zip('abw', params):
            raw = ('i64.shr_s(i *%% %d +%% %s +%% z, %d)' % (k1, lit(k2), sh) if sh
                   else '(i64.rem(i *%% %d +%% %s +%% z, 2000) -%% 1000)' % (k1, lit(k2)))
            main_ += ('  let %s_%s = for i in 0..n_%s with x: Array(i64, n_%s) = Array.new(n_%s, 0) '
                      '{ Array.set(x, i, %s +%% %s) };\n') % (nm, tag, tag, tag, tag, lit(base), raw)
        main_ += '  let w2_%s = %s(n_%s, a_%s, b_%s, w_%s, %s +%% z, %s +%% z);\n' % (tag, name, tag, tag, tag, tag, lit(p), lit(q))
        main_ += '  let h_%s = for i in 0..n_%s with h: i64 = 0 { h *%% 1000003 +%% w2_%s[i] };\n' % (tag, tag, tag)
        main_ += '  print_line(h_%s);\n  Array.drop(a_%s); Array.drop(b_%s); Array.drop(w2_%s);\n' % (tag, tag, tag, tag)
        h = 0
        for v in w:
            h = s64(h * 1000003 + v)
        expect.append(str(h))
    return src, main_, expect


def numbers(r, name, mean):
    """Numbers to text and back, `u64` and `i128`."""
    main_ = ''
    expect = []
    src = ''
    say = lambda o: 'match %s { some(v) => print_line($"some {v}"), none => print_line("none") };' % o
    opt = lambda v: 'none' if v is None else 'some %d' % v
    for ci in range(14):
        tag = '%s_%d' % (name, ci)
        kind = r.choice(['show', 'parse', 'parse', 'u64', 'u64', 'i128', 'i128', 'wide', 'muldiv', 'muldiv'])
        if kind == 'show':
            v = number(r)
            main_ += '  let n_%s = %s +%% z;\n  let s_%s = $"{n_%s}";\n  print_line($"{s_%s} {Str.len(s_%s)}");\n' % (tag, lit(v), tag, tag, tag, tag)
            main_ += '  %s\n  Str.drop(s_%s);\n' % (say('text.parse_i64(s_%s)' % tag), tag)
            expect += ['%d %d' % (v, len(str(v))), opt(v)]
        elif kind == 'parse':
            t = r.choice(['', '-', '+1', '--1', ' 1', '1 ', '-0', '007', '-007', '1a', 'a1', '9223372036854775807', '9223372036854775808',
                          '-9223372036854775808', '-9223372036854775809', '18446744073709551615', '18446744073709551616', '92233720368547758070',
                          '000000000000000000000000000001', '170141183460469231731687303715884105727', '170141183460469231731687303715884105728',
                          '-170141183460469231731687303715884105728', '-170141183460469231731687303715884105729', str(number(r)),
                          str(number(r)) + r.choice(['', '0', '9', '.', ':', '/']), '0' * r.randint(1, 20) + str(abs(number(r))),
                          str(r.getrandbits(r.choice([64, 65, 127, 128, 129]))), '1234567:', '12345678901234567/', '\x00', '1\x00', '1-'])
            main_ += '  let s_%s = Str.clone(%s);\n  %s\n  %s\n  %s\n  Str.drop(s_%s);\n' % (
                tag, quoted(t), say('text.parse_i64(s_%s)' % tag), say('u64.parse(s_%s)' % tag), say('i128.parse(s_%s)' % tag), tag)
            expect += [opt(parsed(t, MIN, -(MIN + 1))), opt(parsed(t, 0, M - 1, False)), opt(parsed(t, -(1 << 127), (1 << 127) - 1))]
        elif kind == 'u64':
            a, b = [r.choice([number(r), -1, -2, 0, 1, MIN]) for _ in range(2)]
            ua, ub = a % M, b % M
            main_ += '  let a_%s = u64.of_bits(%s +%% z);\n  let b_%s = u64.of_bits(%s +%% z);\n' % (tag, lit(a), tag, lit(b))
            main_ += '  print_line($"{a_%s} {b_%s} {u64.cmp(a_%s, b_%s)} {u64.mul_wraps(a_%s, b_%s)} {u64.add_wraps(a_%s, b_%s)} {u64.sub_wraps(a_%s, b_%s)}");\n' % ((tag,) * 10)
            expect.append('%d %d %d %d %d %d' % (ua, ub, (ua > ub) - (ua < ub), ua * ub % M, (ua + ub) % M, (ua - ub) % M))
            main_ += '  if b_%s.bits != 0 { print_line($"{u64.div(a_%s, b_%s)} {u64.rem(a_%s, b_%s)}"); }\n' % ((tag,) * 5)
            if ub:
                expect.append('%d %d' % (ua // ub, ua % ub))
        elif kind == 'wide':
            pick = lambda: r.choice([0, 1, 2, 3, 2 ** 31, 2 ** 32 - 1, 2 ** 32, 2 ** 32 + 1, 2 ** 63 - 1, 2 ** 63, 2 ** 63 + 1, M - 1, M - 2,
                                     10 ** 18, 10 ** 19, r.getrandbits(64), r.getrandbits(33), r.getrandbits(63) | (1 << 62)])
            d = pick() or 1
            h = r.choice([0, d - 1, max(0, d - 2), pick() % d, r.randrange(d)])
            low = pick()
            main_ += '  let h_%s = u64.of_bits(%s +%% z);\n  let l_%s = u64.of_bits(%s +%% z);\n  let d_%s = u64.of_bits(%s +%% z);\n' % (
                tag, lit(s64(h)), tag, lit(s64(low)), tag, lit(s64(d)))
            main_ += '  if u64.lt(h_%s, d_%s) { print_line(u64.div_wide(h_%s, l_%s, d_%s)); }\n' % ((tag,) * 5)
            if h < d:
                expect.append(str(((h << 64) | low) // d))
        elif kind == 'i128':
            def big():
                return r.choice([0, 1, -1, -(1 << 127), (1 << 127) - 1, 1 << 64, -(1 << 64), (1 << 63), 10 ** 18, 10 ** 36, -(10 ** 36),
                                 10 ** 18 - 1, number(r), r.getrandbits(128) - (1 << 127), r.getrandbits(70) * r.choice([1, -1]),
                                 10 ** r.randint(17, 38) + r.randint(-2, 2)])
            a, b, d = big(), big(), r.choice([1, -1, 2, -3, 10, -(2 ** 63), 2 ** 63 - 1, number(r) or 7])
            w = lambda x: wrapn(x, 128)
            a, b = w(a), w(b)
            of = lambda x: 'i128.of_words(%s +%% z, %s +%% z)' % (lit(s64(x >> 64)), lit(s64(x)))
            main_ += '  let a_%s = %s;\n  let b_%s = %s;\n  let d_%s = %s +%% z;\n' % (tag, of(a), tag, of(b), tag, lit(d))
            main_ += '  print_line($"{a_%s} {b_%s} {i128.cmp(a_%s, b_%s)} {i128.mul_wraps(a_%s, b_%s)} {i128.add_wraps(a_%s, b_%s)} {i128.sub_wraps(a_%s, b_%s)}");\n' % ((tag,) * 10)
            expect.append('%d %d %d %d %d %d' % (a, b, (a > b) - (a < b), w(a * b), w(a + b), w(a - b)))
            main_ += '  if d_%s != 0 { match i128.div_rem(a_%s, d_%s) { parts(q, m) => print_line($"{q} {m}") }; }\n' % ((tag,) * 3)
            q = abs(a) // abs(d) * (-1 if (a < 0) != (d < 0) else 1)
            m = abs(a) % abs(d) * (-1 if a < 0 else 1)
            expect.append('%d %d' % (w(q), m))
            main_ += '  let s_%s = $"{a_%s}";\n  %s\n  Str.drop(s_%s);\n' % (tag, tag, say('i128.parse(s_%s)' % tag), tag)
            expect.append(opt(a))
        else:
            a, b = number(r), number(r)
            d = r.choice([number(r), 1, -1, 2, MIN, a, b, 10 ** 9, -(10 ** 18)]) or 3
            main_ += '  let a_%s = %s +%% z;\n  let b_%s = %s +%% z;\n  let d_%s = %s +%% z;\n' % (tag, lit(a), tag, lit(b), tag, lit(d))
            main_ += '  if d_%s != 0 { %s }\n' % (tag, say('i128.mul_div(a_%s, b_%s, d_%s)' % (tag, tag, tag)))
            q = abs(a * b) // abs(d) * (-1 if (a * b < 0) != (d < 0) else 1)
            expect.append(opt(q if MIN <= q <= -(MIN + 1) else None))
    return src, main_, expect


def gen(seed, mean):
    r = random.Random(seed)
    out = ''.join('import "std/%s.vow";\n' % m for m in ['vec', 'text', 'u8', 'i32', 'u64', 'i128', 'option'])
    out += ('type Pair : Own { pair(a: Str, b: Str) }\ntype W : Own { w(v: vec.Vec(i64), h: i64) }\ntype P { p(a: i64, b: u8, c: i64) }\n'
            'proc hash_str(ref s: Str) -> i64 {\n  for i in 0..Str.len(s) with h: i64 = 0 { h *% 1000003 +% s[i] }\n}\n')
    main_ = '  let t = $"{123}"; let z = Str.len(t) - 3; Str.drop(t);\n'
    expect = []
    kinds = [texts, texts, vectors, vectors, minima, minima, numbers]
    for kn, kind in enumerate(r.sample(kinds, 5)):
        src, m, e = kind(r, 'k%d' % kn, mean)
        out += src
        main_ += m
        expect += e
    out += 'proc main() {\n' + main_ + '}\n'
    return out, ''.join(x + '\n' for x in expect)


if __name__ == '__main__':
    main(gen, 'a')
