"""Random scalar programs: many live values, many arguments, tail calls, records, switches, u64 and i128."""
import os, random, sys, time
from common import *
from genvec import G, const, shift

U = M - 1


def u(x):
    return x & U


def s128(x):
    return wrapn(x, 128)


class S(G):
    """G with more kinds of expressions."""

    def expr(self, depth):
        r = self.r
        if depth > 0 and r.random() < 0.3:
            kind = r.choice(['rdiv', 'rdiv', 'rdiv', 'vdiv', 'u64', 'u64', 'i128', 'rcmp', 'mask'])
            a, fa = self.expr(depth - 1)
            if kind == 'rdiv':
                # a dividend whose range is known, then a constant divisor
                how = r.choice(['and', 'shr', 'shrs', 'mod', 'min'])
                if how == 'and':
                    k = r.choice([255, 65535, 0x7fffffff, 0xffffffff, 0x1ffffffff, (1 << 53) - 1, (1 << 62) - 1, (1 << 63) - 1])
                    t, ft = 'i64.and(%s, %d)' % (a, k), lambda e: s64(fa(e) & k)
                elif how == 'shr':
                    k = r.choice([1, 2, 8, 31, 32, 63, 0, 64])
                    t, ft = 'i64.shr_u(%s, %d)' % (a, k), lambda e: shift('shr_u', fa(e), k)
                elif how == 'shrs':
                    k = r.choice([1, 2, 8, 31, 32, 63])
                    t, ft = 'i64.shr_s(%s, %d)' % (a, k), lambda e: fa(e) >> k
                elif how == 'mod':
                    k = r.choice([3, 10, 1000, 1 << 32, -7, MIN, (1 << 63) - 1])
                    t, ft = 'i64.rem(%s, %s)' % (a, lit(k)), lambda e: crem(fa(e), k)
                else:
                    k = const(r)
                    t, ft = 'std.max(0, std.min(%s, %s))' % (a, lit(k)), lambda e: max(0, min(fa(e), k))
                if r.random() < 0.4:
                    m, c = r.choice([3, 10, -5, 1 << 31, 1 << 32, 1000003]), const(r)
                    t0, f0 = t, ft
                    t, ft = '((%s *%% %s) +%% %s)' % (t0, lit(m), lit(c)), lambda e: s64(f0(e) * m + c)
                d = r.choice([3, 5, 6, 7, 10, 11, 25, 100, 125, 641, 1000, 10000, 65535, 65537, 1000000007, (1 << 31) - 1,
                              (1 << 32) + 1, (1 << 62) + 1, (1 << 63) - 1, -3, -10, -(1 << 62), 1 << 32, 1 << 62, MIN, 2, 4, -2, -1, 1])
                op = r.choice(['div', 'rem'])
                f = cdiv if op == 'div' else crem
                return 'i64.%s(%s, %s)' % (op, t, lit(d)), lambda e: f(ft(e), d)
            if kind == 'mask':
                k = r.choice([1, 63, 255, -1, MIN, 1 << 32])
                return 'i64.and(%s, %s)' % (a, lit(k)), lambda e: s64(fa(e) & k)
            b, fb = self.expr(depth - 1)
            if kind == 'vdiv':
                op = r.choice(['div', 'rem'])
                f = cdiv if op == 'div' else crem
                if r.random() < 0.3:
                    b0, fb0 = b, fb
                    b, fb = 'i64.and(%s, 3) - 2' % b0, lambda e: (fb0(e) & 3) - 2
                    b = '(%s)' % b
                dflt = const(r)
                return ('(if %s != 0 { i64.%s(%s, %s) } else { %s })' % (b, op, a, b, lit(dflt)),
                        lambda e: f(fa(e), fb(e)) if fb(e) != 0 else dflt)
            if kind == 'rcmp':
                k, m = const(r), r.choice([255, 0x7fffffff, 0xffffffff, (1 << 63) - 1])
                c = r.choice([1, -1, 100, 1 << 31, 1 << 62, (1 << 63) - 1])
                op = r.choice(['<', '<=', '==', '>', '>='])
                f = {'<': lambda x, y: x < y, '<=': lambda x, y: x <= y, '==': lambda x, y: x == y,
                     '>': lambda x, y: x > y, '>=': lambda x, y: x >= y}[op]
                return ('(if (i64.and(%s, %d) +%% %s) %s %s { %s } else { %d })' % (a, m, lit(c), op, lit(k), b, 7),
                        lambda e: fb(e) if f(s64((fa(e) & m) + c), k) else 7)
            if kind == 'u64':
                op = r.choice(['lt', 'div', 'rem', 'div', 'rem'])
                if op == 'lt':
                    return ('(if u64.lt(u64.of_bits(%s), u64.of_bits(%s)) { 1 } else { 0 })' % (a, b),
                            lambda e: int(u(fa(e)) < u(fb(e))))
                if r.random() < 0.5:
                    k = r.choice([1, 2, 3, 10, 1 << 32, -1, -2, MIN, (1 << 63) - 1, 1000000007, -1000])
                    b, fb = lit(k), lambda e: k
                else:
                    b0, fb0 = b, fb
                    b, fb = 'i64.or(%s, 1)' % b0, lambda e: fb0(e) | 1
                f = (lambda x, y: x // y) if op == 'div' else (lambda x, y: x % y)
                return ('u64.%s(u64.of_bits(%s), u64.of_bits(%s)).bits' % (op, a, b), lambda e: s64(f(u(fa(e)), u(fb(e)))))
            # i128
            op = r.choice(['mulhi', 'mullo', 'sum', 'divq', 'divr', 'lt'])
            c, fc = self.expr(depth - 1)
            prod = 'i128.mul(%s, %s)' % (a, b)
            if op in ('mulhi', 'mullo'):
                fld = 'high' if op == 'mulhi' else 'low'
                return '%s.%s' % (prod, fld), lambda e: s64((fa(e) * fb(e)) >> 64) if op == 'mulhi' else s64(fa(e) * fb(e))
            if op == 'sum':
                fn = r.choice(['add', 'sub'])
                fld = r.choice(['high', 'low'])
                g = (lambda x, y: x + y) if fn == 'add' else (lambda x, y: x - y)

                def ev(e):
                    v = s128(g(fa(e) * fb(e), fc(e)))
                    return s64(v >> 64) if fld == 'high' else s64(v)
                return 'i128.%s_wraps(%s, i128.of(%s)).%s' % (fn, prod, c, fld), ev
            if op == 'lt':
                return ('(if i128.lt(%s, i128.of(%s)) { 1 } else { 0 })' % (prod, c), lambda e: int(fa(e) * fb(e) < fc(e)))
            d = r.choice([1, -1, 2, 3, -7, 1000000007, MIN, (1 << 63) - 1, 1 << 32, -(1 << 32)])
            if op == 'divq':
                fld = r.choice(['high', 'low'])

                def ev(e):
                    n = fa(e) * fb(e)
                    q = abs(n) // abs(d)
                    q = s128(q if (n < 0) == (d < 0) else -q)
                    return s64(q >> 64) if fld == 'high' else s64(q)
                return 'i128.div_rem(%s, %s).quotient.%s' % (prod, lit(d), fld), ev

            def ev(e):
                n = fa(e) * fb(e)
                m = abs(n) % abs(d)
                return s64(m if n >= 0 else -m)
            return 'i128.div_rem(%s, %s).rest' % (prod, lit(d)), ev
        return G.expr(self, depth)


HEAD = 'import "std/i32.vow";\nimport "std/i16.vow";\nimport "std/u8.vow";\nimport "std/u64.vow";\nimport "std/i128.vow";\n'


def names(p, n):
    return ['%s%d' % (p, k) for k in range(n)]


def leaf(n):
    return (n, lambda e, n=n: e[n])


def gen(seed):
    r = random.Random(seed)
    # a record of many fields returned by a function of many parameters
    np_, nf = r.randint(1, 14), r.randint(1, 20)
    ps = names('a', np_)
    g = S(r, [leaf(p) for p in ps])
    fields = [g.expr(r.randint(1, 3)) for _ in range(nf)]
    out = HEAD
    out += 'type Big { big(%s) }\n' % ', '.join('f%d: i64' % k for k in range(nf))
    out += 'fn mk(%s) -> Big {\n  Big.big(%s)\n}\n' % (', '.join(p + ': i64' for p in ps), ', '.join(t for t, f in fields))

    # a loop with many variables that are all live, around calls of mk
    nv = r.randint(2, 30)
    vs = names('v', nv)
    g = S(r, [leaf(v) for v in vs] + [leaf('i')])
    lets = []
    call_args = [g.expr(r.randint(0, 2)) for _ in range(np_)]
    calls = r.random() < 0.8
    if calls:
        g.leaves += [('r.f%d' % k, lambda e, k=k: e['r'][k]) for k in range(nf)]
    nexts = [g.expr(r.randint(1, 3)) for _ in range(nv)]
    inits = [const(r) for _ in range(nv)]
    exits = []
    for _ in range(r.choice([0, 0, 1, 2])):
        c, fc = g.cond(1)
        t, ft = g.expr(2)
        exits.append((c, fc, t, ft))
    out += 'proc spin(n: i64, %s) -> i64 {\n' % ', '.join('s%d: i64' % k for k in range(nv))
    out += '  loop (i: i64 = 0, %s) -> i64 where 0 <= i {\n' % ', '.join('v%d: i64 = s%d' % (k, k) for k in range(nv))
    out += '    if i < n {\n'
    if calls:
        out += '      let r = mk(%s);\n' % ', '.join(t for t, f in call_args)
    for c, fc, t, ft in exits:
        out += '      if %s { break(%s) } else {\n' % (c, t)
    order = list(range(nv))
    r.shuffle(order)
    out += '      print_line($"{v0}");\n' if r.random() < 0.2 else ''
    printing = 'print_line($"{v0}");' in out
    out += '      continue(i + 1, %s)\n' % ', '.join(t for t, f in nexts)
    out += '      }\n' * len(exits)
    mix = lambda names_: ' +% '.join('(%s *%% %d)' % (v, 2 * k + 3) for k, v in enumerate(names_))
    out += '    } else { break(%s) }\n  }\n}\n' % mix(vs)

    def spin(n, start, log):
        e = {v: x for v, x in zip(vs, start)}
        i = 0
        while i < n:
            e['i'] = i
            if calls:
                args = dict(zip(ps, [f(e) for t, f in call_args]))
                e['r'] = [f(args) for t, f in fields]
            for c, fc, t, ft in exits:
                if fc(e):
                    return ft(e)
            if printing:
                log.append(str(e['v0']))
            new = [f(e) for t, f in nexts]
            for v, x in zip(vs, new):
                e[v] = x
            i += 1
        h = 0
        for k, v in enumerate(vs):
            h = s64(h + e[v] * (2 * k + 3))
        return h

    # tail calls between procs with different numbers of arguments
    na = r.randint(1, 4)
    nb = r.randint(7, 18)
    pa, pb = names('x', na), names('y', nb)
    gp = S(r, [leaf(v) for v in pa])
    gq = S(r, [leaf(v) for v in pb])
    to_q = [gp.expr(r.randint(0, 2)) for _ in range(nb)]
    to_p = [gq.expr(r.randint(0, 2)) for _ in range(na)]
    self_q = [gq.expr(r.randint(0, 1)) for _ in range(nb)]
    end_p = gp.expr(2)
    cq = gq.cond(1)
    out += 'rec {\n  proc tp(n: i64, %s) -> i64 {\n    if 0 < n { tq(n - 1, %s) } else { %s }\n  }\n' % (
        ', '.join(v + ': i64' for v in pa), ', '.join(t for t, f in to_q), end_p[0])
    out += '  proc tq(n: i64, %s) -> i64 {\n    if 0 < n {\n      if %s { tq(n - 1, %s) } else { tp(n - 1, %s) }\n    } else { %s }\n  }\n}\n' % (
        ', '.join(v + ': i64' for v in pb), cq[0], ', '.join(t for t, f in self_q), ', '.join(t for t, f in to_p), mix(pb))

    def tail(n, args):
        which, vals = 'p', args
        while True:
            if which == 'p':
                e = dict(zip(pa, vals))
                if n <= 0:
                    return end_p[1](e)
                which, vals = 'q', [f(e) for t, f in to_q]
            else:
                e = dict(zip(pb, vals))
                if n <= 0:
                    h = 0
                    for k, v in enumerate(pb):
                        h = s64(h + e[v] * (2 * k + 3))
                    return h
                if cq[1](e):
                    vals = [f(e) for t, f in self_q]
                else:
                    which, vals = 'p', [f(e) for t, f in to_p]
            n -= 1

    # a switch over many constructors, and over numbers with holes
    nc = r.randint(3, 24)
    ars = [r.randint(0, 3) for _ in range(nc)]
    out += 'type E { %s }\n' % ', '.join(
        'c%d' % k if a == 0 else 'c%d(%s)' % (k, ', '.join('c%d_%d: i64' % (k, j) for j in range(a))) for k, a in enumerate(ars))
    ge = S(r, [leaf('x'), leaf('y')])
    arms = []
    for k in range(nc):
        bs = ['b%d' % j for j in range(ars[k])]
        ge2 = S(r, [leaf('x'), leaf('y')] + [leaf(b) for b in bs])
        arms.append(ge2.expr(r.randint(0, 3)) if r.random() < 0.7 else (lambda k_: (lit(k_), lambda e, k_=k_: k_))(const(r)))
    holes = set(r.sample(range(nc), r.randint(0, nc - 1))) if r.random() < 0.6 else set()
    other = ge.expr(2)
    out += 'fn sel(e: E, x: i64, y: i64) -> i64 {\n  match e {\n'
    for k in range(nc):
        if k not in holes:
            pat = 'c%d' % k + ('(%s)' % ', '.join('b%d' % j for j in range(ars[k])) if ars[k] else '')
            out += '    %s => %s,\n' % (pat, arms[k][0])
    if holes:
        out += '    _ => %s,\n' % other[0]
    out += '  }\n}\n'
    keys = sorted(r.sample(range(-6, 40), r.randint(3, 20)))
    if r.random() < 0.4:
        base = r.choice([0, 100, 1 << 40, -(1 << 40), 255])
        keys = [base + k for k in keys]
    if r.random() < 0.2:
        keys += [r.choice([MIN, (1 << 63) - 1, -(1 << 40) - 9, 1 << 62])]
        keys = sorted(set(keys))
    vals = [const(r) if r.random() < 0.5 else None for _ in keys]
    karms = [ge.expr(2) if v is None else (lit(v), lambda e, v=v: v) for v in vals]
    out += 'fn num(n: i64, x: i64, y: i64) -> i64 {\n  match n {\n'
    for k, a in zip(keys, karms):
        out += '    %s => %s,\n' % (k, a[0])
    out += '    _ => %s,\n  }\n}\n' % other[0]

    # main
    main = '  let t = $"{123}"; let z = Str.len(t) - 3; Str.drop(t);\n'
    want = []
    gm = []
    for ci, n in enumerate(r.sample([0, 1, 2, 3, 4, 5, 7, 8, 9, 31, 32, 33, 100], 4)):
        literal = r.random() < 0.3
        start = [const(r) if r.random() < 0.5 else inits[k] for k in range(nv)]
        zz = '' if literal else ' +% z'
        main += '  let s%d = spin(%s, %s);\n  print_line(s%d);\n' % (ci, str(n) + zz, ', '.join(lit(x) + zz for x in start), ci)
        res = spin(n, start, want)
        want.append(str(res))
    for ci, n in enumerate(r.sample([0, 1, 2, 3, 4, 7, 8, 33, 1000], 3)):
        args = [const(r) for _ in range(na)]
        main += '  let w%d = tp(%d +%% z, %s);\n  print_line(w%d);\n' % (ci, n, ', '.join(lit(x) + ' +% z' for x in args), ci)
        want.append(str(tail(n, args)))
    for k in range(min(nc, 24)):
        a = [const(r) for _ in range(ars[k])]
        x, y = const(r), const(r)
        con = 'E.c%d' % k + ('(%s)' % ', '.join(lit(v) + ' +% z' for v in a) if a else '')
        main += '  let m%d = sel(%s, %s +%% z, %s);\n  print_line(m%d);\n' % (k, con, lit(x), lit(y), k)
        env = {'x': x, 'y': y}
        env.update({'b%d' % j: v for j, v in enumerate(a)})
        want.append(str(other[1](env) if k in holes else arms[k][1](env)))
    probes = []
    for k in keys:
        probes += [k, k + 1, k - 1]
    probes += [MIN, (1 << 63) - 1, 0, -1, 1 << 32]
    probes = [p for p in probes if MIN <= p < (1 << 63)]
    for j, p in enumerate(r.sample(probes, min(len(probes), 14))):
        x, y = const(r), const(r)
        main += '  let q%d = num(%s +%% z, %s, %s +%% z);\n  print_line(q%d);\n' % (j, lit(p), lit(x), lit(y), j)
        env = {'x': x, 'y': y}
        want.append(str(karms[keys.index(p)][1](env) if p in keys else other[1](env)))
    out += 'proc main() {\n' + main + '}\n'
    return out, ''.join(x + '\n' for x in want)


if __name__ == '__main__':
    work = 'work'
    os.makedirs(work, exist_ok=True)
    seed, budget = int(sys.argv[1]), float(sys.argv[2])
    modes = sys.argv[3].split(',') if len(sys.argv) > 3 else ['native', 'noopt', 'avx2', 'wasm']
    t0 = time.time()
    n = found = rejected = 0
    while time.time() - t0 < budget:
        src, want = gen(seed)
        path = '%s/s%d.vow' % (work, seed)
        open(path, 'w').write(src)
        rc, so, se = run([VOW, 'check', path], 60)
        if rc != 0:
            rejected += 1
            if rejected <= 2:
                print('rejected', seed, rc, so[-800:], se[-800:], flush=True)
            else:
                os.remove(path)
        else:
            res = build_run(path, work, 's', modes)
            bad = judge(res, want)
            n += 1
            if bad:
                found += 1
                open(path + '.want', 'w').write(want)
                print('BAD seed', seed, bad, [(m, res[m][0], res[m][2][-600:]) for m in bad][:2], flush=True)
                if found >= 6:
                    break
            else:
                os.remove(path)
        seed += 1
    print('ran', n, 'found', found, 'rejected', rejected, 'last seed', seed)
