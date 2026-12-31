"""Checked sums, differences and products in counted and nested loops: where the program stops, and what it printed before."""
import os, random, sys, time
from common import *

class Stop(Exception): pass

def chk(x):
    if not MIN <= x < (1 << 63): raise Stop
    return x

BIG = [0, 1, 2, 3, 7, 255, 65535, 1 << 31, 1 << 32, 1 << 40, 1 << 53, 1 << 60, 1 << 61, (1 << 62) - 1, 1 << 62, (1 << 63) - 1,
       (1 << 63) - 2, (1 << 63) - 4, MIN, MIN + 1, MIN + 8, -(1 << 62), -(1 << 32), -1, -2, -100, 3074457345618258602, 1844674407370955161]

def term(r, names, depth):
    """An expression of what is added: (source, function, checked?)."""
    k = r.choice(['const', 'const', 'and', 'and', 'shr', 'var', 'sel', 'neg', 'mulc', 'rem', 'div', 'min'])
    v = r.choice(names)
    if k == 'const':
        c = r.choice([1, 1, 2, 3, 100, 1 << 31, 1 << 61, 1 << 62, -1, -(1 << 62), r.choice(BIG)])
        return lit(c), lambda e: c
    if k == 'and':
        m = r.choice([1, 255, 0xffffffff, (1 << 53) - 1, (1 << 61) - 1, (1 << 62) - 1, (1 << 63) - 1])
        if r.random() < 0.5:
            return 'i64.and(%s *%% 0x9E3779B97F4A7C1, %d)' % (v, m), lambda e: s64(e[v] * 0x9E3779B97F4A7C1) & m
        return 'i64.and(%s, %d)' % (v, m), lambda e: e[v] & m
    if k == 'shr':
        s = r.choice([1, 2, 3, 32, 62])
        return 'i64.shr_u(%s, %d)' % (v, s), lambda e: shr(e[v], s)
    if k == 'var':
        return v, lambda e: e[v]
    if k == 'rem':
        c = r.choice([7, 1000, 1 << 62, -(1 << 62), MIN])
        return 'i64.rem(%s, %s)' % (v, lit(c)), lambda e: crem(e[v], c)
    if k == 'div':
        c = r.choice([2, 3, -3, 1 << 32, -1])
        return 'i64.div(%s, %s)' % (v, lit(c)), lambda e: cdiv(e[v], c)
    if k == 'min':
        c = r.choice(BIG)
        w = r.choice(['min', 'max'])
        f = min if w == 'min' else max
        return 'std.%s(%s, %s)' % (w, v, lit(c)), lambda e: f(e[v], c)
    if k == 'neg':
        t, f = term(r, names, depth - 1) if depth > 0 else (v, lambda e: e[v])
        return '(0 -%% %s)' % t, lambda e: s64(-f(e))
    if k == 'mulc':
        c = r.choice([2, 3, -1, 1 << 31, -3, 10])
        t = 'i64.and(%s, %d)' % (v, 0xffffffff)
        return '(%s * %s)' % (t, lit(c)), lambda e: chk((e[v] & 0xffffffff) * c)
    a, fa = term(r, names, depth - 1) if depth > 0 else (v, lambda e: e[v])
    b, fb = term(r, names, depth - 1) if depth > 0 else ('1', lambda e: 1)
    c = r.choice([0, 100, -1, 1 << 40])
    return '(if %s < %s { %s } else { %s })' % (v, lit(c), a, b), lambda e: fa(e) if e[v] < c else fb(e)

def shr(x, k):
    return s64((x & (M - 1)) >> k)

def mk_term(r, names, depth=2):
    return term(r, names, depth)

def loop(r, idx, nacc, inner, outer_names):
    """One proc: a counted loop with accumulators, perhaps with a loop inside."""
    accs = ['s%d' % k for k in range(nacc)]
    names = accs + ['i', 'x', 'y']
    down = r.random() < 0.3
    step = r.choice([1, 1, 1, 2, 3, 1 << 31, 1 << 61])
    kind = r.choice(['count', 'count', 'far'])
    turns = r.choice([0, 1, 2, 3, 4, 5, 7, 8, 9, 17, 40])
    if kind == 'far':
        base = r.choice([(1 << 63) - 1 - 50 * min(step, 3), MIN + 50 * min(step, 3), 1 << 62, -(1 << 62), 0])
    else:
        base = r.choice([0, 0, 0, 1, -5, 100])
    lo = base
    hi = base + turns * step
    top = (1 << 63) - 1 - 3 * step
    if kind == 'far':
        base = r.choice([top - turns * step, -top, 1 << 61, -(1 << 61), 0])
        lo, hi = base, base + turns * step
    if not (-top <= lo and hi <= top):
        lo, hi = 0, min(turns, top // step) * step
    updates = []
    for a in accs:
        t, f = mk_term(r, names)
        op = r.choice(['+', '+', '+', '-', '*', 'keep', 'sel', 'dead'])
        updates.append((a, op, t, f))
    printing = r.random() < 0.4
    src = 'proc l%d(lo: i64, hi: i64, x: i64, y: i64%s) -> i64 where %s <= lo, lo <= %d, %s <= hi, hi <= %d {\n' % (
        idx, ''.join(', a%d: i64' % k for k in range(nacc)), lit(-top), top, lit(-top), top)
    start = 'hi' if down else 'lo'
    src = src.replace(' where ', ' where ') 
    src += '  loop (i: i64 = %s%s) -> i64 where %s {\n' % (
        start, ''.join(', s%d: i64 = a%d' % (k, k) for k in range(nacc)),
        ('i <= %d' % (top + step) if not down else '%s <= i' % lit(-top - step)))
    src += '    if %s {\n' % ('lo < i' if down else 'i < hi')
    if printing:
        src += '      print_line($"{i} {s0}");\n'
    if inner:
        src += '      let w = l%d(%s);\n' % (inner[0], inner[1])
    nxt = []
    for a, op, t, f in updates:
        n = 'n' + a
        if op == 'keep':
            u = a
        elif op == 'sel':
            u = 'if i64.and(i, 1) == 0 { %s + %s } else { %s }' % (a, t, a)
        elif op == 'dead':
            src += '      let d%s = %s + %s;\n' % (a, a, t)
            u = a
        else:
            u = '%s %s %s' % (a, op, t)
        src += '      let %s = %s;\n' % (n, u)
        nxt.append(n)
    if inner:
        src += '      let %s = %s + w;\n' % ('m0', nxt[0])
        nxt[0] = 'm0'
    src += '      continue(i %s %d, %s)\n' % ('-' if down else '+', step, ', '.join(nxt))
    src += '    } else { break(%s) }\n  }\n}\n' % ' +% '.join(accs)

    def run_(lo_, hi_, x, y, a0, log, funs):
        e = {'x': x, 'y': y, 'i': hi_ if down else lo_}
        for a, v in zip(accs, a0):
            e[a] = v
        turns_ = 0
        while (lo_ < e['i']) if down else (e['i'] < hi_):
            turns_ += 1
            if turns_ > 2000: raise RuntimeError('long')
            if printing:
                log.append('%d %d' % (e['i'], e['s0']))
            w = inner[2](e, log) if inner else 0
            new = []
            for a, op, t, f in updates:
                if op == 'keep':
                    v = e[a]
                elif op == 'sel':
                    v = chk(e[a] + f(e)) if e['i'] & 1 == 0 else e[a]
                elif op == 'dead':
                    chk(e[a] + f(e)); v = e[a]
                else:
                    z = f(e)
                    v = chk(e[a] + z if op == '+' else e[a] - z if op == '-' else e[a] * z)
                new.append(v)
            if inner:
                new[0] = chk(new[0] + w)
            for a, v in zip(accs, new):
                e[a] = v
            e['i'] = e['i'] - step if down else e['i'] + step
        h = 0
        for a in accs:
            h = s64(h + e[a])
        return h

    return src, run_, lo, hi, step, nacc

def gen(seed):
    r = random.Random(seed)
    src = ''
    main = '  let t = Str.push("ab", 99); let z = Str.len(t) - 3; Str.drop(t);\n'
    want = []
    funs = []
    inner = None
    n = r.choice([1, 1, 2, 3])
    for k in range(n):
        nacc = r.randint(1, 3)
        call = None
        if funs and r.random() < 0.7:
            prun, plo, phi, pstep, pnacc = funs[-1]
            ks = [r.choice(BIG + [0, 1, 2, 3]) if r.random() < 0.5 else 0 for _ in range(pnacc)]
            args = '%s, %s, s0, i%s' % (lit(plo), lit(phi), ''.join(', ' + lit(v) for v in ks))
            call = (k - 1, args, lambda e, log, prun=prun, plo=plo, phi=phi, ks=ks: prun(plo, phi, e['s0'], e['i'], ks, log, funs))
        s, run_, lo, hi, step, na = loop(r, k, nacc, call, [])
        src += s
        funs.append((run_, lo, hi, step, na))
    run_, lo, hi, step, na = funs[-1]
    x, y = r.choice(BIG), r.choice(BIG)
    a0 = [r.choice(BIG) if r.random() < 0.4 else r.randint(-3, 3) for _ in range(na)]
    lit_args = r.random() < 0.35
    zz = '' if lit_args else ' +% z'
    main += '  let v = l%d(%s);\n  print_line(v);\n' % (n - 1, ', '.join(lit(v) + zz for v in [lo, hi, x, y] + a0))
    src += 'proc main() {\n' + main + '}\n'
    log = []
    stopped = False
    try:
        v = run_(lo, hi, x, y, a0, log, funs)
        log.append(str(v))
    except Stop:
        stopped = True
    return src, ''.join(l + '\n' for l in log), stopped

if __name__ == '__main__':
    os.makedirs('work', exist_ok=True)
    seed, budget = int(sys.argv[1]), float(sys.argv[2])
    modes = sys.argv[3].split(',') if len(sys.argv) > 3 else ['native', 'noopt', 'wasm']
    t0 = time.time(); n = found = rejected = stops = 0
    while time.time() - t0 < budget:
        try:
            src, want, stopped = gen(seed)
        except RuntimeError:
            seed += 1; continue
        path = 'work/o%d.vow' % seed
        open(path, 'w').write(src)
        rc, so, se = run([VOW, 'check', path], 60)
        if rc != 0:
            rejected += 1
            if rejected <= 2: print('rejected', seed, rc, so[-800:], se[-800:], flush=True)
            else: os.remove(path)
        else:
            res = build_run(path, 'work', 'o', modes)
            bad = judge(res, want, stopped)
            n += 1; stops += stopped
            if bad:
                found += 1
                open(path + '.want', 'w').write(want)
                print('BAD seed', seed, bad, stopped, [(m, res[m][0], res[m][1][-200:], res[m][2][-400:]) for m in bad][:2], flush=True)
                if found >= 6: break
            else:
                os.remove(path)
        seed += 1
    print('ran', n, 'stops', stops, 'found', found, 'rejected', rejected, 'last seed', seed)
