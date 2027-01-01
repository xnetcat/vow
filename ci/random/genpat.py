"""String patterns, `in` tests and number patterns, the answer computed in Python."""
import os, random, sys, time
from common import *

def slit(b):
    return '"' + ''.join(chr(c) if 32 <= c < 127 and c not in (34, 92) else '\\x%02x' % c for c in b) + '"'

def gen(seed):
    r = random.Random(seed)
    alpha = r.choice([[97, 98], [0, 1, 97], [97, 98, 99, 100, 101, 0, 255, 63, 64, 65]])
    stem = bytes(r.choice(alpha) for _ in range(r.choice([0, 1, 3, 7, 8, 9, 15, 16, 17])))
    pool = set()
    for _ in range(r.randint(2, 30)):
        base = stem[:r.randint(0, len(stem))]
        pool.add(base + bytes(r.choice(alpha) for _ in range(r.choice([0, 0, 1, 2, 3, 5, 8]))))
    pats = sorted(pool); r.shuffle(pats)
    probes = list(pats)
    for p in pats:
        probes += [p + bytes([r.choice(alpha)]), p[:-1], bytes([r.choice(alpha)]) + p]
        if p:
            k = r.randrange(len(p)); probes.append(p[:k] + bytes([r.choice(alpha)]) + p[k+1:])
    probes = r.sample(probes, min(len(probes), 40))
    src = 'fn pick(ref s: Str) -> i64 {\n  match s {\n' + ''.join('    %s => %d,\n' % (slit(p), i + 1) for i, p in enumerate(pats)) + '    _ => 0,\n  }\n}\n'
    # sets and ranges of numbers
    sets = []
    edge = [0, 1, 63, 64, 65, 127, 128, 191, 192, 255, 256, -1, -64, MIN, (1 << 63) - 1, 1 << 32, (1 << 32) + 97]
    for k in range(4):
        if r.random() < 0.6:
            s = bytes(set(r.choice([0, 1, 31, 32, 33, 47, 63, 64, 65, 96, 97, 126, 127, r.randrange(128)]) for _ in range(r.randint(1, 10))))
            sets.append((slit(s), lambda x, s=s: 0 <= x < 256 and x in s))
        else:
            a = r.choice(edge[:-4] + [-5, 10, MIN, (1 << 63) - 20])
            b = a + r.choice([0, 1, 5, 63, 64, 1000])
            if b > (1 << 63) - 1: b = (1 << 63) - 1
            sets.append(('%d..=%d' % (a, b), lambda x, a=a, b=b: a <= x <= b))
        src += 'fn in%d(x: i64) -> i64 { if x in %s { 1 } else { 0 } }\n' % (k, sets[k][0])
    # number patterns
    nums = sorted(set(r.choice([r.randint(-3, 70), r.choice(edge)]) for _ in range(r.randint(2, 25))))
    src += 'fn num(n: i64) -> i64 {\n  match n {\n' + ''.join('    %d => %d,\n' % (n, i + 1) for i, n in enumerate(nums)) + '    _ => 0,\n  }\n}\n'
    main = '  let t = $"{123}"; let z = Str.len(t) - 3; Str.drop(t);\n'
    want = []
    for j, p in enumerate(probes):
        main += '  let s%d = %s;\n  print_line(pick(s%d));\n  Str.drop(s%d);\n' % (j, slit(p), j, j)
        want.append(pats.index(p) + 1 if p in pats else 0)
    xs = edge + [r.randint(-300, 600) for _ in range(20)] + [a + d for a in (0, 64, 128, 192, 256) for d in (-1, 0, 1, 33)]
    for j, x in enumerate(xs):
        for k in range(4):
            main += '  print_line(in%d(%s +%% z));\n' % (k, lit(x))
            want.append(int(sets[k][1](x)))
        main += '  print_line(num(%s +%% z));\n' % lit(x)
        want.append(nums.index(x) + 1 if x in nums else 0)
    return src + 'proc main() {\n' + main + '}\n', ''.join('%d\n' % v for v in want)

if __name__ == '__main__':
    os.makedirs('work', exist_ok=True)
    seed, budget = int(sys.argv[1]), float(sys.argv[2])
    modes = ['native', 'noopt', 'wasm']
    t0 = time.time(); n = found = rejected = 0
    while time.time() - t0 < budget:
        src, want = gen(seed)
        path = 'work/p%d.vow' % seed
        open(path, 'w').write(src)
        rc, so, se = run([VOW, 'check', path], 60)
        if rc != 0:
            rejected += 1
            if rejected <= 2: print('rejected', seed, rc, so[-800:], se[-800:], flush=True)
            else: os.remove(path)
        else:
            res = build_run(path, 'work', 'p', modes)
            bad = judge(res, want); n += 1
            if bad:
                found += 1; open(path + '.want', 'w').write(want)
                print('BAD seed', seed, bad, [(m, res[m][0], res[m][2][-400:]) for m in bad][:2], flush=True)
                if found >= 4: break
            else: os.remove(path)
        seed += 1
    print('ran', n, 'found', found, 'rejected', rejected, 'last seed', seed)
