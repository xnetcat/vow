"""The loop that the newer generators share: `gen(seed, mean) -> (source, expected output)`.

`MEAN=1` asks a generator for its harder programs: more values that are live at once, loops in loops, values used again behind the loop."""
import os, sys, time
from common import *


def main(gen, prefix):
    work = 'work'
    os.makedirs(work, exist_ok=True)
    seed, seconds = int(sys.argv[1]), float(sys.argv[2])
    modes = sys.argv[3].split(',') if len(sys.argv) > 3 else ['native', 'noopt', 'wasm']
    mean = bool(os.environ.get('MEAN'))
    t0 = time.time()
    n = found = rejected = 0
    while time.time() - t0 < seconds:
        src, want = gen(seed, mean)
        path = '%s/%s%d.vow' % (work, prefix, seed)
        with open(path, 'w') as f:
            f.write(src)
        rc, so, se = run([VOW, 'check', path], 120)
        if rc != 0:
            rejected += 1
            if rejected <= 3:
                print('rejected', seed, rc, so[-1500:], se[-1500:], flush=True)
            else:
                os.remove(path)
        else:
            res = build_run(path, work, prefix, modes)
            bad = judge(res, want)
            n += 1
            if bad:
                found += 1
                with open(path + '.want', 'w') as f:
                    f.write(want)
                print('BAD seed', seed, bad, flush=True)
                for m in bad:
                    rc, so, se = res[m]
                    got, exp = so.split('\n'), want.split('\n')
                    at = next((k for k, (a, b) in enumerate(zip(got, exp)) if a != b), min(len(got), len(exp)))
                    print(' ', m, rc, 'line', at, 'got', got[at:at + 1], 'want', exp[at:at + 1], se[-300:], flush=True)
                if found >= 6:
                    break
            else:
                os.remove(path)
        seed += 1
    print('ran', n, 'found', found, 'rejected', rejected, 'last seed', seed, flush=True)
