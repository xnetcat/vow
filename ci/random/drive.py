"""The loop that all generators share. `gen(seed, mean)` gives the source and its expected output, for some generators also whether
the program has to end at a sum that does not fit, or `None` if this seed makes no program.

`MEAN=1` asks a generator for its harder programs: more values that are live at once, loops in loops, values used again behind the loop.

`vow check` refuses a program with status 1. That is counted, as the generator may write one that is not right. Any other end of it is a
fault of the compiler like a wrong answer: a crash, or more time or memory than there is."""
import os, sys, time
from common import *

WORK = 'work'
KEEP = 3


def show(seed, res, want):
    for m, (rc, so, se) in res.items():
        got, exp = so.split('\n'), want.split('\n')
        at = next((k for k, (a, b) in enumerate(zip(got, exp)) if a != b), min(len(got), len(exp)))
        print(' ', m, rc, 'line', at, 'got', got[at:at + 1], 'want', exp[at:at + 1], se[-400:], flush=True)


def main(gen, prefix, usual=('native', 'noopt', 'wasm')):
    os.makedirs(WORK, exist_ok=True)
    seed, seconds = int(sys.argv[1]), float(sys.argv[2])
    modes = modes_or(usual)
    mean = bool(os.environ.get('MEAN'))
    t0 = time.time()
    n = found = rejected = stops = 0
    while time.time() - t0 < seconds and found < 6:
        made = gen(seed, mean)
        seed += 1
        if made is None:
            continue
        src, want, stop = made if len(made) == 3 else (*made, False)
        path = os.path.join(WORK, '%s%d.vow' % (prefix, seed - 1))
        with open(path, 'w') as f:
            f.write(src)
        rc, so, se = run([VOW, 'check', path], 120)
        if rc == 1:
            rejected += 1
            if rejected <= KEEP:
                print('rejected', seed - 1, so[-1500:], se[-1500:], flush=True)
            else:
                os.remove(path)
            continue
        if rc != 0:
            found += 1
            print('BAD seed', seed - 1, 'vow check ends with', rc, so[-700:], se[-700:], flush=True)
            continue
        res = build_run(path, WORK, prefix, modes)
        bad = judge(res, want, stop)
        n += 1
        stops += stop
        if bad:
            found += 1
            with open(path + '.want', 'w') as f:
                f.write(want)
            print('BAD seed', seed - 1, bad, flush=True)
            show(seed - 1, {m: res[m] for m in bad}, want)
        else:
            os.remove(path)
    print('ran', n, *(['stops', stops] if stops else []), 'found', found, 'rejected', rejected, 'last seed', seed, flush=True)
    sys.exit(found > 0)
