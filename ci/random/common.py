import os, platform, subprocess, sys

# VOW: the compiler, if not the one built here; CAP: a command in front of each program that limits its memory, `ci/capped.sh 3`, or nothing (macOS).
HERE = os.path.dirname(os.path.abspath(__file__))
VOW = os.environ.get('VOW', os.path.join(HERE, '..', '..', 'target', 'release', 'vow'))
CAP = os.environ.get('CAP', '').split()
M = 1 << 64
MIN = -(1 << 63)


def s64(x):
    x &= M - 1
    return x - M if x >= (1 << 63) else x


def lit(k):
    return '(%d)' % k if k < 0 else str(k)


def wrapn(x, bits):
    x &= (1 << bits) - 1
    return x - (1 << bits) if x >= 1 << (bits - 1) else x


def cdiv(a, b):
    q = abs(a) // abs(b)
    return s64(q if (a < 0) == (b < 0) else -q)


def crem(a, b):
    r = abs(a) % abs(b)
    return s64(r if a >= 0 else -r)


ENV = dict(os.environ, VOW_CACHE_DIR=os.environ.get('VOW_CACHE_DIR', os.path.join(HERE, 'cache')))

MODES = {
    'native': [],
    'noopt': ['--no-opt'],
    'avx2': ['--cpu', 'avx2'],
    'nosimd': ['--no-simd'],
    'wasm': ['--target', 'wasm', '--loader'],
    'wasmsmall': ['--target', 'wasm', '--loader', '--small'],
    'wasmnoopt': ['--target', 'wasm', '--loader', '--no-opt'],
    'wasmthreads': ['--target', 'wasm', '--loader', '--threads'],
    'wasmnosimd': ['--target', 'wasm', '--loader', '--no-simd'],
}


# `--cpu avx2` is for x86-64 only.
if platform.machine().lower() not in ('x86_64', 'amd64'):
    del MODES['avx2']


def modes_or(usual):
    """The modes of the command line, or the usual ones that this computer has."""
    return sys.argv[3].split(',') if len(sys.argv) > 3 else [m for m in usual if m in MODES]


def run(cmd, t=60, cwd=None):
    try:
        p = subprocess.run(CAP + cmd, capture_output=True, env=ENV, cwd=cwd, timeout=t)
    except subprocess.TimeoutExpired:
        return 'TIMEOUT', '', ''
    return p.returncode, p.stdout.decode(errors='replace'), p.stderr.decode(errors='replace')


def build_run(src, work, name, modes):
    """src path -> {mode: (status, stdout, stderr)}"""
    res = {}
    for m in modes:
        d = os.path.join(work, name + '-' + m)
        os.makedirs(d, exist_ok=True)
        wasm = m.startswith('wasm')
        out = os.path.join(d, 'p.wasm' if wasm else 'p')
        rc, so, se = run([VOW, 'build', src, '-o', out] + MODES[m], 120)
        if rc != 0:
            res[m] = ('BUILD %s' % rc, so[-3000:], se[-3000:])
            continue
        if wasm:
            js = os.path.join(d, 'run.mjs')
            with open(js, 'w') as f:
                f.write('import {loadVow} from "./vow.js"; import fs from "node:fs";\n'
                        'const app = await loadVow(fs.readFileSync(new URL("./p.wasm", import.meta.url)));\n'
                        'process.exitCode = await app.main();\n')
            res[m] = run(['node', js], 30)
        else:
            res[m] = run([out], 20)
    return res


def judge(res, want_out, stops=False):
    """The modes whose build, output or end is wrong. With `stops` the program has to end at a sum that does not fit."""
    bad = []
    for m, (rc, so, se) in res.items():
        ended = rc == 134 and 'does not fit' in se if stops else rc == 0
        if so != want_out or not ended:
            bad.append(m)
    return bad
