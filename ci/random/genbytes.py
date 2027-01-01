"""Hashes, checksums and encodings of the library against those of Python, for all lengths up to 300 and around 4096, begun at each
offset of 0 to 15 of a buffer; and, for odd seeds, random byte shuffles and lane arithmetic on vectors that the program names."""
import base64, hashlib, random, zlib
from common import *
from drive import main


def table(poly, width):
    out = []
    for b in range(256):
        c = b
        for _ in range(8):
            c = (c >> 1) ^ poly if c & 1 else c >> 1
        out.append(c)
    return out


C32C, C64 = table(0x82F63B78, 32), table(0xC96C5795D7870F42, 64)


def crc(t, top, data):
    c = top
    for b in data:
        c = t[(c ^ b) & 255] ^ (c >> 8)
    return c ^ top


def hashes(r, mean):
    k1, k2, k3 = r.randrange(1, 1 << 20), r.randrange(1, 1 << 20), r.randrange(256)
    zeros = r.random() < 0.1
    top = 0x80 if r.random() < 0.15 else 0  # only bytes above 127
    if zeros:
        k1, k2 = 0, 0
    byte = lambda i: (((i * k1 + ((i * k2) >> 7) + k3) & 255) | top)
    lo = r.choice([0, 0, 0, 1, 2])
    hi = 301
    step = 1
    out = ''.join('import "std/%s.vow";\n' % m for m in ['text', 'vec', 'checksum', 'encoding', 'crypto/sha1', 'crypto/sha2', 'crypto/sha3'])
    out += ('proc buffer(n: i64, z: i64) -> Str where 0 <= n {\n  for i in 0..n with s: Str = "" {\n'
            '    Str.push(s, i64.and(i64.or(i64.and(i *%% %d +%% i64.shr_u(i *%% %d, 7) +%% %d +%% z, 255), %d), 255))\n  }\n}\n') % (k1, k2, k3, top)
    out += 'proc say(s: Str) { print_line(s); Str.drop(s); }\nproc hexed(s: Str) { say(encoding.hex(s)); Str.drop(s); }\n'
    out += ('proc one(ref s: Str, k: i64, len: i64) where 0 <= k, 0 <= len, len <= 100000, k <= 100000 {\n'
            '  if k + len <= Str.len(s) {\n'
            '    print_line($"{len} {k} {checksum.crc32_more(0, s, k, k + len)} {checksum.crc32c_more(0, s, k, k + len)} '
            '{checksum.adler32_more(1, s, k, k + len)} {checksum.crc64_more(0, s, k, k + len)}");\n')
    for kind in (256, 384, 512):
        out += '    hexed(sha2.finish(sha2.add_part(sha2.new(%d), s, k, len)));\n' % kind
    out += ('    let p = text.slice(s, k, k + len);\n'
            '    hexed(sha1.of(p));\n    hexed(sha2.of(256, p));\n    hexed(sha3.of(256, p));\n    hexed(sha3.of(512, p));\n'
            '    say(encoding.hex(p));\n    say(encoding.base64(p));\n    say(encoding.base64url(p, false));\n'
            '    let e = encoding.base64(p);\n'
            '    match encoding.unbase64(e) { ok(q) => { print_line(Str.eq(p, q)); Str.drop(q) }, bad(at) => print_line($"bad {at}") };\n'
            '    let h = encoding.hex(p);\n'
            '    match encoding.unhex(h) { ok(q) => { print_line(Str.eq(p, q)); Str.drop(q) }, bad(at) => print_line($"bad {at}") };\n'
            '    Str.drop(h); Str.drop(e); Str.drop(p);\n  }\n}\n')
    # a wrong character somewhere in an encoding
    out += ('proc wrong(ref s: Str, len: i64, at: i64, c: i64, hex: Bool) where 0 <= len, 0 <= c, c < 256 {\n'
            '  let p = text.slice(s, 3, 3 +% len);\n  let e = if hex { encoding.hex(p) } else { encoding.base64(p) };\n'
            '  let bad_ = for i in 0..Str.len(e) with t: Str = "" { Str.push(t, if i == at { c } else { i64.and(e[i], 255) }) };\n'
            '  let d = if hex { encoding.unhex(bad_) } else { encoding.unbase64(bad_) };\n'
            '  match d { ok(q) => { print_line("ok"); Str.drop(q) }, bad(x) => print_line($"bad {x}") };\n'
            '  Str.drop(bad_); Str.drop(e); Str.drop(p);\n}\n')
    offset = r.randrange(16)
    mul = r.choice([1, 3, 5, 7, 9, 11, 13, 15])
    main_ = '  let t = $"{123}"; let z = Str.len(t) - 3; Str.drop(t);\n'
    main_ += '  let s = buffer(std.max(0, 4200 +% z), z);\n'
    main_ += ('  for n in %d..%d { one(s, i64.and(n *%% %d +%% %d, 15), std.max(0, std.min(n +%% z, 1000))) };\n' % (lo, hi, mul, offset))
    main_ += ('  for k in 0..16 { let k = std.max(0, std.min(k +% z, 15)); one(s, k, std.max(0, std.min(4095 +% z, 5000))); one(s, k, std.max(0, std.min(4096 +% z, 5000))); '
              'one(s, k, std.max(0, std.min(4097 +% z, 5000))) };\n')
    data = bytes(byte(i) for i in range(4200))
    expect = []

    def one(k, n):
        p = data[k:k + n]
        expect.append('%d %d %d %d %d %d' % (n, k, zlib.crc32(p), crc(C32C, 0xffffffff, p), zlib.adler32(p), s64(crc(C64, M - 1, p))))
        for h in (hashlib.sha256, hashlib.sha384, hashlib.sha512, hashlib.sha1, hashlib.sha256, hashlib.sha3_256, hashlib.sha3_512):
            expect.append(h(p).hexdigest())
        expect.append(p.hex())
        expect.append(base64.b64encode(p).decode())
        expect.append(base64.urlsafe_b64encode(p).decode().rstrip('='))
        expect.extend(['true', 'true'])

    for n in range(lo, hi):
        one((n * mul + offset) & 15, n)
    for k in range(16):
        for n in (4095, 4096, 4097):
            one(k, n)
    for _ in range(60):
        n = r.choice([r.randrange(1, 40), r.randrange(40, 200)])
        hx = r.random() < 0.5
        size = 2 * n if hx else (n + 2) // 3 * 4
        pad = 0 if hx else (3 - n % 3) % 3
        at = r.randrange(size - pad - (0 if hx else 4)) if size - pad - (0 if hx else 4) > 0 else 0
        c = r.choice([ord('!'), ord('*'), 0, 128, 255, ord(' '), ord('.'), ord('\n')])
        if not hx and size - pad - 4 <= 0:
            continue
        main_ += '  wrong(s, %d, %d, %d, %s);\n' % (n, at, c, 'true' if hx else 'false')
        expect.append('bad %d' % at)
    main_ += '  Str.drop(s);\n'
    out += 'proc main() {\n' + main_ + '}\n'
    return out, ''.join(x + '\n' for x in expect)


# ----- vectors -----

SHAPES = {'u8x16': (8, 16, False), 'i16x8': (16, 8, True), 'i32x4': (32, 4, True), 'i64x2': (64, 2, True)}


def lane(v, bits, signed):
    return wrapn(v, bits) if signed else v & ((1 << bits) - 1)


def to_bytes(v, ty):
    bits = SHAPES[ty][0]
    return [((x & ((1 << bits) - 1)) >> (8 * k)) & 255 for x in v for k in range(bits // 8)]


def of_bytes(b, ty):
    bits, n, signed = SHAPES[ty]
    w = bits // 8
    return [lane(sum(b[i * w + k] << (8 * k) for k in range(w)), bits, signed) for i in range(n)]


class V:
    def __init__(self, r, leaves):
        self.r, self.leaves = r, leaves  # leaves: type -> [(text, f(env))]

    def expr(self, ty, d):
        r = self.r
        bits, n, signed = SHAPES[ty]
        T = 'simd.%s' % ty
        L = lambda x: lane(x, bits, signed)
        if d <= 0 or r.random() < 0.18:
            if ty == 'u8x16' and r.random() < 0.85 or r.random() < 0.3 and self.leaves.get(ty):
                return r.choice(self.leaves[ty])
            if r.random() < 0.5:
                k = r.choice([0, 1, -1, 127, 128, 255, 256, 32767, 32768, -32768, 15, 16, 7, 8, 2147483647, 2147483648, MIN])
                return ('%s.splat(%s)' % (T, lit(k)), lambda e: [L(k)] * n)
            if ty == 'u8x16':
                return r.choice(self.leaves[ty])
            a, fa = self.expr('u8x16', d - 1)
            return ('%s.of_bytes(%s)' % (T, a), lambda e: of_bytes(fa(e), ty))
        ops = ['add', 'sub', 'eq', 'lt', 'select', 'and', 'or', 'xor', 'not', 'shl', 'shr_u', 'splat_lane', 'with_lane']
        if ty != 'i64x2':
            ops += ['min', 'max'] * 2
        if ty in ('i16x8', 'i32x4', 'i64x2'):
            ops += ['mul'] * (2 if ty != 'i64x2' else 0)
        if ty in ('u8x16', 'i16x8'):
            ops += ['add_sat', 'sub_sat', 'narrow'] * 2
        if ty in ('i16x8', 'i32x4'):
            ops += ['shr_s'] * 2
        if ty in ('i16x8', 'i32x4', 'i64x2'):
            ops += ['widen_lo', 'widen_hi'] * 2
        if ty == 'u8x16':
            ops += ['shuffle'] * 14
        else:
            ops += ['cast'] * 3
        op = r.choice(ops)
        if op == 'cast':
            a, fa = self.expr('u8x16', d - 1)
            return ('%s.of_bytes(%s)' % (T, a), lambda e: of_bytes(fa(e), ty))
        if op in ('widen_lo', 'widen_hi'):
            src = {'i16x8': 'u8x16', 'i32x4': 'i16x8', 'i64x2': 'i32x4'}[ty]
            a, fa = self.expr(src, d - 1)
            half = slice(0, n) if op == 'widen_lo' else slice(n, 2 * n)
            return ('%s.%s(%s)' % (T, op, a), lambda e: [L(x) for x in fa(e)[half]])
        if op == 'narrow':
            src = {'u8x16': 'i16x8', 'i16x8': 'i32x4'}[ty]
            a, fa = self.expr(src, d - 1)
            b, fb = self.expr(src, d - 1)
            lo, hi = (0, 255) if ty == 'u8x16' else (-32768, 32767)
            return ('%s.narrow(%s, %s)' % (T, a, b), lambda e: [max(lo, min(x, hi)) for x in fa(e) + fb(e)])
        a, fa = self.expr(ty, d - 1)
        if op == 'not':
            return ('%s.not(%s)' % (T, a), lambda e: [L(~x) for x in fa(e)])
        if op in ('shl', 'shr_u', 'shr_s'):
            k = r.choice([0, 1, bits - 1, bits, bits + 1, r.randrange(bits), 63, 64, -1])
            text_k = lit(k) if r.random() < 0.6 else 'n_by'
            get = (lambda e, k=k: k) if text_k != 'n_by' else (lambda e: e['n_by'])

            def sh(e, fa=fa, op=op, get=get):
                c = get(e) & (bits - 1)
                mask = (1 << bits) - 1
                return [L(x << c) if op == 'shl' else L((x & mask) >> c) if op == 'shr_u' else L(wrapn(x, bits) >> c) for x in fa(e)]
            return ('%s.%s(%s, %s)' % (T, op, a, text_k), sh)
        if op == 'splat_lane':
            j = r.randrange(n)
            return ('%s.splat(%s.lane(%s, %d))' % (T, T, a, j), lambda e: [fa(e)[j]] * n)
        if op == 'with_lane':
            j, k = r.randrange(n), r.choice([0, 255, -1, 256, 32768, MIN, 100])
            return ('%s.with_lane(%s, %d, %s)' % (T, a, j, lit(k)), lambda e: [L(k) if i == j else x for i, x in enumerate(fa(e))])
        b, fb = self.expr(ty, d - 1)
        if op == 'shuffle':
            if r.random() < 0.5:
                idx = [r.choice([r.randrange(16), r.randrange(16), i, 15 - i, (i + 1) & 15, 0, 16, 255, 128]) for i in range(16)]
                if r.random() < 0.5:
                    pattern = r.choice([[15 - i for i in range(16)], [i ^ 1 for i in range(16)], [(i + 4) & 15 for i in range(16)],
                                        [i // 2 for i in range(16)], [8 + i // 2 for i in range(16)], [i ^ 3 for i in range(16)],
                                        [i * 2 & 15 for i in range(16)], [3] * 16, [i + 8 for i in range(16)]])
                    idx = pattern
                t = 'simd.u8x16.splat(0)'
                for i, x in enumerate(idx):
                    t = 'simd.u8x16.with_lane(%s, %d, %d)' % (t, i, x)
                return ('simd.u8x16.shuffle(%s, %s)' % (a, t), lambda e: [fa(e)[x] if x < 16 else 0 for x in idx])
            if r.random() < 0.5:
                return ('simd.u8x16.shuffle(%s, simd.u8x16.and(%s, simd.u8x16.splat(15)))' % (a, b),
                        lambda e: (lambda v: [v[x & 15] for x in fb(e)])(fa(e)))
            return ('simd.u8x16.shuffle(%s, %s)' % (a, b), lambda e: (lambda v: [v[x] if x < 16 else 0 for x in fb(e)])(fa(e)))
        if op in ('and', 'or', 'xor'):
            f = {'and': lambda x, y: x & y, 'or': lambda x, y: x | y, 'xor': lambda x, y: x ^ y}[op]
            return ('%s.%s(%s, %s)' % (T, op, a, b), lambda e: [L(f(x, y)) for x, y in zip(fa(e), fb(e))])
        if op == 'select':
            c, fc = self.expr(ty, d - 1)
            return ('%s.select(%s, %s, %s)' % (T, a, b, c),
                    lambda e: [y if x & (1 << (bits - 1)) else z for x, y, z in zip(fa(e), fb(e), fc(e))])
        lo, hi = (0, 255) if ty == 'u8x16' else (-32768, 32767)
        f = {'add': lambda x, y: L(x + y), 'sub': lambda x, y: L(x - y), 'mul': lambda x, y: L(x * y), 'min': min, 'max': max,
             'add_sat': lambda x, y: max(lo, min(x + y, hi)), 'sub_sat': lambda x, y: max(lo, min(x - y, hi)),
             'eq': lambda x, y: L(-1) if x == y else 0, 'lt': lambda x, y: L(-1) if x < y else 0}[op]
        return ('%s.%s(%s, %s)' % (T, op, a, b), lambda e: [f(x, y) for x, y in zip(fa(e), fb(e))])


def vectors(r, mean):
    out = 'import "std/simd.vow";\n'
    main_ = '  let t = $"{123}"; let z = Str.len(t) - 3; Str.drop(t);\n'
    expect = []
    for kn in range(4):
        name = 'k%d' % kn
        offs = [r.choice([0, 0, 1, 2, 3, 4, 7, 8, 9, 15, 16, 17]) for _ in range(3)]
        leaves = {'u8x16': [('x0', lambda e: e['x0']), ('x1', lambda e: e['x1']), ('x2', lambda e: e['x2']), ('acc', lambda e: e['acc'])]}
        g = V(r, leaves)
        lets = []
        for k in range(r.randint(10, 36) if mean else r.choice([0, 1, 2, 3])):
            ty = r.choice(['u8x16', 'u8x16', 'i16x8', 'i32x4', 'i64x2'])
            t, f = g.expr(ty, r.randint(1, 2))
            lets.append(('t%d' % k, t, f))
            leaves.setdefault(ty, []).extend([('t%d' % k, lambda e, k=k: e['t%d' % k])] * 3)
        store, fs = g.expr('u8x16', r.randint(2, 4))
        acc, fac = g.expr('u8x16', r.randint(1, 3))
        if mean:
            for nm, t, f in [x for x in lets if x[0] in [y[0] for y in leaves['u8x16']]][:8]:
                store = 'simd.u8x16.add(%s, %s)' % (store, nm)
                fs = lambda e, fs=fs, nm=nm: [(x + y) & 255 for x, y in zip(fs(e), e[nm])]
        step = r.choice([16, 16, 16, 1, 5, 8])
        out += ('proc %s(n: i64, ref a: Bytes(n), ref b: Bytes(n), w: Bytes(n), n_by: i64) -> Bytes(n) where 0 <= n {\n'
                '  loop (i: i64 = 0, w: Bytes(n) = w, acc: simd.u8x16 = simd.u8x16.splat(n_by), bits: i64 = 0) -> Bytes(n) where 0 <= i {\n'
                '    if i < n - 40 {\n'
                '      let x0 = simd.u8x16.load(a, i + %d);\n      let x1 = simd.u8x16.load(b, i + %d);\n      let x2 = simd.u8x16.load(w, i + %d);\n') % (
            name, offs[0], offs[1], offs[2])
        for nm, t, f in lets:
            out += '      let %s = %s;\n' % (nm, t)
        out += ('      let nacc = %s;\n      let v = %s;\n'
                '      let w = simd.u8x16.store(w, i, v);\n'
                '      continue(i + %d, w, nacc, bits *%% 31 +%% simd.u8x16.bits(v))\n'
                '    } else if 24 <= n {\n'
                '      let w = simd.u8x16.store(w, 0, acc);\n'
                '      let w = simd.i64x2.store_bytes_%s(w, bits);\n'
                '      break(w)\n    } else { break(w) }\n  }\n}\n') % (acc, store, step, name)
        # the last store: the eight bytes of `bits`
        out = out.replace('proc %s(n: i64' % name, (
            'proc tail_%s(n: i64, w: Bytes(n), x: i64) -> Bytes(n) where 24 <= n {\n'
            '  for k in 0..8 with w: Bytes(n) = w where 24 <= n { Bytes.set(w, 16 + k, i64.and(i64.shr_u(x, k * 8), 255)) }\n}\n'
            'proc %s(n: i64') % (name, name))
        out = out.replace('simd.i64x2.store_bytes_%s(w, bits)' % name, 'tail_%s(n, w, bits)' % name)

        def py(n, a, b, w, by):
            acc_v = [by & 255] * 16
            bits = 0
            i = 0
            while i < n - 40:
                e = {'x0': a[i + offs[0]:i + offs[0] + 16], 'x1': b[i + offs[1]:i + offs[1] + 16],
                     'x2': w[i + offs[2]:i + offs[2] + 16], 'acc': acc_v, 'n_by': by}
                for nm, t, f in lets:
                    e[nm] = f(e)
                nacc = fac(e)
                v = fs(e)
                w[i:i + 16] = v
                acc_v = nacc
                bits = s64(bits * 31 + sum((x >> 7) << k for k, x in enumerate(v)))
                i += step
            if 24 <= n:
                w[0:16] = acc_v
                for k in range(8):
                    w[16 + k] = ((bits & (M - 1)) >> (8 * k)) & 255

        for ci, n in enumerate([r.choice([41, 56, 57]), r.choice([73, 100, 128]), r.choice([0, 23, 24, 40, 200, 333])]):
            tag = '%s_%d' % (name, ci)
            main_ += '  let n_%s = std.max(0, %d +%% z);\n' % (tag, n)
            data = []
            for nm in 'abw':
                k1, k2 = r.randrange(1, 100000), r.randrange(1, 100000)
                main_ += ('  let %s_%s = for i in 0..n_%s with x: Bytes(n_%s) = Bytes.new(n_%s, 0) '
                          '{ Bytes.set(x, i, i64.and(i *%% %d +%% i64.shr_u(i *%% %d, 5) +%% z, 255)) };\n') % (nm, tag, tag, tag, tag, k1, k2)
                data.append([(i * k1 + ((i * k2) >> 5)) & 255 for i in range(n)])
            by = r.choice([0, 1, 3, 7, 8, 9, 15, 16, 31, 32, 33, 63, 64, -1, 255])
            main_ += '  let w2_%s = %s(n_%s, a_%s, b_%s, w_%s, %s +%% z);\n' % (tag, name, tag, tag, tag, tag, lit(by))
            main_ += '  let h_%s = for i in 0..n_%s with h: i64 = 0 { h *%% 1000003 +%% w2_%s[i] };\n' % (tag, tag, tag)
            main_ += '  print_line(h_%s);\n  Bytes.drop(a_%s); Bytes.drop(b_%s); Bytes.drop(w2_%s);\n' % (tag, tag, tag, tag)
            a, b, w = data
            py(n, a, b, w, by)
            h = 0
            for x in w:
                h = s64(h * 1000003 + x)
            expect.append(str(h))
    out += 'proc main() {\n' + main_ + '}\n'
    return out, ''.join(x + '\n' for x in expect)


def gen(seed, mean):
    r = random.Random(seed)
    return vectors(r, mean) if seed % 2 else hashes(r, mean)


if __name__ == '__main__':
    main(gen, 'y')
