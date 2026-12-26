// `std/checksum.vow` against sums that are computed here in the plainest way, for every length up to 700 and some long ones.
import { bytes, finish, random, same } from "./peer.mjs";

const crcs = (poly) => {
  const table = Array.from({ length: 256 }, (_, i) => { for (let k = 0; k < 8; k++) i = i & 1 ? (i >>> 1) ^ poly : i >>> 1; return i >>> 0; });
  return (b) => { let c = 0xffffffff; for (const x of b) c = (c >>> 8) ^ table[(c ^ x) & 255]; return ~c >>> 0; };
};
const crc32 = crcs(0xedb88320), crc32c = crcs(0x82f63b78);
const adler = (b) => { let x = 1, y = 0; for (const v of b) { x = (x + v) % 65521; y = (y + x) % 65521; } return y * 65536 + x; };

// xxHash as its description has it (github.com/Cyan4973/xxHash/blob/dev/doc/xxhash_spec.md), for words of `bits` bits.
function xxh(bits, p, rounds, turns, ends, small, last) {
  const size = bits / 8, all = (1n << BigInt(bits)) - 1n;
  const mul = (a, b) => (a * b) & all, add = (a, b) => (a + b) & all;
  const rotl = (x, r) => ((x << BigInt(r)) | (x >> BigInt(bits - r))) & all;
  const word = (b, at, n = size) => BigInt("0x" + Buffer.from(b.subarray(at, at + n)).reverse().toString("hex"));
  const round = (acc, w) => mul(rotl(add(acc, mul(w, p[1])), rounds), p[0]);
  return (b, seed) => {
    seed = BigInt(seed);
    let at = 0, h;
    if (b.length >= 4 * size) {
      const v = [add(add(seed, p[0]), p[1]), add(seed, p[1]), seed, (seed - p[0]) & all];
      for (; at + 4 * size <= b.length; at += 4 * size) for (let k = 0; k < 4; k++) v[k] = round(v[k], word(b, at + k * size));
      h = v.reduce((sum, x, k) => add(sum, rotl(x, turns[k])), 0n);
      if (bits === 64) for (const x of v) h = add(mul(h ^ round(0n, x), p[0]), p[3]);
    } else h = add(seed, p[4]);
    h = add(h, BigInt(b.length));
    h = small({ h, b, at, mul, add, rotl, word, round });
    for (const [shift, k] of last) { h ^= h >> BigInt(shift); if (k !== undefined) h = mul(h, p[k]); }
    return BigInt.asIntN(64, h);
  };
}
const P32 = [0x9e3779b1n, 0x85ebca77n, 0xc2b2ae3dn, 0x27d4eb2fn, 0x165667b1n];
const P64 = [0x9e3779b185ebca87n, 0xc2b2ae3d27d4eb4fn, 0x165667b19e3779f9n, 0x85ebca77c2b2ae63n, 0x27d4eb2f165667c5n];
const xxh32 = xxh(32, P32, 13, [1, 7, 12, 18], 0, ({ h, b, at, mul, add, rotl, word }) => {
  for (; at + 4 <= b.length; at += 4) h = mul(rotl(add(h, mul(word(b, at), P32[2])), 17), P32[3]);
  for (; at < b.length; at++) h = mul(rotl(add(h, mul(BigInt(b[at]), P32[4])), 11), P32[0]);
  return h;
}, [[15, 1], [13, 2], [16]]);
const xxh64 = xxh(64, P64, 31, [1, 7, 12, 18], 0, ({ h, b, at, mul, add, rotl, word, round }) => {
  for (; at + 8 <= b.length; at += 8) h = add(mul(rotl(h ^ round(0n, word(b, at)), 27), P64[0]), P64[3]);
  if (at + 4 <= b.length) { h = add(mul(rotl(h ^ mul(word(b, at, 4), P64[0]), 23), P64[1]), P64[2]); at += 4; }
  for (; at < b.length; at++) h = mul(rotl(h ^ mul(BigInt(b[at]), P64[4]), 11), P64[0]);
  return h;
}, [[33, 1], [29, 2], [32]]);

const check = (b) => same("all", b, String(random(b.length + 1)), `true ${crc32(b)} ${crc32c(b)} ${adler(b)} ${xxh64(b, 5)} ${xxh32(b, 5)}`);
for (let n = 0; n < 700; n++) check(bytes(n));
// The highest bytes, where sums that are kept too long would not fit.
for (const n of [1, 31, 32, 5551, 5552, 5553, 11104, 100_000]) check(Buffer.alloc(n, 255));
for (let i = 0; i < 40; i++) check(bytes(700 + random(9000)));
for (const n of [65_535, 65_536, 200_001]) check(bytes(n));
finish();
