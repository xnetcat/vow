// `std/blake3.vow` against BLAKE3 written here after section 2 of its paper, one block at a time.
import { bytes, finish, random, same } from "./peer.mjs";

const IV = [0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19];
const P = [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8];
const STEPS = [[0, 4, 8, 12], [1, 5, 9, 13], [2, 6, 10, 14], [3, 7, 11, 15], [0, 5, 10, 15], [1, 6, 11, 12], [2, 7, 8, 13], [3, 4, 9, 14]];
const right = (x, n) => (x >>> n) | (x << (32 - n));
function compress(cv, m, count, length, flags) {
  const v = [...cv, ...IV.slice(0, 4), count, 0, length, flags];
  for (let r = 0; r < 7; r++) {
    STEPS.forEach(([a, b, c, d], i) => {
      for (const [x, p, q] of [[m[2 * i], 16, 12], [m[2 * i + 1], 8, 7]]) {
        v[a] = (v[a] + v[b] + x) | 0; v[d] = right(v[d] ^ v[a], p);
        v[c] = (v[c] + v[d]) | 0; v[b] = right(v[b] ^ v[c], q);
      }
    });
    m = P.map((i) => m[i]);
  }
  return [...v.slice(0, 8).map((x, i) => x ^ v[i + 8]), ...cv.map((x, i) => v[i + 8] ^ x)];
}
const words = (b) => { const all = Buffer.alloc(64); b.copy(all); return Array.from({ length: 16 }, (_, i) => all.readInt32LE(4 * i)); };
// What the last compression of a subtree gets.
function node(b, key, count, flags) {
  if (b.length <= 1024) {
    let cv = key;
    for (let at = 0; ; at += 64) {
      const f = flags | (at ? 0 : 1);
      if (b.length - at <= 64) return [cv, words(b.subarray(at)), count, b.length - at, f | 2];
      cv = compress(cv, words(b.subarray(at, at + 64)), count, 64, f).slice(0, 8);
    }
  }
  let left = 1024;
  while (left * 2 < b.length) left *= 2;
  const a = compress(...node(b.subarray(0, left), key, count, flags)), c = compress(...node(b.subarray(left), key, count + left / 1024, flags));
  return [key, [...a.slice(0, 8), ...c.slice(0, 8)], 0, 64, flags | 4];
}
function hash(b, n, key = IV, flags = 0) {
  const [cv, m, , length, f] = node(b, key, 0, flags), out = [];
  for (let i = 0; 64 * i < n; i++) { const o = Buffer.alloc(64); compress(cv, m, i, length, f | 8).forEach((x, k) => o.writeInt32LE(x | 0, 4 * k)); out.push(o); }
  return Buffer.concat(out).subarray(0, n);
}
const eight = (b) => words(b).slice(0, 8);
const key = eight(Buffer.from("whats the Elvish word for friend"));
const context = eight(hash(Buffer.from("BLAKE3 2019-12-27 16:29:52 test vectors context"), 32, IV, 32));

// The published answers for the bytes 0, 1, .. 250, 0, 1, ..
const counted = (n) => Buffer.from(Array.from({ length: n }, (_, i) => i % 251));
for (const [n, h] of [[0, "af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262"], [1, "2d3adedff11b61f14c886e35afa036736dcd87a74d27b5c1510225d0f592e213"],
  [1024, "42214739f095a406f3fc83deb889744ac00df831c10daa55189b5d121c855af7"], [1025, "d00278ae47eb27b34faecf67b4fe263f82d5412916c1ffd97c8cb7fb814b8444"]])
  if (hash(counted(n), 32).toString("hex") !== h) throw new Error(`the reference itself is wrong for ${n}`);

const check = (b, size) => same("hash", b, String(size), `true ${hash(b, 70).toString("hex")} ${hash(b, 32, key, 16).toString("hex")} ${hash(b, 32, context, 64).toString("hex")}`);
for (const chunks of [0, 1, 2, 3, 4, 7, 8, 9, 15, 16, 17, 24, 31, 32, 33]) for (const more of [-65, -64, -1, 0, 1, 63, 64, 65]) {
  const n = 1024 * chunks + more;
  if (n >= 0) check(bytes(n), [1024, 1 + random(3000), 64, 63][random(4)]);
}
for (let i = 0; i < 150; i++) check(bytes(random(300)), 1 + random(70));
check(counted(100_000), 1);
check(counted(300_001), 65_537);
finish();
