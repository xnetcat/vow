// ML-KEM-768 written straight from the formulas of FIPS 203, slowly: the transform is evaluated number by number,
// without butterflies. It says what `std/crypto/mlkem.vow` has to give.
import crypto from "node:crypto";

const q = 3329;
const hash = (name, ...parts) => crypto.createHash(name).update(Buffer.concat(parts)).digest();
const shake = (bits, length, ...parts) => crypto.createHash("shake" + bits, { outputLength: length }).update(Buffer.concat(parts)).digest();
const powers = [1];
for (let i = 1; i < 256; i++) powers.push((powers[i - 1] * 17) % q);
const zeta = (e) => powers[((e % 256) + 256) % 256];
const turned = (i) => parseInt(i.toString(2).padStart(7, "0").split("").reverse().join(""), 2);
const polynomial = (f) => Array.from({ length: 256 }, (_, i) => ((f(i) % q) + q) % q);
const sum = (length, f) => { let r = 0; for (let j = 0; j < length; j++) r = (r + f(j)) % q; return r; };

const forward = (f) => polynomial((n) => sum(128, (j) => f[2 * j + (n & 1)] * zeta((2 * turned(n >> 1) + 1) * j)));
// 3303 is 1 / 128.
const back = (f) => polynomial((n) => 3303 * sum(128, (i) => f[2 * i + (n & 1)] * zeta(-(2 * turned(i) + 1) * (n >> 1))));
const times = (a, b) => polynomial((n) => {
  const i = n & ~1;
  return n & 1 ? a[i] * b[i + 1] + a[i + 1] * b[i] : a[i] * b[i] + ((a[i + 1] * b[i + 1]) % q) * zeta(2 * turned(n >> 1) + 1);
});
const plus = (...all) => polynomial((n) => all.reduce((r, f) => r + f[n], 0));

const even = (seed, i, j) => {
  const s = shake(128, 5000, seed, Buffer.from([i, j])), r = [];
  for (let at = 0; r.length < 256; at += 3)
    for (const x of [s[at] + 256 * (s[at + 1] % 16), (s[at + 1] >> 4) + 16 * s[at + 2]]) if (x < q && r.length < 256) r.push(x);
  return r;
};
const small = (seed, n) => {
  const s = shake(256, 128, seed, Buffer.from([n])), bit = (i) => (s[i >> 3] >> (i & 7)) & 1;
  return polynomial((i) => bit(4 * i) + bit(4 * i + 1) - bit(4 * i + 2) - bit(4 * i + 3));
};
const pack = (f, bits) => {
  let x = 0n;
  f.forEach((y, i) => { x |= BigInt(y) << BigInt(bits * i); });
  return Buffer.from(x.toString(16).padStart(64 * bits, "0"), "hex").reverse();
};
const unpack = (b, bits) => {
  const x = BigInt("0x" + Buffer.from(b).reverse().toString("hex"));
  return Array.from({ length: 256 }, (_, i) => Number((x >> BigInt(bits * i)) & ((1n << BigInt(bits)) - 1n)));
};
const shorter = (f, bits) => f.map((x) => Math.floor((x * 2 ** bits) / q + 0.5) % 2 ** bits);
const longer = (f, bits) => f.map((y) => Math.floor((y * q) / 2 ** bits + 0.5));
const three = [0, 1, 2];

export const keys = (d, z) => {
  const g = hash("sha3-512", d, Buffer.from([3])), seed = g.subarray(0, 32), noise = g.subarray(32);
  const s = three.map((i) => forward(small(noise, i)));
  const t = three.map((i) => plus(...three.map((j) => times(even(seed, j, i), s[j])), forward(small(noise, 3 + i))));
  const public_ = Buffer.concat([...t.map((f) => pack(f, 12)), seed]);
  return { public_, secret: Buffer.concat([...s.map((f) => pack(f, 12)), public_, hash("sha3-256", public_), z]) };
};
const encrypt = (public_, m, coins) => {
  const t = three.map((i) => unpack(public_.subarray(384 * i, 384 * (i + 1)), 12)), seed = public_.subarray(1152);
  const y = three.map((i) => forward(small(coins, i)));
  const u = three.map((i) => plus(back(plus(...three.map((j) => times(even(seed, i, j), y[j])))), small(coins, 3 + i)));
  const v = plus(back(plus(...three.map((j) => times(t[j], y[j])))), small(coins, 6), longer(unpack(m, 1), 1));
  return Buffer.concat([...u.map((f) => pack(shorter(f, 10), 10)), pack(shorter(v, 4), 4)]);
};
export const seal = (public_, m) => {
  const g = hash("sha3-512", m, hash("sha3-256", public_));
  return { key: g.subarray(0, 32), sealed: encrypt(public_, m, g.subarray(32)) };
};
export const open = (secret, sealed) => {
  const u = three.map((i) => forward(longer(unpack(sealed.subarray(320 * i, 320 * (i + 1)), 10), 10)));
  const s = three.map((i) => unpack(secret.subarray(384 * i, 384 * (i + 1)), 12));
  const w = back(plus(...three.map((i) => times(s[i], u[i]))));
  const m = pack(shorter(plus(longer(unpack(sealed.subarray(960), 4), 4), w.map((x) => q - x)), 1), 1);
  const g = hash("sha3-512", m, secret.subarray(2336, 2368));
  return encrypt(secret.subarray(1152, 2336), m, g.subarray(32)).equals(sealed) ? g.subarray(0, 32) : shake(256, 32, secret.subarray(2368), sealed);
};
