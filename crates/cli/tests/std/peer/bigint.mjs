// `std/bigint.vow` against the BigInt of Node.
import { finish, pick, random, same } from "./peer.mjs";

const bits = () => pick([random(8), 28, 56, random(64), random(200), random(1200), random(3000), 28 * random(100)]);
// Many ones or zeros next to each other are what makes carries go far.
function size(n) {
  let x = 0n;
  while (n > 0) {
    const k = Math.min(n, 1 + random(pick([28, 28, 60, 300])));
    x = (x << BigInt(k)) | pick([0n, (1n << BigInt(k)) - 1n, 1n, 1n << BigInt(k - 1), BigInt(random(2 ** 31)) & ((1n << BigInt(k)) - 1n)]);
    n -= k;
  }
  return x;
}
const number = (n = bits()) => (random(2) ? -1n : 1n) * (size(n) + pick([0n, 0n, 0n, 1n, 2n]));
const hex = (x) => x.toString(16);
const abs = (x) => (x < 0n ? -x : x);
const gcd = (a, b) => { a = abs(a); b = abs(b); while (b) [a, b] = [b, a % b]; return a; };
const mod = (a, m) => ((a % m) + abs(m)) % abs(m);
const power = (a, e, m) => { let r = 1n % m; for (a = mod(a, m); e; e >>= 1n) { if (e & 1n) r = (r * a) % m; a = (a * a) % m; } return r; };

function binary(a, b) {
  same("add", hex(a), hex(b), hex(a + b));
  same("sub", hex(a), hex(b), hex(a - b));
  same("mul", hex(a), hex(b), hex(a * b));
  same("cmp", hex(a), hex(b), a < b ? "-1" : a > b ? "1" : "0");
  same("div", hex(a), hex(b), b ? `${hex(a / b)} ${hex(a % b)}` : `0 ${hex(a)}`);
  same("mod", hex(a), hex(b), hex(b ? mod(a, b) : abs(a)));
}
function unary(a) {
  same("text", hex(a), "", a.toString());
  same("parse", pick(["", "0", "000000000"]) .concat(abs(a).toString()).replace(/^/, a < 0n ? "-" : pick(["", "+"])), "", hex(a));
  same("bits", hex(a), "", String(a ? abs(a).toString(2).length : 0));
  same("i64", hex(a), "", BigInt.asIntN(64, a) === a ? a.toString() : "none");
}

for (let i = 0; i < 4000; i++) {
  const a = number(), b = pick([number, number, () => a, () => a + 1n, () => -a, () => abs(a) >> 28n])();
  binary(a, b);
  // A quotient that is just right, or one less.
  if (b) binary(a * b + pick([-1n, 0n, 1n]), b);
  unary(a);
  if (i % 4 === 0) { const c = number(random(400)); same("gcd", hex(a * c), hex(b * c), hex(gcd(a * c, b * c))); same("quot", hex(a), hex(b), b ? `${hex(a / b)} ${hex(a % b)}` : `0 ${hex(a)}`); }
  if (i % 8 === 0) {
    const n = random(20), m = abs(number(random(700))) + 1n, e = abs(number(random(300))), x = number(random(900));
    same("pow", hex(a), hex(BigInt(n)), hex(a ** BigInt(n)));
    same("powmod", hex(x), `${hex(e)} ${hex(random(2) ? m : -m)}`, hex(power(x, e, m)));
  }
}
for (let i = -3n; i <= 3n; i++) for (const p of [28n, 31n, 32n, 56n, 63n, 64n, 84n]) { unary((1n << p) + i); unary(-(1n << p) + i); binary((1n << p) + i, -(1n << 28n) + i); }
// Long ones, which are split.
for (let i = 0; i < 40; i++) { const a = number(random(60000)), b = number(random(40000)); binary(a, b); unary(a); same("gcd", hex(a * 7n), hex(b), hex(gcd(a * 7n, b))); }
// A long number by a long one is divided by products of halves.
for (let i = 0; i < 80; i++) {
  const n = () => 28 * (450 + random(pick([200, 700, 3000]))) + pick([0, 0, 1, random(28)]);
  const b = 1n + size(n()), q = pick([() => size(n()), () => (1n << BigInt(n())) - 1n, () => 1n << BigInt(n())])();
  for (const r of [0n, -1n, b - 1n, size(random(n()))]) { const a = q * b + r; same("div", hex(a), hex(b), `${hex(a / b)} ${hex(a % b)}`); }
}
// The largest digits in hundreds of rows, for which a sum of products does not fit in 64 bits if it is never carried.
const row = (digit, n) => { let x = 0n; for (let i = 0; i < n; i++) x = (x << 28n) | digit; return x; };
const ones = row(0xfffffffn, 700), half = row(0x7ffffffn, 700);
for (const b of [ones, ones - 1n, ones >> 5n]) for (const q of [half, half + 1n, ones, ones >> 27n]) binary(q * b + (random(2) ? b - 1n : 0n), b);
for (const x of [ones >> 1n, half, ones - 5n]) same("powmod", hex(x), `3 ${hex(ones)}`, hex(power(x, 3n, ones)));
for (const n of [99, 201, 301, 640]) { const m = size(28 * n) | 1n | (1n << BigInt(28 * n - 1)), x = m - 1n, e = 0xb5n; same("powmod", hex(x), `${hex(e)} ${hex(m)}`, hex(power(x, e, m))); const y = size(28 * n + 9); same("powmod", hex(y), `${hex(e)} ${hex(m)}`, hex(power(y, e, m))); }
// Divisors of which the first digit is the least or the largest, and the others 0 or the largest: the quotient's digits are guessed from
// these alone. As many digits as the blocks of four and the sixteen or 32 rows between two carries have, and one more or less.
for (const n of [2, 3, 9, 10, 11, 12, 33, 100]) for (const k of [1, 3, 4, 5, 31, 32, 33, 36, 130]) {
  const B = 1n << BigInt(28 * (n - 1)), b = pick([B, B + 1n, 2n * B - 1n, (1n << BigInt(28 * n)) - 1n, B + size(28 * (n - 1)), 0xfffffffn * B]);
  binary(row(pick([0n, 1n, 0x7ffffffn, 0x8000000n, 0xfffffffn]), k) * b + pick([0n, 1n, b - 1n]), b);
}
// Text whose carries go through all digits, at the lengths where the way of converting changes.
for (const n of [1, 8, 9, 255, 256, 257, 264, 511, 512, 513, 1024, 5000]) for (const d of [-1n, 0n, 1n]) unary(10n ** BigInt(n) + d);
for (const n of [31, 32, 33, 64, 65, 127, 128, 129, 1000]) for (const x of [row(0xfffffffn, n), row(1n, n), 1n << BigInt(28 * n)]) { unary(x); same("pow", hex(x), "2", hex(x * x)); }
for (const n of [299, 300, 301, 602]) { const x = size(28 * n); same("pow", hex(x), "3", hex(x ** 3n)); }
for (const s of ["", "-", "+", "--1", "1-", "1 ", " 1", "0x1", "1_0", "1.", "a", "٣", "1\0", "-+1", "9".repeat(100) + "x"]) { same("parse", s, "", "none"); if (s !== "a") same("unhex", s, "", "none"); }
same("unhex", "-00FfA", "", "-ffa"); same("parse", "-0", "", "0"); same("powmod", "5", "-1 7", "none"); same("powmod", "5", "1 0", "none"); same("powmod", "0", "0 1", "0"); same("powmod", "0", "0 5", "1");
finish();
