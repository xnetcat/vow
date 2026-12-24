// `std/decimal.vow` against fractions of BigInt.
import { finish, pick, random, same } from "./peer.mjs";

const ten = (n) => 10n ** BigInt(n);
const abs = (x) => (x < 0n ? -x : x);
// `units` with `scale` digits after the point, as text.
const show = (units, scale) => {
  const s = abs(units).toString().padStart(scale + 1, "0");
  return (units < 0n ? "-" : "") + s.slice(0, s.length - scale) + (scale ? "." + s.slice(s.length - scale) : "");
};
// The whole number that is right for n / d: the definition of each way of rounding, on the two whole numbers around it.
const round = (how, n, d) => {
  if (d < 0n) { n = -n; d = -d; }
  let low = n / d;
  if (n < 0n && low * d !== n) low--;
  if (low * d === n) return low;
  const high = low + 1n, near = 2n * (n - low * d) - d, inner = n < 0n ? high : low, outer = n < 0n ? low : high;
  if (how === "F") return low;
  if (how === "C") return high;
  if (how === "D") return inner;
  if (how === "U") return outer;
  if (near !== 0n) return near < 0n ? low : high;
  return how === "u" ? outer : how === "d" ? inner : low % 2n === 0n ? low : high;
};
const number = () => {
  const n = pick([1, 2, 5, 18, 40, 200]);
  let units = "";
  for (let i = 0; i < n; i++) units += pick(["0", "0", "9", "5", String(random(10))]);
  return { units: BigInt(units) * pick([1n, -1n]), scale: pick([0, 0, 1, 2, 3, random(30)]) };
};

for (let i = 0; i < 12_000; i++) {
  const a = number(), b = random(8) ? number() : { units: a.units * 10n, scale: a.scale + 1 }, s = Math.max(a.scale, b.scale);
  const x = show(a.units, a.scale), y = show(b.units, b.scale), p = a.units * ten(s - a.scale), q = b.units * ten(s - b.scale);
  same("parse", x, "", x);
  same("add", x, y, show(p + q, s));
  same("sub", x, y, show(p - q, s));
  same("mul", x, y, show(a.units * b.units, a.scale + b.scale));
  same("compare", x, y, p < q ? "-1" : p > q ? "1" : "0");
  same("trim", x, "", x.includes(".") ? x.replace(/\.?0+$/, "").replace(/^-0$/, "0") : x);
  for (const how of "eudDUFC") {
    // Often in the middle between two numbers.
    const keep = random(random(4) ? 6 : 60), c = random(2) ? a : { units: a.units * 10n + 5n, scale: keep + 1 };
    const z = c.units * ten(keep), d = ten(c.scale);
    same("round", show(c.units, c.scale), `${how} ${keep}`, show(round(how, z, d), keep));
    if (how === "eudDUFC"[i % 7]) same("div", x, `${how} ${keep} ${y}`, b.units ? show(round(how, a.units * ten(b.scale) * ten(keep), b.units * ten(a.scale)), keep) : "none");
  }
}
for (const s of ["", ".", "-", "1.", ".5", "-.5", "+", "1e5", "1,5", "1.2.3", " 1", "1 ", "--1", "1.-2", "1.+2", "+-1", "NaN", "Infinity", "1_0", "0x1", "1.5\0"]) same("parse", s, "", "none");
same("parse", "+1.50", "", "1.50"); same("parse", "-0.00", "", "0.00"); same("parse", "007.10", "", "7.10");
// Not calculated digit by digit: there is no room for 10^999999999.
same("round", `0.${"0".repeat(1000)}1`, "U 3", "0.001"); same("round", "-0.0000000000000000000000000000004", "F 0", "-1");
finish();
