// `std/semver.vow` against the regular expression that semver.org gives, and the order of section 11 of the specification.
import { finish, pick, random, same } from "./peer.mjs";

const form = /^(0|[1-9]\d*)\.(0|[1-9]\d*)\.(0|[1-9]\d*)(?:-((?:0|[1-9]\d*|\d*[a-zA-Z-][0-9a-zA-Z-]*)(?:\.(?:0|[1-9]\d*|\d*[a-zA-Z-][0-9a-zA-Z-]*))*))?(?:\+([0-9a-zA-Z-]+(?:\.[0-9a-zA-Z-]+)*))?$/;
const small = (m) => m && m.slice(1, 4).every((n) => BigInt(n) < 1n << 63n);
const sign = (a, b) => (a < b ? -1 : a > b ? 1 : 0);
function order(a, b) {
  for (let i = 1; i < 4; i++) if (a[i] !== b[i]) return sign(BigInt(a[i]), BigInt(b[i]));
  if (!a[4] || !b[4]) return sign(a[4] ? 0 : 1, b[4] ? 0 : 1);
  const x = a[4].split("."), y = b[4].split(".");
  for (let i = 0; i < x.length && i < y.length; i++) {
    const p = /^\d+$/.test(x[i]), q = /^\d+$/.test(y[i]);
    const r = p && q ? sign(BigInt(x[i]), BigInt(y[i])) : p !== q ? (p ? -1 : 1) : sign(x[i], y[i]);
    if (r) return r;
  }
  return sign(x.length, y.length);
}
const word = () => Array.from({ length: 1 + random(3) }, () => pick(["0", "1", "10", "9", "a", "B", "-", "Z"])).join("");
const words = () => Array.from({ length: 1 + random(3) }, word).join(".");
const number = () => pick(["0", "1", "2", "10", "9", "11", "9223372036854775807", "9223372036854775808", "0", "1", "1"]);
const some = () => [number(), pick(["0", "1"]), pick(["0", "1"])].join(".") + (random(3) ? "-" + words() : "") + (random(3) ? "" : "+" + words());

for (let i = 0; i < 30_000; i++) {
  let a = some(), b = some();
  if (random(3) === 0) { const at = random(a.length + 1); a = a.slice(0, at) + pick(["", ".", "-", "+", "0", " ", "_", "é", "x"]) + a.slice(at + random(2)); }
  const x = form.exec(a), y = form.exec(b);
  same("one", a, "", small(x) ? `${a} ${x[4] ?? ""} ${x[5] ?? ""}` : "none");
  if (small(x) && small(y)) same("two", a, b, String(order(x, y)));
}
finish();
