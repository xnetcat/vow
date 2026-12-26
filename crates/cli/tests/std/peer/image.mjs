// `std/image.vow` against the same in floating point, one pixel after the other.
import { bytes, finish, pick, random, same } from "./peer.mjs";

const light = (x) => (x <= 0.04045 ? x / 12.92 : ((x + 0.055) / 1.055) ** 2.4);
const back = (x) => (x <= 0.0031308 ? x * 12.92 : 1.055 * x ** (1 / 2.4) - 0.055);
const sinc = (x) => (x === 0 ? 1 : Math.sin(Math.PI * x) / (Math.PI * x));
const filters = [
  [0.5, (x) => (x > -0.5 && x <= 0.5 ? 1 : 0)],
  [1, (x) => Math.max(0, 1 - Math.abs(x))],
  [2, (x) => { const d = Math.abs(x); return d < 1 ? 1.5 * d ** 3 - 2.5 * d ** 2 + 1 : d < 2 ? -0.5 * d ** 3 + 2.5 * d ** 2 - 4 * d + 2 : 0; }],
  [3, (x) => (Math.abs(x) < 3 ? sinc(x) * sinc(x / 3) : 0)],
];
// `list`: rows of numbers; each new one is a mean of old ones.
function resample(list, to, [reach, weight]) {
  const scale = list.length / to, wide = Math.max(1, scale);
  return Array.from({ length: to }, (_, x) => {
    const center = (x + 0.5) * scale, sum = list[0].map(() => 0);
    let whole = 0;
    list.forEach((row, i) => {
      if (Math.abs(i + 0.5 - center) > reach * wide) return;
      const w = weight((i + 0.5 - center) / wide);
      whole += w;
      if (w) row.forEach((v, k) => { sum[k] += w * v; });
    });
    return sum.map((v) => v / whole);
  });
}
const clamp = (x) => Math.max(0, Math.min(1, x));
const get = (w, h, p, x, y) => (x < 0 || y < 0 || x >= w || y >= h ? [0, 0, 0, 0] : [...p.subarray(4 * (y * w + x), 4 * (y * w + x) + 4)]);

// A picture that differs by no more than `far` from the numbers of `want`, where it is not transparent.
const near = (w, h, want, far) => (got) => {
  const [gw, gh, x] = got.split(" ");
  if (+gw !== w || +gh !== h || x?.length !== 8 * w * h) return false;
  const b = Buffer.from(x, "hex");
  for (let i = 0; i < w * h; i++) {
    const a = want[4 * i + 3];
    // What was multiplied by a small alpha has fewer digits.
    const f = far * Math.max(1, 200 / Math.max(a, 1));
    if (Math.abs(b[4 * i + 3] - a) > 1) return false;
    if (a > 3) for (let k = 0; k < 3; k++) if (Math.abs(b[4 * i + k] - want[4 * i + k]) > f) return false;
  }
  return true;
};
const exact = (w, h, want) => `${w} ${h} ${Buffer.from(want).toString("hex")}`;

function picture(w, h) {
  const p = pick([
    () => bytes(4 * w * h),
    () => Buffer.alloc(4 * w * h, Buffer.from([random(256), random(256), random(256), 255])),
    () => Buffer.from(Array.from({ length: w * h }, (_, i) => [(i % w) * 9 % 256, 255 - i % 256, i * 77 % 256, 255]).flat()),
    () => Buffer.from(Array.from({ length: w * h }, () => (random(2) ? [255, 255, 255, 255] : [0, 0, 0, 255])).flat()),
  ])();
  if (random(2)) for (let i = 3; i < p.length; i += 4) p[i] = 255;
  return p;
}

for (let i = 0; i < 400; i++) {
  const w = 1 + random(24), h = 1 + random(24), p = picture(w, h), q = 1 + random(random(3) ? 24 : 90), r = 1 + random(random(3) ? 24 : 90), f = random(4), lit = random(3) === 0;
  const to = (c) => (lit ? light(c / 255) : c / 255);
  let rows = Array.from({ length: h }, (_, y) => Array.from({ length: w }, (_, x) => { const c = get(w, h, p, x, y), a = c[3] / 255; return [to(c[0]) * a, to(c[1]) * a, to(c[2]) * a, a]; }));
  rows = rows.map((row) => resample(row, q, filters[f]).flat());
  const out = resample(rows, r, filters[f]).flatMap((row) => Array.from({ length: q }, (_, x) => {
    const [cr, cg, cb, a] = row.slice(4 * x, 4 * x + 4);
    return [...[cr, cg, cb].map((c) => (a <= 0 ? 0 : 255 * (lit ? back(clamp(c / Math.min(a, 1))) : clamp(c / a)))), 255 * clamp(a)];
  }));
  same(lit ? "l" : "r", p, `${w} ${h} ${q} ${r} ${f}`, near(q, r, out, lit ? 3 : 1.05));
}
for (let i = 0; i < 300; i++) {
  const w = 1 + random(20), h = 1 + random(20), p = picture(w, h), x = random(50) - 25, y = random(50) - 25, q = 1 + random(30), r = 1 + random(30);
  const make = (q, r, at) => Array.from({ length: q * r }, (_, i) => at(i % q, Math.floor(i / q))).flat();
  same("c", p, `${w} ${h} ${x} ${y} ${q} ${r}`, exact(q, r, make(q, r, (a, b) => get(w, h, p, a + x, b + y))));
  const k = random(5);
  const at = [(a, b) => [b, h - 1 - a], (a, b) => [w - 1 - b, a], (a, b) => [w - 1 - a, h - 1 - b], (a, b) => [w - 1 - a, b], (a, b) => [a, h - 1 - b]][k];
  const [nw, nh] = k < 2 ? [h, w] : [w, h];
  same("t", p, `${w} ${h} ${k}`, exact(nw, nh, make(nw, nh, (a, b) => get(w, h, p, ...at(a, b)))));
  const opacity = pick([255, 255, 0, random(256)]), under = pick([255, 255, 0, random(256)]);
  same("b", p, `${w} ${h} ${x} ${y} ${opacity} ${under}`, exact(w, h, make(w, h, (a, b) => {
    const base = [51, 102, 153, under];
    if (a < x || b < y || a >= x + w || b >= y + h) return base;
    const c = get(w, h, p, a - x, b - y), s = Math.round(c[3] * opacity / 255), wa = s * 255, wb = under * (255 - s), all = wa + wb;
    if (all === 0) return [0, 0, 0, 0];
    return [0, 1, 2].map((k) => Math.floor((c[k] * wa + base[k] * wb + (all >> 1)) / all)).concat(Math.floor((all + 127) / 255));
  })));
}
finish();
