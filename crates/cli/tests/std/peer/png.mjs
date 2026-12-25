// `std/png.vow` against files and a reader made in `pngs.mjs`.
import { bytes, finish, pick, random, same } from "./peer.mjs";
import { chunk, file, kinds, read } from "./pngs.mjs";

for (const kind of kinds) for (let i = 0; i < 30; i++) {
  const w = 1 + random(random(4) ? 20 : 70), h = 1 + random(12), f = file(w, h, kind);
  same("r", f.file, `${w * h}`, `${w} ${h} ${f.pixels.toString("hex")}`);
  if (w * h > 1 && i < 3) same("r", f.file, `${w * h - 1}`, "large");
}
// Cut and changed files give the picture, another one if the change is in a part without a checksum, or a reason.
for (let i = 0; i < 1500; i++) {
  const w = 1 + random(20), h = 1 + random(12), f = file(w, h), b = Buffer.from(f.file);
  if (random(2)) same("r", b.subarray(0, random(b.length)), "1000", (got) => !got.startsWith("none") && !/^\d/.test(got) && got !== "large");
  else { b[random(b.length)] ^= 1 << random(8); same("r", b, "1000", (got) => got !== undefined && (!/^\d/.test(got) || got === `${w} ${h} ${f.pixels.toString("hex")}`)); }
}
// The same with checksums that are right, so that the changes reach what is behind them.
for (let i = 0; i < 1500; i++) {
  const f = file(1 + random(20), 1 + random(12)).file, out = [f.subarray(0, 8)];
  for (let i = 8; i < f.length;) {
    const n = f.readUInt32BE(i), kind = f.toString("latin1", i + 4, i + 8), d = Buffer.from(f.subarray(i + 8, i + 8 + n));
    if (n && random(3) === 0) d[random(n)] = random(256);
    if (random(20)) out.push(chunk(kind, random(20) ? d : d.subarray(0, random(n + 1))));
    if (random(20) === 0) out.push(chunk(pick(["PLTE", "tRNS", "IDAT", "IEND", "IHDR", "ABCD", "abcd"]), bytes(random(10))));
    i += 12 + n;
  }
  same("r", Buffer.concat(out), "100000", (got) => got !== undefined);
}
for (let i = 0; i < 700; i++) {
  const w = 1 + random(random(4) ? 20 : 300), h = 1 + random(12), few = Array.from({ length: 1 + random(pick([3, 20, 300])) }, () => [...bytes(3), random(2) ? 255 : random(256)]);
  const grey = random(3) === 0, solid = random(2);
  const p = Buffer.from(Array.from({ length: w * h }, (_, i) => {
    const x = i % w, y = Math.floor(i / w), c = random(3) ? [x * 3 % 256, y * 9 % 256, (x + y) % 256, x % 256] : pick(few);
    return few.length > 200 || i % 7 === 0 && few.length > 100 ? c : pick(few);
  }).flatMap((c) => (grey ? [c[0], c[0], c[0], solid ? 255 : c[3]] : [c[0], c[1], c[2], solid ? 255 : c[3]])));
  same("w", p, `${w} ${h} ${pick([1, 6, 9])}`, (got) => { const r = read(Buffer.from(got, "hex")); return r?.width === w && r.height === h && r.pixels.equals(p); });
}
finish();
