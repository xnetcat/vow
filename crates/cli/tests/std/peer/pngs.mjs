// PNG files written and read here, after the text of the standard.
import zlib from "node:zlib";
import { bytes, pick, random } from "./peer.mjs";

const head = Buffer.from("\x89PNG\r\n\x1a\n", "latin1");
const number = (x) => { const b = Buffer.alloc(4); b.writeUInt32BE(x >>> 0); return b; };
export function chunk(kind, data) {
  const body = Buffer.concat([Buffer.from(kind, "latin1"), data]);
  return Buffer.concat([number(data.length), body, number(zlib.crc32(body))]);
}
const samples = { 0: 1, 2: 3, 3: 1, 4: 2, 6: 4 };
export const kinds = [[0, 1], [0, 2], [0, 4], [0, 8], [0, 16], [2, 8], [2, 16], [3, 1], [3, 2], [3, 4], [3, 8], [4, 8], [4, 16], [6, 8], [6, 16]];
const adam = [[0, 0, 8, 8], [4, 0, 8, 8], [0, 4, 4, 8], [2, 0, 4, 4], [0, 2, 2, 4], [1, 0, 2, 2], [0, 1, 1, 2]];
const paeth = (a, b, c) => { const p = a + b - c, x = Math.abs(p - a), y = Math.abs(p - b), z = Math.abs(p - c); return x <= y && x <= z ? a : y <= z ? b : c; };
const guess = (f, a, b, c) => [0, a, b, (a + b) >> 1, paeth(a, b, c)][f];

// Rows of samples to bytes, each behind the number of a filter.
function pack(rows, depth, colour, filter) {
  const step = Math.max(1, (depth * samples[colour]) >> 3), out = [];
  let above = null;
  for (const row of rows) {
    const bits = row.map((x) => x.toString(2).padStart(depth, "0")).join("");
    const raw = Buffer.from((bits.padEnd(Math.ceil(bits.length / 8) * 8, random(2) ? "1" : "0").match(/.{8}/g) || []).map((x) => parseInt(x, 2)));
    above ??= Buffer.alloc(raw.length);
    const f = filter();
    out.push(Buffer.from([f]), Buffer.from(raw.map((x, i) => x - guess(f, i < step ? 0 : raw[i - step], above[i], i < step ? 0 : above[i - step]))));
    above = raw;
  }
  return Buffer.concat(out);
}
// A random file, and the pixels it stands for.
export function file(w, h, [colour, depth] = pick(kinds)) {
  const n = samples[colour], top = 2 ** depth;
  const colours = colour === 3 ? 1 + random(Math.min(top, 256)) : top;
  const smooth = random(2), any = () => random(Math.min(colours, top));
  const at = Array.from({ length: h }, (_, y) => Array.from({ length: w }, (_, x) => Array.from({ length: n }, (_, k) => (smooth ? Math.floor(((x * 3 + y * 5 + k * 40) * top) / 512) % Math.min(colours, top) : any()))));
  const table = Array.from({ length: colour === 3 ? colours : 0 }, () => [random(256), random(256), random(256), 255]);
  const before = [], behind = [];
  let key = null;
  if (colour === 3) {
    const alpha = random(2) ? bytes(1 + random(colours)) : null;
    alpha?.forEach((a, i) => { table[i][3] = a; });
    before.push(chunk("PLTE", Buffer.from(table.flatMap((c) => c.slice(0, 3)))));
    if (alpha) before.push(chunk("tRNS", alpha));
  } else if ((colour === 0 || colour === 2) && random(2)) {
    key = random(4) ? at[random(h)][random(w)] : Array.from({ length: n }, () => random(top));
    before.push(chunk("tRNS", Buffer.concat(key.map((x) => number(x).subarray(2)))));
  }
  if (random(3) === 0) before.unshift(chunk("gAMA", number(45455)));
  if (random(3) === 0) behind.push(chunk("tEXt", Buffer.from("Comment\0none")));
  const lace = random(2), one = random(5), filter = random(3) ? () => random(5) : () => one;
  const rows = lace
    ? Buffer.concat(adam.map(([x0, y0, dx, dy]) => (x0 >= w ? Buffer.alloc(0) : pack(at.filter((_, y) => y >= y0 && (y - y0) % dy === 0).map((r) => r.filter((_, x) => x >= x0 && (x - x0) % dx === 0).flat()), depth, colour, filter))))
    : pack(at.map((r) => r.flat()), depth, colour, filter);
  const data = zlib.deflateSync(rows, { level: random(10) }), cut = random(data.length);
  const parts = random(2) ? [data] : [data.subarray(0, cut), Buffer.alloc(0), data.subarray(cut)];
  const level = (x) => (depth === 16 ? Math.round(x / 257) : (x * 255) / (top - 1));
  const pixels = at.flat().flatMap((s) => {
    if (colour === 3) return table[s[0]];
    const clear = key && key.every((x, k) => x === s[k]), v = s.map(level);
    return n < 3 ? [v[0], v[0], v[0], n === 2 ? v[1] : clear ? 0 : 255] : [v[0], v[1], v[2], n === 4 ? v[3] : clear ? 0 : 255];
  });
  return {
    file: Buffer.concat([head, chunk("IHDR", Buffer.concat([number(w), number(h), Buffer.from([depth, colour, 0, 0, lace])])), ...before, ...parts.map((d) => chunk("IDAT", d)), ...behind, chunk("IEND", Buffer.alloc(0))]),
    pixels: Buffer.from(pixels),
  };
}
// The pixels of a file that is not interlaced and has 8 bits or a palette.
export function read(b) {
  let i = 8, data = Buffer.alloc(0), table = [], alpha = [], info;
  if (!b.subarray(0, 8).equals(head)) return null;
  for (;;) {
    const n = b.readUInt32BE(i), kind = b.toString("latin1", i + 4, i + 8), d = b.subarray(i + 8, i + 8 + n);
    if (b.readUInt32BE(i + 8 + n) !== zlib.crc32(b.subarray(i + 4, i + 8 + n))) return null;
    if (kind === "IHDR") info = [d.readUInt32BE(0), d.readUInt32BE(4), d[8], d[9]];
    if (kind === "PLTE") table = d;
    if (kind === "tRNS") alpha = d;
    if (kind === "IDAT") data = Buffer.concat([data, d]);
    i += 12 + n;
    if (kind === "IEND") break;
  }
  const [w, h, depth, colour] = info, n = samples[colour], step = Math.max(1, (depth * n) >> 3), size = Math.ceil((w * depth * n) / 8), out = [];
  const rows = zlib.inflateSync(data);
  if (i !== b.length || rows.length !== h * (size + 1)) return null;
  let above = Buffer.alloc(size);
  for (let y = 0; y < h; y++) {
    const f = rows[y * (size + 1)], row = Buffer.from(rows.subarray(y * (size + 1) + 1, (y + 1) * (size + 1)));
    for (let k = 0; k < size; k++) row[k] += guess(f, k < step ? 0 : row[k - step], above[k], k < step ? 0 : above[k - step]);
    for (let x = 0; x < w; x++) {
      if (colour === 3) { const p = (row[(x * depth) >> 3] >> (8 - depth - ((x * depth) & 7))) & (2 ** depth - 1); out.push(table[3 * p], table[3 * p + 1], table[3 * p + 2], alpha[p] ?? 255); }
      else { const v = row.subarray(x * n, x * n + n); out.push(...(n < 3 ? [v[0], v[0], v[0], n === 2 ? v[1] : 255] : [v[0], v[1], v[2], n === 4 ? v[3] : 255])); }
    }
    above = row;
  }
  return { width: w, height: h, colour, depth, pixels: Buffer.from(out) };
}
