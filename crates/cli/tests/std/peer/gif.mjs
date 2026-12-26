// `std/gif.vow` against a slow decoder here, which is written after the text of GIF89a: files with all that the format has, and damaged ones.
import { bytes, finish, hex, pick, random, same } from "./peer.mjs";

const two = (x) => [x & 255, x >> 8];

// ----- Packing: greedy, with new beginnings now and then, or with none so that the table is full for a while -----
function lzw(pixels, min) {
  const out = [], clear = 1 << min, often = random(3) ? 0 : 1 + random(200), short = random(4) === 0;
  let have = 0, bits = 0, size, next, theirs, first, table, since;
  const put = (x) => { bits |= x << have; have += size; while (have >= 8) { out.push(bits & 255); bits >>>= 8; have -= 8; } };
  const start = () => { size ??= min + 1; put(clear); size = min + 1; next = theirs = clear + 2; first = true; table = new Map(); since = 0; };
  // The decoder has an entry only one word later, and the size of the words goes by that.
  const give = (x) => { put(x); since++; if (!first && theirs < 4096 && ++theirs === 1 << size && size < 12) size++; first = false; };
  start();
  let word = "", code = -1;
  for (const x of pixels) {
    const longer = word + "," + x;
    if (code >= 0 && table.has(longer) && !(short && random(3) === 0)) { word = longer; code = table.get(longer); continue; }
    if (code >= 0) {
      give(code);
      if (next < 4096) table.set(longer, next++);
      if ((often && since >= often) || (next === 4096 && random(50) === 0)) start();
    }
    word = "," + x; code = x;
  }
  if (code >= 0) give(code);
  if (random(8)) put(clear + 1);
  if (have) out.push(bits & 255);
  return out;
}
const blocks = (list) => { const out = []; for (let i = 0; i < list.length;) { const n = Math.min(list.length - i, random(3) ? 255 : 1 + random(255)); out.push(n, ...list.slice(i, i + n)); i += n; } out.push(0); return out; };

function file() {
  const w = 1 + random(pick([4, 30, 90])), h = 1 + random(pick([4, 30, 90])), common = random(5) ? random(8) : -1;
  const palette = (k) => [...bytes(3 * (2 << k))];
  const out = [...Buffer.from(pick(["GIF89a", "GIF87a", "GIF89a"])), ...two(w), ...two(h), (common < 0 ? 0 : 128 | common) | (random(8) << 4), random(256), 0, ...(common < 0 ? [] : palette(common))];
  if (random(3) === 0) out.push(0x21, 0xff, 11, ...Buffer.from("NETSCAPE2.0"), 3, 1, ...two(random(4)), 0);
  if (random(5) === 0) out.push(0x21, 0xfe, ...blocks([...bytes(random(600))]));
  for (let k = random(5) ? 1 + random(4) : 0; k >= 0; k--) {
    if (random(3)) out.push(0x21, 0xf9, 4, (random(5) << 2) | random(2), ...two(random(300)), random(pick([4, 256])), 0);
    if (random(9) === 0) out.push(0x21, 1, ...blocks([...bytes(random(30))]));
    // Mostly inside of the canvas, and sometimes over its edge.
    const over = random(6) === 0, x = random(w), y = random(h), fw = over ? 1 + random(60) : 1 + random(w - x), fh = over ? 1 + random(60) : 1 + random(h - y);
    const own = common < 0 || random(3) === 0 ? random(8) : -1, min = pick([2 + random(7), 8]);
    const top = 1 << min, few = 1 + random(top), n = fw * fh, runs = random(2), pixels = [];
    while (pixels.length < n) { const c = random(few); for (let i = runs ? 1 + random(40) : 1; i > 0 && pixels.length < n; i--) pixels.push(c); }
    if (random(12) === 0) pixels.push(...Array(random(9)).fill(0));
    out.push(0x2c, ...two(x), ...two(y), ...two(fw), ...two(fh), (own < 0 ? 0 : 128 | own) | (random(3) ? 0 : 64), ...(own < 0 ? [] : palette(own)), min, ...blocks(lzw(pixels, min)));
  }
  out.push(0x3b);
  return Buffer.from(out);
}

// ----- Unpacking, or the reason why not -----
class Bad extends Error {}
function unpack(s, most) {
  const at = (i) => { if (i >= s.length) throw new Bad("the file ends too early"); return s[i]; };
  const num = (i) => at(i) + 256 * at(i + 1);
  if (s.length < 13) throw new Bad(/^GIF8/.test(s.toString("latin1")) ? "the file ends too early" : "no GIF file");
  const w = num(6), h = num(8);
  if (!/^GIF8[79]a/.test(s.toString("latin1", 0, 6)) || !w || !h) throw new Bad("no GIF file");
  if (w * h > most) throw new Bad("too large");
  const colours = (i, n) => Array.from({ length: 256 }, (_, k) => (k < n ? [s[i + 3 * k] ?? 0, s[i + 3 * k + 1] ?? 0, s[i + 3 * k + 2] ?? 0, 255] : [0, 0, 0, 255]));
  const count = at(10) & 128 ? 2 << (at(10) & 7) : 0, common = colours(13, count);
  let i = 13 + 3 * count, canvas = Array.from({ length: w * h }, () => [0, 0, 0, 0]), loops = 1, control = [0, -1, 0], undo = null;
  const frames = [];
  const data = (j) => { const list = []; for (;;) { const n = at(j); if (n === 0) return [list, j + 1]; if (j + n >= s.length) at(s.length); for (let k = 1; k <= n; k++) list.push(s[j + k]); j += n + 1; } };
  for (;;) {
    const kind = at(i);
    if (kind === 0x3b) return { w, h, frames, loops };
    if (kind === 0x21) {
      const label = s[i + 1], [list, end] = data(i + 2);
      // 23.d: a control is for the next block that draws, and a text is one.
      if (label === 1) control = [0, -1, 0];
      if (label === 0xf9 && s[i + 2] === 4) control = [10 * num(i + 4), at(i + 3) & 1 ? at(i + 6) : -1, (at(i + 3) >> 2) & 7];
      if (label === 0xff && Buffer.from(s.subarray(i + 3, i + 14)).toString("latin1") === "NETSCAPE2.0" && s[i + 14] === 3 && s[i + 15] === 1) { const n = (s[i + 16] ?? 0) + 256 * (s[i + 17] ?? 0); loops = n === 0 ? 0 : n + 1; }
      i = end;
      continue;
    }
    if (kind !== 0x2c) throw new Bad("a block of an unknown kind");
    if (undo) undo();
    undo = null;
    const flags = s[i + 9] ?? 0, own = flags & 128 ? 2 << (flags & 7) : 0, j = i + 10 + 3 * own;
    const min = at(j), [list, end] = data(j + 1), x = num(i + 1), y = num(i + 3), fw = num(i + 5), fh = num(i + 7);
    if (min < 2 || min > 8) throw new Bad("a code is wrong");
    if (!fw || !fh) throw new Bad("too few pixels");
    if (fw * fh > most) throw new Bad("too large");
    const pixels = [], n = fw * fh, clear = 1 << min;
    let table = [], size = min + 1, last = null, p = 0;
    while (pixels.length < n) {
      if (p + size > 8 * list.length) throw new Bad("too few pixels");
      let c = 0;
      for (let k = 0; k < size; k++, p++) c |= ((list[p >> 3] >> (p & 7)) & 1) << k;
      if (c === clear) { table = []; size = min + 1; last = null; continue; }
      if (c === clear + 1) throw new Bad("too few pixels");
      const next = clear + 2 + table.length;
      let word;
      if (c < clear) word = [c]; else if (c < next) word = table[c - clear - 2]; else if (c === next && last && next < 4096) word = [...last, last[0]]; else throw new Bad("a code is wrong");
      if (last && next < 4096) { table.push([...last, word[0]]); if (next + 1 === 1 << size && size < 12) size++; }
      last = word;
      for (const v of word) pixels.push(v);
    }
    const table3 = own ? colours(i + 10, own) : common, old = canvas.slice(), [wait, none, after] = control;
    const rows = flags & 64 ? [...Array(fh).keys()].filter((r) => r % 8 === 0).concat([...Array(fh).keys()].filter((r) => r % 8 === 4), [...Array(fh).keys()].filter((r) => r % 4 === 2), [...Array(fh).keys()].filter((r) => r % 2 === 1)) : [...Array(fh).keys()];
    rows.forEach((r, k) => { for (let c = 0; c < fw; c++) { const v = pixels[k * fw + c]; if (v !== none && x + c < w && y + r < h) canvas[(y + r) * w + x + c] = table3[v]; } });
    if (after === 2 || after === 3) undo = () => { for (let r = 0; r < fh; r++) for (let c = 0; c < fw; c++) if (x + c < w && y + r < h) canvas[(y + r) * w + x + c] = after === 3 ? old[(y + r) * w + x + c] : [0, 0, 0, 0]; };
    frames.push(`${wait}:${hex(Buffer.from(canvas.flat()))}`);
    control = [0, -1, 0];
    i = end;
  }
}
const all = (s, most) => { try { const r = unpack(s, most); return r.frames.map((f) => f + " ").join("") + r.loops; } catch (e) { if (e instanceof Bad) return e.message; throw e; } };

for (let i = 0; i < 700; i++) {
  const s = file(), want = all(s, 1e6);
  if (!/^[0-9a-f: ]*$/.test(want)) throw new Error(`the packer here is wrong: ${want}`);
  same("a", s, "1000000", want);
  if (want.includes(" ")) same("r", s, "1000000", want.split(" ")[0].split(":")[1]);
  for (let k = 0; k < 6; k++) {
    const hit = Buffer.from(s), at = random(3) ? random(s.length) : random(Math.min(40, s.length));
    if (random(4)) hit[at] ^= 1 << random(8); else hit[at] = random(256);
    same("a", hit, "20000", all(hit, 20000));
  }
  const cut = s.subarray(0, random(s.length));
  same("a", cut, "20000", all(cut, 20000));
}
finish();
