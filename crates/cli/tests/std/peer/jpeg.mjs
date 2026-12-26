// `std/jpeg.vow` against files made here from random numbers, whose pixels are computed in floating point.
import { bytes, finish, pick, random, same } from "./peer.mjs";

const zigzag = [];
for (let s = 0; s < 15; s++) for (let i = 0; i <= s; i++) { const [r, c] = s % 2 ? [i, s - i] : [s - i, i]; if (r < 8 && c < 8) zigzag.push(8 * r + c); }
const two = (x) => [x >> 8, x & 255];
const part = (kind, body) => [255, kind, ...two(body.length + 2), ...body];

// A code for the symbols that occur, with words of random lengths up to 16 bits.
function code(used) {
  const all = [...new Set(used)], skew = pick([3, 50, 100000]);
  for (;;) {
    let nodes = [-1, ...all].map((s) => ({ w: s < 0 ? 0 : 1 + random(skew), s: [s], len: 0 }));
    const len = new Map([...all, -1].map((s) => [s, 0]));
    while (nodes.length > 1) {
      const least = () => { let i = 0; nodes.forEach((x, j) => { if (x.w < nodes[i].w) i = j; }); return nodes.splice(i, 1)[0]; };
      const a = least(), b = least();
      for (const s of [...a.s, ...b.s]) len.set(s, len.get(s) + 1);
      nodes.push({ w: a.w + b.w, s: [...a.s, ...b.s] });
    }
    const most = Math.max(...len.values());
    if (most > 16) continue;
    // The word of ones is not used, so the symbol that does not exist has to be among the longest.
    for (const s of all) if (len.get(s) === most) { len.set(s, len.get(-1)); len.set(-1, most); break; }
    const counts = Array(16).fill(0), list = [], words = new Map();
    let word = 0;
    for (let n = 1; n <= 16; n++, word *= 2) for (const s of all) if (len.get(s) === n) { counts[n - 1]++; list.push(s); words.set(s, [word++, n]); }
    return { body: [...counts, ...list], words };
  }
}
const size = (x) => (x === 0 ? 0 : 32 - Math.clz32(Math.abs(x)));
const extra = (x, n) => [x < 0 ? x + 2 ** n - 1 : x, n];

// The symbols of one block in a scan: `[class, symbol, bits, count]`, class 0 for first numbers, 1 for others, 2 for bare bits.
function symbols(b, scan, state, c) {
  const { from, end, high, low } = scan, out = [], shifted = (x) => (x < 0 ? -(-x >> low) : x >> low);
  if (from === 0) {
    if (high) return [[2, 0, (b[0] >> low) & 1, 1]];
    const x = b[0] >> low, d = x - (state.last[c] ?? 0);
    state.last[c] = x;
    out.push([0, size(d), ...extra(d, size(d))]);
    if (end === 0) return out;
  }
  let run = 0, k = Math.max(from, 1);
  if (!high) {
    for (; k <= end; k++) {
      const x = shifted(b[zigzag[k]]);
      if (x === 0) { run++; continue; }
      for (; run > 15; run -= 16) out.push([1, 240, 0, 0]);
      out.push([1, 16 * run + size(x), ...extra(x, size(x))]);
      run = 0;
    }
    if (run) out.push([1, 0, 0, 0]);
    return out;
  }
  // One bit more: bits for the numbers that were there wait until the symbol before them is written.
  let wait = [], last = from - 1;
  for (let j = from; j <= end; j++) if (Math.abs(shifted(b[zigzag[j]])) === 1) last = j;
  for (; k <= end; k++) {
    const x = Math.abs(shifted(b[zigzag[k]]));
    if (x > 1) { wait.push([2, 0, x & 1, 1]); continue; }
    if (x === 0) { if (++run === 16 && k < last) { out.push([1, 240, 0, 0], ...wait); wait = []; run = 0; } continue; }
    out.push([1, 16 * run + 1, b[zigzag[k]] < 0 ? 0 : 1, 1], ...wait);
    wait = []; run = 0;
  }
  if (run || wait.length) out.push([1, 0, 0, 0], ...wait);
  return out;
}
// Blocks with nothing more, one after the other, become one symbol.
function runs(blocks) {
  const out = [];
  for (let i = 0; i < blocks.length;) {
    const rest = (l) => { const j = l.findIndex((s) => s[0] === 1 && s[1] === 0); return j; };
    const j = rest(blocks[i]);
    if (j < 0) { out.push(blocks[i++]); continue; }
    let n = 1, wait = blocks[i].slice(j + 1);
    while (i + n < blocks.length && rest(blocks[i + n]) === 0 && n < 200 && random(20)) wait.push(...blocks[i + n++].slice(1));
    const k = 31 - Math.clz32(n);
    out.push([...blocks[i].slice(0, j), [1, 16 * k, n - 2 ** k, k], ...wait]);
    i += n;
  }
  return out;
}
class Bits {
  out = []; text = "";
  put([x, n]) { if (n) this.text += x.toString(2).padStart(n, "0"); }
  end() { while (this.text.length % 8) this.text += "1"; for (const b of this.text.match(/.{8}/g) || []) { const x = parseInt(b, 2); this.out.push(x); if (x === 255) this.out.push(0); } this.text = ""; }
}

function file() {
  const kind = pick(["grey", "colour", "colour", "colour", "rgb", "inks", "ycck"]), n = { grey: 1, colour: 3, rgb: 3 }[kind] ?? 4;
  const width = 1 + random(40), height = 1 + random(40), progressive = random(2);
  const sample = pick([[1, 1], [2, 2], [2, 1], [1, 2], [4, 1], [1 + random(4), 1 + random(2)]]);
  const parts = Array.from({ length: n }, (_, c) => ({ id: kind === "rgb" ? "RGB".charCodeAt(c) : c + 1, h: c === 0 || c === 3 ? sample[0] : 1, v: c === 0 || c === 3 ? sample[1] : 1, q: random(4) }));
  if (n > 1 && parts.reduce((s, p) => s + p.h * p.v, 0) > 10) for (const p of parts) p.h = p.v = 1;
  const H = Math.max(...parts.map((p) => p.h)), V = Math.max(...parts.map((p) => p.v));
  const quant = Array.from({ length: 4 }, () => Array.from({ length: 64 }, () => 1 + random(pick([1, 8, 30])))), units = [Math.ceil(width / 8 / H), Math.ceil(height / 8 / V)];
  for (const p of parts) {
    p.w = units[0] * p.h; p.r = units[1] * p.v; p.sw = Math.ceil((width * p.h) / H); p.sh = Math.ceil((height * p.v) / V);
    const many = pick([0, 1, 5, 64]);
    p.blocks = Array.from({ length: p.w * p.r }, () => { const b = Array(64).fill(0), q = quant[p.q]; b[0] = Math.round((random(2000) - 1000) / q[0]); for (let i = 0; i < many; i++) { const k = random(random(2) ? 64 : 10); if (k) b[zigzag[k]] = Math.round((random(400) - 200) / pick([1, 10, 100]) / q[zigzag[k]]); } return b; });
  }
  const scans = [], all = parts.map((_, c) => c);
  const cut = (list) => (n === 1 || random(3) ? [list] : list.map((c) => [c]));
  if (!progressive) for (const l of cut(all)) scans.push({ list: l, from: 0, end: 63, high: 0, low: 0 });
  else {
    const a = random(3);
    for (const l of cut(all)) scans.push({ list: l, from: 0, end: 0, high: 0, low: a });
    for (let k = a; k > 0; k--) scans.push({ list: all, from: 0, end: 0, high: k, low: k - 1 });
    for (const c of all) {
      const b = random(3), at = pick([63, 1, 5, 20]);
      for (const [from, end] of at === 63 ? [[1, 63]] : [[1, at], [at + 1, 63]]) {
        scans.push({ list: [c], from, end, high: 0, low: b });
        for (let k = b; k > 0; k--) scans.push({ list: [c], from, end, high: k, low: k - 1 });
      }
    }
  }
  const out = [255, 216];
  if (random(3) === 0) out.push(...part(0xfe, [...Buffer.from("made of random numbers")]));
  if (kind === "inks" && random(2)) out.adobe = 0; else if (kind === "ycck") out.adobe = 2; else if (kind === "rgb" && random(2)) { out.adobe = 0; parts.forEach((p, c) => { p.id = c; }); }
  if (out.adobe !== undefined) out.push(...part(0xee, [...Buffer.from("Adobe"), 0, 100, 0, 0, 0, 0, out.adobe]));
  quant.forEach((q, i) => { const wide = random(4) === 0; out.push(...part(0xdb, [16 * wide + i, ...zigzag.flatMap((k) => (wide ? two(q[k]) : [q[k]]))])); });
  out.push(...part(progressive ? 0xc2 : pick([0xc0, 0xc1]), [8, ...two(height), ...two(width), n, ...parts.flatMap((p) => [p.id, 16 * p.h + p.v, p.q])]));
  let every = 0;
  for (const scan of scans) {
    if (random(3) === 0) { every = random(3) ? 1 + random(9) : 0; out.push(...part(0xdd, two(every))); }
    const single = scan.list.length === 1, p = parts[scan.list[0]], blocks = [], state = { last: {} };
    const [across, down] = single ? [Math.ceil(p.sw / 8), Math.ceil(p.sh / 8)] : units, pieces = [];
    let piece = [];
    for (let u = 0; u < across * down; u++) {
      if (every && u && u % every === 0) { pieces.push(piece); piece = []; state.last = {}; }
      const x = u % across, y = Math.floor(u / across);
      for (const c of scan.list) { const p = parts[c]; for (let v = 0; v < (single ? 1 : p.v); v++) for (let h = 0; h < (single ? 1 : p.h); h++) piece.push(Object.assign(symbols(p.blocks[single ? y * p.w + x : (y * p.v + v) * p.w + x * p.h + h], scan, state, c), { c })); }
    }
    pieces.push(piece);
    const ready = progressive && scan.from ? pieces.map(runs) : pieces;
    const words = [0, 1].map((t) => { const used = ready.flat(2).filter((s) => s[0] === t).map((s) => s[1]); return used.length ? code(used) : null; });
    words.forEach((w, t) => { if (w) out.push(...part(0xc4, [16 * t + 1, ...w.body])); });
    out.push(...part(0xda, [scan.list.length, ...scan.list.flatMap((c) => [parts[c].id, 0x11]), scan.from, scan.end, 16 * scan.high + scan.low]));
    ready.forEach((piece, i) => {
      if (i) out.push(255, 0xd0 + ((i - 1) & 7));
      const b = new Bits();
      for (const block of piece) for (const [t, s, x, n] of block) { if (t < 2) b.put(words[t].words.get(s)); b.put([x, n]); }
      b.end();
      for (const x of b.out) out.push(x);
    });
  }
  out.push(255, 217);

  // The samples, and the pixels.
  const wave = Array.from({ length: 8 }, (_, x) => Array.from({ length: 8 }, (_, u) => Math.cos(((2 * x + 1) * u * Math.PI) / 16) * (u ? 0.5 : Math.SQRT1_2 / 2) * 1));
  const clamp = (x) => Math.max(0, Math.min(255, x));
  for (const p of parts) {
    p.s = Array.from({ length: 8 * p.r }, () => Array(8 * p.w).fill(0));
    p.blocks.forEach((b, i) => {
      const q = quant[p.q], half = Array.from({ length: 8 }, (_, v) => Array.from({ length: 8 }, (_, x) => { let s = 0; for (let u = 0; u < 8; u++) s += wave[x][u] * b[8 * v + u] * q[8 * v + u]; return s; }));
      for (let y = 0; y < 8; y++) for (let x = 0; x < 8; x++) { let s = 0; for (let v = 0; v < 8; v++) s += wave[y][v] * half[v][x]; p.s[8 * Math.floor(i / p.w) + y][8 * (i % p.w) + x] = clamp(s + 128); }
    });
    // Twice as many samples: three quarters of the nearest and a quarter of the next one.
    const smooth = (size, count) => (x) => { const i = x >> 1, j = Math.max(0, Math.min(count - 1, x & 1 ? i + 1 : i - 1)); return [[i, 0.75], [j, 0.25]]; };
    const nearest = (f, F) => (x) => [[Math.floor((x * f) / F), 1]];
    const across = 2 * p.h === H && (p.v === V || 2 * p.v === V), down = 2 * p.v === V && (p.h === H || 2 * p.h === H);
    const fx = across ? smooth(width, p.sw) : nearest(p.h, H), fy = down ? smooth(height, p.sh) : nearest(p.v, V);
    p.at = (x, y) => { let s = 0; for (const [j, a] of fy(y)) for (const [i, b] of fx(x)) s += a * b * p.s[j][i]; return s; };
  }
  const want = [];
  for (let y = 0; y < height; y++) for (let x = 0; x < width; x++) {
    const [a, b, c, k] = parts.map((p) => p.at(x, y));
    const rgb = () => [a + 1.402 * (c - 128), a - 0.344136 * (b - 128) - 0.714136 * (c - 128), a + 1.772 * (b - 128)].map(clamp);
    want.push(...(kind === "grey" ? [a, a, a] : kind === "colour" ? rgb() : kind === "rgb" ? [a, b, c] : kind === "ycck" ? rgb().map((x) => ((255 - x) * k) / 255) : [a, b, c].map((x) => (out.adobe === undefined ? ((255 - x) * (255 - k)) / 255 : (x * k) / 255))), 255);
  }
  return { file: Buffer.from(out), width, height, want };
}
const near = (w, h, want, far) => (got) => {
  const [gw, gh, x] = got.split(" ");
  if (+gw !== w || +gh !== h || x?.length !== 8 * w * h) return false;
  const b = Buffer.from(x, "hex");
  return b.every((v, i) => Math.abs(v - want[i]) <= far);
};

const made = Array.from({ length: 350 }, file);
for (const f of made) {
  same("r", f.file, `${f.width * f.height}`, near(f.width, f.height, f.want, 3.5));
  if (random(10) === 0) same("r", f.file, `${f.width * f.height - 1}`, "large");
}
// Cut files are none, and changed ones give some picture or a reason.
for (let i = 0; i < 2000; i++) {
  const f = pick(made).file, b = Buffer.from(f);
  if (random(3) === 0) same("r", b.subarray(0, random(b.length - 1)), "10000", (got) => got !== undefined && got !== "large" && !/^\d/.test(got));
  else { for (let k = 0; k <= random(4); k++) b[random(random(3) ? b.length : 300) % b.length] = random(2) ? random(256) : pick([255, 0, 0xd9, 0xda, 0xd0]); same("r", b, "100000", (got) => got !== undefined); }
}
for (let i = 0; i < 300; i++) {
  const w = 1 + random(40), h = 1 + random(40), grey = random(4) === 0, [a, b, c, d] = bytes(4);
  const p = Buffer.from(Array.from({ length: w * h }, (_, i) => { const x = i % w, y = Math.floor(i / w), g = Math.round(128 + 100 * Math.sin((x + a) / 9) * Math.cos((y + b) / 7)); return grey ? [g, g, g, 255] : [g, Math.round(127 + 90 * Math.cos((x + y + c) / 11)), Math.round(100 + 80 * Math.sin((x - y + d) / 13)), 255]; }).flat());
  same("f", p, `${w} ${h} 100`, near(w, h, p, 4));
  same("f", p, `${w} ${h} 75`, near(w, h, p, 45));
  same("h", p, `${w} ${h} 100`, near(w, h, p, 30));
  same("f", bytes(4 * w * h), `${w} ${h} ${random(101)}`, (got) => got.startsWith(`${w} ${h} `));
}
finish();
