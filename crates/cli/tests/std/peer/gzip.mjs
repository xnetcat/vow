// `std/gzip.vow` against the zlib of Node: what Node packs in every way it can, the same with damage, and what Vow packs.
import zlib from "node:zlib";
import { bytes, finish, pick, pieces, random, same } from "./peer.mjs";

const table = Array.from({ length: 256 }, (_, i) => { for (let k = 0; k < 8; k++) i = i & 1 ? (i >>> 1) ^ 0xedb88320 : i >>> 1; return i >>> 0; });
const crc = (b) => { let c = 0xffffffff; for (const x of b) c = (c >>> 8) ^ table[(c ^ x) & 255]; return ~c >>> 0; };
const adler = (b) => { let x = 1, y = 0; for (const v of b) { x = (x + v) % 65521; y = (y + x) % 65521; } return y * 65536 + x; };
const shown = (b, most) => (!b ? "bad" : b.length > most ? "long" : `ok ${b.length} ${crc(b)} ${adler(b)}`);

// What comes out if all of `s` belongs to it, else null.
function whole(unpack, s) {
  try {
    const { buffer, engine } = unpack(s, { info: true });
    return engine.bytesWritten === s.length ? buffer : null;
  } catch { return null; }
}
const inflate = (s) => whole(zlib.inflateRawSync, s);
const unzlib = (s) => whole(zlib.inflateSync, s);
function gunzip(s) {
  const all = [];
  for (let at = 0; at === 0 || s.subarray(at).some((x) => x); ) {
    const flags = s[at + 3], from = at;
    if (s.length - at < 10 || s.readUIntBE(at, 3) !== 0x1f8b08 || flags > 31) return null;
    at += 10;
    if (flags & 4) { if (s.length < at + 2) return null; at += 2 + s.readUInt16LE(at); }
    for (const f of [8, 16]) if (flags & f) { at = s.indexOf(0, at) + 1; if (at < from + 11) return null; }
    if (flags & 2) { if (s.length < at + 2 || s.readUInt16LE(at) !== (crc(s.subarray(from, at)) & 65535)) return null; at += 2; }
    let r;
    try { r = zlib.inflateRawSync(s.subarray(at), { info: true }); } catch { return null; }
    at += r.engine.bytesWritten;
    if (s.length < at + 8 || s.readUInt32LE(at) !== crc(r.buffer) || s.readUInt32LE(at + 4) !== r.buffer.length) return null;
    at += 8;
    all.push(r.buffer);
  }
  return Buffer.concat(all);
}

const words = ["the ", "of ", "\n", "a", "b", "compress", "0123456789", "\0\0\0\0", "xyz", "é", "aaaaaaaaaaaaaaaaaaaaaaaa", "\r\n", "1", " "];
function data() {
  const kind = random(10), n = random(20) ? random(800) : random(60_000);
  if (kind < 5) return pieces(n >> 2, words);
  if (kind === 5) return bytes(n);
  if (kind === 6) return Buffer.alloc(n, random(256));
  if (kind === 7) { const b = bytes(1 + random(40)); return Buffer.concat(Array.from({ length: 1 + ((n / b.length) | 0) }, () => b)); }
  // Copies from far away, with a few bytes of other lengths of words in between.
  if (kind === 8) { const b = bytes(200), far = pieces(random(4) ? 50 : 9000, words); return Buffer.concat([b, far, b, bytes(3), b.subarray(random(99))]); }
  return Buffer.from(Array.from({ length: n }, () => 255 * Math.pow(random(1000) / 1000, 9)));
}
const options = () => ({
  level: random(10), memLevel: 1 + random(9), windowBits: 9 + random(7),
  strategy: pick([zlib.constants.Z_DEFAULT_STRATEGY, zlib.constants.Z_FILTERED, zlib.constants.Z_HUFFMAN_ONLY, zlib.constants.Z_RLE, zlib.constants.Z_FIXED]),
});
function member(b) {
  const flags = random(3) ? 0 : random(32), text = () => Buffer.concat([pieces(random(4), ["name", "x", ".", "é"]), Buffer.from([0])]);
  const extra = bytes(random(300)), size = Buffer.alloc(2), sum = Buffer.alloc(2), tail = Buffer.alloc(8);
  size.writeUInt16LE(extra.length);
  const head = Buffer.concat([Buffer.from([31, 139, 8, flags]), bytes(6), ...(flags & 4 ? [size, extra] : []), ...(flags & 8 ? [text()] : []), ...(flags & 16 ? [text()] : [])]);
  sum.writeUInt16LE(crc(head) & 65535);
  tail.writeUInt32LE(crc(b));
  tail.writeUInt32LE(b.length, 4);
  return Buffer.concat([head, flags & 2 ? sum : Buffer.alloc(0), zlib.deflateRawSync(b, options()), tail]);
}
function damaged(s) {
  s = Buffer.from(s);
  const at = random(random(2) ? s.length + 1 : Math.min(s.length + 1, 40));
  switch (random(5)) {
    case 0: return s.subarray(0, at);
    case 1: return Buffer.concat([s, pick([bytes(1 + random(12)), Buffer.alloc(9)])]);
    case 2: return Buffer.concat([s.subarray(0, at), bytes(1 + random(3)), s.subarray(at + random(4))]);
    default: if (s.length) s[at % s.length] ^= 1 << random(8); return s;
  }
}

const most = 1 << 24, right = (unpack, b) => (answer) => { const r = unpack(Buffer.from(answer, "hex")); return r !== null && r.equals(b); };
for (let i = 0; i < 500; i++) {
  const b = data(), raw = zlib.deflateRawSync(b, options()), z = zlib.deflateSync(b, options());
  const g = Buffer.concat(random(5) ? [member(b)] : [member(b), member(data()), Buffer.alloc(random(2) * random(30))]);
  for (const [op, s, unpack] of [["raw", raw, inflate], ["zlib", z, unzlib], ["gzip", g, gunzip]]) {
    const out = unpack(s), limit = Math.max(0, pick([out.length, out.length - 1, out.length + 1, random(out.length + 1), 0]));
    same(op, s, String(most), shown(out, most));
    same(op, s, String(limit), shown(out, limit));
    for (let k = 0; k < 6; k++) { const bad = damaged(s); same(op, bad, String(most), shown(unpack(bad), most)); }
    const size = pick([1, 2, 7, 100, 1000, 100_000]);
    same("s" + op, s, String(size), shown(out, most));
    for (let k = 0; k < 3; k++) { const bad = damaged(s); same("s" + op, bad, String(pick([1, 3, 50, 100_000])), shown(unpack(bad), most)); }
  }
  // Damage that a checksum does not hide.
  for (let k = 0; k < 6; k++) { const s = Buffer.concat([Buffer.from([4 + random(2) + 8 * random(32)]), bytes(random(60))]); same("raw", s, String(most), shown(inflate(s), most)); }
  same(pick(["1r", "2r", "3r"]), b, "", right(inflate, b));
  same(pick(["1z", "2z", "3z"]), b, "", right(unzlib, b));
  same(pick(["1g", "2g", "3g"]), b, "", right(gunzip, b));
  same(pick(["s1r", "s2r", "s3r"]), b, String(1 + random(9000)), right(inflate, b));
  same(pick(["s1z", "s2z", "s3z"]), b, String(1 + random(9000)), right(unzlib, b));
  same(pick(["s1g", "s2g", "s3g"]), b, String(1 + random(9000)), right(gunzip, b));
}
// Flushed on the way: empty stored blocks between the others.
for (let i = 0; i < 60; i++) {
  const parts = Array.from({ length: 2 + random(5) }, data), all = Buffer.concat(parts);
  const s = Buffer.concat(parts.map((b, k) => zlib.deflateRawSync(b, { ...options(), windowBits: 15, finishFlush: k + 1 < parts.length ? zlib.constants.Z_SYNC_FLUSH : zlib.constants.Z_FINISH })));
  same("raw", s, String(most), shown(inflate(s), most));
  same("sraw", s, String(1 + random(300)), shown(all, most));
}

// Blocks that no packer makes: words of all lengths up to 15 bits for literals, lengths and distances, with all the bits that can be added to them. A block
// begins at any bit, and its first symbols may take as many bits as there can be.
const shuffled = (list) => { for (let i = list.length - 1; i > 0; i--) { const k = random(i + 1); [list[i], list[k]] = [list[k], list[i]]; } return list; };
function code(used, size) {
  const deep = random(3), sizes = [1, 1], all = Array(size).fill(0);
  while (sizes.length < used.length) {
    let i = random(3) < deep ? sizes.length - 1 : random(sizes.length);
    if (sizes[i] > 14) i = sizes.findIndex((n) => n < 15);
    const n = sizes.splice(i, 1)[0] + 1;
    sizes.push(n, n);
  }
  shuffled(used).forEach((symbol, i) => { all[symbol] = sizes[i]; });
  const words = Array(size).fill(0);
  for (let n = 1, word = 0; n < 16; n++, word <<= 1) all.forEach((m, symbol) => { if (m === n) words[symbol] = word++; });
  return { all, words, used };
}
function by_hand(blocks) {
  const bits = [], put = (x, n) => { for (let i = 0; i < n; i++) bits.push((x >>> i) & 1); };
  const word = (c, symbol) => { for (let i = c.all[symbol] - 1; i >= 0; i--) bits.push((c.words[symbol] >>> i) & 1); };
  const added = (n) => put(random(3) ? (1 << n) - 1 - random(Math.min(1 << n, 3)) : random(1 << n), n);
  for (let k = 0; k < blocks; k++) {
    const some = (n, from, count) => shuffled(Array.from({ length: count }, (_, i) => from + i)).slice(0, n);
    const lit = code([...some(1 + random(200), 0, 256), 256, ...some(1 + random(29), 257, 29)], 286), dist = code(some(2 + random(29), 0, 30), 30);
    // The sizes themselves: a word of 4 bits for each of 0 to 15.
    put((k + 1 === blocks ? 1 : 0) + 4, 3); put(29, 5); put(29, 5); put(15, 4);
    for (let i = 0; i < 19; i++) put(i < 3 ? 0 : 4, 3);
    for (const n of [...lit.all, ...dist.all]) for (let i = 3; i >= 0; i--) bits.push((n >> i) & 1);
    const more = (i) => (i < 8 || i === 28 ? 0 : (i >> 2) - 1), far = (d) => (d < 4 ? 0 : (d >> 1) - 1);
    const copy = (symbol, d) => { word(lit, symbol); added(more(symbol - 257)); word(dist, d); added(far(d)); };
    // The one with the most bits, whose word is in the table for the next 11 bits.
    const most_of = (c, from, to, extra, limit) => c.used.filter((x) => x >= from && x < to && c.all[x] <= limit).sort((a, b) => c.all[b] + extra(b) - c.all[a] - extra(a))[0];
    const worst = [most_of(lit, 0, 256, () => 0, 11), most_of(lit, 257, 286, (x) => more(x - 257), 11), most_of(dist, 0, 30, far, 15)];
    if (random(4) && worst.every((x) => x !== undefined)) { word(lit, worst[0]); copy(worst[1], worst[2]); }
    for (let n = random(40); n > 0; n--) {
      const symbol = pick(lit.used);
      if (symbol < 256) word(lit, symbol);
      else if (symbol > 256) copy(symbol, pick(dist.used));
    }
    word(lit, 256);
  }
  const out = Buffer.alloc((bits.length + 7) >> 3);
  bits.forEach((x, i) => { out[i >> 3] |= x << (i & 7); });
  return out;
}
for (let i = 0; i < 100; i++) {
  // A window full before them, so that every distance is one.
  const s = Buffer.concat([Buffer.from([0, 0, 128, 255, 127]), bytes(32_768), by_hand(1 + random(60)), Buffer.alloc(i & 15)]);
  const all = zlib.inflateRawSync(s), cut = s.subarray(0, s.length - (i & 15));
  same("raw", cut, String(most), shown(inflate(cut), most));
  same("sraw", cut, String(pick([1, 7, 1000, 40_000])), shown(all, most));
  for (let k = 0; k < 3; k++) { const bad = damaged(cut); same("raw", bad, String(most), shown(inflate(bad), most)); }
}

// More than the window and more than a piece: the buffer slides while unpacking and while packing.
for (const b of [pieces(200_000, words), bytes(400_000), Buffer.alloc(3_000_000, 7), Buffer.concat([bytes(32_768), pieces(9000, words), bytes(9), Buffer.alloc(300_000, "ab"), bytes(32_768)])]) {
  const twice = Buffer.concat([b, b.subarray(1000, 34_000), b]);
  for (const level of [1, 6, 9]) for (const size of [997, 65_536, 1 << 24]) same("sgzip", zlib.gzipSync(twice, { level }), String(size), shown(twice, most));
  for (const op of ["s1g", "s2g", "s3g"]) same(op, twice, String(pick([10_007, 262_144, 262_145, 1 << 24])), right(gunzip, twice));
}
finish();
