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

// More than the window and more than a piece: the buffer slides while unpacking and while packing.
for (const b of [pieces(200_000, words), bytes(400_000), Buffer.alloc(3_000_000, 7), Buffer.concat([bytes(32_768), pieces(9000, words), bytes(9), Buffer.alloc(300_000, "ab"), bytes(32_768)])]) {
  const twice = Buffer.concat([b, b.subarray(1000, 34_000), b]);
  for (const level of [1, 6, 9]) for (const size of [997, 65_536, 1 << 24]) same("sgzip", zlib.gzipSync(twice, { level }), String(size), shown(twice, most));
  for (const op of ["s1g", "s2g", "s3g"]) same(op, twice, String(pick([10_007, 262_144, 262_145, 1 << 24])), right(gunzip, twice));
}
finish();
