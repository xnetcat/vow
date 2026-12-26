// `std/zstd.vow` against libzstd in Node: what each of them packs, unpacked by the other, and damaged frames.
import zlib from "node:zlib";
import fs from "node:fs";
import { bytes, finish, hex, pick, pieces, random, same } from "./peer.mjs";

if (!zlib.zstdCompressSync) {
  console.log(`skipped: zstd is compared with Node 22.15 or later, and this is ${process.version}`);
  process.exit(0);
}
const c = zlib.constants;
const pack = (s, params) => zlib.zstdCompressSync(s, { params });
let large = false;
const unpack = (b) => { try { large = false; return zlib.zstdDecompressSync(b); } catch (e) { large = e.code === "ZSTD_error_frameParameter_windowTooLarge"; return null; } };
// What is refused must not come out as a text; the reasons differ.
const refused = (got) => /[^0-9a-f]/.test(got);

const source = fs.readFileSync(new URL(import.meta.url));
const program = fs.readFileSync(process.argv[2]);
function some(n) {
  const kind = random(9);
  if (kind === 0) return bytes(n);
  if (kind === 1) return Buffer.alloc(n, random(256));
  if (kind === 2) return Buffer.alloc(n, bytes(1 + random(40)));
  if (kind === 3) { const at = random(source.length); return Buffer.concat([source.subarray(at), source, source, source]).subarray(0, n); }
  if (kind === 4) { const at = random(program.length); return program.subarray(at, at + n); }
  // Few symbols, some of them rare, and copies that are far away.
  if (kind === 5) { const k = 2 + random(30); return Buffer.from(Array.from({ length: n }, () => 100 + random(1 + random(k)))); }
  if (kind === 6) { const a = bytes(1 + random(5000)); return Buffer.concat(Array.from({ length: Math.ceil(n / 60) }, () => { const at = random(a.length); return Buffer.concat([a.subarray(at, at + 4 + random(90)), bytes(random(12))]); })).subarray(0, n); }
  return pieces(n, ["a", "ab", " the ", "\n", "0123456789abcdef", "\0\0\0\0\0\0\0\0", source.subarray(0, 100)]).subarray(0, n);
}
const params = () => ({
  [c.ZSTD_c_compressionLevel]: pick([-7, -1, 1, 2, 3, 4, 5, 6, 8, 12, 16, 19]), [c.ZSTD_c_checksumFlag]: random(2), [c.ZSTD_c_contentSizeFlag]: random(2),
  ...(random(4) ? {} : { [c.ZSTD_c_windowLog]: 10 + random(8) }), ...(random(4) ? {} : { [c.ZSTD_c_minMatch]: 3 + random(5) }),
  ...(random(4) ? {} : { [c.ZSTD_c_strategy]: 1 + random(9) }),
});
const four = (x) => { const b = Buffer.alloc(4); b.writeUInt32LE(x >>> 0); return b; };
const skipped = () => { const b = bytes(random(30)); return Buffer.concat([Buffer.from([0x50 + random(16), 0x2a, 0x4d, 0x18]), four(b.length), b]); };
const size = () => random(pick([1, 8, 40, 300, 3000, 20_000]));

for (let i = 0; i < 1500; i++) {
  const s = some(size()), b = pack(s, params());
  same("u", b, String(s.length), hex(s));
  if (s.length) same("u", b, String(s.length - 1), "long");
  if (i % 3 === 0) same("su", b, String(1 + random(pick([3, 100, 5000]))), hex(s));
  for (let k = 0; k < 3; k++) {
    const hit = Buffer.from(b), at = random(3) ? random(Math.min(40, b.length)) : random(b.length);
    if (random(4)) hit[at] ^= 1 << random(8); else hit[at] = random(256);
    const t = unpack(hit);
    // Node stops at the end of the first frame, gives what there is of one that ends too early, and lets through what RFC 8878 forbids:
    // bits that are missing, bits that have to be 0, blocks that are larger than the window. It refuses windows of more than 128 MB.
    const right = t === null ? (large ? () => true : refused) : (got) => got === hex(t) || refused(got) || (t.length > 1e6 && got === "long");
    same("u", hit, "1000000", right);
  }
  const cut = b.subarray(0, random(b.length));
  same("u", cut, "1000000", refused);
  same("su", cut, "50", (got) => refused(got));
}
// Several frames, and some that are to be skipped.
for (let i = 0; i < 100; i++) {
  const list = Array.from({ length: 1 + random(4) }, () => some(size())), b = Buffer.concat(list.flatMap((s) => (random(3) ? [pack(s, params())] : [skipped(), pack(s, params())])));
  const all = Buffer.concat(list);
  same("u", b, String(all.length), hex(all));
  same("su", b, String(1 + random(1000)), hex(all));
}
// Long ones: blocks that use the tables of the one before, windows that move.
for (let i = 0; i < 24; i++) {
  const s = some(150_000 + random(700_000)), b = pack(s, params());
  same("u", b, String(s.length), hex(s));
  same("su", b, String(pick([1000, 65536, 1 << 20])), hex(s));
}
// Where the first frame ends, or -1: Node reads one frame and does not say that there is more.
function end(b) {
  const flags = b[4], one = flags >> 5 & 1;
  let i = 5 + (one ? 0 : 1) + [0, 1, 2, 4][flags & 3] + [one, 2, 4, 8][flags >> 6];
  for (let last = 0; !last;) {
    if (i + 3 > b.length) return -1;
    const h = b.readUIntLE(i, 3);
    last = h & 1; i += 3 + ((h >> 1 & 3) === 1 ? 1 : h >> 3);
  }
  return i + (flags & 4 ? 4 : 0);
}
const back = (s) => (got) => { const b = Buffer.from(got, "hex"), t = unpack(b); return t !== null && t.equals(s) && end(b) === b.length; };
for (let i = 0; i < 900; i++) { const s = some(size()); same(pick(["1", "2"]), s, "", back(s)); same(pick(["s1", "s2"]), s, String(1 + random(5000)), back(s)); }
for (let i = 0; i < 24; i++) { const s = some(100_000 + random(700_000)); same(pick(["1", "2"]), s, "", back(s)); same(pick(["s1", "s2"]), s, String(pick([5000, 131_072, 300_000])), back(s)); }
for (const n of [0, 1, 2, 3, 4, 5, 31, 32, 33, 255, 256, 257, 1023, 1024, 65_791, 65_792, 131_071, 131_072, 131_073, 262_144, 524_288, 524_289]) for (const op of ["1", "2", "s1", "s2"]) { const s = some(n); same(op, s, "70000", back(s)); }
finish();
