// `std/brotli.vow` against the brotli library in Node: what it packs in many ways, and damaged data.
import zlib from "node:zlib";
import fs from "node:fs";
import { bytes, finish, hex, pick, pieces, random, same } from "./peer.mjs";

const c = zlib.constants;
const pack = (s, params) => zlib.brotliCompressSync(s, { params });
// Everything has to be used up, which `brotliDecompressSync` does not ask for.
const unpack = (b) => { try { const { buffer, engine } = zlib.brotliDecompressSync(b, { info: true, maxOutputLength: 1 << 24 }); return engine.bytesWritten === b.length ? buffer : null; } catch { return null; } };
const refused = (got) => /[^0-9a-f]/.test(got);

const source = fs.readFileSync(new URL(import.meta.url));
const program = fs.readFileSync(process.argv[2]);
// Words of the dictionary, in several shapes.
const words = "the time people government International http://www. background-color: Copyright available information about Management description . , \" ( ' = </div> été función который परमाणु after The OF AND".split(" ");
function some(n) {
  const kind = random(10);
  if (kind === 0) return bytes(n);
  if (kind === 1) return Buffer.alloc(n, random(256));
  if (kind === 2) return Buffer.alloc(n, bytes(1 + random(40)));
  if (kind === 3) { const at = random(source.length); return Buffer.concat([source.subarray(at), source, source, source]).subarray(0, n); }
  if (kind === 4) { const at = random(program.length); return program.subarray(at, at + n); }
  if (kind === 5) { const k = 2 + random(30); return Buffer.from(Array.from({ length: n }, () => 100 + random(1 + random(k)))); }
  if (kind === 6) { const a = bytes(1 + random(5000)); return Buffer.concat(Array.from({ length: Math.ceil(n / 60) }, () => { const at = random(a.length); return Buffer.concat([a.subarray(at, at + 4 + random(90)), bytes(random(12))]); })).subarray(0, n); }
  if (kind === 7) return Buffer.from(Array.from({ length: Math.ceil(n / 5) }, () => { const w = pick(words), r = random(6); return (r === 0 ? w.toUpperCase() : r === 1 ? w[0].toUpperCase() + w.slice(1) : r === 2 ? w.slice(random(3)) : w) + pick([" ", ", ", ". ", "\n", "=\"", "'"]); }).join("")).subarray(0, n);
  return pieces(n, ["a", "ab", " the ", "\n", "0123456789abcdef", "\0\0\0\0\0\0\0\0", source.subarray(0, 100)]).subarray(0, n);
}
const params = () => ({
  [c.BROTLI_PARAM_QUALITY]: pick([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 11]), [c.BROTLI_PARAM_LGWIN]: 10 + random(15),
  ...(random(2) ? { [c.BROTLI_PARAM_MODE]: random(3) } : {}), ...(random(4) ? {} : { [c.BROTLI_PARAM_LGBLOCK]: 16 + random(9) }),
  ...(random(3) ? {} : (() => { const p = random(4); return { [c.BROTLI_PARAM_NPOSTFIX]: p, [c.BROTLI_PARAM_NDIRECT]: random(16) << p }; })()),
  ...(random(4) ? {} : { [c.BROTLI_PARAM_DISABLE_LITERAL_CONTEXT_MODELING]: 1 }),
});
const size = () => random(pick([1, 8, 40, 300, 3000, 20_000]));

for (let i = 0; i < 1500; i++) {
  const s = some(size()), b = pack(s, params());
  same("u", b, String(s.length), hex(s));
  if (s.length) same("u", b, String(s.length - 1), "long");
  if (i % 3 === 0) same("s", b, String(1 + random(pick([3, 100, 5000]))), hex(s));
  for (let k = 0; k < 4; k++) {
    const hit = Buffer.from(b), at = random(3) ? random(Math.min(60, b.length)) : random(b.length);
    if (random(4)) hit[at] ^= 1 << random(8); else hit[at] = random(256);
    const t = unpack(hit), right = t === null ? (got) => refused(got) : t.length > 1e6 ? "long" : hex(t);
    same("u", hit, "1000000", right);
    if (k === 0) same("s", hit, String(1 + random(300)), t === null ? refused : hex(t));
  }
  const cut = b.subarray(0, random(b.length));
  same("u", cut, "1000000", refused);
  same("s", cut, "50", refused);
  same("u", Buffer.concat([b, bytes(1 + random(4))]), "1000000", "something after the end");
}
// Long ones: many blocks and codes, windows that move.
for (let i = 0; i < 40; i++) {
  const s = Buffer.concat(Array.from({ length: 1 + random(5) }, () => some(20_000 + random(300_000)))), b = pack(s, params());
  same("u", b, String(s.length), hex(s));
  same("s", b, String(pick([1000, 65536, 1 << 20])), hex(s));
}
// Each way to change each length of the words that brotli knows, in data with one command and codes with one symbol.
function word(length, number, size) {
  const list = [];
  const put = (x, n) => { for (let i = 0; i < n; i++) list.push((x >> i) & 1); };
  put(1, 1); put(5, 3); // 4 MB
  put(1, 1); put(0, 1); put(0, 2); put(size - 1, 16); // the last part, `size` bytes
  put(0, 1 + 1 + 1 + 2 + 4 + 2 + 1 + 1); // one type of each kind of block, one code of each
  put(1, 2); put(0, 2); put(65, 8);
  const base = [2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 18, 22, 30], more = [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 2, 2, 3, 3], k = base.findLastIndex((x) => x <= length);
  put(1, 2); put(0, 2); put(k < 8 ? 128 + k : 192 + k - 8, 10);
  let h = 0;
  const bits = () => 1 + (h >> 1), least = () => ((2 + (h & 1)) << bits()) - 3;
  while (least() + (1 << bits()) <= number + 1) h++;
  put(1, 2); put(0, 2); put(16 + h, 6);
  put(length - base[k], more[k]);
  put(number + 1 - least(), bits());
  while (list.length % 8) list.push(0);
  return Buffer.from(Array.from({ length: list.length / 8 }, (_, i) => list.slice(8 * i, 8 * i + 8).reduce((a, x, j) => a | (x << j), 0)));
}
const counts = [0, 0, 0, 0, 10, 10, 11, 11, 10, 10, 10, 10, 10, 9, 9, 8, 7, 7, 8, 7, 7, 6, 6, 5, 5];
let found = 0;
for (let way = 0; way < 122; way++) for (let length = 4; length < 25; length++) {
  const number = (way << counts[length]) + random(1 << counts[length]);
  // The length that comes out is one that the library takes.
  let size = Math.max(1, length - 9), b = word(length, number, size), t = unpack(b);
  while (t === null && size < length + 14) { size++; b = word(length, number, size); t = unpack(b); }
  if (t !== null) found++;
  same("u", b, "100", t === null ? refused : hex(t));
}
if (found < 2400) throw new Error(`only ${found} words`);
// Nothing but noise.
for (let i = 0; i < 1500; i++) { const b = bytes(random(pick([4, 20, 200]))), t = unpack(b); same("u", b, "1000000", t === null ? refused : hex(t)); }
finish();
