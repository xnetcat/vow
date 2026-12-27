// Every unpacker of the library as one call and as a stream, fed pieces of random sizes: valid, joined and damaged inputs. `TIMES=20` makes 20 times as many.
import zlib from "node:zlib";
import fs from "node:fs";
import { spawnSync } from "node:child_process";
import { bytes, finish, hex, pick, pieces, random, same } from "./peer.mjs";

const times = Number(process.env.TIMES || 1);
const source = fs.readFileSync(new URL(import.meta.url));
function some(n) {
  const kind = random(5);
  if (kind === 0) return bytes(n);
  if (kind === 1) return Buffer.alloc(n, bytes(1 + random(40)));
  if (kind === 2) { const at = random(source.length); return source.subarray(at, at + n); }
  if (kind === 3) { const k = 2 + random(30); return Buffer.from(Array.from({ length: n }, () => 100 + random(1 + random(k)))); }
  return pieces(n, ["a", "ab", " the ", "\n", "0123456789abcdef", "\0\0\0\0\0\0\0\0", source.subarray(0, 100)]).subarray(0, n);
}
const text = () => some(random(pick([1, 8, 40, 300, 3000, 20_000])));

// What Node does not pack: the program itself, and Python's lzma.
function ask(command, args, lines) {
  const run = spawnSync(command, args, { input: lines.join(""), maxBuffer: 1 << 30 });
  if (run.status !== 0) throw new Error(`${command}: ${run.stderr}`);
  return run.stdout.toString().split(/\r?\n/).slice(0, -1).map((x) => Buffer.from(x, "hex"));
}
const python = "import lzma, sys\nfor line in sys.stdin: print(lzma.compress(bytes.fromhex(line), check=len(line) // 2 % 3 and 1).hex())";
const packers = {
  g: (list) => list.map((s) => zlib.gzipSync(s, { level: random(10) })),
  z: (list) => list.map((s) => zlib.deflateSync(s, { level: random(10) })),
  r: (list) => list.map((s) => zlib.deflateRawSync(s, { level: random(10) })),
  b: (list) => list.map((s) => zlib.brotliCompressSync(s, { params: { [zlib.constants.BROTLI_PARAM_QUALITY]: random(12) } })),
  s: (list) => (zlib.zstdCompressSync ? list.map((s) => zlib.zstdCompressSync(s, { params: { [zlib.constants.ZSTD_c_compressionLevel]: 1 + random(19), [zlib.constants.ZSTD_c_checksumFlag]: random(2) } })) : own("P", list)),
  l: (list) => own("L", list),
  n: (list) => own("S", list),
  x: (list) => ask("python3", ["-I", "-c", python], list.map((s) => hex(s) + "\n")),
};
const own = (op, list) => ask(process.argv[2], [], list.map((s) => `${op} ${hex(s) || "-"} -\n`));
const joined = "gxsln"; // several of them one after the other are one text

function damaged(b, others) {
  b = Buffer.from(b);
  for (let k = pick([1, 1, 1, 2, 4]); k; k--) {
    const i = random(random(2) ? Math.min(b.length, 40) + 1 : b.length + 1), n = pick([1, 2, 4, 30]), kind = random(8);
    if (kind < 3 && i < b.length) b[i] ^= 1 << random(8);
    else if (kind === 3 && i < b.length) b[i] = pick([0, 255, random(256)]);
    else if (kind === 4) b = b.subarray(0, i);
    else if (kind === 5) b = Buffer.concat([b.subarray(0, i), b.subarray(i + n)]);
    else if (kind === 6) b = Buffer.concat([b.subarray(0, i), bytes(n), b.subarray(i)]);
    else { const o = pick(others), at = random(o.length + 1); b = Buffer.concat([b.subarray(0, i), o.subarray(at, at + 200), b.subarray(i)]); }
  }
  return b;
}
// With two faults the reasons may differ, but not whether it is refused.
const agree = (got) => { const [is, , a, , b] = got.split(" "); return is !== "differ" || [a, b].every((x) => Buffer.from(x, "hex").toString().startsWith("bad ")); };
const seed = () => String(1 + random(2 ** 31));
for (const [op, pack] of Object.entries(packers)) {
  const texts = Array.from({ length: 250 * times }, text), packed = pack(texts);
  texts.forEach((s, i) => {
    same(op, packed[i], seed(), hex(s));
    const j = random(texts.length);
    if (joined.includes(op)) same(op, Buffer.concat([packed[i], packed[j]]), seed(), hex(s) + hex(texts[j]));
    for (let k = 0; k < 4; k++) same(op, damaged(packed[i], packed), seed(), agree);
  });
  // Long ones by single bytes: what a stream keeps is copied once, not with each piece.
  for (const s of [bytes(400_000), Buffer.alloc(3_000_000, 7), Buffer.concat([some(200_000), some(200_000)])]) for (const b of pack([s])) for (const n of ["-1", seed()]) same(op, b, n, hex(s));
}
finish();
