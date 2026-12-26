// `std/xz.vow` against liblzma in Python: what it packs in many ways, and damaged files.
import fs from "node:fs";
import { spawnSync } from "node:child_process";
import { bytes, finish, hex, pick, pieces, random, same } from "./peer.mjs";

// `p`: packs a text; `u`: unpacks one, `!` if it is refused.
const python = `
import lzma, sys, json
checks = [lzma.CHECK_NONE, lzma.CHECK_CRC32, lzma.CHECK_CRC64]
for line in sys.stdin:
    q = json.loads(line)
    s = bytes.fromhex(q["s"])
    if q["op"] == "p":
        f = [dict(q["filter"], id=lzma.FILTER_LZMA2)]
        print(lzma.compress(s, format=lzma.FORMAT_XZ, check=checks[q["check"]], filters=f).hex())
    else:
        try:
            d, out = lzma.LZMADecompressor(lzma.FORMAT_XZ), b""
            while True:
                out += d.decompress(s)
                if not d.eof: raise EOFError
                s = d.unused_data
                while s[:4] == b"\\0\\0\\0\\0": s = s[4:]
                if not s: break
                d = lzma.LZMADecompressor(lzma.FORMAT_XZ)
            print(out.hex())
        except (lzma.LZMAError, EOFError): print("!")
`;
function ask(questions) {
  const run = spawnSync("python3", ["-I", "-c", python], { input: questions.map((q) => JSON.stringify(q) + "\n").join(""), maxBuffer: 1 << 30 });
  if (run.status !== 0) throw new Error(`python3: ${run.stderr}`);
  return run.stdout.toString().split(/\r?\n/).slice(0, -1);
}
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
  if (kind === 5) { const k = 2 + random(30); return Buffer.from(Array.from({ length: n }, () => 100 + random(1 + random(k)))); }
  if (kind === 6) { const a = bytes(1 + random(5000)); return Buffer.concat(Array.from({ length: Math.ceil(n / 60) }, () => { const at = random(a.length); return Buffer.concat([a.subarray(at, at + 4 + random(90)), bytes(random(12))]); })).subarray(0, n); }
  return pieces(n, ["a", "ab", " the ", "\n", "0123456789abcdef", "\0\0\0\0\0\0\0\0", source.subarray(0, 100)]).subarray(0, n);
}
function filter() {
  const lc = random(5);
  return { preset: pick([0, 1, 3, 6]), dict_size: pick([4096, 5000, 65_536, 1 << 20]), ...(random(2) ? { lc, lp: random(5 - lc), pb: random(5) } : {}) };
}
const size = () => random(pick([1, 8, 40, 300, 3000, 20_000]));

const texts = [...Array.from({ length: 700 }, () => some(size())), ...Array.from({ length: 24 }, () => Buffer.concat([some(100_000 + random(500_000)), bytes(random(100_000)), some(random(100_000))]))];
const packed = ask(texts.map((s) => ({ op: "p", s: hex(s), check: random(3), filter: filter() }))).map((x) => Buffer.from(x, "hex"));
texts.forEach((s, i) => {
  const b = packed[i];
  same("u", b, String(s.length), hex(s));
  if (s.length) same("u", b, String(s.length - 1), "long");
  same("s", b, String(1 + random(pick([3, 100, 5000]))), hex(s));
});
const hits = [];
for (let i = 0; i < 700; i++) {
  const b = packed[i];
  // Most bits are under a checksum, so the ends of the file and its headers get as many hits as the data.
  for (let k = 0; k < 6; k++) {
    const hit = Buffer.from(b), at = pick([random(b.length), random(Math.min(60, b.length)), b.length - 1 - random(Math.min(40, b.length))]);
    if (random(4)) hit[at] ^= 1 << random(8); else hit[at] = random(256);
    hits.push(hit);
  }
  const cut = b.subarray(0, random(b.length));
  same("u", cut, "1000000", refused);
  same("s", cut, "50", refused);
  // Several streams, with zeros between them and behind.
  const j = random(700), gap = Buffer.alloc(random(10));
  hits.push(Buffer.concat([b, gap, packed[j], Buffer.alloc(pick([0, 0, 4, 3]))]));
}
// Data without a check, so that what is damaged is unpacked to its end.
const bare = Array.from({ length: 700 }, () => some(size()));
ask(bare.map((s) => ({ op: "p", s: hex(s), check: 0, filter: filter() }))).forEach((x) => {
  for (let k = 0; k < 4; k++) { const hit = Buffer.from(x, "hex"); hit[random(hit.length)] ^= 1 << random(8); hits.push(hit); }
});
ask(hits.map((s) => ({ op: "u", s: hex(s) }))).forEach((t, i) => {
  same("u", hits[i], "2000000", t === "!" ? refused : t);
  if (i % 5 === 0) same("s", hits[i], String(1 + random(300)), t === "!" ? refused : t);
});
// CRC-64, bit by bit.
const crc64 = (s) => { let c = 0xffffffffffffffffn; for (const x of s) { c ^= BigInt(x); for (let i = 0; i < 8; i++) c = (c >> 1n) ^ (c & 1n ? 0xc96c5795d7870f42n : 0n); } return String(BigInt.asIntN(64, ~c)); };
for (let n = 0; n < 100; n++) { const s = bytes(n); same("c", s, String(random(n + 1)), crc64(s)); }
finish();
