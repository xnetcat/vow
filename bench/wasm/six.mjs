// Builds bench/wasm/six.vow for speed and for size, tests its answers, and prints the sizes next to those that
// Blood's repository gives for the same six workloads in Blood and Rust. `node bench/wasm/six.mjs [VOW]`

import { createHash } from "node:crypto";
import { execFileSync } from "node:child_process";
import { mkdirSync, readFileSync, statSync } from "node:fs";
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";
import { loadVow } from "../../web/vow.js";

const here = dirname(fileURLToPath(import.meta.url)), root = join(here, "..", "..");
const vow = process.argv[2] ?? join(root, "target", "release", "vow");
const out = join(root, "target", "tmp", "six");
mkdirSync(out, { recursive: true });

const MASK = (1n << 64n) - 1n, PRIME = 0x100000001b3n, FIRST = 0xcbf29ce484222325n;
const mix = (h, v) => ((h ^ (BigInt(v) & MASK)) * PRIME) & MASK;
const fold = (h, s) => Buffer.from(s).reduce(mix, h);
const same = (what, a, b) => { if (a !== b) throw new Error(`${what}: ${a}, and it should be ${b}`); };

const ROWS = 2000;
const needles = ["timeout", "refused", "denied", "panic", "overflow", "corrupt", "expired", "deadlock", "unreachable", "abort", "retry", "throttle", "quota",
  "missing", "invalid", "fatal"];
const csv = Array.from({ length: ROWS }, (_, i) => [String(i), `name ${i}`, i % 3 ? "Oslo" : 'a "big", town', "", `${i * 7}.50`]);
const quoted = (f) => (/[",\n]/.test(f) ? `"${f.replaceAll('"', '""')}"` : f);
const log = Array.from({ length: ROWS }, (_, i) => `line ${i} level=info ${i % 37 ? "all is well" : needles[(i / 37) % 16]} id=${i}\n`).join("");
const records = Array.from({ length: ROWS }, (_, i) => ({ id: i, ts: 1765000000 + i, level: ["info", "warn"][i % 2], msg: `a "message" ${i}`, lat: 100 + i }));
const bytes = Uint8Array.from({ length: 100_000 }, (_, i) => (i * i + (i >> 7)) & 255);
const hex = (b) => Buffer.from(b).toString("hex");

const text = csv.map((r) => `${r.map(quoted).join(",")}\r\n`).join("");
const answers = {
  csv_parse: [[text], csv.flat().reduce((h, f) => mix(fold(h, f), Buffer.byteLength(f)), FIRST)],
  csv_count: [[text], mix(mix(FIRST, ROWS), ROWS * 5)],
  words: [[log, needles.join(",")], [...log.matchAll(new RegExp(needles.join("|"), "g"))].reduce((h, m) => mix(h, m.index), FIRST)],
  records: [[records.map((r) => `${JSON.stringify(r)}\n`).join("")],
    records.reduce((h, r) => fold(fold(mix(mix(mix(h, r.id), r.ts), r.lat), r.level), r.msg), FIRST)],
};

for (const [what, options, others] of [["for speed", [], "Blood 228558 70195, Rust 255238 95585"], ["for size", ["--small"], "Blood 154361 56040, Rust 200803 74777"]]) {
  const file = join(out, `six${options.join("")}.wasm`);
  execFileSync(vow, ["build", join(here, "six.vow"), "--target", "wasm", ...options, "-o", file], { stdio: ["ignore", "ignore", "inherit"] });
  const numbers = Object.fromEntries(Object.entries(answers).map(([name, [args]]) => [name, { params: args.map(() => "str"), result: "big" }]));
  const digest = { params: ["bytes"], result: "bytes" };
  const app = await loadVow(readFileSync(file), { exports: { ...numbers, sha256: digest, blake3: digest } });
  for (const [name, [args, answer]] of Object.entries(answers)) same(name, BigInt.asUintN(64, app.exports[name](...args)), answer);
  same("sha256", hex(app.exports.sha256(bytes)), createHash("sha256").update(bytes).digest("hex"));
  // From the test vectors of BLAKE3: bytes that count from 0 to 250 and again.
  for (const [n, begin] of [[0, "af1349b9f5f9a1a6a0404dea36dcc949"], [1024, "42214739f095a406f3fc83deb889744a"], [2049, "5f4d72f40d7a5f82b15ca2b2e44b1de3"], [31744, "62b6960e1a44bcc1eb1a611a8d6235b6"]]) {
    same(`blake3 of ${n} bytes`, hex(app.exports.blake3(Uint8Array.from({ length: n }, (_, i) => i % 251))).slice(0, 32), begin);
  }
  same("blocks left", app.live().blocks, 0);
  const packed = execFileSync("gzip", ["-9", "-n", "-c", file], { maxBuffer: 1 << 28 }).length;
  console.log(`${what}: Vow ${statSync(file).size} ${packed}, ${others} (bytes, and after gzip -9)`);
}
