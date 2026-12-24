// The other half of `cases.vow`: random inputs, and the comparison of the answers.
import { spawnSync } from "node:child_process";

// The same numbers in every run.
let state = 0x9e3779b97f4a7c15n;
export function random(n) {
  state = (state * 6364136223846793005n + 1442695040888963407n) & 0xffffffffffffffffn;
  return Number((state >> 33n) % BigInt(n));
}
export const pick = (list) => list[random(list.length)];
export const bytes = (n) => Buffer.from(Array.from({ length: n }, () => random(256)));
// `n` pieces of the list, one after the other.
export const pieces = (n, list) => Buffer.concat(Array.from({ length: n }, () => Buffer.from(pick(list))));
export const hex = (b) => Buffer.from(b).toString("hex");

const cases = [];
// `want`: the answer, or a function that says whether an answer is right.
export function same(op, a, b, want) { cases.push({ op, a: Buffer.from(a), b: Buffer.from(b), want }); }

// Runs the program (the first argument) on all cases at once.
export function finish() {
  const input = cases.map((c) => `${c.op} ${hex(c.a) || "-"} ${hex(c.b) || "-"}\n`).join("");
  const run = spawnSync(process.argv[2], [], { input, maxBuffer: 1 << 30, timeout: 100_000 });
  if (run.status !== 0) { console.log(`the program ended with ${run.status} ${run.signal}: ${run.stderr}`); process.exit(1); }
  const got = run.stdout.toString("latin1").split("\n");
  let wrong = got.length === cases.length + 1 ? 0 : 1;
  if (wrong) console.log(`${got.length - 1} answers to ${cases.length} questions`);
  cases.forEach((c, i) => {
    const good = typeof c.want === "function" ? got[i] !== undefined && c.want(got[i]) : got[i] === c.want;
    if (!good && wrong++ < 20) {
      console.log(`${c.op} ${JSON.stringify(c.a.toString("latin1"))} ${JSON.stringify(c.b.toString("latin1"))}\n  got  ${got[i]}\n  want ${c.want}`);
    }
  });
  const kinds = {};
  for (const c of cases) kinds[c.op] = (kinds[c.op] || 0) + 1;
  console.log(`${cases.length} cases, ${wrong} wrong: ${JSON.stringify(kinds)}`);
  process.exit(wrong ? 1 : 0);
}
