// `std/args.vow` against the tokens of Node's `util.parseArgs`.
import { parseArgs } from "node:util";
import { finish, hex, pick, random, same } from "./peer.mjs";

const options = { verbose: { type: "boolean", short: "v" }, x: { type: "boolean", short: "x" }, help: { type: "boolean", short: "h" },
  width: { type: "string", short: "w" }, name: { type: "string", short: "n" } };
const answer = (args) => {
  const { tokens } = parseArgs({ args, options, strict: false, allowPositionals: true, tokens: true });
  const got = { verbose: 0, x: 0, width: [], name: [] }, positional = [];
  for (const t of tokens) {
    if (t.kind === "positional") positional.push(t.value);
    if (t.kind !== "option") continue;
    if (!(t.name in options)) return "wrong";
    if (options[t.name].type === "boolean") { if (t.value !== undefined) return "wrong"; if (t.name === "help") return "help"; got[t.name]++; continue; }
    if (t.value === undefined) return "wrong";
    if (t.name === "width" && (!/^-?[0-9]+$/.test(t.value) || Math.abs(Number(t.value)) > 100)) return "wrong";
    got[t.name].push(t.value);
  }
  const list = (n, v) => [n, ...v.map(hex)].join(":");
  return `ok ${got.verbose} ${got.x} ${got.width.map((n) => " " + BigInt(n)).join(":").replace(/: /g, ":")} ${list("n", got.name)} ${list("f", positional.slice(0, 1))} ${list("r", positional.slice(1))}`;
};
const words = ["a", "", "é", "-", "--", "-v", "-x", "-vx", "-xvv", "--verbose", "--x", "-w", "-w5", "-w-7", "--width", "--width=5", "--width=", "--width=101", "-5",
  "5", "-n", "-nab", "-n=ab", "--name", "--name=", "--name=a=b", "-vn", "-vnq", "--verbose=1", "--nam", "-y", "-h", "--help", "---", "--=", "0", "007", "-vw", "-hq"];
const usual = ["a", "b", "-v", "-x", "-vx", "--verbose", "-w", "5", "-w5", "--width=5", "-n", "-nab", "--name", "--name=a=b", "-vn", "6", "--"];
for (let i = 0; i < 20000; i++) {
  const args = Array.from({ length: random(8) }, () => pick(random(4) ? usual : words));
  same("read", args.map((a) => a + "\0").join(""), "", answer(args));
}
finish();
