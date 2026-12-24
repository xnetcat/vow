// `std/csv.vow` against a parser made of regular expressions; the same in pieces of 1 to 9 bytes and through a pipe.
import { spawnSync } from "node:child_process";
import { finish, hex, pick, random, same } from "./peer.mjs";

// `t` has a character for each byte.
function parse(t, sep) {
  const quoted = /"((?:[^"]|"")*)"(?!")/y, plain = new RegExp(`[^${sep === "|" ? "\\|" : sep}"\\r\\n]*`, "y"), rows = [];
  let i = t.startsWith("\xef\xbb\xbf") ? 3 : 0, line = 1;
  while (i < t.length) {
    const blank = /\r?\n/y;
    blank.lastIndex = i;
    if (blank.test(t)) { i = blank.lastIndex; line++; continue; }
    const row = [], begin = i;
    for (;;) {
      const re = t[i] === '"' ? quoted : plain;
      re.lastIndex = i;
      const m = re.exec(t);
      if (!m) return `bad ${line} a quote is not closed`;
      row.push(re === quoted ? m[1].replaceAll('""', '"') : m[0]);
      i = re.lastIndex;
      if (t[i] === sep) { i++; continue; }
      if (i >= t.length || t[i] === "\n") { i++; break; }
      if (t[i] === "\r") { if (t[i + 1] !== "\n") return `bad ${line} a carriage return without a line feed`; i += 2; break; }
      return `bad ${line} ${re === quoted ? "something after a closing quote" : "a quote in a field that does not begin with one"}`;
    }
    rows.push(row);
    line += t.slice(begin, i).split("\n").length - 1;
  }
  return rows.map((r) => r.map((f) => " " + hex(Buffer.from(f, "latin1"))).join("") + ";").join("");
}
const write = (fields, sep) => {
  const s = fields.map((f) => (/["\r\n]/.test(f) || f.includes(sep) ? `"${f.replaceAll('"', '""')}"` : f)).join(sep);
  return (s || (fields.length ? '""' : "")) + "\r\n";
};
const latin = (t) => Buffer.from(t, "latin1");
const parts = (sep) => ["a", "bc", " ", sep, sep, sep, "\n", "\n", "\r\n", "\r\n", '"', '""', '"x"', `"a${sep}b"`, '"1\n2"', '"q""q"', "\xe9", '"\r\n"'];

for (let i = 0; i < 20_000; i++) {
  const sep = pick([",", ",", ";", "\t", "|"]), list = parts(sep);
  let t = random(20) ? "" : pick(["\xef\xbb\xbf", "\xef\xbb", "\xef", "\xef\xbb\xbf\xef\xbb\xbf", '\xef\xbb\xbf"a"']);
  for (let n = random(16); n > 0; n--) t += pick(list);
  // Most of the inputs are to have no mistake in them.
  if (random(3)) t = Array.from({ length: random(4) }, () => write(Array.from({ length: 1 + random(4) }, () => pick(["", "a", "b c", sep, '"', "\n", "\r\n", "\r", 'x"y', "é", '""'])), sep)).join("").slice(0, random(9) ? undefined : -1);
  const want = parse(t, sep);
  same("parse", latin(t), sep, want);
  same("pieces", latin(t), sep + (1 + random(9)), want);
  const fields = Array.from({ length: random(5) }, () => pick(["", "", "a", "b c", sep, '"', "\n", 'x"y', "\r", "é", '""', "\t"])), line = write(fields, sep);
  same("write", latin(fields.map((f) => f + "\x01").join("")), sep, hex(latin(line)));
  const back = parse(line, sep), all = fields.map((f) => " " + hex(latin(f))).join("");
  if (back !== (fields.length ? all + ";" : "")) throw new Error(`the parser of this file is wrong: ${JSON.stringify(line)}`);
}

// Through a pipe, in pieces of 64 KiB at most.
let long = "";
while (long.length < 1_500_000) long += write(Array.from({ length: 1 + random(9) }, () => pick(["", "a", "b,c", 'x"y', "\n", "\r\n", "word ".repeat(random(900)), '"'.repeat(random(50))])), ",");
for (const [t, want] of [[long, parse(long, ",")], [long + '"open' + long.replaceAll('"', ""), null], ['a,"' + "x".repeat(300_000), "bad 1 the record is too long"], [",".repeat(300_000), "bad 1 the record is too long"]]) {
  const run = spawnSync(process.argv[2], ["pipe"], { input: latin(t), maxBuffer: 1 << 30, timeout: 60_000 }), got = run.stdout.toString("latin1").trimEnd();
  const lines = long.split("\n").length;
  if (run.status !== 0 || got !== (want ?? `${parse(long, ",")}bad ${lines} the record is too long`)) { console.log(`through a pipe: status ${run.status}, ${got.length} bytes: ${got.slice(-100)}`); process.exit(1); }
}
finish();
