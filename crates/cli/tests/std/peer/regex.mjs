// `std/regex.vow` against the regular expressions of Node.
//
// Node goes another way in two things, which are left out: what a repetition does when its inside can match nothing
// (`loop`), and which groups are left from an earlier round of one (`group`). A match of nothing right after another match
// counts for Node, but not here, nor in Rust and Go.
import { pattern, subject } from "./patterns.mjs";
import { finish, hex, pick, random, same } from "./peer.mjs";

const flags = { "": "", "(?m)": "m", "(?s)": "s", "(?i)": "i", "(?ims)": "ims" };
// These have a great many states.
const wide = ["(a|b)*a(a|b){13}", "(?:a|b)*?a(?:[abc]){12}(c)", "([ab]|é)+b.{14}"];
const templates = ["$0", "${0}", "$1", "${1}", "$2", "$$", "$", "x", "é", "$9", "${9}", "${no}", "${1", "1", "}"];

for (let done = 0; done < 6_000; ) {
  const long = done % 50 === 0;
  let p = pattern(3), s = subject();
  if (p.loop) continue;
  if (long) {
    const part = [subject(), pick(["a", "ab", "b", "aé", "abc ", "1a\n"]).repeat(random(60)), subject()];
    while (s.length < 1500) s += pick(part) + "b";
    if (random(3) === 0) { const w = pick(wide); p = { text: w, js: w, group: true }; }
  }
  // \B, and what stands for \A and \z, also match in the middle of a character of two units in Node.
  if (/\\[ABz]/.test(p.text)) s = s.replaceAll("😀", "€");
  // With this in front, which matches nothing, there is too much for the states to be made in advance.
  const much = done % 12 === 5 ? "(?:[ACEGIKMOQSUWYacegikmoqsuwy02468]{300}){0}" : "";
  const flag = pick(["", "", ...Object.keys(flags)]), text = flag + much + p.text;
  const at = [0];
  for (let i = 0; i < s.length; i++) { const c = s.charCodeAt(i); at.push(at[i] + (c < 0x80 ? 1 : c < 0x800 ? 2 : c >= 0xd800 && c < 0xe000 ? 2 : 3)); }
  let last = -1;
  const found = [...s.matchAll(new RegExp(p.js, "dgu" + flags[flag]))].filter((m) => {
    const [from, to] = m.indices[0], good = from !== to || from !== last;
    if (good) last = to;
    return good;
  });
  const spans = "ok" + found.map((m) => ` ${at[m.indices[0][0]]}-${at[m.indices[0][1]]}`).join("");
  const groups = found.length ? found[0].indices.map((g) => (g ? ` ${at[g[0]]} ${at[g[1]]}` : " -1 -1")).join("") : "";
  if (p.group) same("find", text, s, spans); else same("groups", text, s, `${spans} |${groups}`);
  same("match", text, s, found.length ? "yes" : "no");

  const by = Array.from({ length: random(5) }, () => pick(p.group ? templates.filter((t) => !/^\$\{?[1-9]|^1/.test(t)) : templates)).join("");
  const pieces = [];
  let out = "", from = 0;
  for (const m of found) {
    pieces.push(s.slice(from, m.index));
    out += s.slice(from, m.index) + by.replace(/\$(?:(\$)|(\d+)|\{(\w+)\})/g, (all, dollar, a, b) => (dollar ? "$" : Number(a ?? b) < m.length ? m[Number(a ?? b)] ?? "" : all));
    from = m.index + m[0].length;
  }
  pieces.push(s.slice(from));
  if (!p.group || !/\$\{?[1-9]/.test(by)) same("replace", text, by + "\x01" + s, hex(out + s.slice(from)));
  same("split", text, s, pieces.map((x) => ` ${hex(x)}`).join(""));
  done++;
}
finish();
