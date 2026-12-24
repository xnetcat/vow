// Random regular expressions. `js` is how the expression is written for Node, `text` for the others.
import { pick, random } from "./peer.mjs";

const letters = ["a", "b", "c", "a", "b", "é", "€", "😀", "\\n", "\\.", "A", "_", "1", " ", "\\x{e9}", "\\u20AC"];
const classes = ["[ab]", "[^a]", "[a-c]", "\\d", "\\w", "\\s", "\\D", "\\W", "\\S", ".", "[^\\w]", "[\\da-b-]", "[]a]", "[é-€]", "[^é😀]", "[\\W1]", "[a^]", "[^\\n]", "[A-_]", "[^\\x{0}-a]"];
const looks = ["^", "$", "\\b", "\\B", "\\A", "\\z"];
const inJs = { "\\x{e9}": "é", "[]a]": "[\\]a]", "[^\\x{0}-a]": "[^\\0-a]", "\\A": "(?<![^])", "\\z": "(?![^])" };
const leaf = (s, empty) => ({ text: s, js: inJs[s] ?? s, empty, loop: false, group: false });

// `empty`: it can match nothing; `loop`: a repetition has something in it that can match nothing; `group`: one has a group.
export function pattern(depth) {
  const kind = random(depth > 0 ? 14 : 5);
  if (kind < 3) return leaf(pick(letters), false);
  if (kind < 4) return leaf(pick(classes), false);
  if (kind < 5) return random(3) ? leaf(pick(letters), false) : leaf(pick(looks), true);
  if (kind < 9) {
    const parts = Array.from({ length: 1 + random(4) }, () => pattern(depth - 1));
    return { text: parts.map((p) => p.text).join(""), js: parts.map((p) => p.js).join(""), empty: parts.every((p) => p.empty), loop: parts.some((p) => p.loop), group: parts.some((p) => p.group), groups: parts.some((p) => p.groups) };
  }
  if (kind < 11) {
    const parts = Array.from({ length: 2 + random(2) }, () => (random(9) ? pattern(depth - 1) : leaf("", true)));
    const open = random(2) ? "(" : "(?:";
    return { text: `${open}${parts.map((p) => p.text).join("|")})`, js: `${open}${parts.map((p) => p.js).join("|")})`, empty: parts.some((p) => p.empty), loop: parts.some((p) => p.loop), group: parts.some((p) => p.group), groups: open === "(" || parts.some((p) => p.groups) };
  }
  const p = pattern(depth - 1), open = random(2) ? "(" : "(?:", n = random(3), m = n + random(3);
  const times = pick(["*", "+", "?", "*", "+", `{${n}}`, `{${n},}`, `{${n},${m}}`]) + (random(3) ? "" : "?");
  const groups = open === "(" || p.groups;
  return { text: `${open}${p.text})${times}`, js: `${open}${p.js})${times}`, empty: p.empty || /^([*?]|\{0)/.test(times), loop: p.loop || p.empty, group: p.group || groups, groups };
}
const chars = ["a", "b", "c", "a", "b", "a", "é", "€", "😀", "\n", ".", "A", "_", "1", " ", "\u0800"];
export const subject = () => Array.from({ length: random(random(6) ? 12 : 40) }, () => pick(chars)).join("");
