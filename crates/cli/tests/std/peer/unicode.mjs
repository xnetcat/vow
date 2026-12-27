// `std/unicode.vow` against Node: every character, and random texts of characters for which the rules have something to say.
import { finish, hex, pick, random, same } from "./peer.mjs";

const VERSION = "17.0";
if (process.versions.unicode !== VERSION) {
  console.log(`left out: this Node knows Unicode ${process.versions.unicode} and the tables are of ${VERSION}`);
  process.exit(0);
}

const names = "Lu Ll Lt Lm Lo Mn Mc Me Nd Nl No Pc Pd Ps Pe Pi Pf Po Sm Sc Sk So Zs Zl Zp Cc Cf Cs Co Cn".split(" ");
const kinds = names.map((n) => [n.toLowerCase(), new RegExp(`^\\p{${n}}$`, "u")]);
const word = /^[\p{Alphabetic}\p{M}\p{Nd}\p{Pc}\p{Join_Control}]$/u, space = /^\p{White_Space}$/u, digits = /^\p{Nd}$/u, letter = /^\p{Cased}$/u, passed = /^\p{Case_Ignorable}$/u;
const known = [];
// The simple folding, by comparing with the letters that `(?i)` takes for the same: the lowest one of them stands for all.
const cased = [];
for (let c = 0; c < 0x110000; c++) {
  if (c >= 0xd800 && c < 0xe000) continue;
  if (/^[\p{L}\p{M}\p{N}\p{S}]$/u.test(String.fromCodePoint(c)) && /\p{Changes_When_Casemapped}|\p{Changes_When_Casefolded}/u.test(String.fromCodePoint(c))) cased.push(c);
}
// Letters are the same for a regular expression with `i` and `u` if their simple foldings are.
const circle = new Map(), lowest = new Map();
{
  // Letters that are the same are among what case makes of each other.
  const near = new Map();
  const link = (a, b) => { if (!near.has(a)) near.set(a, new Set()); near.get(a).add(b); };
  for (const c of cased) {
    const s = String.fromCodePoint(c);
    for (const t of [s.toUpperCase(), s.toLowerCase(), s.toUpperCase().toLowerCase(), s.toLowerCase().toUpperCase()]) {
      const d = t.codePointAt(0);
      if (String.fromCodePoint(d) === t && d !== c) { link(c, d); link(d, c); }
    }
  }
  // Those that only the simple foldings join: the capital sharp s, and the Greek letters with an iota.
  link(0x1e9e, 0xdf); link(0xdf, 0x1e9e);
  for (const c of cased) if (c >= 0x1f80 && c <= 0x1ffc) for (const d of [c + 8, c - 8, c + 9, c - 9]) if (cased.includes(d)) { link(c, d); link(d, c); }
  for (const [a, b] of [[0x390, 0x1fd3], [0x3b0, 0x1fe3], [0xfb05, 0xfb06]]) { link(a, b); link(b, a); }
  for (const c of cased) {
    const seen = new Set([c]), todo = [c];
    while (todo.length) for (const d of near.get(todo.pop()) ?? []) if (!seen.has(d)) { seen.add(d); todo.push(d); }
    const alike = new RegExp(`^\\u{${c.toString(16)}}$`, "iu");
    const all = [...seen].filter((d) => alike.test(String.fromCodePoint(d))).sort((a, b) => a - b);
    circle.set(c, all[(all.indexOf(c) + 1) % all.length]);
    lowest.set(c, all);
  }
}
let start = 0;
// All planes: those from 0x40000 to 0xdffff have nothing, and once they were taken for marks and signs of the plane 0xe0000.
const ranges = [[0, 0xd800], [0xe000, 0x110000]];
let last = "";
for (const [from, to] of ranges) for (let at = from; at < to; at += 256) {
  const chars = Array.from({ length: Math.min(256, to - at) }, (_, i) => at + i), want = [];
  for (const c of chars) {
    const s = String.fromCodePoint(c), kind = kinds.find((k) => k[1].test(s))[0];
    if (digits.test(s)) { if (last !== "nd" || c !== known.at(-1) + 1) start = c; known.push(c); }
    last = kind;
    want.push([kind, word.test(s), space.test(s), digits.test(s) ? (c - start) % 10 : -1, circle.get(c) ?? c, letter.test(s), passed.test(s)]);
  }
  same("chars", String(at), String(chars.length), (got) => {
    const all = got.split(";").slice(0, -1);
    return all.length === chars.length && all.every((x, i) => {
      const y = x.split(" "), w = want[i], c = chars[i], alike = lowest.get(c) ?? [c];
      const good = w.join(" ") === [...y.slice(0, 5), ...y.slice(7)].join(" ") && alike.includes(+y[5]);
      if (!good) console.log(`${c.toString(16)}: got ${x}, want ${w.join(" ")}`);
      return good;
    });
  });
}

const hexed = (s) => hex(Buffer.from(s));
const joined = (l) => hexed(l.map((s) => s + "|").join(""));
const clusters = new Intl.Segmenter("en", { granularity: "grapheme" });
const change = (s) => {
  same("upper", s, "", hexed(s.toUpperCase()));
  same("lower", s, "", hexed(s.toLowerCase()));
  for (const form of ["nfc", "nfd", "nfkc", "nfkd"]) same(form, s, "", hexed(s.normalize(form.toUpperCase())));
};
for (let at = 0; at < 0x32400; at += 64) {
  if (at >= 0xd800 && at < 0xe000) continue;
  change(Array.from({ length: 64 }, (_, i) => String.fromCodePoint(at + i) + " ").join(""));
}
// Characters for which there are rules, more often than others.
const some = [
  "a", "b", "A", "Z", "1", "2", " ", "  ", ".", ",", "'", '"', ":", ";", "_", "-", "\r", "\n", "\t", "\u0085", "\u00ad", "\u200d", "\u200c", "\u2060", "\u0301", "\u0308", "\u0327", "\u0323",
  "\u05b0", "\u05d0", "\u05d1", "\u30ab", "\u30fc", "\u3042", "\u4e00", "\uac00", "\uac01", "\u1100", "\u1161", "\u11a8", "\u0e01", "\u0e33", "\u0915", "\u094d", "\u0937", "\u093f", "\u0903",
  "\u0600", "\u0661", "\u066c", "\u{1f468}", "\u{1f469}", "\u2764", "\ufe0f", "\u{1f3fd}", "\u{1f1e9}", "\u{1f1ea}", "\u{1f1eb}", "#", "\u20e3", "\u03a3", "\u03c3", "\u00df", "\u0130", "\u01c4",
  "\ufb01", "\u1e9b", "\u0344", "\u0345", "\u1fb3", "\u212b", "\u00c5", "\u0c4d", "\u0c15", "\u0d4d", "\u09cd", "\u0995", "\u1039", "\u1000", "\u2019", "\u2024", "\u00b7", "\u{e0067}", "\u{e007f}",
  "\u{1d157}", "\u{1d165}", "\u{16fe4}", "\u3099", "\u304b", "\u0b47", "\u0b3e", "\u0f71", "\u0f72", "\u0f74",
];
const letters = ["σ", "Σ", "a", "A", "ß", "ŉ", " ", ".", "'", "\u0301", "\u00ad", "ŷ", "İ", "ǅ", "ﬁ", "ʰ", "1", "ª", "Ⅷ", "ⓐ", "ᾳ", "ΐ", "-", ":", "·"];
for (let i = 0; i < 8_000; i++) {
  const s = Array.from({ length: 1 + random(12) }, () => pick(some)).join(""), t = Array.from({ length: 1 + random(8) }, () => pick(letters)).join("");
  const cut = [...clusters.segment(s)].map((x) => x.segment);
  same("clusters", s, "", joined(cut));
  const n = random(5);
  same("start", s, String(n), hexed(cut.slice(0, n).join("")));
  same("sizes", s, "", (got) => { const [a, b, c] = got.split(" "); return +a === cut.length && +b <= 2 * cut.length && (c === "true") === (s === s.normalize("NFC")); });
  change(i % 2 ? s : t);
  same("same", t, t.toUpperCase(), "yes");
  same("same", t, t + "x", "no");
}
// Long rows of marks, which a slow way of putting them in order would take for ever for, as it does in Node: so the answer is made here.
const classes = { "\u0301": 230, "\u0323": 220, "\u0327": 202, "\u0345": 240, "\u05b0": 10 };
const row = Array.from({ length: 200_000 }, () => pick(Object.keys(classes))), marks = row.join("");
same("nfd", "a" + marks, "", hexed("a" + row.sort((a, b) => classes[a] - classes[b]).join("")));
change("a" + marks.slice(0, 2000));
same("clusters", "a" + marks + "b", "", joined(["a" + marks, "b"]));
same("sizes", "\u{1f1e9}".repeat(100_001), "", "50001 100002 true".replace("100002", "100001"));

// Bytes that are no UTF-8 stay as they are.
for (const op of ["upper", "lower", "fold", "nfc", "nfkd", "title"]) same(op, Buffer.from([0xff, 0xc3, 0x28, 0xe2, 0x82, 0xf0, 0x9f, 0x98]), "", "ffc328e282f09f98");
const say = (op, a, b, want) => same(op, a, b, hexed(want));
say("title", "hello wORLD, don't ǆ ﬁne ß", "", "Hello World, Don't ǅ Fine Ss");
say("fold", "Straße ẞ ΣΊΣΥΦΟΣ İ Ꭰ ꭰ", "", "strasse ss σίσυφοσ i̇ Ꭰ Ꭰ");
say("bare", "Crème brûlée Łódź ệ 한", "", "Creme brulee Łodz e 한");
say("words", "Don't stop, 3.14! (x_1) — 日本 שלום", "", "Don't|stop|3.14|x_1|日|本|שלום|");
for (const [s, n] of [["", 0], ["abc", 3], ["日本", 4], ["e\u0301", 1], ["👩‍👩‍👧", 2], ["🇩🇪", 2], ["❤", 1], ["❤️", 2], ["한", 2], ["한", 2], ["क्षि", 2], ["a\tb", 2], ["ﬀ", 1]])
  same("sizes", s, "", (got) => +got.split(" ")[1] === n);
say("pad", "日本語", "5", "日本 ");
say("pad", "ab", "4", "ab  ");
say("pad", "👩‍👩‍👧x", "2", "👩‍👩‍👧");
say("pad", "👩‍👩‍👧x", "1", " ");
finish();
