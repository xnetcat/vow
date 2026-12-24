// `std/url.vow` against the grammar of RFC 3986 as a regular expression, against Node's URL where both
// texts say the same, and against URLSearchParams.
import { bytes, finish, hex, pick, pieces, random, same } from "./peer.mjs";

const pct = "%[0-9A-Fa-f]{2}", un = "A-Za-z0-9\\-._~", sub = "!$&'()*+,;=";
const octet = "(?:25[0-5]|2[0-4][0-9]|1[0-9]{2}|[1-9][0-9]|[0-9])", v4 = `${octet}(?:\\.${octet}){3}`;
const h16 = "[0-9A-Fa-f]{1,4}", ls32 = `(?:${h16}:${h16}|${v4})`;
const v6 = [`(?:${h16}:){6}${ls32}`, `::(?:${h16}:){5}${ls32}`, `(?:${h16})?::(?:${h16}:){4}${ls32}`,
  `(?:(?:${h16}:){0,1}${h16})?::(?:${h16}:){3}${ls32}`, `(?:(?:${h16}:){0,2}${h16})?::(?:${h16}:){2}${ls32}`,
  `(?:(?:${h16}:){0,3}${h16})?::${h16}:${ls32}`, `(?:(?:${h16}:){0,4}${h16})?::${ls32}`,
  `(?:(?:${h16}:){0,5}${h16})?::${h16}`, `(?:(?:${h16}:){0,6}${h16})?::`].join("|");
const host = `\\[(?:${v6}|[vV][0-9A-Fa-f]+\\.[${un}${sub}:]+)\\]|(?:[${un}${sub}]|${pct})*`;
const pchar = `(?:[${un}${sub}:@]|${pct})`, noColon = `(?:[${un}${sub}@]|${pct})`;
const authority = `//(?:((?:[${un}${sub}:]|${pct})*)@)?(${host})(?::([0-9]*))?`;
const tail = `(?:\\?((?:${pchar}|[/?])*))?(?:#((?:${pchar}|[/?])*))?`;
const uri = new RegExp(`^([A-Za-z][A-Za-z0-9+\\-.]*):(?:${authority}((?:/${pchar}*)*)|(/(?:${pchar}+(?:/${pchar}*)*)?|${pchar}+(?:/${pchar}*)*|))${tail}$`);
const relative = new RegExp(`^()(?:${authority}((?:/${pchar}*)*)|(/(?:${pchar}+(?:/${pchar}*)*)?|${noColon}+(?:/${pchar}*)*|))${tail}$`);
const split = (t) => {
  const m = uri.exec(t) || relative.exec(t);
  if (!m || Number(m[4] || 0) > 65535) return null;
  const [, s, u, h, p, a, b, q, f] = m, o = (n, x) => (x === undefined ? "" : `${n}${x}|`);
  return `${s ? `s${s}|` : ""}${o("u", u)}${o("h", h)}p${p ? Number(p) : -1}|a${a ?? b}|${o("q", q)}${o("f", f)}`;
};
const latin = (t) => Buffer.from(t, "latin1");
const parse = (t) => {
  const want = split(t);
  if (want !== null) { same("parse", latin(t), "", want); same("print", latin(t), "", t.replace(/^([^/?#]*:)?(\/\/[^/?#]*?):0*([0-9]*)(?=$|[/?#])/, (_, s, a, p) => (s || "") + a + (p ? `:${p}` : /:0+$/.test(_) ? ":0" : ""))); }
  else refused.push(t);
};
const refused = [];

const words = ["a", "b1", "~", "%41", "%c3%A9", "x.y", "-", "_", "!$&'()*+,;=", ":", "@"];
const names = ["a", "example.org", "EXAMPLE.org", "1.2.3.4", "256.1.1.1", "a%20b", "", "[::1]", "[1:2:3:4:5:6:7:8]", "[::ffff:1.2.3.4]", "[1::8]",
  "[1:2:3:4:5:6:7::]", "[1:2:3:4:5:6:7:8:9]", "[::1::2]", "[12345::]", "[1:2]", "[]", "[::", "[v1.a:b]", "[v.a]", "[1:2:3:4:5:6:1.2.3.4]", "[::01.2.3.4]", "[:1:2:3:4:5:6:7]", "[1:2:3:4:5:6:7:]", "[fe80::1%25eth0]"];
const path = (n) => pieces(n, [...words, "/", "/", "/", "..", ".", "/../", "/./"]).toString();
const some = (p, f) => (random(p) ? "" : f());
const address = () => some(2, () => pick(["http:", "foo+1.2-x:", "A:", "1a:", ":", "+:", "%41:"])) +
  some(2, () => "//" + some(4, () => pieces(random(4), words.slice(0, 10)) + "@") + pick(names) + some(3, () => ":" + pick(["", "0", "80", "0080", "65535", "65536", "99999999999999999999", "8a", "-1"]))) +
  path(random(6)) + some(3, () => "?" + path(random(5)) + some(3, () => "?")) + some(3, () => "#" + path(random(5)));
for (let i = 0; i < 12000; i++) {
  let t = address();
  if (i % 3 === 0) { const b = latin(t); for (let k = random(3); k > 0 && b.length; k--) b[random(b.length)] = pick([...latin("%:/?#[]@ \\<>\"{}|^`\0\x7f"), 128, 255, random(256)]); t = b.toString("latin1"); }
  parse(t);
}
const group = () => pick(["1", "ab", "0", "FFFF", "12345", "g", "", "::", "::", "1.2.3.4", "1.2.3", "1.2.3.400"]);
for (let i = 0; i < 6000; i++) parse(`x://[${Array.from({ length: 1 + random(9) }, group).join(random(8) ? ":" : "")}]`);
for (const t of refused) same("print", latin(t), "", "bad");

// RFC 3986, 5.4.
const base = "http://a/b/c/d;p?q";
const examples = { "g:h": "g:h", g: "http://a/b/c/g", "./g": "http://a/b/c/g", "g/": "http://a/b/c/g/", "/g": "http://a/g", "//g": "http://g",
  "?y": "http://a/b/c/d;p?y", "g?y": "http://a/b/c/g?y", "#s": "http://a/b/c/d;p?q#s", "g#s": "http://a/b/c/g#s", "g?y#s": "http://a/b/c/g?y#s",
  ";x": "http://a/b/c/;x", "g;x": "http://a/b/c/g;x", "g;x?y#s": "http://a/b/c/g;x?y#s", "": "http://a/b/c/d;p?q", ".": "http://a/b/c/", "./": "http://a/b/c/",
  "..": "http://a/b/", "../": "http://a/b/", "../g": "http://a/b/g", "../..": "http://a/", "../../": "http://a/", "../../g": "http://a/g",
  "../../../g": "http://a/g", "../../../../g": "http://a/g", "/./g": "http://a/g", "/../g": "http://a/g", "g.": "http://a/b/c/g.", ".g": "http://a/b/c/.g",
  "g..": "http://a/b/c/g..", "..g": "http://a/b/c/..g", "./../g": "http://a/b/g", "./g/.": "http://a/b/c/g/", "g/./h": "http://a/b/c/g/h",
  "g/../h": "http://a/b/c/h", "g;x=1/./y": "http://a/b/c/g;x=1/y", "g;x=1/../y": "http://a/b/c/y", "g?y/./x": "http://a/b/c/g?y/./x",
  "g?y/../x": "http://a/b/c/g?y/../x", "g#s/./x": "http://a/b/c/g#s/./x", "g#s/../x": "http://a/b/c/g#s/../x", "http:g": "http:g" };
for (const [r, want] of Object.entries(examples)) same("resolve", base, r, want);

// Node, where the two texts agree: no colon in a first segment, no `'` in a query, no needless `%`.
const plain = ["a", "b1", "x.y", "%20", "-", "(", "...", "..", ".", "..", ".", "/", "/", "/", "/", "@", ".a"];
const piece = (n) => pieces(n, plain).toString();
const tails = () => some(3, () => "?" + piece(random(4))) + some(3, () => "#" + piece(random(4)));
let apart = 0;
for (let i = 0; i < 9000; i++) {
  const b = pick(["http://h.org", "HTTP://u:p@Host:80", "https://h:443", "ws://x:81", "ftp://f:21", "foo://bar:80", "https://[::1]:80"]) + pick(["", "/"]);
  const from = b + (b.endsWith("/") ? piece(random(8)).replace(/^\/+/, "") : "") + tails();
  const to = pick([() => piece(random(8)), () => "/" + piece(random(6)).replace(/^\/+/, ""), () => "//n:80/" + piece(random(5)), () => "http://z/" + piece(random(5)), () => ""])().replace(/^\/\/(?!n:80)\/*/, "/") + tails();
  // Where they differ: Node loses an empty query of the base; it takes the dots out of the path of the base
  // first, so that a last `..` is gone before the reference is put in its place (Python does it as we do); and
  // it leaves the `/.` in `http://z//.a/.`, but not in `http://z/.a/.`.
  if (/\?(#|$)/.test(from) || /\/\.\.?([?#]|$)/.test(from) || /[a-z0-9.\]/]\/\/\./.test(from + " " + to)) { apart++; continue; }
  let want = new URL(to, from).href;
  // Only the schemes that browsers know have a path at least; RFC 3986 lets every address have one.
  if (/^foo:\/\/[^/?#]*($|[?#])/.test(want)) want = want.replace(/^(foo:\/\/[^/?#]*)/, "$1/");
  same("normal", from, to, want);
}

for (let i = 0; i < 6000; i++) {
  const q = pieces(random(14), ["a", "b", "=", "=", "&", "&", "+", "%20", "%26", "%3D", "%C3%A9", "%00", "é", ";", "?", "/", "~", "*"]).toString() + some(40, () => "%2");
  const at = q.search(/%(?![0-9A-Fa-f]{2})/);
  const list = [...new URLSearchParams("?" + q)];
  const position = Buffer.byteLength(q.slice(0, Math.max(at, 0)));
  same("fields", q, "", at >= 0 ? `bad ${position}` : ["ok", ...list.map(([n, v]) => `${hex(n)}=${hex(v)}`)].join(" "));
  if (at < 0) same("query", q, "", new URLSearchParams(list).toString());
}
console.log(`${refused.length} addresses refused, ${apart} left out`);
finish();
