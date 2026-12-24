// `std/encoding.vow` against Node: Buffer, encodeURIComponent, URLSearchParams and TextDecoder.
import { bytes, finish, hex, pick, pieces, random, same } from "./peer.mjs";

const ok = (b) => hex(b);
// The first place at which `good(prefix)` cannot go on: where the decoder has to point.
const base64Bad = (text, web, pad) => {
  const set = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789" + (web ? "-_" : "+/");
  let body = text, n = text.length;
  if (pad && n % 4 === 0) body = text.replace(/={1,2}$/, "");
  for (let i = 0; i < body.length; i++) if (!set.includes(body[i])) return i;
  if (body.length % 4 === 1) return body.length;
  const last = set.indexOf(body[body.length - 1]);
  if (body.length % 4 === 2 && last % 16) return body.length - 1;
  if (body.length % 4 === 3 && last % 4) return body.length - 1;
  return pad && n % 4 ? n : -1;
};
const unbase64 = (text, web, pad) => {
  const at = base64Bad(text, web, pad);
  return at < 0 ? ok(Buffer.from(text, web ? "base64url" : "base64")) : `bad ${at}`;
};
const unhex = (text) => {
  const at = text.search(/[^0-9a-fA-F]/);
  return at >= 0 ? `bad ${at}` : text.length % 2 ? `bad ${text.length}` : ok(Buffer.from(text, "hex"));
};
const unpercent = (text, plus) => {
  const at = text.search(/%(?![0-9a-fA-F]{2})/);
  if (at >= 0) return `bad ${at}`;
  if (plus) text = text.replaceAll("+", " ");
  return ok(Buffer.from(text.replace(/%(..)/g, (_, d) => String.fromCharCode(parseInt(d, 16))), "latin1"));
};
const percent = (b, keep) => [...b].map((c) => /[A-Za-z0-9\-._~]/.test(String.fromCharCode(c)) || (c < 128 && keep.includes(String.fromCharCode(c)))
  ? String.fromCharCode(c) : "%" + c.toString(16).toUpperCase().padStart(2, "0")).join("");
const damaged = (text) => {
  const b = Buffer.from(text, "latin1");
  for (let i = random(3); i > 0 && b.length; i--) b[random(b.length)] = pick([61, 43, 45, 47, 95, 37, 32, 10, 64, 91, 96, 123, 58, 0, 255, 128, random(256)]);
  return (random(4) ? b : b.subarray(0, random(b.length + 1))).toString("latin1");
};
const utf8 = new TextDecoder("utf-8", { ignoreBOM: true });
const strict = new TextDecoder("utf-8", { ignoreBOM: true, fatal: true });
const valid = (b) => { try { strict.decode(b); return true; } catch { return false; } };
// The longest valid beginning.
const end = (b) => { for (let i = b.length; ; i--) if (valid(b.subarray(0, i))) return i; };
const latin = (t) => Buffer.from(t, "latin1");

for (let i = 0; i < 3000; i++) {
  const a = bytes(random(i % 10 ? 70 : 400));
  same("hex", a, "", a.toString("hex"));
  same("base64", a, "", a.toString("base64"));
  same("base64url", a, "", a.toString("base64url"));
  for (const t of [a.toString("hex"), a.toString("hex").toUpperCase()]) { const d = damaged(t); same("unhex", latin(d), "", unhex(d)); }
  for (const t of [a.toString("base64"), a.toString("base64"), a.toString("base64url")]) {
    const d = damaged(t);
    same("unbase64", latin(d), "", unbase64(d, false, true));
    same("unbase64url", latin(d), "", unbase64(d, true, false));
    same("unbase64url=", latin(d), "", unbase64(d, true, true));
  }
  const keep = pick(["", "/", "/:@!$&'()*+,;=", "é~A"]);
  same("percent", a, keep, percent(a, Buffer.from(keep).toString("latin1")));
  const d = damaged(percent(a, ""));
  same("unpercent", latin(d), "", unpercent(d, false));
  same("unform", latin(d), "", unpercent(d, true));
  const words = pieces(random(30), ["a", " ", "é", "€", "😀", "~", "*", "+", "%", "&", "=", "\n", "\0", "Zz9"]);
  same("form", words, "", new URLSearchParams([["", words.toString()]]).toString().slice(1));
  same("percent", words, "!*'()", encodeURIComponent(words.toString()));
  const mixed = pieces(random(24), ["abcdefgh", "a", "é", "€", "😀", "\u07ff", "\u0800", "\uffff", "\u{10ffff}", [0x80], [0xc0, 0x80], [0xc3],
    [0xe2, 0x82], [0xe0, 0x9f, 0xbf], [0xed, 0xa0, 0x80], [0xf0, 0x9f, 0x98], [0xf0, 0x8f, 0xbf, 0xbf], [0xf4, 0x90, 0x80, 0x80], [0xf5], [0xff]]);
  for (const b of [mixed, a, words]) {
    const text = utf8.decode(b), codes = [...text].map((c) => c.codePointAt(0));
    same("utf8", b, "", String(end(b)));
    same("repaired", b, "", hex(text));
    same("chars", b, "", [codes.length, ...codes].join(" "));
  }
}
finish();
