// `std/log.vow` against `JSON.stringify` and `JSON.parse`, on names and values with every kind of character and damage.
import { bytes, finish, hex, pick, pieces, random, same } from "./peer.mjs";

const decoder = new TextDecoder("utf-8", { ignoreBOM: true });
const quoted = (s) => JSON.stringify(s).replace(/\\b/g, (m, i, t) => (/(^|[^\\])(\\\\)*$/.test(t.slice(0, i)) ? "\\u0008" : m))
  .replace(/\\f/g, (m, i, t) => (/(^|[^\\])(\\\\)*$/.test(t.slice(0, i)) ? "\\u000c" : m))
  .replace(/[\x7f-\x9f\u2028\u2029]/g, (c) => "\\u" + c.charCodeAt(0).toString(16).padStart(4, "0"));
const word = (s) => (/^[!-~]+$/.test(s) && !/["\\=]/.test(s) ? s : quoted(s));
const list = ["a", "B9", " ", "=", '"', "\\", "\\b", "\n", "\r", "\t", "\b", "\f", "\0", "\x1b[2J", "\x7f", "\x80", "\x9b", "\xa0", "é", "€", "\u2027", "\u2028", "\u2029", "\u202a", "😀", "\ufeff", "level=error"];

for (let i = 0; i < 20_000; i++) {
  const some = () => (random(4) ? pieces(random(6), list) : random(2) ? bytes(random(8)) : pieces(3, list).subarray(random(3), 5));
  const a = some(), b = some(), name = decoder.decode(a), value = decoder.decode(b), time = "1970-01-01T00:00:00.000Z";
  const line = `{"time":"${time}","level":"info","msg":${quoted(value)},${quoted(name)}:${quoted(value)}}`;
  const back = JSON.parse(line);
  if (back.msg !== value || /[\x00-\x1f\x7f-\x9f\u2028\u2029]/.test(line)) throw new Error("the line this file expects is wrong");
  same("json", a, b, hex(line));
  same("text", a, b, hex(`time=${time} level=info msg=${word(value)} ${word(name)}=${word(value)}`));
}
finish();
