// `std/uuid.vow` against the texts that Node makes and the usual regular expression.
import { randomUUID } from "node:crypto";
import { bytes, finish, hex, pick, random, same } from "./peer.mjs";

const form = /^[0-9a-f]{8}(-[0-9a-f]{4}){3}-[0-9a-f]{12}$/i;
const text = (h) => [h.slice(0, 8), h.slice(8, 12), h.slice(12, 16), h.slice(16, 20), h.slice(20)].join("-");

for (let i = 0; i < 20_000; i++) {
  const a = hex(bytes(8)), b = random(8) ? hex(bytes(8)) : a, order = a < b ? -1 : a > b ? 1 : 0;
  same("text", a, b, `${text(a + b)} ${order}`);
  let s = random(2) ? randomUUID() : text(hex(bytes(16)));
  if (random(3) === 0) s = s.toUpperCase();
  if (random(2)) { const at = random(37); s = s.slice(0, at) + pick(["", "-", "g", "0", "F", "@", "/", ":", "`", "\0", "é"]) + s.slice(at + random(3)); }
  same("read", s, "", form.test(s) ? s.toLowerCase() : "none");
}
finish();
