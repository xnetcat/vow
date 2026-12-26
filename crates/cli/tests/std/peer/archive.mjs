// `std/tar.vow` and `std/zip.vow` against readers and writers written here after the texts that describe the formats.
import zlib from "node:zlib";
import { bytes, finish, hex, pick, pieces, random, same } from "./peer.mjs";

const number = (x, k) => { const b = Buffer.alloc(k); let v = BigInt.asUintN(8 * k, BigInt(x)); for (let i = 0; i < k; i++) { b[i] = Number(v & 255n); v >>= 8n; } return b; };
const letters = "abcdefghijklmnopqrstuvwxyz0123456789-_. ä€";
const part = (n) => Array.from({ length: 1 + random(n) }, () => pick([...letters])).join("");
// A name that stays in a directory as it is written.
function name(n = 30) {
  const parts = Array.from({ length: 1 + random(4) }, () => part(n)).map((p) => (/^\.*$/.test(p) ? "x" + p : p));
  return parts.join("/");
}
const data = () => pick([() => bytes(random(5)), () => bytes(random(2000)), () => Buffer.alloc(random(5000), "to and fro "), () => Buffer.alloc(512 * random(4), 7), () => pieces(random(400), ["a", "the ", "\n"])])();
function entry() {
  const kind = pick(["file", "file", "file", "file", "directory", "link"]);
  const long = random(4) === 0;
  return {
    kind, name: long ? name(120) : name(), data: kind === "file" ? data() : Buffer.alloc(0), mode: random(4096) || 420,
    time: pick([() => random(2 ** 31), () => 0, () => 315532800 + random(2 ** 31 - 315532800)])(), target: kind === "link" ? (random(4) ? name() : name(100)) : "",
  };
}
const entries = () => Array.from({ length: random(6) }, entry);
const show = (l, end = "done") => hex(l.map((e) => `${e.kind} ${hex(e.name)} ${e.data.length} ${e.mode} ${e.time} ${hex(e.target)} ${zlib.crc32(e.data)}\n`).join("") + end);

// ----- tar -----

const field = (s, n) => { const b = Buffer.alloc(n); Buffer.from(s).copy(b, 0, 0, n); return b; };
const octal = (x, n) => field(x.toString(8).padStart(n - 1, "0"), n);
const up = (b) => Buffer.concat([b, Buffer.alloc(-b.length & 511)]);
function header(form, name, size, mode, time, type, target) {
  const large = (x, n) => { const b = Buffer.from([...number(x, n)].reverse()); b[0] |= 128; return b; };
  let first = "";
  if (form === "ustar" && Buffer.byteLength(name) > 100) {
    const b = Buffer.from(name);
    for (let i = Math.min(155, b.length - 2); i > 0; i--) if (b[i] === 47 && b.length - i - 1 <= 100) { first = b.subarray(0, i); name = b.subarray(i + 1); break; }
  }
  const h = Buffer.concat([
    field(name, 100), random(2) ? octal(mode, 8) : field(mode.toString(8).padStart(6, " ") + " ", 8), octal(1000, 8), octal(0, 8),
    form === "gnu" && random(3) === 0 ? large(size, 12) : octal(size, 12), form === "gnu" && random(3) === 0 ? large(time, 12) : octal(time, 12), Buffer.alloc(8, " "),
    Buffer.from(type), field(target, 100), form === "old" ? Buffer.alloc(8) : Buffer.from(form === "gnu" ? "ustar  \0" : "ustar\x0000"), field("kuno", 32), field("users", 32),
    Buffer.alloc(16), field(first, 155), Buffer.alloc(12),
  ]);
  let sum = 0;
  for (const x of h) sum += x;
  Buffer.from(sum.toString(8).padStart(6, "0") + "\0 ").copy(h, 148);
  return h;
}
const record = (k, v) => { const t = ` ${k}=${v}\n`, m = Buffer.byteLength(t); let n = m + 1; while (String(n).length + m !== n) n++; return n + t; };
// `ends`: the places where the archive may end without the zeros, and how many entries stand before each.
function tar(list, form, ends = []) {
  const out = [];
  ends.push([0, 0]);
  // For all entries: a remark, and sometimes a time, which counts for those without one of their own.
  let all;
  if (form === "pax" && random(2)) {
    all = random(2) ? undefined : random(2 ** 31);
    const b = Buffer.from(record("comment", "an archive") + (all === undefined ? "" : record("mtime", all)));
    out.push(header(form, "g", b.length, 420, 0, "g", ""), up(b));
  }
  if (out.length) ends.push([1024, 0]);
  for (const e of list) {
    const n = e.name + (e.kind === "directory" ? "/" : ""), long = Buffer.byteLength(n) > 100, far = Buffer.byteLength(e.target) > 100;
    const type = { file: form === "old" ? "\0" : pick(["0", "7"]), directory: form === "old" ? "\0" : "5", link: "2" }[e.kind];
    if (form === "gnu") {
      const extra = [[long, "L", n], [far, "K", e.target]];
      for (const [is, t, s] of random(2) ? extra : extra.reverse()) if (is) { const b = Buffer.from(s + "\0"); out.push(header(form, "././@LongLink", b.length, 0, 0, t, ""), up(b)); }
    }
    if (form === "pax") {
      const l = [];
      if (long || random(3) === 0) l.push(record("path", n));
      if (far) l.push(record("linkpath", e.target));
      if (all !== undefined && random(4) === 0) l.push(record("mtime", ""));
      else if (all !== undefined || random(3) === 0) l.push(record("mtime", `${e.time}.${random(1000)}`));
      if (random(5) === 0) l.push(record("size", e.data.length));
      if (random(3) === 0) l.push(record("SCHILY.dev", "a=b\nc"));
      const b = Buffer.from(l.join(""));
      if (l.length) out.push(header(form, "pax", b.length, 420, 0, "x", ""), up(b));
    }
    out.push(header(form, n, e.data.length, e.mode, e.time, type, e.target), up(e.data));
    ends.push([out.reduce((n, b) => n + b.length, 0), ends.at(-1)[1] + 1]);
  }
  return Buffer.concat([...out, Buffer.alloc(random(5) ? 1024 : 10240)]);
}
// Whether ustar has room for the names, or old tar.
const fits = (form) => (e) => {
  const n = Buffer.from(e.name + (e.kind === "directory" ? "/" : ""));
  if (Buffer.byteLength(e.target) > 100) return false;
  if (n.length <= 100) return true;
  if (form === "old") return false;
  for (let i = 1; i <= Math.min(155, n.length - 2); i++) if (n[i] === 47 && n.length - i - 1 <= 100) return true;
  return false;
};
// A strict reader of ustar with pax headers.
function untar(b) {
  const list = [], text = (i, n) => { const s = b.subarray(i, i + n), z = s.indexOf(0); return s.subarray(0, z < 0 ? n : z).toString(); }, need = (x) => { if (!x) throw new Error("tar"); };
  let i = 0, more = {};
  need(b.length % 512 === 0);
  for (;; ) {
    need(i + 1024 <= b.length);
    if (b.subarray(i, i + 512).every((x) => x === 0)) { need(i + 1024 === b.length && b.subarray(i).every((x) => x === 0)); return list; }
    const oct = (k, n) => { const s = text(i + k, n); need(/^[0-7]+$/.test(s)); return parseInt(s, 8); };
    let sum = 256; for (let k = 0; k < 512; k++) if (k < 148 || k > 155) sum += b[i + k];
    need(oct(148, 8) === sum && text(i + 257, 6) === "ustar" && b.subarray(i + 263, i + 265).toString() === "00");
    const type = String.fromCharCode(b[i + 156]), size = more.size !== undefined ? Number(more.size) : oct(124, 12), first = text(i + 345, 155);
    const e = { kind: { 0: "file", 5: "directory", 2: "link" }[type], name: more.path ?? (first ? first + "/" : "") + text(i, 100), mode: oct(100, 8), time: more.mtime !== undefined ? Number(more.mtime) : oct(136, 12), target: more.linkpath ?? text(i + 157, 100), data: b.subarray(i + 512, i + 512 + size) };
    need(e.data.length === size && b.subarray(i + 512 + size, i + 512 + size + (-size & 511)).every((x) => x === 0));
    i += 512 + size + (-size & 511);
    if (type === "x") {
      more = {};
      for (let k = 0; k < size; ) { const s = e.data.subarray(k).toString("latin1"), n = parseInt(s), t = e.data.subarray(k, k + n).toString(), m = /^\d+ ([^=]+)=([^]*)\n$/.exec(t); need(m); more[m[1]] = m[2]; k += n; }
    } else { need(e.kind); list.push(e); more = {}; }
  }
}

// ----- zip -----

function dos(t) { const d = new Date(1000 * Math.max(t, 315532800)); return ((d.getUTCFullYear() - 1980) << 25 | (d.getUTCMonth() + 1) << 21 | d.getUTCDate() << 16 | d.getUTCHours() << 11 | d.getUTCMinutes() << 5 | d.getUTCSeconds() >> 1) >>> 0; }
function packZip(list) {
  const out = [], dir = [];
  let at = 0;
  const push = (...l) => { for (const b of l) { out.push(b); at += b.length; } };
  if (random(5) === 0) push(bytes(random(50)));
  const lie = random(2) ? at : 0;
  for (const e of list) {
    const n = Buffer.from(e.name + (e.kind === "directory" ? "/" : "")), body = e.kind === "link" ? Buffer.from(e.target) : e.data, method = random(3) ? 8 : 0;
    const z = method ? zlib.deflateRawSync(body, { level: random(10) }) : body, crc = zlib.crc32(body), large = random(4) === 0, after = method && random(3) === 0;
    const time = Buffer.concat([number(0x5455, 2), number(5, 2), number(1, 1), number(e.time, 4)]);
    const size64 = Buffer.concat([number(1, 2), number(16, 2), number(after ? 0 : body.length, 8), number(after ? 0 : z.length, 8)]);
    const flags = 2048 + (after ? 8 : 0), here = at, x = Buffer.concat(random(2) ? [time, ...(large ? [size64] : [])] : [...(large ? [size64] : []), number(0x7075, 2), number(3, 2), bytes(3), time]);
    const most = 0xffffffff, s = (v) => number(large ? most : after ? 0 : v, 4);
    push(number(0x04034b50, 4), number(large ? 45 : 20, 2), number(flags, 2), number(method, 2), number(dos(e.time), 4), number(after ? 0 : crc, 4), s(z.length), s(body.length), number(n.length, 2), number(x.length, 2), n, x, z);
    if (after) push(...(random(2) ? [number(0x08074b50, 4)] : []), number(crc, 4), number(z.length, large ? 8 : 4), number(body.length, large ? 8 : 4));
    const sl = random(4) === 0, zl = random(4) === 0, al = random(4) === 0, k = 8 * (sl + zl + al);
    const cx = Buffer.concat([time, ...(k ? [number(1, 2), number(k, 2), ...(sl ? [number(body.length, 8)] : []), ...(zl ? [number(z.length, 8)] : []), ...(al ? [number(here - lie, 8)] : [])] : [])]);
    const comment = bytes(random(3) ? 0 : random(20)), mode = e.mode | { file: 0x8000, directory: 0x4000, link: 0xa000 }[e.kind];
    dir.push(Buffer.concat([number(0x02014b50, 4), number(0x0300 + 45, 2), number(45, 2), number(flags, 2), number(method, 2), number(dos(e.time), 4), number(crc, 4), number(zl ? most : z.length, 4), number(sl ? most : body.length, 4),
      number(n.length, 2), number(cx.length, 2), number(comment.length, 2), number(0, 2), number(0, 2), number(mode, 2), Buffer.alloc(0)].map((b, i) => (i === 14 ? Buffer.concat([number(0, 2), b]) : b)).concat([number(al ? most : here - lie, 4), n, cx, comment])));
  }
  const from = at - lie, d = Buffer.concat(dir), large = random(3) === 0, comment = random(3) ? Buffer.alloc(0) : bytes(random(300));
  push(d);
  if (large) push(number(0x06064b50, 4), number(44, 8), number(45, 2), number(45, 2), number(0, 8), number(list.length, 8), number(list.length, 8), number(d.length, 8), number(from, 8), number(0x07064b50, 4), number(0, 4), number(from + d.length, 8), number(1, 4));
  push(number(0x06054b50, 4), number(0, 4), number(large ? 0xffff : list.length, 2), number(large ? 0xffff : list.length, 2), number(large ? 0xffffffff : d.length, 4), number(large ? 0xffffffff : from, 4), number(comment.length, 2), comment);
  return Buffer.concat(out);
}
// A strict reader, of both the directory and what stands in front of the data.
function unzip(b) {
  const need = (x) => { if (!x) throw new Error("zip"); }, u16 = (i) => b.readUInt16LE(i), u32 = (i) => b.readUInt32LE(i), end = b.length - 22, list = [];
  need(u32(end) === 0x06054b50);
  const count = u16(end + 10), size = u32(end + 12), from = u32(end + 16);
  need(from + size === end && u16(end + 8) === count);
  let i = from, at = 0;
  for (let k = 0; k < count; k++) {
    need(u32(i) === 0x02014b50);
    const flags = u16(i + 8), method = u16(i + 10), crc = u32(i + 16), packed = u32(i + 20), full = u32(i + 24), n = u16(i + 28), x = u16(i + 30), mode = u16(i + 40), here = u32(i + 42), name = b.subarray(i + 46, i + 46 + n);
    need(here === at && u32(here) === 0x04034b50 && u16(here + 6) === flags && u16(here + 8) === method && u32(here + 10) === u32(i + 12) && u16(here + 26) === n && name.equals(b.subarray(here + 30, here + 30 + n)));
    need((flags & 2048) !== 0 && x === 9 && u16(i + 46 + n) === 0x5455);
    const body = here + 30 + n + u16(here + 28), z = b.subarray(body, body + packed), data = method ? zlib.inflateRawSync(z) : z;
    need(data.length === full && zlib.crc32(data) === crc);
    at = body + packed;
    if (flags & 8) { need(u32(here + 18) === 0xffffffff && u32(at) === 0x08074b50 && u32(at + 4) === crc && b.readBigUInt64LE(at + 8) === BigInt(packed) && b.readBigUInt64LE(at + 16) === BigInt(full)); at += 24; } else need(u32(here + 14) === crc && u32(here + 18) === packed && u32(here + 22) === full);
    const kind = { 8: "file", 4: "directory", 10: "link" }[mode >> 12];
    list.push({ kind, name: name.toString(), mode: mode & 4095, time: b.readInt32LE(i + 46 + n + 5), target: kind === "link" ? data.toString() : "", data: kind === "link" ? Buffer.alloc(0) : data });
    i += 46 + n + x + u16(i + 32);
  }
  need(i === end && at === from);
  return list;
}

// ----- The comparison -----

const slash = (e) => (e.kind === "directory" ? { ...e, name: e.name + "/" } : e);
for (let i = 0; i < 1200; i++) {
  const form = pick(["old", "ustar", "gnu", "pax"]);
  let l = entries();
  if (form === "old" || form === "ustar") l = l.filter(fits(form));
  const ends = [], b = tar(l, form, ends), want = l.map(slash);
  same("t", b, String(pick([1, 1 + random(700), 512, 1e6])), show(want));
  // Damaged ones must end, with a list or a reason.
  for (let k = 0; k < 4; k++) {
    const bad = Buffer.from(b); bad[pick([random(bad.length), random(Math.min(bad.length, 700)), 124 + random(36)])] = pick([random(256), 0, 48, 255]);
    same("t", bad, "4000", (got) => got.length > 0);
  }
  // Cut behind an entry, or behind the first zeros, it has the entries before; cut anywhere else, it ends too early.
  const at = random(3) ? random(b.length - 1023) : pick(ends)[0], [from, n] = ends.findLast((e) => e[0] <= at);
  const good = at === from || (from === ends.at(-1)[0] && at >= from + 512);
  same("t", b.subarray(0, at), String(pick([1000, 1e6])), show(want.slice(0, n), good ? "done" : "the data ends too early"));
}
const list = (l) => JSON.stringify(l.map((e) => [e.kind, e.name, e.mode, e.time, e.target, e.data.toString("latin1")]));
const reads = (read, l) => (got) => { try { return list(read(Buffer.from(got, "hex"))) === list(l); } catch { return false; } };
for (let i = 0; i < 900; i++) {
  const l = entries().map((e) => (e.kind === "link" ? { ...e, mode: 511 } : e)), b = tar(l, "pax");
  same("T", b, "", reads(untar, l.map(slash)));
  same("Z", b, String(1 + random(900)), reads(unzip, l.map(slash)));
}
for (let i = 0; i < 1200; i++) {
  const l = entries(), b = packZip(l), want = l.map((e) => slash(e.kind === "link" ? { ...e, target: "", data: Buffer.from(e.target) } : e));
  same("z", b, "", show(want));
  for (let k = 0; k < 6; k++) {
    const bad = Buffer.from(b); bad[pick([random(bad.length), bad.length - 1 - random(Math.min(bad.length, 120))])] = pick([random(256), 0, 1, 255]);
    same("z", bad, "", (got) => got.length > 0);
  }
  same("z", b.subarray(0, random(b.length)), "", (got) => got.length > 0);
  same("z", b.subarray(random(b.length)), "", (got) => got.length > 0);
}
finish();
