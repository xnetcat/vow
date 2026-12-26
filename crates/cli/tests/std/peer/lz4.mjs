// `std/lz4.vow` and `std/snappy.vow` against readers and writers written here after the texts that describe the formats.
import { bytes, finish, hex, pick, pieces, random, same } from "./peer.mjs";

// What a sequence of plain bytes and copies says, or null where a copy reaches too far.
class Out {
  constructor() { this.a = []; }
  plain(b) { for (const x of b) this.a.push(x); }
  copy(d, n) { if (d < 1 || d > this.a.length) return false; for (let i = 0; i < n; i++) this.a.push(this.a[this.a.length - d]); return true; }
}
const formats = {
  l: {
    write(parts) {
      const out = [];
      const more = (n) => { for (n -= 15; n >= 255; n -= 255) out.push(255); out.push(n); };
      parts.forEach(({ plain, d, n }) => {
        out.push(Math.min(plain.length, 15) << 4 | (n ? Math.min(n - 4, 15) : 0));
        if (plain.length >= 15) more(plain.length);
        out.push(...plain);
        if (n) { out.push(d & 255, d >> 8); if (n >= 19) more(n - 4); }
      });
      return Buffer.from(out);
    },
    // `out`: what came in the blocks before.
    read(b, out = new Out()) {
      let i = 0;
      const more = (n) => { if (n !== 15) return n; for (;;) { if (i >= b.length) return NaN; n += b[i]; if (b[i++] !== 255) return n; } };
      while (i < b.length) {
        const token = b[i++], n = more(token >> 4);
        if (!(n <= b.length - i)) return null;
        out.plain(b.subarray(i, i += n));
        if (i === b.length) return Buffer.from(out.a);
        if (i + 2 > b.length) return null;
        const d = b[i] | b[i + 1] << 8; i += 2;
        const m = more(token & 15) + 4;
        if (!(m < 1e6) || !out.copy(d, m)) return null;
      }
      return null;
    },
  },
  s: {
    write(parts, size) {
      const out = [];
      for (; size > 127; size >>>= 7) out.push(size & 127 | 128);
      out.push(size);
      for (const { plain, d, n } of parts) {
        const k = plain.length;
        if (k) {
          if (k <= 60 && random(4)) out.push(k - 1 << 2); else if (k <= 256 && random(4)) out.push(240, k - 1); else if (random(4)) out.push(244, k - 1 & 255, k - 1 >> 8);
          else if (random(2)) out.push(248, k - 1 & 255, k - 1 >> 8 & 255, 0); else out.push(252, k - 1 & 255, k - 1 >> 8 & 255, 0, 0);
          out.push(...plain);
        }
        for (let m = n; m > 0;) {
          const k = Math.min(m, 1 + random(64));
          if (k >= 4 && k <= 11 && d < 2048 && random(4)) out.push(1 | k - 4 << 2 | d >> 8 << 5, d & 255);
          else if (random(4)) out.push(2 | k - 1 << 2, d & 255, d >> 8); else out.push(3 | k - 1 << 2, d & 255, d >> 8, 0, 0);
          m -= k;
        }
      }
      return Buffer.from(out);
    },
    read(b) {
      const out = new Out();
      let i = 0, size = 0;
      for (let k = 0; ; k++) { if (i >= b.length || k > 4) return null; size += (b[i] & 127) * 2 ** (7 * k); if (b[i++] < 128) break; }
      const low = (k) => { let x = 0; for (let j = 0; j < k; j++) x += b[i + j] * 2 ** (8 * j); i += k; return x; };
      while (i < b.length) {
        const tag = b[i++], kind = tag & 3, k = tag >> 2;
        if (kind === 0) {
          const n = 1 + (k < 60 ? k : low(k - 59));
          if (!(n <= b.length - i)) return null;
          out.plain(b.subarray(i, i += n));
        } else {
          const n = kind === 1 ? 4 + (k & 7) : k + 1, d = kind === 1 ? 256 * (tag >> 5) + low(1) : low(kind === 2 ? 2 : 4);
          if (i > b.length || !out.copy(d, n)) return null;
        }
        if (out.a.length > size) return null;
      }
      return out.a.length === size ? Buffer.from(out.a) : null;
    },
  },
};

// Checksums, bit by bit and word by word.
function crc32c(b) { let c = ~0; for (const x of b) { c ^= x; for (let k = 0; k < 8; k++) c = c >>> 1 ^ (c & 1 ? 0x82f63b78 : 0); } return ~c >>> 0; }
const [P1, P2, P3, P4, P5] = [0x9e3779b1, 0x85ebca77, 0xc2b2ae3d, 0x27d4eb2f, 0x165667b1];
const left = (x, n) => x << n | x >>> 32 - n, times = Math.imul;
function xxh32(b) {
  let i = 0, h = P5;
  if (b.length >= 16) {
    const v = [P1 + P2, P2, 0, -P1].map((x) => x | 0);
    for (; i + 16 <= b.length; i += 16) for (let k = 0; k < 4; k++) v[k] = times(left(v[k] + times(b.readInt32LE(i + 4 * k), P2) | 0, 13), P1);
    h = left(v[0], 1) + left(v[1], 7) + left(v[2], 12) + left(v[3], 18);
  }
  h = h + b.length | 0;
  for (; i + 4 <= b.length; i += 4) h = times(left(h + times(b.readInt32LE(i), P3) | 0, 17), P4);
  for (; i < b.length; i++) h = times(left(h + times(b[i], P5) | 0, 11), P1);
  h = times(h ^ h >>> 15, P2); h = times(h ^ h >>> 13, P3);
  return (h ^ h >>> 16) >>> 0;
}
if (xxh32(Buffer.from("")) !== 0x02cc5d05 || crc32c(Buffer.from("123456789")) !== 0xe3069283) throw new Error("the reference itself is wrong");
const four = (x) => { const b = Buffer.alloc(4); b.writeUInt32LE(x >>> 0); return b; };

// Text that repeats, noise, long runs, and pieces of source code.
const source = Buffer.from(Object.values(formats).map((f) => f.read + "" + f.write).join("") + crc32c + xxh32);
function some(n) {
  const kind = random(6);
  if (kind === 0) return bytes(n);
  if (kind === 1) return Buffer.alloc(n, random(256));
  if (kind === 2) { const p = bytes(1 + random(40)); return Buffer.alloc(n, p); }
  if (kind === 3) { const at = random(source.length); return Buffer.concat([source.subarray(at), source, source, source, source]).subarray(0, n); }
  return pieces(n, ["a", "ab", " the ", "\n", "0123456789abcdef", "\0\0\0\0\0\0\0\0", source.subarray(0, 100)]).subarray(0, n);
}
// Random parts with copies that are allowed, and what they give.
function parts(count) {
  const out = new Out(), list = [];
  for (let i = 0; i < count; i++) {
    const last = i === count - 1, plain = bytes(pick([0, 0, 1, 3, 14, 15, 16, 40, 61, 270, 300]) || (i ? 0 : 1));
    out.plain(plain);
    const d = Math.min(1 + random(pick([1, 2, 8, 16, 33, 500, 65535])), out.a.length), n = last ? 0 : 4 + random(pick([4, 14, 16, 40, 300]));
    if (n) out.copy(d, n);
    list.push({ plain, d, n });
  }
  return [list, Buffer.from(out.a)];
}
// What is refused must not come out as a text; the reasons differ.
const refused = (got) => /[^0-9a-f]/.test(got);
const unpacked = (f, b, most = 1e6) => { const s = formats[f].read(b); return s ? s.length <= most ? hex(s) : (got) => got === "long" : refused; };

for (const f of ["l", "s"]) {
  const { read, write } = formats[f];
  const packs = (s) => (got) => { const b = read(Buffer.from(got, "hex")); return b !== null && b.equals(s); };
  for (let i = 0; i < 700; i++) {
    const [list, s] = parts(1 + random(12)), b = write(list, s.length);
    if (!read(b)?.equals(s)) throw new Error("the reference does not read what it wrote");
    same(f + "u", b, "1000000", hex(s));
    same(f + "u", b, String(Math.max(0, s.length - 1)), s.length ? (got) => got === "long" : "");
    same(f + "u", b, String(s.length), hex(s));
    const cut = b.subarray(0, random(b.length));
    same(f + "u", cut, "1000000", unpacked(f, cut));
    const hit = Buffer.from(b);
    for (let k = random(3); k >= 0; k--) hit[random(hit.length)] = random(256);
    same(f + "u", hit, "1000000", unpacked(f, hit));
    const noise = bytes(random(40));
    same(f + "u", noise, "1000000", unpacked(f, noise));
  }
  for (let i = 0; i < 400; i++) { const s = some(random(pick([1, 20, 100, 5000]))); same(f + "p", s, "", packs(s)); }
  for (const n of [65535, 65536, 65537, 140_000]) { const s = some(n); same(f + "p", s, "", packs(s)); }
}

// Frames. One of LZ4: blocks that may refer to those before, checksums of blocks and of everything, sizes, frames to skip.
function lz4_frame(list, { linked, block_sum, sum, size }) {
  const all = Buffer.concat(list.map((x) => x.s));
  const head = Buffer.from([64 | (linked ? 0 : 32) | (block_sum ? 16 : 0) | (size ? 8 : 0) | (sum ? 4 : 0), 0x40, ...(size ? [...four(all.length), 0, 0, 0, 0] : [])]);
  const out = [Buffer.from([0x04, 0x22, 0x4d, 0x18]), head, Buffer.from([xxh32(head) >>> 8 & 255])];
  for (const { b, plain } of list) { out.push(four(plain ? b.length + 2 ** 31 : b.length), b); if (block_sum) out.push(four(xxh32(b))); }
  out.push(four(0));
  if (sum) out.push(four(xxh32(all)));
  return [Buffer.concat(out), all];
}
const skipped = () => { const b = bytes(random(30)); return Buffer.concat([Buffer.from([0x50 + random(16), 0x2a, 0x4d, 0x18]), four(b.length), b]); };
const chunk = (kind, b) => Buffer.concat([Buffer.from([kind, b.length & 255, b.length >> 8 & 255, b.length >> 16]), b]);
const mask = (c) => (c >>> 15 | c << 17) + 0xa282ead8;
const files = {
  l() {
    const out = [], all = [];
    for (let k = random(3); k >= 0; k--) {
      const list = Array.from({ length: random(4) }, () => { const [p, s] = parts(1 + random(6)); return random(3) ? { s, b: formats.l.write(p) } : { s, b: s, plain: true }; });
      const [b, s] = lz4_frame(list, { linked: random(2), block_sum: random(2), sum: random(2), size: random(2) });
      if (random(3) === 0) out.push(skipped());
      out.push(b); all.push(s);
    }
    return [Buffer.concat(out), Buffer.concat(all)];
  },
  s() {
    const out = [chunk(255, Buffer.from("sNaPpY"))], all = [];
    for (let k = random(5); k > 0; k--) {
      const [p, s] = parts(1 + random(6)), packed = random(3);
      out.push(chunk(packed ? 0 : 1, Buffer.concat([four(mask(crc32c(s))), packed ? formats.s.write(p, s.length) : s]))); all.push(s);
      if (random(3) === 0) out.push(chunk(128 + random(127), bytes(random(30))));
      if (random(5) === 0) out.push(out[0]);
    }
    return [Buffer.concat(out), Buffer.concat(all)];
  },
};
for (const f of ["l", "s"]) {
  for (let i = 0; i < 300; i++) {
    const [b, s] = files[f]();
    same(f + "U", b, "1000000", hex(s));
    same(f + "s", b, String(pick([1, 2, 7, 100, 5000])), hex(s));
    if (s.length) same(f + "U", b, String(s.length - 1), "long");
    // A changed byte in the text is found by a checksum or changes nothing that matters.
    if (f === "s") {
      const hit = Buffer.from(b), at = random(b.length);
      hit[at] ^= 1 << random(8);
      same(f + "U", hit, "1000000", (got) => got === hex(s) || refused(got));
      same(f + "s", hit, "3", (got) => got === hex(s) || refused(got));
    }
    const cut = b.subarray(0, random(b.length));
    for (const op of ["U", "s"]) same(f + op, cut, "1000000", (got) => refused(got) || hex(s).startsWith(got));
    same(f + "s", bytes(random(20)), "4", f === "l" ? (got) => refused(got) || got === "" : (got) => refused(got) || got === "");
  }
  for (let i = 0; i < 60; i++) {
    const s = some(random(pick([1, 30, 2000, 100_000])));
    const right = f === "s" ? read_snappy(s) : read_lz4(s);
    same(f + "P", s, "", right);
    same(f + "S", s, String(pick([1, 100, 65536, 70_000]) + (s.length > 5000 ? 50 : 0)), right);
  }
}
function read_snappy(s) {
  return (got) => {
    const b = Buffer.from(got, "hex"), all = [];
    if (hex(b.subarray(0, 10)) !== "ff060000" + hex("sNaPpY")) return false;
    for (let i = 10; i < b.length;) {
      if (i + 8 > b.length || b[i] > 1) return false;
      const n = b.readUInt32LE(i) >>> 8;
      if (n < 4 || i + 4 + n > b.length) return false;
      const body = b.subarray(i + 8, i + 4 + n), t = b[i] ? body : formats.s.read(body);
      if (!t || t.length > 65536 || b.readUInt32LE(i + 4) !== mask(crc32c(t)) >>> 0) return false;
      all.push(t); i += 4 + n;
    }
    return Buffer.concat(all).equals(s);
  };
}
// The reader itself: another kind of chunk, and one that claims more than there is.
{
  const s = Buffer.from("a"), b = Buffer.concat([Buffer.from("ff060000734e6150705901050000", "hex"), Buffer.alloc(4), s]);
  b.writeUInt32LE(mask(crc32c(s)) >>> 0, 14);
  const kind = Buffer.from(b), long = Buffer.from(b);
  kind[10] = 2; long.fill(255, 11, 14);
  const read = read_snappy(s);
  if (!read(hex(b)) || read(hex(kind)) || read(hex(long))) throw new Error("the reader for snappy is wrong");
}
// The blocks are linked, so each is read with what came before.
function read_lz4(s) {
  return (got) => {
    const b = Buffer.from(got, "hex");
    if (hex(b.subarray(0, 6)) !== "04224d184450" || b[6] !== (xxh32(b.subarray(4, 6)) >>> 8 & 255)) return false;
    const out = new Out();
    let i = 7;
    for (;;) {
      if (i + 4 > b.length) return false;
      const n = b.readUInt32LE(i); i += 4;
      if (!n) break;
      if (i + (n & 0x7fffffff) > b.length) return false;
      const body = b.subarray(i, i + (n & 0x7fffffff)); i += body.length;
      if (n >= 2 ** 31) out.plain(body);
      else if (!formats.l.read(body, out)) return false;
    }
    return i + 4 === b.length && b.readUInt32LE(i) === xxh32(s) && Buffer.from(out.a).equals(s);
  };
}
finish();
