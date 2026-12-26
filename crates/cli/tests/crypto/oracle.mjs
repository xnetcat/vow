// `node oracle.mjs GROUP COUNT SEED` prints questions for `tool.vow` with the answers of Node's crypto
// module (OpenSSL) or of BigInts: `QUESTION<tab>ANSWER` on each line. The same seed gives the same
// questions, except for signatures with random numbers in them.
import crypto from "node:crypto";
import * as mlkem from "./mlkem.mjs";

const [group, count, seed] = process.argv.slice(2);
let state = BigInt(seed ?? 1);
const next = () => {
  state = (state + 0x9e3779b97f4a7c15n) & 0xffffffffffffffffn;
  let z = state;
  z = ((z ^ (z >> 30n)) * 0xbf58476d1ce4e5b9n) & 0xffffffffffffffffn;
  z = ((z ^ (z >> 27n)) * 0x94d049bb133111ebn) & 0xffffffffffffffffn;
  return z ^ (z >> 31n);
};
const below = (n) => Number(next() % BigInt(n));
const pick = (list) => list[below(list.length)];
const bytes = (n) => Buffer.from(Array.from({ length: n }, () => below(256)));
// Random bytes, or all the same: 0 and 255 are the extremes of every number.
const some = (n) => (below(4) === 0 ? Buffer.alloc(n, pick([0, 255])) : bytes(n));
const hex = (b) => (b.length ? Buffer.from(b).toString("hex") : "-");
const num = (b) => BigInt("0x" + (Buffer.from(b).toString("hex") || "0"));
const big = (x, n) => Buffer.from(x.toString(16).padStart(2 * n, "0"), "hex");
const lines = [];
const ask = (answer, ...words) =>
  lines.push(words.map((w) => (typeof w === "object" ? hex(w) : w)).join(" ") + "\t" + (typeof answer === "object" ? hex(answer) : answer));
const flip = (b) => { const r = Buffer.from(b); r[below(r.length)] ^= 1 << below(8); return r; };
const kinds = [256, 384, 512];
// Lengths around the borders of blocks.
const border = () => pick([0, 1, 3, 15, 16, 17, 31, 32, 33, 47, 48, 55, 56, 57, 63, 64, 65, 111, 112, 113, 119, 120, 127, 128, 129, 191, 192, 255, 256, 257, below(700)]);
const power = (a, e, m) => {
  let r = 1n % m;
  for (a %= m; e > 0n; e >>= 1n) { if (e & 1n) r = (r * a) % m; a = (a * a) % m; }
  return r;
};

const groups = {
  sha(i) {
    const kind = pick(kinds);
    const s = some(i < 300 ? i : border());
    ask(crypto.createHash("sha" + kind).update(s).digest(), "sha", kind, s);
  },
  hmac() {
    const kind = pick(kinds);
    const [key, s, info] = [some(border()), some(border()), some(border() % 150)];
    const mac = crypto.createHmac("sha" + kind, key).update(s).digest();
    ask(mac, "hmac", kind, key, s);
    ask(mac, "hkdf-extract", kind, key, s);
    const len = pick([1, 12, 16, 32, 48, 64, 65, 200, 255 * (kind / 8)]);
    // Node's function extracts first: what it then expands is the key for ours.
    const salt = some(kind / 8);
    const prk = crypto.createHmac("sha" + kind, salt).update(s).digest();
    ask(Buffer.from(crypto.hkdfSync("sha" + kind, s, salt, info, len)), "hkdf-expand", kind, prk, info, len);
  },
  chacha(i) {
    const [key, nonce, ad] = [some(32), some(12), some(border() % 80)];
    const s = some(i < 330 ? i : pick([511, 512, 1023, 1024, 1025, 1919, 1920, 1921, 1983, 1984, 1985, 2047, 2048, 2049, 5000, 16385]));
    const c = crypto.createCipheriv("chacha20-poly1305", key, nonce, { authTagLength: 16 });
    c.setAAD(ad);
    const sealed = Buffer.concat([c.update(s), c.final(), c.getAuthTag()]);
    ask(sealed, "chacha-seal", key, nonce, ad, s);
    ask(s, "chacha-open", key, nonce, ad, sealed);
    ask("forged", "chacha-open", key, nonce, ad, flip(sealed));
    ask("forged", "chacha-open", key, flip(nonce), ad, sealed);
    if (ad.length) ask("forged", "chacha-open", key, nonce, flip(ad), sealed);
  },
  gcm(i) {
    const size = pick([16, 32]), suite = size === 16 ? 4865 : 4866;
    const [key, nonce, ad] = [some(size), some(12), some(border() % 80)];
    // Up to 64 blocks of 16 bytes are made at once, one of them for the tag.
    const s = some(i < 330 ? i : pick([495, 496, 497, 751, 752, 753, 767, 768, 769, 1007, 1008, 1009, 1023, 1024, 1025, 1777, 2031, 2032, 2033, 2048, 5000, 16385]));
    const c = crypto.createCipheriv(`aes-${8 * size}-gcm`, key, nonce);
    c.setAAD(ad);
    const sealed = Buffer.concat([c.update(s), c.final(), c.getAuthTag()]);
    ask(sealed, "aead-seal", suite, key, nonce, ad, s);
    ask(s, "aead-open", suite, key, nonce, ad, sealed);
    // Without the instructions that not every processor has.
    ask(sealed, "aead-seal", suite + 10000, key, nonce, ad, s);
    ask(s, "aead-open", suite + 10000, key, nonce, ad, sealed);
    ask("forged", "aead-open", suite + 10000, key, nonce, ad, flip(sealed));
    ask("forged", "aead-open", suite, key, nonce, ad, flip(sealed));
    ask("forged", "aead-open", suite, key, flip(nonce), ad, sealed);
    if (ad.length) ask("forged", "aead-open", suite, key, nonce, flip(ad), sealed);
  },
  // Products, squares, inverses modulo 2^255 - 19 of numbers whose five parts are as great as they get.
  f25519() {
    const p = (1n << 255n) - 19n, m = (1n << 51n) - 1n;
    const part = () => pick([() => next() & m, () => next() >> 11n, () => pick([0n, 1n, m, m - 1n, m - 18n, m - 19n, m + 8192n, (1n << 53n) - 1n])])();
    const number = () => Array.from({ length: 5 }, part);
    const value = (l) => l.reduce((r, x, i) => r + (x << BigInt(51 * i)), 0n);
    const words = (l) => Buffer.concat(l.map((x) => big(x, 8).reverse()));
    const [x, y] = [number(), number()];
    const [a, b] = [value(x), value(y)];
    const out = (v) => big(((v % p) + p) % p, 32).reverse();
    ask(Buffer.concat([out(a * b), out(a * a), out(b * b + 121665n * a), out(power(a * b, p - 2n, p) * (a * a - b * b))]), "f25519", words(x), words(y));
  },
  x25519() {
    const pkcs = Buffer.from("302e020100300506032b656e04220420", "hex"), spki = Buffer.from("302a300506032b656e032100", "hex");
    const k = some(32);
    const u = pick([bytes(32), Buffer.concat([Buffer.from([below(20)]), Buffer.alloc(31)]), Buffer.concat([Buffer.from([0xed + below(19)]), Buffer.alloc(30, 255), Buffer.from([127 + 128 * below(2)])])]);
    const secret = crypto.createPrivateKey({ key: Buffer.concat([pkcs, k]), format: "der", type: "pkcs8" });
    ask(crypto.createPublicKey(secret).export({ format: "der", type: "spki" }).subarray(12), "x25519-public", k);
    let answer = "refused";
    try { answer = crypto.diffieHellman({ privateKey: secret, publicKey: crypto.createPublicKey({ key: Buffer.concat([spki, u]), format: "der", type: "spki" }) }); } catch {}
    ask(answer, "x25519", k, u);
    ask("refused", "x25519", k, u.subarray(0, below(32)));
  },
  ed25519() {
    const pkcs = Buffer.from("302e020100300506032b657004220420", "hex"), spki = Buffer.from("302a300506032b6570032100", "hex");
    const seed = some(32), s = some(border());
    const secret = crypto.createPrivateKey({ key: Buffer.concat([pkcs, seed]), format: "der", type: "pkcs8" });
    const public_ = crypto.createPublicKey(secret).export({ format: "der", type: "spki" }).subarray(12);
    const sig = crypto.sign(null, s, secret);
    ask(Buffer.concat([public_, sig]), "ed-sign", seed, s);
    ask("bad key", "ed-sign", bytes(pick([0, 31, 33, 64])), s);
    ask("good", "ed-verify", public_, s, sig);
    const check = (key, text, sig) => {
      let good = false;
      try { good = crypto.verify(null, text, crypto.createPublicKey({ key: Buffer.concat([spki, key]), format: "der", type: "spki" }), sig); } catch {}
      return good ? "good" : "bad";
    };
    for (const [k, t, g] of [[flip(public_), s, sig], [public_, Buffer.concat([s, Buffer.from([0])]), sig], [public_, s, flip(sig)], [bytes(32), s, sig], [public_, s, sig.subarray(0, below(64))], [public_, s, Buffer.concat([sig, Buffer.from([0])])]])
      ask(check(k, t, g), "ed-verify", k, t, g);
    // The same number plus the order of the group, as often as it fits.
    const order = 2n ** 252n + 27742317777372353535851937790883648493n;
    for (let n = num(Buffer.from(sig.subarray(32)).reverse()) + order; n < 2n ** 256n; n += order)
      ask("bad", "ed-verify", public_, s, Buffer.concat([sig.subarray(0, 32), big(n, 32).reverse()]));
    // Points of small order, y = 0, 1, -1 and what is not below the prime: they are only good for what they have signed.
    const small = pick(["00".repeat(32), "01" + "00".repeat(31), "ec" + "ff".repeat(30) + "7f", "26e8958fc2b227b045c3f489f2ef98f0d5dfac05d3c63339b13802886d53fc05", "c7176a703d4dd84fba3c0b760d10670f2a2053fa2c39ccc64ec7fd7792ac037a"]);
    ask(check(Buffer.from(small, "hex"), s, sig), "ed-verify", Buffer.from(small, "hex"), s, sig);
    for (const twice of ["ed" + "ff".repeat(30) + "7f", "ee" + "ff".repeat(30) + "7f", "01" + "00".repeat(30) + "80", "ec" + "ff".repeat(31)])
      ask("bad", "ed-verify", Buffer.from(twice, "hex"), s, Buffer.concat([Buffer.from("01" + "00".repeat(31), "hex"), Buffer.alloc(32)]));
  },
  sha3(i) {
    const s = some(i < 410 ? i : border()), kind = pick([256, 512]), strength = pick([128, 256]), n = pick([0, 1, 31, 32, 135, 136, 137, 167, 168, 169, below(700)]);
    ask(crypto.createHash("sha3-" + kind).update(s).digest(), "sha3", kind, s);
    ask(n ? crypto.createHash("shake" + strength, { outputLength: n }).update(s).digest() : Buffer.alloc(0), "shake", strength, s, n);
  },
  mlkem() {
    const [d, z, m] = [some(32), some(32), some(32)];
    const { public_, secret } = mlkem.keys(d, z);
    const { key, sealed } = mlkem.seal(public_, m);
    ask(Buffer.concat([public_, secret]), "mlkem-keys", d, z);
    ask(Buffer.concat([key, sealed]), "mlkem-seal", public_, m);
    ask(key, "mlkem-open", secret, sealed);
    // Another key, and not a word about it.
    for (const other of [flip(sealed), some(1088)]) ask(mlkem.open(secret, other), "mlkem-open", secret, other);
    for (const bad of [public_.subarray(0, below(1184)), Buffer.concat([public_, Buffer.alloc(1)]), Buffer.alloc(0)]) ask("refused", "mlkem-seal", bad, m);
    for (const bad of [sealed.subarray(0, below(1088)), Buffer.concat([sealed, Buffer.alloc(1)])]) ask("refused", "mlkem-open", secret, bad);
    // A number that is 3329 or more.
    const large = Buffer.from(public_), at = 3 * below(384), x = 3329 + below(767);
    if (below(2)) { large[at] = x & 255; large[at + 1] = (large[at + 1] & 240) | (x >> 8); } else { large[at + 1] = (large[at + 1] & 15) | ((x & 15) << 4); large[at + 2] = x >> 4; }
    ask("refused", "mlkem-seal", large, m);
  },
  // Powers modulo odd numbers of all sizes, those next to a power of 2 included.
  power(i) {
    const bits = i % 40 === 0 ? pick([3072, 4095, 4096]) : pick([8, 50, 51, 52, 53, 64, 103, 104, 105, 256, 384, 521, 1024, 2048]);
    const top = 1n << BigInt(bits - 1);
    const size = Math.ceil(bits / 8);
    const m = pick([() => (num(bytes(size)) % top) | top | 1n, () => 2n * top - pick([1n, 3n, 5n]), () => top + pick([1n, 3n])])();
    const a = pick([() => num(bytes(size)) % m, () => m - 1n, () => pick([0n, 1n, 2n])])();
    const e = pick([Buffer.from([1, 0, 1]), Buffer.alloc(0), some(8), some(bits < 600 ? size : 3)]);
    ask(big(power(a, num(e), m), size + (i % 3)), pick(["power", "secret-power"]), big(m, size + (i % 3)), big(a, size), e);
  },
  ecdsa(i) {
    const [bits, name, order] = pick([
      [256, "prime256v1", 0xffffffff00000000ffffffffffffffffbce6faada7179e84f3b9cac2fc632551n],
      [384, "secp384r1", 0xffffffffffffffffffffffffffffffffffffffffffffffffc7634d81f4372ddf581a0db248b0a77aecec196accc52973n],
    ]);
    const size = bits / 8;
    const d = pick([() => (num(bytes(size)) % (order - 1n)) + 1n, () => pick([1n, 2n, 3n, 15n, 16n, 17n, order - 1n, order - 2n])])();
    const pair = crypto.createECDH(name);
    pair.setPrivateKey(big(d, size));
    const point = pair.getPublicKey();
    ask(point, "ecdsa-public", bits, big(d, size));
    const part = (from) => point.subarray(1 + from * size, 1 + (from + 1) * size).toString("base64url");
    const key = crypto.createPrivateKey({ format: "jwk", key: { kty: "EC", crv: "P-" + bits, d: big(d, size).toString("base64url"), x: part(0), y: part(1) } });
    // Node hashes what it signs, so the tool is given the hash.
    const kind = pick(kinds);
    const text = some(border());
    const hash = crypto.createHash("sha" + kind).update(text).digest();
    const sig = crypto.sign("sha" + kind, text, { key, dsaEncoding: "ieee-p1363" });
    ask("good", "ecdsa-verify", bits, point, hash, sig);
    ask("bad", "ecdsa-verify", bits, point, flip(hash.subarray(0, size)), sig);
    ask("bad", "ecdsa-verify", bits, point, hash, flip(sig));
    ask("bad", "ecdsa-verify", bits, flip(point), hash, sig);
    const [r, s] = [num(sig.subarray(0, size)), num(sig.subarray(size))];
    // The other signature with the same r is good as well, and nothing is outside 1 to n - 1.
    ask("good", "ecdsa-verify", bits, point, hash, Buffer.concat([big(r, size), big(order - s, size)]));
    const wrong = pick([[0n, s], [r, 0n], [order, s], [r, order], [r, (1n << BigInt(bits)) - 1n]]);
    ask("bad", "ecdsa-verify", bits, point, hash, Buffer.concat(wrong.map((x) => big(x, size))));
    ask("bad", "ecdsa-verify", bits, point.subarray(0, below(2 * size + 1)), hash, sig);
    if (i % 20 === 0) for (const x of [0n, order, (1n << BigInt(bits)) - 1n]) ask("bad key", "ecdsa-public", bits, big(x, size));
  },
  base64() {
    const s = bytes(below(100));
    let t = s.toString("base64");
    ask(s, "base64", Buffer.from(t));
    ask(s, "base64", Buffer.from(t.replace(/.{1,7}/g, (l) => l + pick(["\n", "\r\n", " ", ""]))));
    // Without the filling, with one character of another kind, with more behind the end.
    if (t.endsWith("=")) ask("bad", "base64", Buffer.from(t.slice(0, -1)));
    if (t.endsWith("=")) ask("bad", "base64", Buffer.from(t + "AAAA"));
    if (t.length) {
      const at = below(t.length);
      ask("bad", "base64", Buffer.from(t.slice(0, at) + pick(["-", "_", "\x00", "\xff", "@", "[", "`", "{", ":", ",", "."]) + t.slice(at + 1), "latin1"));
    }
    // Bits that nothing is made of have to be 0.
    if (t.endsWith("==")) ask("bad", "base64", Buffer.from(t.slice(0, -3) + "B=="));
    else if (t.endsWith("=")) ask("bad", "base64", Buffer.from(t.slice(0, -2) + "B="));
  },
  signature() {
    const size = pick([32, 48]);
    const short = () => { const b = bytes(size); b.fill(0, 0, pick([0, 0, 1, 2, size - 1])); return b; };
    const [r, s] = [short(), short()];
    const integer = (b) => { let i = 0; while (i < b.length - 1 && b[i] === 0) i++; b = b.subarray(i); if (b[0] > 127) b = Buffer.concat([Buffer.alloc(1), b]); return Buffer.concat([Buffer.from([2, b.length]), b]); };
    const seq = (...l) => { const b = Buffer.concat(l); return Buffer.concat([Buffer.from([48, b.length]), b]); };
    const good = seq(integer(r), integer(s));
    ask(hex(Buffer.concat([r, s])) + " " + hex(good), "signature", size, good);
    // Cut off, with more behind it, with needless zeros, a long form of a short length, negative.
    const wrong = [good.subarray(0, below(good.length)), Buffer.concat([good, Buffer.alloc(1)]), seq(integer(r), integer(s), Buffer.alloc(2)),
      seq(Buffer.concat([Buffer.from([2, size + 2, 0, 0]), r]), integer(s)), Buffer.concat([Buffer.from([48, 129, good.length - 2]), good.subarray(2)]),
      seq(integer(r), Buffer.from([2, 1, 255])), seq(integer(r), Buffer.from([2, 0])), seq(integer(r)), seq(integer(Buffer.concat([Buffer.from([1]), r])), integer(s))];
    // (The answer is of an empty signature.)
    ask("- 300402000200", "signature", size, pick(wrong));
  },
  time() {
    const t = below(2 ** 31) * 2 - 2 ** 31 + below(2) + (below(3) === 0 ? 2 ** 32 : 0);
    const iso = new Date(t * 1000).toISOString().replace(/[-:T]|\.000/g, "");
    ask(String(t), "time", 24, Buffer.from(iso));
    const year = Number(iso.slice(0, 4));
    if (year >= 1950 && year < 2050) ask(String(t), "time", 23, Buffer.from(iso.slice(2)));
    const bad = pick([iso.slice(0, -1), iso + "Z", iso.slice(0, 4) + "13" + iso.slice(6), iso.slice(0, 6) + "00" + iso.slice(8), iso.slice(0, 6) + "32" + iso.slice(8), iso.slice(0, 8) + "24" + iso.slice(10),
      iso.slice(0, 12) + "60Z", iso.replace("Z", "+"), iso.replace("Z", "z"), iso.replace("Z", ".5Z"), "20230229120000Z", "20240431120000Z", "21000229000000Z", " " + iso.slice(1), "-" + iso.slice(1)]);
    ask("bad", "time", 24, Buffer.from(bad));
    ask("bad", "time", pick([22, 25]), Buffer.from(iso));
  },
  rsa(i) {
    // Keys are slow to make: a few, of sizes that are and are not multiples of 8.
    const sizes = [2048, 2049, 2055, 3072, 4096];
    keys[i % sizes.length] ??= crypto.generateKeyPairSync("rsa", { modulusLength: sizes[i % sizes.length], publicExponent: i % 5 === 1 ? 3 : 65537 }).privateKey;
    const key = keys[i % sizes.length];
    const { n, e, p, q, dp, dq, qi } = Object.fromEntries(Object.entries(key.export({ format: "jwk" })).map(([k, v]) => [k, Buffer.from(v, "base64url")]));
    const kind = pick(kinds);
    const text = some(border());
    const hash = crypto.createHash("sha" + kind).update(text).digest();
    const sig = crypto.sign("sha" + kind, text, key);
    ask("good", "rsa-verify", kind, n, e, hash, sig);
    ask("bad", "rsa-verify", kind, n, e, flip(hash), sig);
    ask("bad", "rsa-verify", kind, n, e, hash, flip(sig));
    ask("bad", "rsa-verify", pick(kinds.filter((k) => k !== kind)), n, e, hash, sig);
    ask("bad", "pss-verify", kind, n, e, hash, sig);
    ask("bad", "rsa-verify", kind, n, e, hash, sig.subarray(0, below(sig.length)));
    if (num(sig) + num(n) < 1n << BigInt(8 * n.length)) ask("bad", "rsa-verify", kind, n, e, hash, big(num(sig) + num(n), n.length));
    // Padding that is not quite right, signed with the secret key.
    const size = n.length;
    const raw = (block) => crypto.privateEncrypt({ key, padding: crypto.constants.RSA_NO_PADDING }, block);
    const good = crypto.publicDecrypt({ key, padding: crypto.constants.RSA_NO_PADDING }, sig);
    ask("good", "rsa-verify", kind, n, e, hash, raw(good));
    const bent = Buffer.from(good);
    bent[below(size - kind / 8)] ^= 1 << below(2);
    ask("bad", "rsa-verify", kind, n, e, hash, num(bent) < num(n) ? raw(bent) : Buffer.alloc(size));
    // A shorter padding with more behind the hash.
    const short = Buffer.concat([good.subarray(0, 12), good.subarray(good.indexOf(0, 2)), Buffer.alloc(good.indexOf(0, 2) - 12, 7)]);
    ask("bad", "rsa-verify", kind, n, e, hash, raw(short));
    const pss = (saltLength) => crypto.sign("sha" + kind, text, { key, padding: crypto.constants.RSA_PKCS1_PSS_PADDING, saltLength });
    const s2 = pss(kind / 8);
    ask("good", "pss-verify", kind, n, e, hash, s2);
    ask("bad", "pss-verify", kind, n, e, flip(hash), s2);
    ask("bad", "pss-verify", kind, n, e, hash, flip(s2));
    ask("bad", "pss-verify", kind, n, e, hash, pss(pick([0, 20, kind / 8 - 1, kind / 8 + 1])));
    ask("bad", "rsa-verify", kind, n, e, hash, s2);
    // With the salt of the signature just made ours must be the same.
    const block = crypto.publicDecrypt({ key, padding: crypto.constants.RSA_NO_PADDING }, s2);
    ask(s2, "pss-sign", kind, n, e, p, q, dp, dq, qi, hash, saltOf(block, kind, key.asymmetricKeyDetails.modulusLength));
    ask("bad key", "pss-sign", kind, n, e, p, q, flip(dp), dq, qi, hash, Buffer.alloc(kind / 8));
    ask("bad key", "pss-sign", kind, n, e, q, p, dp, dq, qi, hash, Buffer.alloc(kind / 8));
  },
  ecdh() {
    const bits = pick([256, 384]), size = bits / 8;
    const curve = { 256: "prime256v1", 384: "secp384r1" }[bits];
    const [a, b] = [crypto.createECDH(curve), crypto.createECDH(curve)];
    a.generateKeys();
    b.generateKeys();
    const key = big(num(a.getPrivateKey()), size), point = b.getPublicKey();
    ask(a.computeSecret(point), "ecdh", bits, key, point);
    // With the smallest keys: the point itself, and the product of the two keys.
    const one = big(1n, size);
    ask(point.subarray(1, 1 + size), "ecdh", bits, one, point);
    a.setPrivateKey(one);
    ask(b.getPublicKey().subarray(1, 1 + size), "ecdh", bits, big(num(b.getPrivateKey()), size), a.getPublicKey());
    const n = { 256: 0xffffffff00000000ffffffffffffffffbce6faada7179e84f3b9cac2fc632551n, 384: 0xffffffffffffffffffffffffffffffffffffffffffffffffc7634d81f4372ddf581a0db248b0a77aecec196accc52973n }[bits];
    ask(point.subarray(1, 1 + size), "ecdh", bits, big(n - 1n, size), point);
    for (const bad of [0n, n, n + 1n]) ask("refused", "ecdh", bits, big(bad, size), point);
    for (const bad of [flip(point), point.subarray(1), Buffer.concat([point, Buffer.alloc(1)]), Buffer.alloc(1), Buffer.alloc(2 * size + 1), Buffer.concat([Buffer.from([4]), Buffer.alloc(2 * size)]), b.getPublicKey(null, "compressed")])
      ask("refused", "ecdh", bits, key, bad);
    ask("refused", "ecdh", bits, key.subarray(1), point);
  },
  keys(i) {
    const wrap = (label, der) => `-----BEGIN ${label}-----\n${der.toString("base64").replace(/.{1,64}/g, "$&\n")}-----END ${label}-----\n`;
    const kind = ["P-256", "P-384", "2048", "3072"][i % 4], rsa = i % 4 > 1;
    const pair = rsa ? crypto.generateKeyPairSync("rsa", { modulusLength: Number(kind) }) : crypto.generateKeyPairSync("ec", { namedCurve: kind });
    const jwk = pair.publicKey.export({ format: "jwk" });
    const public_ = rsa ? Buffer.from(jwk.n, "base64url") : Buffer.concat([Buffer.from([4]), Buffer.from(jwk.x, "base64url"), Buffer.from(jwk.y, "base64url")]);
    const der = (type) => pair.privateKey.export({ format: "der", type });
    const old = rsa ? ["pkcs1", "RSA PRIVATE KEY"] : ["sec1", "EC PRIVATE KEY"];
    ask(public_, "key", Buffer.from(wrap("PRIVATE KEY", der("pkcs8"))));
    ask(public_, "key", Buffer.from("some words\n" + wrap(old[1], der(old[0])) + "and more\n"));
    const certain = pair.publicKey.export({ format: "pem", type: "spki" });
    ask(public_, "key", Buffer.from(certain + wrap("PRIVATE KEY", der("pkcs8"))));
    for (const bad of ["", "-----BEGIN PRIVATE KEY-----\n", certain, wrap("PRIVATE KEY", Buffer.alloc(0)), pair.privateKey.export({ format: "pem", type: "pkcs8", cipher: "aes-128-cbc", passphrase: "x" }), wrap(old[1], der("pkcs8")), wrap("PRIVATE KEY", der(old[0]))])
      ask("bad", "key", Buffer.from(bad));
    for (const [label, type] of [["PRIVATE KEY", "pkcs8"], [old[1], old[0]]]) for (let j = 0; j < 12; j++) {
      const d = der(type), at = below(d.length);
      ask("bad", "key", Buffer.from(wrap(label, d.subarray(0, at))));
      // A number may still be one, but never of another length than its place has.
      const x = Buffer.from(d);
      x[below(40)] ^= 1 << below(8);
      ask("!what?", "key", Buffer.from(wrap(label, x)));
    }
    const ed = crypto.generateKeyPairSync("ed25519"), form = ed.privateKey.export({ format: "der", type: "pkcs8" });
    ask(Buffer.from(ed.publicKey.export({ format: "jwk" }).x, "base64url"), "key", Buffer.from(wrap("PRIVATE KEY", form)));
    for (let at = 0; at < form.length; at++) ask("bad", "key", Buffer.from(wrap("PRIVATE KEY", form.subarray(0, at))));
    for (const label of ["EC PRIVATE KEY", "RSA PRIVATE KEY"]) ask("bad", "key", Buffer.from(wrap(label, form)));
    for (const other of [["ec", { namedCurve: "P-521" }], ["ec", { namedCurve: "secp256k1" }], ["rsa", { modulusLength: 1024 }], ["x25519", {}], ["ed448", {}]])
      ask("bad", "key", Buffer.from(crypto.generateKeyPairSync(...other).privateKey.export({ format: "pem", type: "pkcs8" })));
  },
};
const keys = [];
const saltOf = (block, kind, bits) => {
  const size = kind / 8;
  const em = bits % 8 === 1 ? block.subarray(1) : block;
  const h = em.subarray(em.length - size - 1, em.length - 1);
  const db = Buffer.from(em.subarray(0, em.length - size - 1));
  let mask = Buffer.alloc(0);
  for (let i = 0; mask.length < db.length; i++) mask = Buffer.concat([mask, crypto.createHash("sha" + kind).update(h).update(Buffer.from([0, 0, 0, i])).digest()]);
  return Buffer.from(db.map((b, i) => b ^ mask[i])).subarray(db.length - size);
};
for (let i = 0; i < Number(count); i++) groups[group](i);
process.stdout.write(lines.join("\n") + "\n");
