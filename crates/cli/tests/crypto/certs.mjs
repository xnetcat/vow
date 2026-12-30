// Certificates made by hand, so that they can be wrong in every way. `node certs.mjs SEED` prints questions
// for `tool.vow` with the right answers, as `oracle.mjs` does; `openssl verify` must agree about the good ones.
// `node certs.mjs costly`: certificates that are made to take as much work as can be.
import crypto from "node:crypto";
import { execFileSync, spawnSync } from "node:child_process";
import { mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import { fileURLToPath, pathToFileURL } from "node:url";

// ----- DER -----

export const tlv = (tag, ...parts) => {
  const body = Buffer.concat(parts.map((p) => Buffer.from(p)));
  const n = body.length;
  const len = n < 128 ? [n] : n < 256 ? [129, n] : n < 65536 ? [130, n >> 8, n & 255] : [131, n >> 16, (n >> 8) & 255, n & 255];
  return Buffer.concat([Buffer.from([tag, ...len]), body]);
};
export const seq = (...parts) => tlv(48, ...parts);
export const int = (n) => tlv(2, [n]);
export const oid = (text) => {
  const [a, b, ...rest] = text.split(".").map(Number);
  const out = [];
  for (const n of [40 * a + b, ...rest]) {
    const low = [n & 127];
    for (let m = n >>> 7; m; m >>>= 7) low.unshift((m & 127) | 128);
    out.push(...low);
  }
  return tlv(6, out);
};
export const name = (cn) => seq(tlv(49, seq(oid("2.5.4.3"), tlv(12, Buffer.from(cn)))));
// With two digits for the year until 2049, as RFC 5280 wants it and LibreSSL insists on.
export const time = (t) => {
  const s = new Date(t * 1000).toISOString().replace(/[-:T]|\.000/g, "");
  return s < "2050" ? tlv(23, Buffer.from(s.slice(2))) : tlv(24, Buffer.from(s));
};
export const ext = (id, value, critical = false) => seq(oid(id), critical ? tlv(1, [255]) : [], tlv(4, value));

export const algorithms = {
  "sha256-rsa": seq(oid("1.2.840.113549.1.1.11"), tlv(5)), "sha384-rsa": seq(oid("1.2.840.113549.1.1.12"), tlv(5)), "sha512-rsa": seq(oid("1.2.840.113549.1.1.13"), tlv(5)),
  "sha1-rsa": seq(oid("1.2.840.113549.1.1.5"), tlv(5)), "sha256-ec": seq(oid("1.2.840.10045.4.3.2")), "sha384-ec": seq(oid("1.2.840.10045.4.3.3")), "sha512-ec": seq(oid("1.2.840.10045.4.3.4")),
  "ed25519": seq(oid("1.3.101.112")),
};
// RSA-PSS: `hash` is 256, 384 or 512, `mask` the hash of its mask, `salt` the length of the salt. `bare`: without the empty parameters.
export const pss = (hash, { mask = hash, salt = hash / 8, bare = false, more = [] } = {}) => {
  const digest = (n) => seq(oid(`2.16.840.1.101.3.4.2.${{ 256: 1, 384: 2, 512: 3 }[n]}`), bare ? [] : tlv(5));
  const how = `pss-${hash}-${mask}-${salt}-${bare}-${more.length}`;
  algorithms[how] = seq(oid("1.2.840.113549.1.1.10"), seq(tlv(160, digest(hash)), tlv(161, seq(oid("1.2.840.113549.1.1.8"), digest(mask))), tlv(162, int(salt)), more));
  return how;
};

// ----- Extensions -----

export const ca = (depth, yes = true) => ext("2.5.29.19", seq(yes ? tlv(1, [255]) : [], depth === undefined ? [] : int(depth)), true);
// The bits: 128 for signatures, 4 for certificates.
export const usage = (bits) => ext("2.5.29.15", tlv(3, [Math.min(7, 31 - Math.clz32(bits & -bits)), bits]), true);
export const purposes = (...ids) => ext("2.5.29.37", seq(...ids.map(oid)));
const general = (n) => (typeof n === "string" ? (/^[\d.]+$/.test(n) ? tlv(135, n.split(".").map(Number)) : tlv(130, Buffer.from(n, "latin1"))) : n);
export const names = (...list) => ext("2.5.29.17", seq(...list.map(general)));
const trees = (tag, list) => (list ? tlv(tag, ...list.map((n) => seq(general(n)))) : []);
export const limits = (permitted, excluded) => ext("2.5.29.30", seq(trees(160, permitted), trees(161, excluded)), true);
export const SERVER = "1.3.6.1.5.5.7.3.1", CLIENT = "1.3.6.1.5.5.7.3.2", ANSWERS = "1.3.6.1.5.5.7.3.9", ANY = "2.5.29.37.0";
// Whoever has it must show an answer about it.
export const staple = (...features) => ext("1.3.6.1.5.5.7.1.24", seq(...(features.length ? features : [5]).map(int)));

// ----- Certificates -----

export const keys = {};
const make = (kind) => (kind === "Ed25519" ? crypto.generateKeyPairSync("ed25519") : /^\d+$/.test(kind) ? crypto.generateKeyPairSync("rsa", { modulusLength: Number(kind) }) : crypto.generateKeyPairSync("ec", { namedCurve: kind }));
// The pair number `id` of a kind: "2048", "P-256", "P-384", "Ed25519".
export const pair = (kind, id = 0) => (keys[kind + id] ??= make(kind));

export const NOW = 1_800_000_000;
let serial = 1;

export const algorithm = (by) => {
  const { asymmetricKeyType: type, asymmetricKeyDetails: details } = by.privateKey;
  return type === "ed25519" ? "ed25519" : type === "rsa" ? "sha256-rsa" : details.namedCurve === "secp384r1" ? "sha384-ec" : "sha256-ec";
};
export const sign = (alg, body, by) => alg.startsWith("pss-") ? crypto.sign(`sha${alg.split("-")[1]}`, body, { key: by.privateKey, padding: crypto.constants.RSA_PKCS1_PSS_PADDING, saltLength: Number(alg.split("-")[3]) }) : crypto.sign(alg === "ed25519" ? null : alg.split("-")[0], body, by.privateKey);

// Signs with the key of `by`; `subject` and `issuer` are common names. `signature`: takes this for one; `sign`: signs in this way, whatever it says.
export const certificate = (o) => {
  const by = o.by ?? o.key;
  const how = o.alg ?? algorithm(by), alg = algorithms[how];
  const version = o.version ?? 3;
  const body = seq(
    version === 1 ? [] : tlv(160, int(version - 1)), tlv(2, o.serial ?? [1, serial++ & 255, 7]), o.inner ? algorithms[o.inner] : alg, name(o.issuer), seq(time(o.from ?? NOW - 86400), time(o.to ?? NOW + 86400)),
    name(o.subject), o.spki ?? o.key.publicKey.export({ format: "der", type: "spki" }), o.exts ? tlv(163, seq(...o.exts)) : []);
  return seq(body, alg, tlv(3, [0], o.signature ?? sign(o.sign ?? how, body, by)));
};

// ----- Answers about certificates (OCSP) -----

const point = (key) => { const { publicKey } = key; const der = publicKey.export({ format: "der", type: "spki" }); let at = 2; if (der[1] & 128) at += der[1] & 127; at += 2 + der[at + 1]; return der.subarray(at + 2 + (der[at + 1] & 128 ? der[at + 1] & 127 : 0) + 1); };
const generalized = (t) => tlv(24, Buffer.from(new Date(t * 1000).toISOString().replace(/[-:T]|\.000/g, "")));
// What the issuer (`issuer`: its name, `key`: its pair) says about the certificate `cert`. `by`: who signs, `certs`: what is sent along.
export const ocsp = (cert, issuer, key, o = {}) => {
  const now = o.now ?? NOW, hash = o.hash ?? "sha1", by = o.by ?? key;
  const digest = (b) => crypto.createHash(hash).update(b).digest();
  const id = seq(seq(oid(hash === "sha1" ? "1.3.14.3.2.26" : hash === "sha256" ? "2.16.840.1.101.3.4.2.1" : "2.16.840.1.101.3.4.2.2"), o.bare ? [] : tlv(5)), tlv(4, digest(name(o.named ?? issuer))), tlv(4, digest(point(o.keyed ?? key))), tlv(2, o.serial ?? serialOf(cert)));
  const status = { good: tlv(128), revoked: tlv(161, generalized(now - 1000)), unknown: tlv(130) }[o.status ?? "good"];
  const single = (id, status) => seq(id, status, generalized(o.from ?? now - 3600), o.to === null ? [] : tlv(160, generalized(o.to ?? now + 3600)), o.singles ? tlv(161, seq(...o.singles)) : []);
  const body = seq(o.version ?? [], o.keyId ? tlv(162, tlv(4, crypto.createHash("sha1").update(point(by)).digest())) : tlv(161, name(issuer)), generalized(now), seq(...(o.before ?? []).map((n) => single(seq(seq(oid("1.3.14.3.2.26")), tlv(4, digest("x")), tlv(4, digest("y")), tlv(2, [n])), tlv(161, generalized(now)))), single(id, status)), o.exts ? tlv(161, seq(...o.exts)) : []);
  const how = o.alg ?? algorithm(by);
  return seq(tlv(10, [o.result ?? 0]), tlv(160, seq(o.type ?? oid("1.3.6.1.5.5.7.48.1.1"), tlv(4, seq(body, algorithms[how], tlv(3, [0], sign(how, body, by)), o.certs ? tlv(160, seq(...o.certs)) : [])))));
};
// The bytes of the serial number.
export const serialOf = (der) => {
  const hex = new crypto.X509Certificate(der).serialNumber, b = Buffer.from(hex, "hex");
  return b[0] & 128 ? Buffer.concat([[0], b].map((x) => Buffer.from(x))) : b;
};
export const pem = (label, der) => `-----BEGIN ${label}-----\n${der.toString("base64").replace(/.{1,64}/g, "$&\n")}-----END ${label}-----\n`;
export const file = (...ders) => ders.map((d) => pem("CERTIFICATE", d)).join("");

const text = (s) => Buffer.from(s, "latin1").toString("hex") || "-";
const [UNKNOWN, SIGNATURE, EXPIRED, NOT_YET, NAME, USE, STRANGE, FORBIDDEN, UNREADABLE, COSTLY] = [
  "the certificate comes from nobody who is trusted", "the signature of a certificate is wrong, or of a kind that is not known", "a certificate has expired", "a certificate is not valid yet",
  "the certificate is for another name", "a certificate may not be used for this", "a certificate has a critical part that is not understood",
  "a certificate has a name that its issuer may not give", "the certificate cannot be read", "the certificates take too much work to check"];

// What a hostile server can send in the largest message that is taken, 131072 bytes: everything of which there can
// be many is there as often as there is room for, against everything that it is compared with.
const costly = () => {
  const host = "www.example.com", room = 131000;
  const rk = pair("P-256"), a = pair("P-256", 1), b = pair("P-256", 2), big = pair("P-384");
  const signs = [ca(), usage(4)];
  const root = certificate({ subject: "root", issuer: "root", key: rk, exts: signs });
  const many = (n, f) => Array.from({ length: n }, (_, i) => f(i));
  const ask = (answer, what, ...sent) => {
    const size = sent.reduce((n, c) => n + c.length + 5, 4);
    if (size > room + 72) throw new Error(`${what}: ${size}`);
    console.log(`x509 ${host} ${NOW} ${text(file(root))} ${text(file(...sent))}\t${answer}\t${what}`);
  };
  const site = (...more) => [names(host, ...more)];
  const dns = (s) => tlv(130, Buffer.from(s));

  // Names against limits: signed by nobody, signed by each other, and by somebody who is trusted.
  const short = site(...many(19000, () => dns("a"))), few = many(11000, () => dns("b"));
  const leaf = (o) => certificate({ subject: "leaf", issuer: "m", key: a, by: b, exts: short, ...o });
  const above = (o) => certificate({ subject: "m", issuer: "root", key: b, by: rk, exts: [...signs, limits(undefined, few)], ...o });
  ask(COSTLY, "names and limits, 25 between", leaf({ issuer: "s", by: a }), ...many(25, () => certificate({ subject: "s", issuer: "m", key: a, by: b, exts: signs })), above({ issuer: "nobody" }));
  ask(COSTLY, "names and limits, nobody trusted", leaf(), above({ issuer: "nobody" }));
  ask(COSTLY, "names and limits", leaf(), above());
  const long = (last) => "a".repeat(240) + last;
  ask(COSTLY, "long names and limits", leaf({ exts: site(...many(250, () => dns(long("b")))) }), above({ exts: [...signs, limits(undefined, many(250, () => dns(long("c"))))] }));
  ask(UNREADABLE, "groups of limits", leaf(), above({ exts: [...signs, ext("2.5.29.30", seq(...many(30000, () => tlv(161))), true)] }));
  // A name that begins with a star is compared from the first dot of the host on.
  ask(NAME, "names with a star", leaf({ exts: [names(...many(26000, () => dns("*.a")))] }));

  // Signatures: a large certificate that many could have signed, and many that have signed each other.
  const odd = (n) => ext("1.2.3.4", Buffer.alloc(n));
  const wrong = certificate({ subject: "m", issuer: "x", key: big, by: a, exts: signs });
  ask(COSTLY, "signatures of a large certificate", certificate({ subject: "leaf", issuer: "m", key: a, by: pair("P-384", 1), alg: "sha256-ec", exts: [...site(), odd(room - 20000)] }), ...many(31, () => wrong));
  // Their names are long, too: at each step the issuer is compared with all of them.
  const same = "m".repeat(1700), round = many(31, () => certificate({ subject: same, issuer: same, key: big, by: big, exts: signs }));
  ask(COSTLY, "certificates that sign each other", certificate({ subject: "leaf", issuer: same, key: a, by: big, exts: site() }), ...round);
  // The largest RSA keys, with the largest exponent. (Nobody has the secret keys, but that is not known before.)
  const spki = seq(seq(oid("1.2.840.113549.1.1.1"), tlv(5)), tlv(3, [0], seq(tlv(2, [0], Buffer.alloc(512, 255)), tlv(2, [0], Buffer.alloc(4, 255)))));
  ask(COSTLY, "signatures with large keys", certificate({ subject: "leaf", issuer: "m", key: a, alg: "sha256-rsa", signature: Buffer.alloc(512, 254), exts: [...site(), odd(room - 40000)] }), ...many(31, () => certificate({ subject: "m", issuer: "x", spki, by: a, exts: signs })));
  // Names of issuers that differ in the last byte only.
  const far = (i) => "n".repeat(1900) + String.fromCharCode(65 + i);
  ask(UNKNOWN, "names of issuers", certificate({ subject: "leaf", issuer: far(0), key: a, by: a, exts: site() }), ...many(31, (i) => certificate({ subject: far(i + 1), issuer: far(i), key: a, by: a, exts: signs })));

  // Extensions, which are compared with each other.
  const id = (...bytes) => seq(tlv(6, [42, ...bytes]), tlv(4));
  ask(UNREADABLE, "extensions", leaf({ exts: [...site(), ...many(13000, (i) => id(1 + (i >> 7), i & 127))] }));
  ask(UNKNOWN, "long names of extensions", leaf({ exts: [...site(), ...many(63, (i) => id(...many(2000, () => 1), i))] }));
};

const main = () => {
  if (process.argv[2] === "costly") return costly();
  const lines = [];
  const tmp = fileURLToPath(new URL("../../../../target/tmp", import.meta.url));
  mkdirSync(tmp, { recursive: true });
  const dir = mkdtempSync(join(tmp, "certs-"));
  const ask = (answer, host, roots, sent, alone = false) => {
    lines.push(`x509 ${host} ${NOW} ${text(file(...roots))} ${text(file(...sent))}\t${answer}`);
    if (answer !== "fine" || alone) return;
    writeFileSync(join(dir, "roots"), file(...roots));
    writeFileSync(join(dir, "leaf"), file(sent[0]));
    writeFileSync(join(dir, "rest"), file(...sent));
    const kind = /^[\d.]+$|:/.test(host) ? "-verify_ip" : "-verify_hostname";
    execFileSync("openssl", ["verify", "-attime", String(NOW), "-purpose", "sslserver", "-partial_chain", "-CAfile", join(dir, "roots"), "-untrusted", join(dir, "rest"), kind, host.replace(/\.$/, ""), join(dir, "leaf")], { stdio: "pipe" });
  };
  const host = "www.example.com";
  const signs = usage(4), site = [names(host)];
  const rk = pair("2048"), mk = pair("P-384"), lk = pair("P-256"), ek = pair("P-256", 1), xk = pair("2048", 1);
  const root = certificate({ subject: "root", issuer: "root", key: rk, exts: [ca(), signs] });
  const middle = (o) => certificate({ subject: "middle", issuer: "root", key: mk, by: rk, exts: [ca(), signs], ...o });
  const leaf = (o) => certificate({ subject: "leaf", issuer: "middle", key: lk, by: mk, exts: site, ...o });
  const direct = (o) => leaf({ issuer: "root", by: rk, ...o });
  const m = middle({}), l = leaf({});

  // Good ones: all kinds of keys, any order, more than is needed.
  ask("fine", host, [root], [l, m]);
  ask("fine", host, [root], [l, m, root]);
  ask("fine", host, [root], [l, root, direct({ subject: "stranger" }), m]);
  ask("fine", host, [m], [l]);
  ask("fine", host, [direct({ subject: "another" }), root], [l, m]);
  ask("fine", host, [l], [l]);
  const dk = pair("Ed25519"), dk2 = pair("Ed25519", 1);
  for (const [key, by] of [[dk, rk], [dk, mk], [dk, dk2], [lk, dk2]]) {
    const top = certificate({ subject: "root", issuer: "root", key: by, exts: [ca(), signs] });
    ask("fine", host, [top], [direct({ key, by, exts: site })]);
    if (by !== dk2) continue;
    const c = direct({ key, by, exts: site });
    c[c.length - 9] ^= 1;
    ask(SIGNATURE, host, [top], [c]);
    // Said to be of the one kind, and made with the other.
    ask(SIGNATURE, host, [top], [direct({ key, by: lk, alg: "sha256-ec", exts: site })]);
    ask(SIGNATURE, host, [certificate({ subject: "root", issuer: "root", key: lk, exts: [ca(), signs] })], [direct({ key, by, alg: "ed25519", exts: site })]);
  }
  for (const key of [rk, mk, lk]) for (const by of [rk, mk, lk]) for (const h of ["sha256", "sha384", "sha512"]) {
    const alg = h + (by.privateKey.asymmetricKeyType === "rsa" ? "-rsa" : "-ec");
    const top = certificate({ subject: "root", issuer: "root", key: by, exts: [ca(), signs] });
    ask("fine", host, [top], [direct({ key, by, alg, exts: site })]);
  }
  for (const hash of [256, 384, 512]) for (const bare of [false, true]) ask("fine", host, [root], [direct({ key: lk, alg: pss(hash, { bare }), exts: site })]);
  ask("fine", host, [root], [l, middle({ alg: pss(384) })]);
  // One hash for everything, and a salt that is as long: OpenSSL takes others, too.
  for (const alg of [pss(256, { salt: 20 }), pss(256, { salt: 48 }), pss(384, { salt: 32 }), pss(256, { mask: 384 }), pss(512, { mask: 256 }), pss(256, { more: tlv(163, int(1)) })])
    ask(SIGNATURE, host, [root], [direct({ alg })]);
  // The parameters are right, and the signature is of another kind, of another salt, or of a key that makes none.
  ask(SIGNATURE, host, [root], [direct({ alg: pss(256), sign: "sha256-rsa" })]);
  ask(SIGNATURE, host, [root], [direct({ alg: "sha256-rsa", sign: pss(256) })]);
  ask(SIGNATURE, host, [root], [direct({ alg: pss(256), sign: pss(256, { salt: 48 }) })]);
  ask(SIGNATURE, host, [root], [direct({ alg: pss(256), sign: pss(384) })]);
  ask(SIGNATURE, host, [certificate({ subject: "root", issuer: "root", key: lk, exts: [ca(), signs] })], [direct({ by: lk, alg: pss(256), sign: "sha256-ec" })]);
  ask("fine", host, [certificate({ subject: "root", issuer: "root", key: rk, version: 1 })], [l, m]);
  // (`true`: OpenSSL finds no way here. It does not try another one after the first.)
  // Two certificates have the name of the issuer, and only one the key; and two that signs each other.
  const twin = middle({ key: ek });
  ask("fine", host, [root], [l, twin, m], true);
  ask(SIGNATURE, host, [root], [l, twin]);
  const a = certificate({ subject: "a", issuer: "b", key: ek, by: mk, exts: [ca(), signs] }), b = certificate({ subject: "b", issuer: "a", key: mk, by: ek, exts: [ca(), signs] });
  ask(UNKNOWN, host, [root], [leaf({ issuer: "b" }), a, b]);
  const a2 = certificate({ subject: "a", issuer: "root", key: ek, by: rk, exts: [ca(), signs] });
  ask("fine", host, [root], [leaf({ issuer: "b" }), a, b, a2], true);

  // Nobody who is trusted.
  ask(UNKNOWN, host, [root], [l]);
  ask(UNKNOWN, host, [], [l, m]);
  ask(UNREADABLE, host, [root], []);
  ask(UNKNOWN, host, [root], [certificate({ subject: "me", issuer: "me", key: lk, exts: site })]);
  ask(SIGNATURE, host, [root], [certificate({ subject: "root", issuer: "root", key: xk, exts: site })]);

  // Signatures.
  const broken = (c) => { const r = Buffer.from(c); r[r.length - 5] ^= 1; return r; };
  ask(SIGNATURE, host, [root], [broken(l), m]);
  ask(SIGNATURE, host, [root], [l, broken(m)]);
  ask(SIGNATURE, host, [root], [leaf({ by: lk }), m]);
  ask(SIGNATURE, host, [root], [direct({ alg: "sha1-rsa" })]);
  ask(UNREADABLE, host, [root], [direct({ inner: "sha384-rsa" })]);
  const weak = pair("1024");
  ask(SIGNATURE, host, [certificate({ subject: "root", issuer: "root", key: weak, exts: [ca(), signs] })], [direct({ by: weak })]);

  // Times: the first and the last second are inside.
  ask(EXPIRED, host, [root], [leaf({ to: NOW - 1 }), m]);
  ask("fine", host, [root], [leaf({ to: NOW }), m], true);
  ask(NOT_YET, host, [root], [leaf({ from: NOW + 1 }), m]);
  ask("fine", host, [root], [leaf({ from: NOW }), m]);
  // After 2049 the year has four digits.
  ask("fine", host, [root], [leaf({ to: 4_000_000_000 }), m], true);
  ask(NOT_YET, host, [root], [leaf({ from: 4_000_000_000, to: 4_000_000_001 }), m]);
  ask(EXPIRED, host, [root], [l, middle({ to: NOW - 1 })]);
  ask(NOT_YET, host, [root], [l, middle({ from: NOW + 1 })]);
  ask("fine", host, [root], [l, middle({ to: NOW - 1 }), m], true);
  ask(EXPIRED, host, [certificate({ subject: "root", issuer: "root", key: rk, exts: [ca(), signs], to: NOW - 1 })], [l, m]);

  // Names.
  const named = (...n) => leaf({ exts: [names(...n)] });
  ask("fine", "WWW.Example.COM.", [root], [l, m]);
  ask("fine", host, [root], [named("other.org", "WWW.EXAMPLE.com"), m]);
  ask("fine", host, [root], [named("*.example.com"), m]);
  ask("fine", host, [root], [named("*.EXAMPLE.com"), m]);
  ask(NAME, "example.com", [root], [named("*.example.com"), m]);
  ask(NAME, "a.b.example.com", [root], [named("*.example.com"), m]);
  ask(NAME, "example.com", [root], [named("*.com"), m]);
  for (const n of ["example.com", "www.example.org", "w*.example.com", "*w.example.com", "www.*.com", "*", "*.", "**.example.com", ".example.com", "www.example.com.", "www.example.com\0.org", "\0www.example.com", "www.example.co", "xwww.example.com", ""])
    ask(NAME, host, [root], [named(n), m]);
  ask(NAME, host, [root], [leaf({ subject: host, exts: undefined }), m]);
  ask(NAME, host, [root], [leaf({ subject: host, exts: [usage(128)] }), m]);
  ask(NAME, host, [root], [named(tlv(129, Buffer.from(host)), tlv(134, Buffer.from(host))), m]);
  ask("fine", "10.1.2.3", [root], [named("10.1.2.3"), m]);
  ask(NAME, "10.1.2.4", [root], [named("10.1.2.3"), m]);
  ask(NAME, "10.1.2.3", [root], [named(tlv(130, Buffer.from("10.1.2.3"))), m]);
  ask(NAME, "10.1.2.3", [root], [named(tlv(130, Buffer.from("*.1.2.3"))), m]);
  const six = Buffer.from("20010db8000000000000000000000001", "hex");
  ask("fine", "2001:db8::1", [root], [named(tlv(135, six)), m]);
  ask(NAME, "2001:db8::2", [root], [named(tlv(135, six)), m]);
  ask(NAME, "10.1.2.3", [root], [named(tlv(135, [10, 1, 2, 3, 255, 255, 255, 255])), m]);
  for (const h of ["www..example.com", "www.exa*mple.com", "*.example.com", ".", "www.example.com/"]) ask(NAME, h, [root], [named("*.example.com", h), m]);

  // What a certificate may be used for.
  ask("fine", host, [root], [leaf({ exts: [...site, usage(128), purposes(CLIENT, SERVER), ca(undefined, false)] }), m]);
  ask(USE, host, [root], [leaf({ exts: [...site, purposes(ANY, CLIENT), usage(4)] }), m]);
  ask(USE, host, [root], [leaf({ exts: [...site, usage(32)] }), m]);
  ask(USE, host, [root], [leaf({ exts: [...site, purposes(CLIENT)] }), m]);
  ask(USE, host, [root], [l, middle({ exts: [signs] })]);
  ask(USE, host, [root], [l, middle({ exts: undefined })]);
  ask(USE, host, [root], [l, middle({ exts: [ca(undefined, false), signs] })]);
  ask(USE, host, [root], [l, middle({ exts: [ca(), usage(128)] })]);
  ask(USE, host, [root], [l, middle({ exts: [ca(), purposes(CLIENT)] })]);
  ask("fine", host, [root], [l, middle({ exts: [ca(), purposes(SERVER)] })]);
  ask(USE, host, [certificate({ subject: "root", issuer: "root", key: rk, exts: [signs] })], [l, m]);
  // A server's certificate that signs another.
  ask(USE, host, [root], [certificate({ subject: "leaf", issuer: "shop", key: ek, by: lk, exts: site }), certificate({ subject: "shop", issuer: "root", key: lk, by: rk, exts: [names("shop.org")] })]);

  // How long a chain may be.
  const lower = certificate({ subject: "lower", issuer: "middle", key: ek, by: mk, exts: [ca(), signs] });
  const low = leaf({ issuer: "lower", by: ek });
  ask("fine", host, [root], [low, lower, m]);
  ask("fine", host, [root], [l, middle({ exts: [ca(0), signs] })]);
  ask(USE, host, [root], [low, lower, middle({ exts: [ca(0), signs] })]);
  ask("fine", host, [root], [low, lower, middle({ exts: [ca(1), signs] })]);
  ask(USE, host, [certificate({ subject: "root", issuer: "root", key: rk, exts: [ca(1), signs] })], [low, lower, m]);
  // One that signs a new key for itself does not count.
  ask("fine", host, [root], [leaf({ by: ek }), certificate({ subject: "middle", issuer: "middle", key: ek, by: mk, exts: [ca(), signs] }), middle({ exts: [ca(0), signs] })], true);
  const long = (n) => {
    const step = (i) => certificate({ subject: "s" + i, issuer: i ? "s" + (i - 1) : "root", key: ek, by: i ? ek : rk, exts: [ca(), signs] });
    return [leaf({ issuer: "s" + (n - 1), by: ek }), ...Array.from({ length: n }, (_, i) => step(i))];
  };
  ask("fine", host, [root], long(7));
  ask(UNKNOWN, host, [root], long(8));

  // Critical parts, and parts that are there twice.
  const odd = (critical) => ext("1.2.3.4", seq(), critical);
  ask("fine", host, [root], [leaf({ exts: [...site, odd(false)] }), middle({ exts: [ca(), signs, odd(false)] })]);
  ask(STRANGE, host, [root], [leaf({ exts: [...site, odd(true)] }), m]);
  ask(STRANGE, host, [root], [l, middle({ exts: [ca(), signs, odd(true)] })]);
  ask(STRANGE, host, [root], [leaf({ exts: [...site, ext("2.5.29.36", seq(tlv(128, [0])), true)] }), m]);
  ask("fine", host, [root], [leaf({ exts: [...site, ext("2.5.29.32", seq(seq(oid("1.2.3"))), true)] }), m]);
  ask(UNREADABLE, host, [root], [leaf({ exts: [...site, ...site] }), m]);
  for (const c of [true, false]) ask(UNREADABLE, host, [root], [leaf({ exts: [...site, odd(false), signs, odd(c)] }), m]);
  ask("fine", host, [root], [leaf({ exts: [...site, ...Array.from({ length: 63 }, (_, i) => ext("1.2.3." + i, seq()))] }), m]);
  ask(UNREADABLE, host, [root], [leaf({ exts: [...site, ...Array.from({ length: 64 }, (_, i) => ext("1.2.3." + i, seq()))] }), m]);
  ask(UNREADABLE, host, [root], [leaf({ exts: [...site, seq(tlv(6), tlv(4))] }), m]);
  // Serial numbers. Some authorities that everybody trusts have 0.
  for (const n of [[0], [127], [0, 128], Array(20).fill(100)]) ask("fine", host, [root], [leaf({ serial: n }), m]);
  for (const n of [[], [128], [255], [255, 1], [0, 1], [0, 0], [0, 127, 9]]) ask(UNREADABLE, host, [root], [leaf({ serial: n }), m]);
  ask(UNREADABLE, host, [root], [leaf({ exts: [] }), m]);
  ask(UNREADABLE, host, [root], [leaf({ version: 1 }), m]);
  ask(UNREADABLE, host, [root], [leaf({ version: 2 }), m]);

  // Limits on names.
  const within = (permitted, excluded) => middle({ exts: [ca(), signs, limits(permitted, excluded)] });
  for (const p of [["example.com"], ["www.example.com"], [".example.com"], ["com"], ["other.org", "EXAMPLE.com"]]) ask("fine", host, [root], [l, within(p)]);
  for (const p of [["other.org"], ["ample.com"], ["a.www.example.com"], [".www.example.com"]]) ask(FORBIDDEN, host, [root], [l, within(p)]);
  for (const p of [["example.com"], ["www.example.com"], [".example.com"], ["com"], ["org", "com"]]) ask(FORBIDDEN, host, [root], [l, within(undefined, p)]);
  for (const p of [["other.org"], ["ample.com"], ["a.www.example.com"], [".www.example.com"]]) ask("fine", host, [root], [l, within(undefined, p)]);
  ask(FORBIDDEN, host, [root], [named(host, "other.org"), within(["example.com"])]);
  ask("fine", host, [root], [named(host), within(["10.0.0.0.255.0.0.0"])]);
  ask("fine", host, [root], [named(host, "10.9.9.9"), within(["10.0.0.0.255.0.0.0", "com"])]);
  ask(FORBIDDEN, host, [root], [named(host, "11.9.9.9"), within(["10.0.0.0.255.0.0.0", "com"])]);
  ask(FORBIDDEN, host, [root], [named(host, "10.9.9.9"), within(undefined, ["10.0.0.0.255.0.0.0"])]);
  ask("fine", host, [root], [named("*.example.com"), within(["example.com"])]);
  ask(FORBIDDEN, host, [root], [named("*.example.com"), within(["www.example.com"])]);
  ask(FORBIDDEN, host, [root], [named("*.example.com"), within(undefined, ["secret.example.com"])]);
  ask("fine", host, [root], [l, within([""])]);
  ask(FORBIDDEN, host, [root], [l, within(undefined, [""])]);
  // Limits that would seem to say something and mean nothing here, whether they permit or exclude.
  const cidr = (n) => tlv(135, Buffer.alloc(n));
  for (const p of ["example.com.", "*.example.com", "*", ".", "..example.com", "example..com", "www.*.com", "example.com ", "ex\u00e4mple.com", "http://example.com", tlv(164, name("x")), cidr(4), cidr(16), cidr(0)]) {
    ask(STRANGE, host, [root], [l, within(["com", p])]);
    ask(STRANGE, host, [root], [l, within(undefined, ["org", p])]);
    ask(STRANGE, host, [root], [l, within(["com"], [p])]);
  }
  const bent = (...parts) => middle({ exts: [ca(), signs, ext("2.5.29.30", seq(...parts), true)] });
  const org = seq(general("org")), com = seq(general("com"));
  ask("fine", host, [root], [l, bent(tlv(160, com), tlv(161, org))]);
  for (const part of [[128, [0]], [129, [3]]]) ask(STRANGE, host, [root], [l, bent(tlv(160, com), tlv(161, seq(general("org"), tlv(...part))))]);
  for (const parts of [[], [tlv(160)], [tlv(161)], [tlv(160, com), tlv(161)], [tlv(161, org), tlv(160, com)], [tlv(161, org), tlv(161, com)], [tlv(160, com), tlv(162, org)], [tlv(160, com, [1])], [tlv(160, general("com"))]])
    ask(UNREADABLE, host, [root], [l, bent(...parts)]);
  ask(FORBIDDEN, host, [root], [named(host, tlv(129, Buffer.from("a@b.c"))), within([tlv(129, Buffer.from("b.c"))])]);
  ask("fine", host, [root], [l, within([tlv(129, Buffer.from("b.c"))])]);
  // From two above, and from the root.
  ask(FORBIDDEN, host, [root], [low, lower, within(["other.org"])]);
  ask(FORBIDDEN, host, [certificate({ subject: "root", issuer: "root", key: rk, exts: [ca(), signs, limits(["other.org"])] })], [low, lower, m]);

  // Clients: any name will do, or none, but not every purpose.
  const mine = (exts, o = {}) => leaf({ exts, ...o });
  ask("fine", "-", [root], [mine([usage(128), purposes(CLIENT)]), m], true);
  ask("fine", "-", [root], [mine([purposes(ANY)]), m], true);
  ask("fine", "-", [root], [mine(undefined), m], true);
  ask(USE, "-", [root], [mine([usage(128), purposes(SERVER)]), m]);
  ask(USE, "-", [root], [mine([usage(4), purposes(CLIENT)]), m]);
  ask(USE, "-", [root], [mine([purposes(CLIENT)]), middle({ exts: [ca(), signs, purposes(SERVER)] })]);
  ask(EXPIRED, "-", [root], [mine([purposes(CLIENT)], { to: NOW - 1 }), m]);
  ask(UNKNOWN, "-", [root], [mine([purposes(CLIENT)])]);
  ask(UNREADABLE, "-", [root], []);

  // Answers about whether a certificate was revoked.
  const answered = (want, answer, sent = [l, m], roots = [root]) => lines.push(`ocsp ${NOW} ${text(file(...roots))} ${text(file(...sent))} ${answer.length ? Buffer.from(answer).toString("hex") : "-"}\t${want}`);
  const said = (o) => ocsp(l, "middle", mk, o);
  for (const o of [{}, { hash: "sha256" }, { bare: true }, { hash: "sha256", bare: true }, { keyId: true }, { before: [1, 2, 3] }, { from: NOW + 299 }, { to: NOW - 299 }, { exts: [ext("1.2.3", seq())] }, { singles: [ext("1.2.3", seq())] }]) {
    answered("good", said(o));
    answered("revoked", said({ ...o, status: "revoked" }));
    answered("useless", said({ ...o, status: "unknown" }));
  }
  // Signed with RSA-PSS.
  const plain = direct({}), pssSaid = (alg) => ocsp(plain, "root", rk, { alg });
  for (const hash of [256, 384, 512]) answered("good", pssSaid(pss(hash)), [plain]);
  answered("useless", pssSaid(pss(256, { salt: 20 })), [plain]);
  for (const [what, o] of Object.entries({
    old: { to: NOW - 301 }, future: { from: NOW + 301 }, endless: { to: null }, "another serial": { serial: [5] }, "another name": { named: "root" }, "another key": { keyed: rk }, "another hash": { hash: "sha384" },
    "signed by another": { by: ek }, "signed by the certificate itself": { by: lk }, "no answer": { result: 1 }, "another type": { type: oid("1.3.6.1.5.5.7.48.1.2") }, "critical": { exts: [ext("1.2.3", seq(), true)] },
    "critical for the one": { singles: [ext("1.2.3", seq(), true)] }, "another version": { version: tlv(160, int(1)) }, sha1: { by: rk, alg: "sha1-rsa" }, "too many": { before: Array.from({ length: 64 }, (_, i) => i + 1) },
  })) for (const status of ["good", "revoked"]) answered("useless", said({ status, ...o }), [l, m]);
  // Signed by somebody who may: a certificate that the issuer made for this.
  const deputy = (o) => certificate({ subject: "deputy", issuer: "middle", key: ek, by: mk, exts: [usage(128), purposes(ANSWERS)], ...o });
  const by = (o, more = {}) => said({ by: more.by ?? ek, certs: [deputy(o)], ...more });
  answered("good", by({}));
  answered("revoked", by({}, { status: "revoked" }));
  answered("good", said({ by: ek, certs: [m, deputy({})] }));
  answered("good", by({ key: dk }, { by: dk }));
  answered("useless", said({ by: ek, certs: [m, root, deputy({})] }));
  answered("useless", said({ by: ek, certs: [] }));
  for (const o of [{ exts: [usage(128)] }, { exts: [usage(128), purposes(SERVER, ANY)] }, { exts: undefined }, { exts: [usage(4), purposes(ANSWERS)] }, { to: NOW - 1 }, { from: NOW + 1 }, { by: rk, issuer: "root" }, { by: lk }, { issuer: "root" }, { key: lk }, { exts: [purposes(ANSWERS), ext("1.2.3", seq(), true)] }])
    for (const status of ["good", "revoked"]) answered("useless", by(o, { status }));
  // The certificate comes straight from one that is trusted, or is that itself.
  const near = direct({}), self = certificate({ subject: "self", issuer: "self", key: lk, exts: site });
  answered("good", ocsp(near, "root", rk), [near]);
  answered("revoked", ocsp(near, "root", rk, { status: "revoked" }), [near, m]);
  answered("good", ocsp(self, "self", lk), [self], [self]);
  answered("good", ocsp(l, "middle", mk), [l], [m]);
  answered("useless", said({}), [near]);
  answered("useless", said({}), []);
  answered("useless", said({}), [l]);
  answered("useless", Buffer.alloc(0));
  // One bit changed, or its end missing: never of use.
  const whole = said({});
  for (let i = 0; i < whole.length; i++) {
    const bent = Buffer.from(whole);
    bent[i] ^= 1 << (i % 8);
    answered("useless", bent);
    answered("useless", whole.subarray(0, i));
  }
  // OpenSSL's answers.
  const ossl = (...args) => execFileSync("openssl", args, { stdio: "pipe", cwd: dir });
  writeFileSync(join(dir, "ca.pem"), file(m));
  writeFileSync(join(dir, "ca.key"), mk.privateKey.export({ format: "pem", type: "pkcs8" }));
  writeFileSync(join(dir, "l.pem"), file(l));
  ossl("ocsp", "-issuer", "ca.pem", "-cert", "l.pem", "-no_nonce", "-reqout", "req");
  const nowish = Math.floor(Date.now() / 1000), number = new crypto.X509Certificate(l).serialNumber;
  for (const [want, row] of [["good", `V\t400101000000Z\t\t${number}\tunknown\t/CN=leaf`], ["revoked", `R\t400101000000Z\t200101000000Z\t${number}\tunknown\t/CN=leaf`], ["useless", `V\t400101000000Z\t\t0FF0\tunknown\t/CN=other`]]) {
    writeFileSync(join(dir, "index"), row + "\n");
    ossl("ocsp", "-index", "index", "-CA", "ca.pem", "-rsigner", "ca.pem", "-rkey", "ca.key", "-reqin", "req", "-ndays", "2", "-respout", "resp");
    lines.push(`ocsp ${nowish} ${text(file(root))} ${text(file(l, m))} ${readFileSync(join(dir, "resp")).toString("hex")}\t${want}`);
  }
  // And what OpenSSL says about ours. The certificates are of another time than today, and some versions look at that. A failure may end with status 0.
  const judged = (o) => {
    writeFileSync(join(dir, "ours"), said({ now: nowish, ...o }));
    const r = spawnSync("openssl", ["ocsp", "-respin", "ours", "-issuer", "ca.pem", "-cert", "l.pem", "-verify_other", "ca.pem", "-partial_chain", "-CAfile", "ca.pem", "-attime", String(NOW), "-no_nonce"], { cwd: dir, encoding: "utf8" });
    return `${r.stdout}${r.stderr}`;
  };
  for (const status of ["good", "revoked"]) {
    const text = judged({ status });
    if (!text.includes(`l.pem: ${status}`) || !text.includes("Response verify OK")) throw new Error(`OpenSSL says about ours: ${text}`);
  }
  if (!judged({ by: rk }).includes("Response Verify Failure")) throw new Error("OpenSSL takes an answer that somebody else has signed");

  // One bit of the certificate changed, or its end missing: always refused.
  const check = (c, from, step) => {
    for (let i = from; i < c.length; i += step) {
      const bent = Buffer.from(c);
      bent[i] ^= 1 << (i % 8);
      lines.push(`x509 ${host} ${NOW} ${text(file(root))} ${text(file(bent, m))}\t!fine`);
      lines.push(`x509 ${host} ${NOW} ${text(file(root))} ${text(file(c.subarray(0, i), m))}\t!fine`);
    }
  };
  check(leaf({ exts: [...site, usage(128), purposes(SERVER), ca(undefined, false)] }), Number(process.argv[2] ?? 0) % 3, 3);
  rmSync(dir, { recursive: true });
  process.stdout.write(lines.join("\n") + "\n");
};
if (import.meta.url === pathToFileURL(process.argv[1]).href) main();
