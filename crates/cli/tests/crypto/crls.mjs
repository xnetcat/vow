// Lists of revoked certificates (CRL) made by hand, so that they can be wrong in every way. `node crls.mjs` prints questions for `tool.vow`
// with the right answers, as `certs.mjs` does. `openssl verify` must agree about the ones that say something, and lists that
// `openssl ca -gencrl` has made are among them. `node crls.mjs large DIR COUNT` writes a list with so many entries, and certificates to look for.
import crypto from "node:crypto";
import { execFileSync, spawnSync } from "node:child_process";
import { mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import { fileURLToPath, pathToFileURL } from "node:url";
import { algorithm, algorithms, ca, certificate, ext, file, int, name, names, NOW, oid, pair, pem, pss, seq, sign, time, tlv, usage } from "./certs.mjs";

// ----- Making them -----

// The place where a list is, as a name in a certificate and in a list.
const at = (uri) => tlv(134, Buffer.from(uri, "latin1"));
// In a certificate: each of `places` is a list of names, or the content of a whole DistributionPoint.
export const points = (...places) => ext("2.5.29.31", seq(...places.map((p) => Array.isArray(p) ? seq(tlv(160, tlv(160, ...p.map(at)))) : p)));
// In a list: for which certificates it is. `more`: what follows.
export const scope = (uris, { user, authority, more = [] } = {}, critical = true) => ext("2.5.29.28",
  seq(uris ? tlv(160, tlv(160, ...uris.map(at))) : [], user ? tlv(129, [255]) : [], authority ? tlv(130, [255]) : [], ...more), critical);
const reason = (n) => ext("2.5.29.21", tlv(10, [n]));

// `entries`: serial numbers as bytes, or what a whole entry is. `exts`: extensions, or none for the first version. `by` signs.
export const crl = (o = {}) => {
  const by = o.by, how = o.alg ?? algorithm(by), alg = algorithms[how];
  const entry = (e) => (e.length && !Buffer.isBuffer(e) ? seq(tlv(2, e), time(NOW - 5000)) : e);
  const entries = o.entries === undefined ? [] : seq(...o.entries.map(entry));
  const body = seq(o.version ?? (o.exts ? int(1) : []), o.inner ? algorithms[o.inner] : alg, name(o.issuer ?? "root"), time(o.from ?? NOW - 3600), o.to === null ? [] : time(o.to ?? NOW + 3600),
    entries, o.exts ? tlv(160, seq(...o.exts)) : []);
  return seq(body, alg, tlv(3, [0], o.signature ?? sign(o.sign ?? how, body, by)), ...(o.after ?? []));
};

const text = (s) => Buffer.from(s, "latin1").toString("hex") || "-";
const [REVOKED, UNLISTED, UNREADABLE, STRANGE, ENDLESS, STRANGER, SIGNATURE] = [
  "the certificate was revoked", "no list that is good now says whether a certificate was revoked", "the list of revoked certificates cannot be read",
  "the list of revoked certificates has a part that is not understood", "the list of revoked certificates does not say until when it is good", "the list of revoked certificates comes from somebody else",
  "the signature of the list of revoked certificates is wrong, or of a kind that is not known"];

const host = "www.example.com";
const rk = pair("P-256"), mk = pair("P-384"), lk = pair("P-256", 1), xk = pair("P-256", 2);
const rootOf = (o = {}) => certificate({ subject: "root", issuer: "root", key: rk, exts: [ca(), usage(6)], ...o });
const root = rootOf();
const leafOf = (serial, ...more) => certificate({ subject: "leaf", issuer: "root", key: lk, by: rk, serial, exts: [names(host), ...more] });

const main = () => {
  const lines = [];
  const tmp = fileURLToPath(new URL("../../../../target/tmp", import.meta.url));
  mkdirSync(tmp, { recursive: true });
  const dir = mkdtempSync(join(tmp, "crls-"));
  const put = (name, s) => { const path = join(dir, name); writeFileSync(path, s); return path; };
  // `alone`: OpenSSL says something else here, or cannot be asked. With `-crl_check_all` it wants a list for the root itself, too.
  const ask = (answer, lists, { sent = [leafOf([5])], roots = [root], issuers = roots, need = "all", now = NOW, alone = false } = {}) => {
    lines.push(`crl ${host} ${now} ${text(file(...roots))} ${text(file(...sent))} ${text(file(...issuers))} ${need} ${lists.map((l) => text(l)).join(" ")}`.trimEnd() + `\t${answer}`);
    if (alone || need === "none" || !["fine", REVOKED, UNLISTED].includes(answer)) return;
    const path = put("lists", lists.map((l) => (l[0] === 48 ? pem("X509 CRL", l) : l)).join(""));
    const r = spawnSync("openssl", ["verify", "-attime", String(now), "-crl_check", ...(need === "all" && sent.length > 1 ? ["-crl_check_all"] : []), "-extended_crl", "-purpose", "sslserver", "-CAfile", put("roots", file(...roots)), "-untrusted", put("rest", file(...sent)), "-CRLfile", path, put("leaf", file(sent[0]))]);
    const said = r.stdout.toString() + r.stderr;
    const same = answer === "fine" ? r.status === 0 : r.status !== 0 && said.includes(answer === REVOKED ? "certificate revoked" : "CRL");
    if (!same) throw new Error(`openssl does not agree: ${answer}: ${said}`);
  };
  const l = (o) => crl({ by: rk, ...o });
  const five = { entries: [[5]] }, six = { entries: [[6], [7]] };

  // The number is on it or not, in both versions, and in all forms of a file.
  for (const more of [{}, { exts: [ext("2.5.29.20", int(3))] }]) {
    ask(REVOKED, [l({ ...five, ...more })]);
    ask("fine", [l({ ...six, ...more })]);
    ask("fine", [l(more)]);
    ask("fine", [l({ entries: [], ...more })]);
  }
  ask(REVOKED, [pem("X509 CRL", l(five))]);
  ask(REVOKED, [`Some words\n${pem("X509 CRL", l(six))}and\n${pem("X509 CRL", l({ ...five, from: NOW - 100 }))}`]);
  ask(REVOKED, [l({ entries: [[1, 1], [5], [7]] })], { need: "none" });
  ask(UNREADABLE, [""]);
  ask(UNREADABLE, ["-----BEGIN X509 CRL-----\nMIIB"]);
  ask(UNREADABLE, [pem("CERTIFICATE", l(five))]);
  ask(UNREADABLE, [root]);
  // Numbers of all lengths, that differ at the end or at the beginning, and one that would be negative without its zero.
  const wide = Array.from({ length: 20 }, (_, i) => 100 - i), high = [0, 200, 1];
  for (const n of [wide, high]) {
    ask(REVOKED, [l({ entries: [[5], n] })], { sent: [leafOf(n)] });
    ask("fine", [l({ entries: [[...n.slice(0, -1), 9], [n[0], 201, ...n.slice(2)], n.slice(0, -1)] })], { sent: [leafOf(n)] });
  }
  ask(UNREADABLE, [l({ entries: [[0, 5]] })]);
  ask(UNREADABLE, [l({ entries: [[255, 200]] })]);
  ask(UNREADABLE, [l({ entries: [seq(tlv(2), time(NOW))] })]);
  ask("fine", [l({ entries: [[200], [128, 1]] })]);

  // From when on and until when, with five minutes for clocks that differ. One that is over still says what was revoked.
  const none = { ...six, alone: true };
  ask("fine", [l({ ...six, from: NOW + 300 })], none);
  ask(UNLISTED, [l({ ...six, from: NOW + 301 })]);
  ask("fine", [l({ ...six, to: NOW - 300 })], none);
  ask(UNLISTED, [l({ ...six, to: NOW - 301 })]);
  ask(REVOKED, [l({ ...five, to: NOW - 1000 })], { alone: true });
  ask(REVOKED, [l({ ...five, from: NOW + 1000, to: NOW + 2000 })], { alone: true, need: "none" });
  ask(UNLISTED, [l({ ...six, to: NOW - 301 })], { need: "first" });
  ask("fine", [l({ ...six, to: NOW - 301 })], { need: "none" });
  ask(UNREADABLE, [l({ ...six, to: NOW - 7200 })]);
  ask(ENDLESS, [l({ ...six, to: null })]);
  ask(ENDLESS, [l({ to: null })]);
  ask(ENDLESS, [l({ to: null, exts: [ext("2.5.29.20", int(3))] })]);
  ask("fine", [l({ ...six, to: 4_000_000_000 })]);

  // Who has signed it.
  const other = rootOf({ subject: "other", issuer: "other", key: xk });
  ask(STRANGER, [crl({ ...six, by: xk, issuer: "other" })]);
  ask(SIGNATURE, [crl({ ...six, by: xk })]);
  ask(SIGNATURE, [l({ ...six, by: rk, sign: "sha512-ec" })]);
  // Somebody else's list is taken when it is given with its issuer, and says nothing about this certificate.
  ask(UNLISTED, [crl({ ...five, by: xk, issuer: "other" })], { issuers: [other, root] });
  // The same key under another name is another authority.
  const alias = rootOf({ subject: "other", issuer: "other" });
  ask(UNLISTED, [l({ ...six, issuer: "other" })], { issuers: [alias] });
  ask("fine", [l({ ...five, issuer: "other" })], { issuers: [alias], need: "none" });
  // The same name and another key: whoever took the name cannot revoke or vouch for what the first one has signed.
  const twin = rootOf({ key: xk });
  ask(UNLISTED, [crl({ ...six, by: xk })], { issuers: [twin], alone: true });
  ask("fine", [crl({ ...five, by: xk })], { issuers: [twin], need: "none" });
  ask("fine", [crl({ ...five, by: xk }), l(six)], { issuers: [twin, root], alone: true });
  // A key that may sign certificates and no lists.
  const mute = rootOf({ exts: [ca(), usage(4)] });
  ask(STRANGER, [l(six)], { roots: [mute] });
  ask(UNLISTED, [l(six)], { roots: [mute], issuers: [root] });
  ask(REVOKED, [l(five)], { roots: [mute], issuers: [root], alone: true });
  ask("fine", [l(six)], { roots: [rootOf({ exts: [ca()] })] });
  const bent = Buffer.from(l(six));
  bent[bent.length - 9] ^= 1;
  ask(SIGNATURE, [bent]);
  ask(UNREADABLE, [l({ ...six, inner: "sha384-ec" })]);
  for (const [kind, alg] of [["2048", undefined], ["2048", pss(256)], ["2048", "sha512-rsa"], ["P-384", undefined], ["Ed25519", undefined]]) {
    const key = pair(kind, 5), top = rootOf({ key });
    const sent = [certificate({ subject: "leaf", issuer: "root", key: lk, by: key, serial: [5], exts: [names(host)] })];
    ask("fine", [crl({ ...six, by: key, alg })], { roots: [top], sent });
    ask(REVOKED, [crl({ ...five, by: key, alg })], { roots: [top], sent });
  }
  const weak = pair("2048", 5);
  ask(SIGNATURE, [crl({ ...six, by: weak, alg: "sha1-rsa" })], { roots: [rootOf({ key: weak })] });

  // Which certificates have to be on record.
  const between = certificate({ subject: "middle", issuer: "root", key: mk, by: rk, serial: [9], exts: [ca(0), usage(6)] });
  const deep = [certificate({ subject: "leaf", issuer: "middle", key: lk, by: mk, serial: [5], exts: [names(host)] }), between];
  const issuers = [root, between], mine = (o) => crl({ by: mk, issuer: "middle", ...o });
  ask("fine", [l(six), mine(six)], { sent: deep, issuers });
  ask(UNLISTED, [mine(six)], { sent: deep, issuers });
  ask(UNLISTED, [l(six)], { sent: deep, issuers });
  ask("fine", [mine(six)], { sent: deep, issuers, need: "first" });
  ask(UNLISTED, [l(six)], { sent: deep, issuers, need: "first" });
  ask("fine", [l(six)], { sent: deep, issuers, need: "none" });
  ask(UNLISTED, [], { sent: deep, issuers, alone: true });
  // 5 is another one's number here, and 9 is that of the authority between.
  ask("fine", [l(five), mine(six)], { sent: deep, issuers });
  ask(REVOKED, [l({ entries: [[9]] }), mine(six)], { sent: deep, issuers });
  for (const need of ["first", "none"]) ask(REVOKED, [l({ entries: [[9]] }), mine(six)], { sent: deep, issuers, need, alone: true });
  ask(REVOKED, [l(six), mine(five)], { sent: deep, issuers });
  // A second way, which nobody has revoked, is taken in place of the first.
  const again = certificate({ subject: "middle", issuer: "root", key: mk, by: rk, serial: [10], exts: [ca(0), usage(6)] });
  ask("fine", [l({ entries: [[9]] }), mine(six)], { sent: [...deep, again], issuers, alone: true });
  // What is trusted itself needs no list.
  ask("fine", [], { roots: deep.slice(0, 1), sent: deep.slice(0, 1), alone: true });
  ask("fine", [mine(six)], { roots: [between], sent: deep, issuers, alone: true });
  // But it is refused when one has it, with its issuer or without: the certificate of the other side, or an authority above it.
  const [five5, nine] = [l(five), l({ entries: [[9]] })], leaf = leafOf([5]);
  for (const need of ["all", "first", "none"]) {
    const more = { need, alone: true };
    for (const roots of [[root, leaf], [leaf, root], [leaf]]) {
      ask(REVOKED, [five5], { ...more, roots, sent: [leaf], issuers: [root] });
      ask("fine", [l(six)], { ...more, roots, sent: [leaf], issuers: [root] });
    }
    for (const roots of [[root, between], [between, root], [between]]) for (const sent of [deep, deep.slice(0, 1)]) {
      ask(REVOKED, [nine, mine(six)], { ...more, roots, sent, issuers });
      ask("fine", [l(six), mine(six)], { ...more, roots, sent, issuers });
    }
    // Another authority of the same name has given the number to somebody else, and a root is on its own list.
    ask("fine", [crl({ ...five, by: xk })], { ...more, roots: [leaf], sent: [leaf], issuers: [twin] });
    const top = rootOf({ serial: [5], exts: [ca(), names(host)] });
    ask("fine", [five5], { ...more, roots: [top], sent: [top], issuers: [root] });
    ask("fine", [l({ entries: [[5]] })], { ...more, roots: [top], sent: [leafOf([6])], issuers: [root] });
  }
  // A new key of the root, signed with the old one, has not signed itself.
  const turned = certificate({ subject: "root", issuer: "root", key: xk, by: rk, serial: [5], exts: [ca(), usage(6)] });
  const under = certificate({ subject: "leaf", issuer: "root", key: lk, by: xk, serial: [6], exts: [names(host)] });
  ask(REVOKED, [five5], { roots: [turned], sent: [under], issuers: [root], need: "none", alone: true });

  // Of two for the same the newer one counts, in whatever order they come.
  const old = l({ ...five, from: NOW - 3000 }), recent = l({ ...six, from: NOW - 1000 });
  for (const lists of [[old, recent], [recent, old]]) ask("fine", lists, { alone: true });
  for (const lists of [[l({ ...six, from: NOW - 3000 }), l({ ...five, from: NOW - 1000 })], [l({ ...five, from: NOW - 1000 }), l({ ...six, from: NOW - 3000 })]]) ask(REVOKED, lists);

  // Of the same day the one with the higher number counts. When neither is newer, what one of them has is revoked.
  const same = (entries, ...n) => l({ entries, from: NOW - 1000, exts: n.length ? [ext("2.5.29.20", tlv(2, n))] : undefined });
  const either = (answer, a, b, o = {}) => { for (const lists of [[a, b], [b, a], [a, b, a]]) ask(answer, lists, { ...o, alone: true }); };
  for (const [low, high] of [[[1], [2]], [[0], [1]], [[127], [0, 128]], [[0, 255], [1, 0]], [[1, 9], [2, 1]], [Array(20).fill(100), [101, ...Array(19).fill(0)]]]) {
    either(REVOKED, same([[5]], ...high), same([[6]], ...low));
    either("fine", same([[5]], ...low), same([[6]], ...high));
  }
  for (const [n, m] of [[[], []], [[7], [7]], [[], [7]]]) for (const need of ["all", "none"]) either(REVOKED, same([[5]], ...n), same([[6]], ...m), { need });
  // The day comes before the number, and a list after both replaces both.
  either("fine", l({ ...five, from: NOW - 2000, exts: [ext("2.5.29.20", int(9))] }), same([[6]], 3));
  ask("fine", [same([[5]], 7), same([[6]], 7), l({ ...six, from: NOW - 500 })], { alone: true });
  for (const n of [[], [128], [255], [0, 1], [0, 0]]) ask(UNREADABLE, [l({ ...six, exts: [ext("2.5.29.20", tlv(2, n))] })]);
  ask(UNREADABLE, [l({ ...six, exts: [ext("2.5.29.20", tlv(4, [1]))] })]);
  ask(STRANGE, [l({ ...six, exts: [ext("2.5.29.20", int(1), true)] })]);
  // One from the future takes the place of none that is good now, and of two from the future the later one stays.
  const later = (entries, more = 1000) => l({ entries, from: NOW + more, to: NOW + 9000 });
  for (const need of ["all", "none"]) {
    either(REVOKED, l(five), later([[6]]), { need });
    either(REVOKED, l(six), later([[5]]), { need });
    either("fine", l(six), later([[7]]), { need });
    either("fine", later([[6]], 2000), later([[5]]), { need: "none" });
  }

  // For whom a list is.
  const here = "http://lists.test/1.crl", there = "http://lists.test/2.crl";
  const placed = (...p) => ({ sent: [leafOf([5], points(...p))] });
  const partial = (uris, o, more = six) => l({ ...more, exts: [scope(uris, o)] });
  ask("fine", [partial([here])], placed([here]));
  ask("fine", [partial([there, here])], placed([here]));
  ask("fine", [partial([here])], placed([there], ["ldap://x", here]));
  ask(UNLISTED, [partial([here])], placed([there]));
  ask(UNLISTED, [partial([here])]);
  ask(UNLISTED, [partial([here])], placed([`${here}x`]));
  ask(UNLISTED, [partial([here])], placed([here.toUpperCase()]));
  ask("fine", [partial([here]), partial([there])], placed([there]));
  ask(UNLISTED, [partial([here]), partial(["x"])], placed([there]));
  // It is revoked wherever it stands.
  ask(REVOKED, [partial([here], {}, five)], placed([here]));
  ask(REVOKED, [partial([here], {}, five)], { ...placed([there]), alone: true });
  ask(REVOKED, [l(six), partial([here], {}, five)], { ...placed([there]), need: "none" });
  // A list for all will do, whatever the certificate says.
  ask("fine", [l(six)], placed([here]));
  // Places that leave out reasons, or are for the list of somebody else, or cannot be read.
  const place = tlv(160, tlv(160, at(here)));
  for (const p of [seq(place, tlv(129, [0, 128])), seq(place, tlv(162, tlv(164, name("other")))), seq(tlv(129, [0, 128])), seq(tlv(160, tlv(161, at(here)))), seq(), tlv(4, [1]), Buffer.from([48, 200])])
    ask(UNLISTED, [partial([here])], { ...placed(p), alone: true });
  ask("fine", [partial(undefined, { user: true })]);
  ask(UNLISTED, [partial(undefined, { authority: true })]);
  ask(UNLISTED, [partial(undefined, { user: true }), mine(six)], { sent: deep, issuers });
  ask("fine", [partial(undefined, { authority: true }), mine(six)], { sent: deep, issuers });
  ask("fine", [partial([here], { user: true })], placed([here]));
  ask("fine", [l({ ...six, exts: [scope([here], {}, false)] })], placed([here]));
  ask(UNLISTED, [l({ ...six, exts: [scope([here], {}, false)] })], { ...placed([there]), alone: true });
  // Some reasons only, certificates of others, attributes, a part of a name, and what is not well formed.
  for (const more of [tlv(131, [0, 128]), tlv(132, [255]), tlv(133, [255])]) ask(STRANGE, [partial([here], { more: [more] })], placed([here]));
  ask(STRANGE, [l({ ...six, exts: [ext("2.5.29.28", seq(tlv(160, tlv(161, seq(oid("2.5.4.3"), tlv(12, [65]))))), true)] })]);
  ask(UNREADABLE, [partial([here], { user: true, authority: true })], placed([here]));
  for (const content of [seq(), seq(tlv(160)), seq(tlv(160, tlv(160))), seq(tlv(129, [0])), seq(tlv(129, [1])), seq(tlv(130, [255]), tlv(129, [255])), seq(tlv(129, [255]), tlv(5)), tlv(5), Buffer.concat([seq(tlv(129, [255])), Buffer.from([0])]), [48, 5, 160, 200, 160, 3, 134]])
    ask(UNREADABLE, [l({ ...six, exts: [ext("2.5.29.28", content, true)] })]);

  // What else a list may say: only what is new since another one, and what nobody knows.
  ask(STRANGE, [l({ ...six, exts: [ext("2.5.29.27", int(1), true)] })]);
  ask(STRANGE, [l({ ...six, exts: [ext("2.5.29.27", int(1))] })]);
  ask(STRANGE, [l({ ...six, exts: [ext("1.2.3.4", seq(), true)] })]);
  ask("fine", [l({ ...six, exts: [ext("1.2.3.4", seq()), ext("2.5.29.20", int(1))] })]);
  ask(UNREADABLE, [l({ ...six, exts: [ext("2.5.29.20", int(1)), ext("2.5.29.20", int(1))] })]);
  ask(UNREADABLE, [l({ ...six, exts: [] })]);
  ask(UNREADABLE, [l({ ...six, exts: [ext("2.5.29.20", int(1))], version: [] })]);
  ask(UNREADABLE, [l({ ...six, version: int(0) })]);
  ask(UNREADABLE, [l({ ...six, version: int(2) })]);
  ask(UNREADABLE, [l({ ...six, exts: Array.from({ length: 65 }, (_, i) => ext(`1.2.3.${i}`, seq())) })]);
  const entry = (n, ...exts) => seq(tlv(2, [n]), time(NOW - 5000), seq(...exts)), version = int(1);
  for (const n of [0, 1, 2, 3, 4, 5, 6, 9, 10]) ask(REVOKED, [l({ version, entries: [entry(5, reason(n))] })]);
  // 8 takes a certificate off a list, which is only for lists of what is new.
  ask(STRANGE, [l({ version, entries: [entry(5, reason(8))] })]);
  for (const n of [7, 11, 255]) ask(UNREADABLE, [l({ version, entries: [entry(6, reason(n))] })]);
  ask(UNREADABLE, [l({ version, entries: [entry(6, ext("2.5.29.21", tlv(10, [0, 1])))] })]);
  ask(REVOKED, [l({ version, entries: [entry(5, reason(1), ext("2.5.29.24", tlv(24, Buffer.from("20260101000000Z"))))] })]);
  ask(STRANGE, [l({ version, entries: [entry(6, ext("2.5.29.29", seq(tlv(164, name("other"))), true))] })]);
  ask(STRANGE, [l({ version, entries: [entry(6, ext("2.5.29.29", seq(tlv(164, name("other")))))] })]);
  ask(STRANGE, [l({ version, entries: [entry(6, ext("1.2.3", seq(), true))] })]);
  ask(UNREADABLE, [l({ version, entries: [entry(6)] })]);
  ask(UNREADABLE, [l({ version, entries: [entry(6, reason(1), reason(1))] })]);
  ask(UNREADABLE, [l({ entries: [entry(6, reason(1))] })]);
  for (const e of [seq(tlv(2, [6])), seq(time(NOW)), seq(time(NOW), tlv(2, [6])), seq(tlv(2, [6]), tlv(23, Buffer.from("991332000000Z"))), seq(), tlv(49, tlv(2, [6]), time(NOW)), seq(tlv(2, [6]), time(NOW), tlv(5)), Buffer.from([48, 100, 2, 1, 6])])
    ask(UNREADABLE, [l({ version, entries: [[7], e] })]);

  // Lengths that reach too far, are written too long, or overlap what holds them.
  const plain = l(six);
  ask(UNREADABLE, [Buffer.concat([plain, Buffer.from([0])])]);
  ask(UNREADABLE, [l({ ...six, after: [tlv(5)] })]);
  for (const [i, n] of [[1, 1], [1, -1], [2, 1], [3, 1], [4, 1], [5, 1]]) { const b = Buffer.from(plain); b[i] += n; ask("!fine", [b]); }
  ask(UNREADABLE, [Buffer.from([48, 128, ...plain.subarray(2), 0, 0])]);
  ask(UNREADABLE, [Buffer.from([48, 132, 0, 0, 1, 0, ...plain.subarray(2)])]);
  // One with a bit of every byte changed, and one cut at every place: nobody has signed these.
  for (let i = 0; i < plain.length; i++) {
    const b = Buffer.from(plain);
    b[i] ^= 1 << i % 8;
    ask("!fine", [b]);
    if (i % 3 === 0) ask(UNREADABLE, [plain.subarray(0, i)]);
  }

  // What OpenSSL makes of an authority with three certificates.
  const conf = put("ca.cnf", `[ca]\ndefault_ca = x\n[x]\ndatabase = index\nserial = serial\nnew_certs_dir = .\ncrlnumber = number\ncertificate = ca.pem\nprivate_key = ca.key\ndefault_md = sha256\ndefault_crl_days = 3\ndefault_days = 3\npolicy = p\n[p]\ncommonName = supplied\n[plain]\n[number]\nauthorityKeyIdentifier = keyid\n[full]\nauthorityKeyIdentifier = keyid\nissuingDistributionPoint = critical,@place\n[place]\nfullname = URI:${here}\n[leaf]\nsubjectAltName = DNS:${host}\ncrlDistributionPoints = URI:${here}\n[top]\nbasicConstraints = critical,CA:TRUE\nkeyUsage = critical,keyCertSign,cRLSign\nsubjectKeyIdentifier = hash\n`);
  const openssl = (...args) => execFileSync("openssl", args, { cwd: dir, stdio: "pipe" });
  put("index", ""); put("serial", "0FA1\n"); put("number", "01\n");
  openssl("req", "-x509", "-newkey", "ec", "-pkeyopt", "ec_paramgen_curve:P-256", "-nodes", "-keyout", "ca.key", "-out", "ca.pem", "-subj", "/CN=Lists", "-days", "3", "-config", conf, "-extensions", "top");
  const der = (path) => new crypto.X509Certificate(readFileSync(join(dir, path))).raw;
  for (const n of [1, 2, 3]) {
    openssl("req", "-new", "-newkey", "ec", "-pkeyopt", "ec_paramgen_curve:P-256", "-nodes", "-keyout", `${n}.key`, "-out", `${n}.csr`, "-subj", `/CN=leaf ${n}`, "-config", conf);
    openssl("ca", "-batch", "-notext", "-config", conf, "-extensions", "leaf", "-in", `${n}.csr`, "-out", `${n}.pem`);
  }
  openssl("ca", "-config", conf, "-revoke", "1.pem", "-crl_reason", "keyCompromise");
  openssl("ca", "-config", conf, "-revoke", "2.pem", "-crl_reason", "certificateHold");
  // OpenSSL dates the lists with the time at which it runs, and allows no difference.
  const now = Math.floor(Date.now() / 1000) + 3600;
  for (const exts of [[], ["-crlexts", "number"], ["-crlexts", "full"]]) {
    openssl("ca", "-config", conf, "-gencrl", ...exts, "-out", "crl.pem");
    openssl("crl", "-in", "crl.pem", "-outform", "DER", "-out", "crl.der");
    for (const list of [readFileSync(join(dir, "crl.pem")), readFileSync(join(dir, "crl.der"))])
      for (const n of [1, 2, 3]) ask(n === 3 ? "fine" : REVOKED, [list], { roots: [der("ca.pem")], sent: [der(`${n}.pem`)], now });
  }
  rmSync(dir, { recursive: true });
  console.log(lines.join("\n"));
};

// For `lists.vow`: a root, a certificate that is on the list and one that is not, and the list.
const large = (dir, count) => {
  // 16 bytes each, as most authorities give them.
  const numbers = crypto.createHash("shake256", { outputLength: 16 * count }).update("numbers").digest();
  const one = (i) => { const n = Buffer.from(numbers.subarray(16 * i, 16 * i + 16)); n[0] = (n[0] & 127) | 64; return n; };
  const when = time(NOW - 5000), why = seq(reason(4));
  const entries = Array.from({ length: count }, (_, i) => seq(tlv(2, one(i)), when, why));
  const list = crl({ by: rk, version: int(1), entries: [Buffer.concat(entries)] });
  writeFileSync(join(dir, "list.der"), list);
  writeFileSync(join(dir, "list.pem"), pem("X509 CRL", list));
  writeFileSync(join(dir, "root.pem"), file(root));
  writeFileSync(join(dir, "bad.pem"), file(leafOf(one(count - 1))));
  writeFileSync(join(dir, "good.pem"), file(leafOf([7, ...one(0)])));
  console.log(list.length);
};

if (import.meta.url === pathToFileURL(process.argv[1]).href) process.argv[2] === "large" ? large(process.argv[3], Number(process.argv[4])) : main();
