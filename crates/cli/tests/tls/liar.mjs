// A server of TLS 1.3 (RFC 8446) made of Node's `crypto` alone, which has the right keys and can lie with them: what it encrypts and signs is
// good cryptography, and says something wrong. It knows X25519, AES-128-GCM and SHA-256.
import crypto from "node:crypto";
import net from "node:net";

const cat = (...parts) => Buffer.concat(parts.map((p) => (typeof p === "string" ? Buffer.from(p, "latin1") : Buffer.from(p))));
const u16 = (n) => [n >> 8, n & 255], u24 = (n) => [n >> 16, (n >> 8) & 255, n & 255];
const sha = (...parts) => crypto.createHash("sha256").update(cat(...parts)).digest();
const hmac = (key, ...parts) => crypto.createHmac("sha256", key).update(cat(...parts)).digest();
// HKDF-Expand-Label, for at most 32 bytes.
const expand = (secret, name, context, n = 32) => hmac(secret, u16(n), [6 + name.length], `tls13 ${name}`, [context.length], context, [1]).subarray(0, n);
const message = (kind, ...parts) => { const b = cat(...parts); return cat([kind], u24(b.length), b); };
const extension = (kind, ...parts) => { const b = cat(...parts); return cat(u16(kind), u16(b.length), b); };
const record = (kind, body) => cat([kind, 3, 3], u16(body.length), body);

// Encrypts records, one after the other. `as`: what stands in the head and what in the inner type.
class Out {
  constructor(secret) { this.key = expand(secret, "key", "", 16); this.iv = expand(secret, "iv", "", 12); this.n = 0; }
  seal(kind, body, { padding = 0 } = {}) {
    const nonce = Buffer.from(this.iv);
    nonce.writeUInt32BE((nonce.readUInt32BE(8) ^ this.n++) >>> 0, 8);
    const inner = cat(body, kind === null ? [] : [kind], Buffer.alloc(padding)), head = cat([23, 3, 3], u16(inner.length + 16));
    const c = crypto.createCipheriv("aes-128-gcm", this.key, nonce).setAAD(head);
    return cat(head, c.update(inner), c.final(), c.getAuthTag());
  }
}

// The first message of a client.
const hello = (s) => new Promise((done) => {
  let all = Buffer.alloc(0);
  s.on("data", function take(d) {
    all = cat(all, d);
    let body = Buffer.alloc(0);
    for (let at = 0; at + 5 <= all.length && at + 5 + all.readUInt16BE(at + 3) <= all.length; at += 5 + all.readUInt16BE(at + 3)) if (all[at] === 22) body = cat(body, all.subarray(at + 5, at + 5 + all.readUInt16BE(at + 3)));
    if (body.length < 4 || body.length < 4 + body.readUIntBE(1, 3)) return;
    s.off("data", take);
    s.on("data", () => {});
    done(body.subarray(0, 4 + body.readUIntBE(1, 3)));
  });
});
const shareOf = (m) => {
  let at = 38;
  const session = m.subarray(at + 1, at + 1 + m[at]);
  at += 1 + m[at];
  at += 2 + m.readUInt16BE(at);
  at += 1 + m[at] + 2;
  for (; at < m.length; at += 4 + m.readUInt16BE(at + 2)) if (m.readUInt16BE(at) === 51) for (let i = at + 6; i < at + 4 + m.readUInt16BE(at + 2); i += 4 + m.readUInt16BE(i + 2)) if (m.readUInt16BE(i) === 29) return { session, share: m.subarray(i + 4, i + 36) };
  throw new Error("the client has no key for X25519");
};

const SPACES = " ".repeat(64);
const signed = (text, by, o = {}) => {
  const pss = { padding: crypto.constants.RSA_PKCS1_PSS_PADDING, saltLength: o.saltLength ?? 32 };
  return crypto.sign(by.privateKey.asymmetricKeyType === "ed25519" ? null : o.hash ?? "sha256", text, by.privateKey.asymmetricKeyType === "rsa" ? { key: by.privateKey, ...(o.plain ? {} : pss) } : by.privateKey);
};

// Listens for one client after the other. `chain`: certificates as DER, `key`: the pair of the first one, `scheme`: how it signs. `lie` may replace each part of
// the handshake; it is given all that the server knows.
export const listen = (chain, key, scheme, lie = {}) => new Promise((done) => {
  const server = net.createServer(async (s) => {
    s.on("error", () => {});
    const first = await hello(s), { session, share } = shareOf(first);
    const mine = crypto.generateKeyPairSync("x25519"), prefix = Buffer.from("302a300506032b656e032100", "hex");
    const shared = crypto.diffieHellman({ privateKey: mine.privateKey, publicKey: crypto.createPublicKey({ key: cat(prefix, share), format: "der", type: "spki" }) });
    const point = lie.point ?? mine.publicKey.export({ format: "der", type: "spki" }).subarray(12);
    const o = { version: 0x0303, session, suite: 0x1301, packed: 0, chosen: 0x0304, more: [], ...lie.hello };
    const answer = message(2, u16(o.version), crypto.randomBytes(32), [o.session.length], o.session, u16(o.suite), [o.packed], ...(() => {
      const e = cat(extension(43, u16(o.chosen)), extension(51, u16(29), u16(32), point), ...o.more);
      return [u16(e.length), e];
    })());
    const zeros = Buffer.alloc(32), nothing = sha("");
    const hs = hmac(expand(hmac(zeros, zeros), "derived", nothing), lie.shared ?? shared);
    const both = sha(first, answer), ours = expand(hs, "s hs traffic", both), theirs = expand(hs, "c hs traffic", both);
    const main = hmac(expand(hs, "derived", nothing), zeros);
    const log = [first, answer];
    const say = (m) => (log.push(m), m);
    const ctx = { first, answer, log, ours, theirs, sha, hmac, expand, message, cat, u16 };
    const extensions = say(lie.extensions?.(ctx) ?? message(8, u16(0)));
    const list = cat(...(lie.chain ?? chain).flatMap((c) => [u24(c.length), c, u16(0)]));
    const certificate = say(message(11, [0], u24(list.length), list));
    const text = (o = {}) => cat(o.spaces ?? SPACES, o.name ?? "TLS 1.3, server CertificateVerify", [0], o.hash ?? sha(...log));
    const verify = say((() => {
      const v = lie.verify?.({ ...ctx, text }) ?? {}, signature = v.signature ?? signed(v.text ?? text(), v.key ?? key, v.how);
      return message(15, u16(v.scheme ?? scheme), u16(signature.length), signature);
    })());
    const finished = say(message(20, lie.finished?.(ctx) ?? hmac(expand(ours, "finished", ""), sha(...log))));
    const out = new Out(ours), later = () => new Out(expand(main, "s ap traffic", sha(...log)));
    const parts = { extensions, certificate, verify, finished };
    const flight = lie.flight?.({ ...ctx, ...parts, out }) ?? [out.seal(22, cat(extensions, certificate, verify, finished))];
    const app = later();
    const sent = lie.sent?.({ ...ctx, ...parts, out, app }) ?? [app.seal(23, "hello"), app.seal(21, [1, 0])];
    s.write(cat(lie.first ? lie.first({ ...ctx, ...parts }) : record(22, answer), ...flight, ...sent));
    s.end();
  });
  server.listen(0, "127.0.0.1", () => done({ port: server.address().port, stop: () => server.close() }));
});

// What a server may do, and what a client takes from it: `hello`, and no error.
export const honest = {
  "as it is": {},
  "each byte in a record": { flight: ({ extensions, certificate, verify, finished, out, cat }) => [...cat(extensions, certificate, verify, finished)].map((b) => out.seal(22, [b])) },
  "cut in the heads of the messages": { flight: ({ extensions, certificate, verify, finished, out, cat }) => [out.seal(22, cat(extensions, certificate.subarray(0, 1))), out.seal(22, cat(certificate.subarray(1), verify.subarray(0, 3))), out.seal(22, cat(verify.subarray(3), finished.subarray(0, 4))), out.seal(22, finished.subarray(4))] },
  "padded": { flight: ({ extensions, certificate, verify, finished, out }) => [extensions, certificate, verify, finished].map((m, i) => out.seal(22, m, { padding: 1 + 700 * i })) },
  "with a record of the old protocol": { flight: ({ extensions, certificate, verify, finished, out, cat }) => [record(20, [1]), out.seal(22, cat(extensions, certificate)), record(20, [1]), out.seal(22, cat(verify, finished))] },
  "the first message in pieces": { first: ({ answer }) => cat(record(22, answer.subarray(0, 3)), record(22, answer.subarray(3, 50)), record(22, answer.subarray(50))) },
  "the largest record": { sent: ({ app }) => [app.seal(23, cat("hello", Buffer.alloc(0)), { padding: 16384 - 5 }), app.seal(21, [1, 0])] },
  "empty data": { sent: ({ app }) => [app.seal(23, ""), app.seal(23, "hel"), app.seal(23, "", { padding: 9 }), app.seal(23, "lo"), app.seal(21, [1, 0])] },
  "data behind the goodbye": { sent: ({ app }) => [app.seal(23, "hello"), app.seal(21, [1, 0]), app.seal(23, "more")] },
};

// What no client may take. `other`: a pair whose certificate the client trusts as well, `rsa`: whether the key is one for RSA.
export const lies = (other, rsa) => {
  let old;
  const all = ({ extensions, certificate, verify, finished, cat }) => cat(extensions, certificate, verify, finished);
  return {
    // What the signature is about.
    "a signature over the messages without the certificate": { verify: ({ text, log, sha }) => ({ text: text({ hash: sha(...log.slice(0, 3)) }) }) },
    "a signature over the first messages": { verify: ({ text, log, sha }) => ({ text: text({ hash: sha(...log.slice(0, 2)) }) }) },
    "a signature over nothing": { verify: ({ text, sha }) => ({ text: text({ hash: sha("") }) }) },
    "a signature from another connection": { verify: ({ text }) => { const was = old ?? text({ hash: crypto.randomBytes(32) }); old = text(); return { text: was }; } },
    "the signature of a client": { verify: ({ text }) => ({ text: text({ name: "TLS 1.3, client CertificateVerify" }) }) },
    "a signature without the spaces": { verify: ({ text }) => ({ text: text({ spaces: "" }) }) },
    "a signature over the hash alone": { verify: ({ log, sha }) => ({ text: sha(...log) }) },
    "a signature with another key": { verify: () => ({ key: other }) },
    "an empty signature": { verify: () => ({ signature: Buffer.alloc(0) }) },
    "a signature with a scheme that nobody knows": { verify: () => ({ scheme: 0x0999 }) },
    ...(rsa ? {
      "a signature of the old kind": { verify: () => ({ scheme: 0x0401, how: { plain: true } }) },
      "a signature of the old kind with the name of the new one": { verify: () => ({ how: { plain: true } }) },
      "another salt": { verify: () => ({ how: { saltLength: 20 } }) },
      "another hash": { verify: () => ({ how: { hash: "sha384", saltLength: 48 } }) },
      "SHA-1": { verify: () => ({ scheme: 0x0201, how: { hash: "sha1", plain: true } }) },
    } : {
      "another hash": { verify: () => ({ how: { hash: "sha384" } }) },
      "the name of another curve": { verify: () => ({ scheme: 0x0503, how: { hash: "sha384" } }) },
      "SHA-1": { verify: () => ({ scheme: 0x0203, how: { hash: "sha1" } }) },
    }),
    // The client would wait for as long as the server likes.
    "empty data without end": { sent: ({ app }) => [...Array.from({ length: 66000 }, () => app.seal(23, "")), app.seal(23, "hello"), app.seal(21, [1, 0])] },
    // The end of the handshake.
    "the end with the client's key": { finished: ({ hmac, expand, theirs, sha, log }) => hmac(expand(theirs, "finished", ""), sha(...log)) },
    "the end without the signature": { finished: ({ hmac, expand, ours, sha, log }) => hmac(expand(ours, "finished", ""), sha(...log.slice(0, -1))) },
    "the end of nothing": { finished: ({ hmac, expand, ours, sha }) => hmac(expand(ours, "finished", ""), sha("")) },
    "an end that is short": { finished: ({ hmac, expand, ours, sha, log }) => hmac(expand(ours, "finished", ""), sha(...log)).subarray(0, 31) },
    "an end that is empty": { finished: () => Buffer.alloc(0) },
    "an end of zeros": { finished: () => Buffer.alloc(32) },
    // Messages that are missing, or in another order.
    "no certificate": { flight: ({ extensions, finished, out, cat }) => [out.seal(22, cat(extensions, finished))] },
    "an empty certificate": { chain: [] },
    "no signature": { flight: ({ extensions, certificate, finished, out, cat }) => [out.seal(22, cat(extensions, certificate, finished))] },
    "no end": { flight: ({ extensions, certificate, verify, out, cat }) => [out.seal(22, cat(extensions, certificate, verify))] },
    "the signature first": { flight: ({ extensions, certificate, verify, finished, out, cat }) => [out.seal(22, cat(extensions, verify, certificate, finished))] },
    "the signature twice": { flight: ({ extensions, certificate, verify, finished, out, cat }) => [out.seal(22, cat(extensions, certificate, verify, verify, finished))] },
    "nothing is encrypted": { flight: (c) => [record(22, all(c))] },
    "the certificate is not encrypted": { flight: ({ extensions, certificate, verify, finished, out, cat }) => [out.seal(22, extensions), record(22, certificate), out.seal(22, cat(verify, finished))] },
    // Records.
    "the first message together with the next": { first: ({ answer, extensions, cat }) => record(22, cat(answer, extensions)) },
    "a ticket together with the end": { flight: (c) => [c.out.seal(22, c.cat(all(c), c.message(4, Buffer.alloc(13))))] },
    "an empty piece of a message": { flight: (c) => [c.out.seal(22, ""), c.out.seal(22, all(c))] },
    "a warning in the middle of a message": { flight: (c) => [c.out.seal(22, all(c).subarray(0, 9)), c.out.seal(21, [1, 90]), c.out.seal(22, all(c).subarray(9))] },
    "data before the end": { flight: ({ extensions, certificate, verify, finished, out, cat }) => [out.seal(22, cat(extensions, certificate, verify)), out.seal(23, "early"), out.seal(22, finished)] },
    "a record without a kind": { flight: (c) => [c.out.seal(null, "", { padding: 5 }), c.out.seal(22, all(c))] },
    "records that changed places": { flight: ({ extensions, certificate, verify, finished, out, cat }) => { const a = out.seal(22, cat(extensions, certificate)), b = out.seal(22, cat(verify, finished)); return [b, a]; } },
    "a record twice": { flight: ({ extensions, certificate, verify, finished, out, cat }) => { const a = out.seal(22, extensions); return [a, a, out.seal(22, cat(certificate, verify, finished))]; } },
    "data with the keys of the handshake": { sent: ({ out }) => [out.seal(23, "hello"), out.seal(21, [1, 0])] },
    "a record that is too long": { sent: ({ app }) => [app.seal(23, Buffer.alloc(16385)), app.seal(21, [1, 0])] },
    "data that is not encrypted": { sent: ({ app }) => [record(23, cat("hello")), app.seal(21, [1, 0])] },
    // The first message.
    "another protocol": { hello: { chosen: 0x0303 } }, "a cipher that was not offered": { hello: { suite: 0x1304 } }, "a session that is not ours": { hello: { session: Buffer.alloc(32, 7) } },
    "a packed connection": { hello: { packed: 1 } }, "an extension that was not asked for": { hello: { more: [extension(16, [0, 3, 2], "h2")] } },
    "a key that makes every secret zero": { point: Buffer.alloc(32), shared: Buffer.alloc(32) },
    "a protocol for the application that was not asked for": { extensions: ({ message, cat, u16 }) => message(8, u16(9), extension(16, [0, 3, 2], "h2")) },
    "a key among the encrypted extensions": { extensions: ({ message, u16 }) => message(8, u16(8), extension(51, u16(29), u16(0))) },
    // The end of the connection.
    "the end in the middle of the handshake": { flight: ({ extensions, certificate, out, cat }) => [out.seal(22, cat(extensions, certificate))], sent: () => [] },
    "a goodbye in the handshake": { flight: ({ extensions, certificate, out, cat }) => [out.seal(22, cat(extensions, certificate)), out.seal(21, [1, 0])], sent: () => [] },
    "no goodbye": { sent: ({ app }) => [app.seal(23, "hello")] },
    "a goodbye that is not encrypted": { sent: ({ app }) => [app.seal(23, "hello"), record(21, [1, 0])] },
    "a goodbye with the keys of the handshake": { sent: ({ app, out }) => [app.seal(23, "hello"), out.seal(21, [1, 0])] },
  };
};
