// `std/tls.vow` against other implementations: OpenSSL's programs and Node. `node talk.mjs PEER DIR SEED STEP`:
// `PEER` is the program made from `peer.vow`, `DIR` a directory for files, and of the attacks on the bytes of
// a connection every `STEP`th is made. `PARTS` in the environment names the parts to run; `web` needs two
// programs in `SERVER` and `FETCH`. Everything is on this machine. Prints one line per check that fails,
// and at the end how many there were.
import crypto from "node:crypto";
import { readFileSync, writeFileSync } from "node:fs";
import http from "node:http";
import https from "node:https";
import net from "node:net";
import tls from "node:tls";
import { ca, certificate, file, names, ocsp, pair, pem, purposes, staple, usage, CLIENT, SERVER } from "../crypto/certs.mjs";
import { spawn } from "../outside/children.mjs";
import { honest, lies as liesOf, listen as liar } from "./liar.mjs";

const [PEER, DIR, SEED = "1", STEP = "17"] = process.argv.slice(2);
const step = Number(STEP);
let checks = 0, wrong = 0;
const check = (what, ok, more = "") => {
  checks++;
  if (!ok) { wrong++; console.log(`wrong: ${what} ${String(more).slice(0, 300)}`); }
};
const sleep = (ms) => new Promise((done) => setTimeout(done, ms));

// ----- Certificates -----

const now = Math.floor(Date.now() / 1000), day = 86400;
const times = { from: now - day, to: now + 3 * day };
const root = pair("P-384", 1), middle = pair("P-256", 2), other = pair("P-256", 4);
const self = (subject, key) => certificate({ ...times, subject, issuer: subject, key, exts: [ca(), usage(6)] });
const top = self("Root", root);
const between = certificate({ ...times, subject: "Middle", issuer: "Root", key: middle, by: root, exts: [ca(0), usage(6)] });
const good = [names("localhost", "example.test", "*.wild.test", "127.0.0.1"), usage(128), purposes(SERVER)];
const leaf = (o = {}) => certificate({ ...times, subject: "leaf", issuer: "Middle", key: pair("P-256", 3), by: middle, exts: good, ...o });
const put = (name, text) => { const path = `${DIR}/${name}`; writeFileSync(path, text); return path; };
const keep = (name, key, ...chain) => ({
  name, chain: put(`${name}.pem`, file(...chain)), rest: chain.length > 1 ? ["-cert_chain", put(`${name}.rest.pem`, file(...chain.slice(1)))] : [], key: put(`${name}.key`, key.privateKey.export({ format: "pem", type: "pkcs8" })),
});
const roots = put("roots.pem", file(self("Another", other), top));
const kinds = [["p256", "P-256"], ["p384", "P-384"], ["rsa2048", "2048"], ["rsa3072", "3072"], ["rsa4096", "4096"], ["ed25519", "Ed25519"]];
const ids = Object.fromEntries(kinds.map(([name, kind]) => [name, keep(name, pair(kind, 3), leaf({ key: pair(kind, 3) }), between)]));

// Clients, which have no name that matters.
const forClients = [usage(128), purposes(CLIENT)];
const mine = Object.fromEntries(kinds.map(([name, kind]) => [name, keep(`my-${name}`, pair(kind, 7), leaf({ key: pair(kind, 7), exts: forClients }), between)]));

// ----- Programs -----

// Runs a program to its end. `out` is what it wrote, or with `hashed` the hash of that.
// Its input ends at once, or when `until` stands in its output. `heard` gets the output as it comes.
const run = (command, args, { input = "", limit = 20000, hashed = false, until = "", heard = () => {} } = {}) => new Promise((done) => {
  const p = spawn(command, args);
  const hash = crypto.createHash("sha256"), parts = [], errors = [];
  const timer = setTimeout(() => p.kill("SIGKILL"), limit);
  p.stdout.on("data", (d) => {
    if (hashed) hash.update(d); else parts.push(d);
    heard(d);
    if (until && Buffer.concat(parts).includes(until)) p.stdin.end();
  });
  p.stderr.on("data", (d) => errors.push(d));
  p.stdin.on("error", () => {});
  if (input) p.stdin.write(input);
  if (!until) p.stdin.end();
  p.on("close", (code, signal) => {
    clearTimeout(timer);
    done({ code, signal, out: hashed ? hash.digest("hex") : Buffer.concat(parts), err: Buffer.concat(errors).toString() });
  });
});

// Starts our server for `count` connections: its port, and what it says at its end.
const serve = (id, { mode = "echo", count = 1, protocol = "", data = "", limit = 5000, wait = limit, asks = "", must = "", status = "" } = {}) => new Promise((done) => {
  const p = spawn(PEER, ["server", id.chain, id.key, protocol, mode, String(count), data, String(limit), String(wait), asks, must, status]);
  let out = "", err = "";
  p.stderr.on("data", (d) => (err += d));
  // It waits for a connection without a limit, and the program that should make one may have ended at once.
  const timer = setTimeout(() => p.kill("SIGKILL"), 60000 + 4 * wait);
  const end = new Promise((ended) => p.on("close", (code, signal) => { clearTimeout(timer); ended({ code, signal, err }); }));
  p.stdout.on("data", (d) => { out += d; if (out.endsWith("\n")) done({ port: Number(out), end, stop: () => p.kill("SIGKILL"), said: () => err }); });
});

const client = (port, { host = "localhost", trust = roots, protocol = "", data = "", limit = 5000, wait = limit, ...rest } = {}) =>
  run(PEER, ["client", String(port), host, trust, protocol, data, String(limit), String(wait)], { ...rest, limit: 20000 + 4 * limit });

let last = 21000 + (process.pid * 7) % 9000;
// What OpenSSL says when it cannot have a port. On Windows it has no text for the errors of sockets: 10048, somebody has the port, and
// 10013, the system keeps it for itself.
const taken = /in use|error:8000(2740|271D):/i;
// OpenSSL's server, which must be listening before this ends. If something else has the port, it takes the next one.
const openssl = async (id, args, use) => {
  for (let attempt = 0; attempt < 20; attempt++) {
    const port = last++;
    const p = spawn("openssl", ["s_server", "-accept", `127.0.0.1:${port}`, "-cert", id.chain, ...id.rest, "-key", id.key, "-tls1_3", ...args]);
    let said = "", ended = false;
    p.stdout.on("data", (d) => (said += d));
    p.stderr.on("data", (d) => (said += d));
    p.on("close", () => (ended = true));
    try {
      // On a busy machine it may take seconds.
      for (let i = 0; i < 6000 && !ended && !said.includes("ACCEPT"); i++) await sleep(10);
      if (said.includes("ACCEPT")) return await use(port, p, () => said);
      if (!taken.test(said)) throw new Error(`openssl s_server ${args.join(" ")} does not listen: ${said}`);
    } finally { p.kill("SIGKILL"); }
  }
  throw new Error("no port for openssl s_server");
};

// Types text, and `k` and `K` to change keys, into a program of OpenSSL's, and `Q` at the end. It knows a command only
// at the beginning of what it reads at once, and leaves out the rest. So each line waits for what the one before it does:
// `text()` has the lines that arrived, and in `said()` the expression `changed` stands for every change.
const type = async (p, lines, text, said, changed) => {
  let changes = 0;
  for (const x of lines) {
    const command = x === "k" || x === "K";
    if (command) changes++;
    const done = () => command ? (said().match(changed) ?? []).length >= changes : text().includes(`${x}\n`);
    p.stdin.write(`${x}\n`);
    for (let i = 0; i < 400 && !done(); i++) await sleep(10);
  }
  p.stdin.write("Q\n");
};
const typed = ["one", "k", "two", "K", "three", "K", "K", "four"];

// How much is done at the same time.
const WIDTH = 4;
// Also that an error came again when the program went on to read after it, see `stays_over`.
const clean = (r) => r.code === 0 && r.signal === null && !/^(read after an error|the end after an error|another error)/m.test(r.err ?? "");
const suites = ["TLS_CHACHA20_POLY1305_SHA256", "TLS_AES_128_GCM_SHA256", "TLS_AES_256_GCM_SHA384"];
const request = put("request.txt", "GET / HTTP/1.0\r\n\r\n");
const small = put("small.txt", "hello\n");

// ----- Our client and OpenSSL's server -----

const withServers = async () => {
  for (const id of Object.values(ids)) for (const suite of suites) {
    await openssl(id, ["-www", "-ciphersuites", suite], async (port) => {
      const r = await client(port, { data: request });
      check(`client, ${id.name}, ${suite}`, clean(r) && r.err === "connected\n" && r.out.includes(`New, TLSv1.3, Cipher is ${suite}`), r.err);
    });
  }
  const forms = {
    "another group": ["-groups", "P-256"], "another hello with a cookie": ["-stateless"], "both": ["-stateless", "-groups", "P-256"], "both, with SHA-384": ["-stateless", "-groups", "P-256", "-ciphersuites", "TLS_AES_256_GCM_SHA384"],
    "wants a certificate": ["-verify", "1"], "wants one and another hello": ["-verify", "1", "-groups", "P-256"], "no tickets": ["-num_tickets", "0"],
    "many tickets": ["-num_tickets", "20"], "short records": ["-max_send_frag", "512"], "padded records": ["-record_padding", "512"], "no middlebox": ["-no_middlebox"],
  };
  for (const [what, args] of Object.entries(forms)) {
    await openssl(ids.p256, ["-www", ...args], async (port) => {
      const r = await client(port, { data: request });
      check(`client, server ${what}`, clean(r) && r.err === "connected\n" && r.out.includes("New, TLSv1.3"), r.err);
    });
  }
  const refusals = { "P-521 only": ["-groups", "P-521"], "a certificate must be shown": ["-Verify", "1"] };
  for (const [what, args] of Object.entries(refusals)) {
    await openssl(ids.p256, ["-www", ...args], async (port) => {
      const r = await client(port, { data: request });
      check(`client, server refuses: ${what}`, clean(r) && r.err.includes("says the other side"), r.err);
    });
  }
  // Nothing goes missing without a word: this server ends without the goodbye that TLS asks for.
  // `k` and `K` change the server's key; with `K` it wants a new one of ours.
  // `-msg` says when it has sent the message about that; what it prints otherwise stays in its buffer.
  await openssl(ids.p256, ["-msg"], async (port, p, said) => {
    let text = "";
    const answer = client(port, { data: small, heard: (d) => (text += d) });
    for (let i = 0; i < 200 && !said().includes("hello"); i++) await sleep(10);
    await type(p, typed, () => text, said, /^>>> .*KeyUpdate/gm);
    const r = await answer;
    check("client, the server's keys change", clean(r) && r.err === "connected\nread: the connection was cut off\n" && r.out.toString() === "one\ntwo\nthree\nfour\n", `${r.code} ${r.signal} ${r.err}${r.out} ${said().slice(-150)}`);
  });
};

// ----- Certificates that are wrong -----

const refusals = async () => {
  const bent = Buffer.from(leaf());
  bent[bent.length - 9] ^= 1;
  const cases = {
    good: [[leaf(), between], "localhost", ""],
    "good for a wildcard": [[leaf(), between], "a.wild.test", ""],
    "good for an address": [[leaf(), between], "127.0.0.1", ""],
    "good, the root is sent, too": [[leaf(), between, top], "localhost", ""],
    "good, in another order": [[leaf(), top, between], "localhost", ""],
    "for another name": [[leaf(), between], "other.test", "for another name"],
    "for another address": [[leaf(), between], "127.0.0.2", "for another name"],
    "wildcard for two labels": [[leaf(), between], "a.b.wild.test", "for another name"],
    "expired": [[leaf({ from: now - 2 * day, to: now - day }), between], "localhost", "expired"],
    "not valid yet": [[leaf({ from: now + day, to: now + 2 * day }), between], "localhost", "not valid yet"],
    "no way to a root": [[leaf()], "localhost", "nobody who is trusted"],
    "from nobody": [[leaf({ subject: "leaf", issuer: "leaf", by: pair("P-256", 3) })], "localhost", "nobody who is trusted"],
    "a broken signature": [[bent, between], "localhost", "signature"],
    "signed by another key": [[leaf({ by: other }), between], "localhost", "signature"],
    "for clients": [[leaf({ exts: [names("localhost"), usage(128), purposes(CLIENT)] }), between], "localhost", "use"],
    "for keys only": [[leaf({ exts: [names("localhost"), usage(32), purposes(SERVER)] }), between], "localhost", "use"],
    "from one that is no authority": [[leaf({ issuer: "leaf", by: pair("P-256", 3), key: pair("P-256", 5), subject: "deep" }), leaf(), between], "localhost", "use", 5],
  };
  for (const [what, [chain, host, reason, key = 3]] of Object.entries(cases)) {
    const id = keep("case", pair("P-256", key), ...chain);
    await openssl(id, ["-www"], async (port) => {
      const r = await client(port, { host, data: request });
      const text = r.err.trim();
      check(`certificate ${what}`, clean(r) && (reason ? text.startsWith("handshake: ") && text.includes(reason) && r.out.length === 0 : text === "connected"), text);
    });
  }
  // The certificate of the server itself is what is trusted.
  const own = certificate({ ...times, subject: "own", issuer: "own", key: pair("P-256", 6), exts: [names("localhost")] });
  const id = keep("own", pair("P-256", 6), own);
  await openssl(id, ["-www"], async (port) => {
    const r = await client(port, { trust: id.chain, data: request });
    check("a certificate that is trusted itself", r.err === "connected\n", r.err);
    const s = await client(port, { data: request });
    check("a certificate that signs itself", s.err.startsWith("handshake: "), s.err);
  });
  const r = await client(1, { trust: put("empty.pem", "nothing\n") });
  check("no roots", r.err.startsWith("roots: no trusted certificates"), r.err);
  for (const [what, chain, key] of [["another key", ids.p256.chain, ids.p384.key], ["no key", ids.p256.chain, ids.p256.chain], ["no certificate", ids.p256.key, ids.p256.key], ["another kind of key", ids.p256.chain, ids.rsa2048.key]]) {
    const r = await run(PEER, ["server", chain, key, "", "echo", "1"]);
    check(`identity with ${what}`, clean(r) && r.err.startsWith("identity: no certificate"), r.err);
  }
};

// ----- Our server and OpenSSL's client -----

const withClients = async () => {
  const ask = async (id, args, options = {}) => {
    const s = await serve(id, options);
    const r = await run("openssl", ["s_client", "-connect", `127.0.0.1:${s.port}`, "-CAfile", roots, "-verify_return_error", ...args], { input: "hello\n", until: "\nhello\n", limit: 8000 });
    const end = await s.end;
    return { r, end, out: r.out.toString() + r.err };
  };
  for (const id of Object.values(ids)) for (const suite of suites) {
    const { r, end, out } = await ask(id, ["-ciphersuites", suite, "-servername", "localhost", "-verify_hostname", "localhost"]);
    check(`server, ${id.name}, ${suite}`, clean(end) && end.err === "" && r.code === 0 && out.includes(`Cipher is ${suite}`) && out.includes("Verify return code: 0 (ok)") && out.includes("\nhello\n"), end.err + out.slice(-300));
  }
  const forms = {
    "P-256": ["-groups", "P-256"], "asked again": ["-groups", "P-521:P-256"], "asked again for x25519": ["-groups", "P-521:X25519"], "asked again, with SHA-384": ["-groups", "P-521:P-256", "-ciphersuites", "TLS_AES_256_GCM_SHA384"], "short records": ["-max_send_frag", "512"],
    "padded records": ["-record_padding", "333"], "no middlebox": ["-no_middlebox"], "RSA first": ["-sigalgs", "RSA-PSS+SHA256:ECDSA+SHA256"], "all versions": ["-max_protocol", "TLSv1.3", "-min_protocol", "TLSv1"],
  };
  for (const [what, args] of Object.entries(forms)) {
    const { end, out } = await ask(ids.p256, args);
    check(`server, client ${what}`, clean(end) && end.err === "" && out.includes("\nhello\n"), end.err + out.slice(-300));
  }
  for (const [hash, args] of [["SHA384", "RSA-PSS+SHA384"], ["SHA512", "RSA-PSS+SHA512"]]) {
    const { end, out } = await ask(ids.rsa2048, ["-sigalgs", `${args}:ECDSA+SHA256`]);
    check(`server, signs with ${hash}`, end.err === "" && out.includes(`Peer signing digest: ${hash}`) && out.includes("\nhello\n"), end.err + out.slice(-300));
  }
  const bad = {
    "TLS 1.2": [["-tls1_2"], "no version"], "P-521 only": [["-groups", "P-521"], "no cipher or key exchange"], "another cipher": [["-ciphersuites", "TLS_AES_128_CCM_SHA256"], "no cipher or key exchange"], "RSA only": [["-sigalgs", "RSA-PSS+SHA256"], "no cipher or key exchange"],
    "another protocol": [["-alpn", "h2"], "no protocol", { protocol: "http/1.1" }], "no trust": [["-CAfile", ids.p256.chain, "-no-CApath", "-no-CAstore"], "says the other side"],
  };
  for (const [what, [args, reason, options]] of Object.entries(bad)) {
    const { end } = await ask(ids.p256, args, options);
    check(`server refuses ${what}`, clean(end) && end.err.startsWith("handshake: ") && end.err.includes(reason), end.err);
  }
  const { out } = await ask(ids.p256, ["-alpn", "h2,http/1.1"], { protocol: "http/1.1" });
  check("server, protocol", out.includes("ALPN protocol: http/1.1") && out.includes("\nhello\n"), out.slice(-300));
  const none = await ask(ids.p256, ["-alpn", "h2,http/1.1"]);
  check("server, any protocol", none.out.includes("No ALPN negotiated") && none.out.includes("\nhello\n"), none.out.slice(-300));
  // The client's keys change, and it wants new ones of ours.
  const s = await serve(ids.p256);
  const p = spawn("openssl", ["s_client", "-connect", `127.0.0.1:${s.port}`, "-CAfile", roots]);
  let text = "", said = "";
  p.stdout.on("data", (d) => (text += d));
  p.stderr.on("data", (d) => (said += d));
  for (let i = 0; i < 300 && !text.includes("Verify return code"); i++) await sleep(10);
  await type(p, typed, () => text, () => said, /^KEYUPDATE$/gm);
  const end = await s.end;
  p.kill();
  check("server, the client's keys change", clean(end) && end.err === "" && ["one", "two", "three", "four"].every((x) => text.includes(`\n${x}\n`)), end.err + text.slice(-200));
};

// ----- Node, and much data -----

const big = async () => {
  const data = crypto.createHash("shake256", { outputLength: 1 << 20 }).update(SEED).digest();
  const size = Number(process.env.SIZE ?? 20) << 20;
  const path = put("big", Buffer.concat(Array(size >> 20).fill(data)));
  const hash = crypto.createHash("sha256").update(readFileSync(path)).digest("hex");
  const both = crypto.createHash("sha256").update(hash).update(readFileSync(path)).digest("hex");
  const connect = (port, use, options = {}) => new Promise((done) => {
    const parts = crypto.createHash("sha256");
    const c = tls.connect({ port, host: "127.0.0.1", ca: readFileSync(roots), servername: "example.test", minVersion: "TLSv1.3", ...options }, () => use(c));
    let n = 0, few = Buffer.alloc(0);
    c.on("data", (d) => { parts.update(d); n += d.length; if (n < 1000) few = Buffer.concat([few, d]); });
    c.on("error", (e) => done({ error: e.message }));
    c.on("end", () => done({ n, hash: parts.digest("hex"), few, suite: c.getCipher()?.standardName }));
  });
  for (const suite of suites) {
    let said = "";
    const server = tls.createServer({ cert: readFileSync(ids.p256.chain), key: readFileSync(ids.p256.key), minVersion: "TLSv1.3", ciphers: suite, ALPNProtocols: ["http/1.1"] }, (c) => {
      const h = crypto.createHash("sha256");
      let n = 0;
      said = c.getCipher().standardName;
      c.on("error", () => {});
      c.on("data", (d) => {
        h.update(d);
        n += d.length;
        if (n === size) { c.write(h.digest("hex")); c.end(readFileSync(path)); }
      });
    });
    await new Promise((done) => server.listen(0, "127.0.0.1", done));
    const r = await client(server.address().port, { protocol: "http/1.1", data: path, hashed: true, limit: 60000 });
    check(`client and Node, much data both ways, ${suite}`, clean(r) && r.err === "connected\n" && r.out === both && said === suite, r.err + said);
    server.close();
    let s = await serve(ids.p256, { mode: "hash" });
    let x = await connect(s.port, (c) => c.end(readFileSync(path)), { ciphers: suite });
    let end = await s.end;
    check(`server and Node, much data in, ${suite}`, clean(end) && end.err === "" && x.few?.toString("hex") === hash, end.err + x.error);
    s = await serve(ids.rsa2048, { mode: "send", data: path });
    x = await connect(s.port, () => {}, { ciphers: suite });
    end = await s.end;
    check(`server and Node, much data out, ${suite}`, clean(end) && end.err === "" && x.hash === hash && x.suite === suite, end.err + x.error + x.suite);
  }
  // Many small records there, and back again each on its own.
  const s = await serve(ids.p256);
  const count = 5000;
  const x = await connect(s.port, async (c) => {
    c.setNoDelay(true);
    for (let i = 0; i < count; i++) { c.write(data.subarray(i, i + 1 + (i % 3))); if (i % 50 === 0) await sleep(0); }
    c.end();
  });
  const end = await s.end;
  const sent = crypto.createHash("sha256");
  for (let i = 0; i < count; i++) sent.update(data.subarray(i, i + 1 + (i % 3)));
  check("server and Node, small records", clean(end) && end.err === "" && x.hash === sent.digest("hex"), end.err + x.error);
};

// ----- Attacks on the messages before they are encrypted -----

const memory = async () => {
  for (const [id, by, each] of [[ids.p256, "", step], [ids.rsa2048, "http/1.1", 4 * step]]) {
    const r = await run(PEER, ["memory", id.chain, id.key, roots, "localhost", by, SEED, String(each), mine.p256.chain, mine.p256.key], { limit: 600000 });
    check(`changed messages, ${id.name}`, clean(r) && r.err === "" && /^\d{3,} handshakes, wrong: 0\n$/.test(r.out.toString()), r.err + r.out);
  }
};

// ----- Sessions, certificates of clients, answers about certificates -----

// Our client, which comes back `count` times: what it says about each time.
const revisit = async (port, { count = 3, protocol = "", strict = "", me = { chain: "", key: "" }, data = request, trust = roots } = {}) => {
  const r = await run(PEER, ["revisit", String(port), "localhost", trust, protocol, String(count), strict, me.chain, me.key, data]);
  return { ...r, said: r.out.toString().trim().split("\n").join(", ") + r.err.trim() };
};

const sessions = async () => {
  {
    const r = await run(PEER, ["again", ids.p256.chain, ids.p256.key, roots, mine.p256.chain, mine.p256.key]);
    const lines = r.out.toString().trim().split("\n"), bad = lines.filter((l) => !l.startsWith("ok "));
    check("in memory", clean(r) && r.err === "" && lines.length === 145 && bad.length === 0, r.err + bad.join("; ") + lines.length);
  }
  // Our client comes back to OpenSSL's server, which has to say that it knows it.
  for (const suite of suites) for (const args of [[], ["-stateless"], ["-groups", "P-256"], ["-no_ticket"]]) {
    await openssl(ids.p256, ["-www", "-ciphersuites", suite, ...args], async (port, p, said) => {
      const r = await revisit(port);
      check(`sessions, client, ${suite} ${args}`, clean(r) && r.said === "new , resumed , resumed", r.said + said().slice(-200));
    });
  }
  await openssl(ids.p256, ["-www", "-num_tickets", "0"], async (port) => {
    const r = await revisit(port);
    check("sessions, client without tickets", r.said === "new , new , new", r.said);
  });
  // OpenSSL's client comes back to our server.
  for (const suite of suites) for (const more of [[], ["-groups", "P-521:P-256"], ["-groups", "X25519"]]) {
    const s = await serve(ids.p256, { count: 2 });
    const file = `${DIR}/session`;
    const go = (...args) => run("openssl", ["s_client", "-connect", `127.0.0.1:${s.port}`, "-CAfile", roots, "-verify_return_error", "-ciphersuites", suite, ...more, ...args], { input: "hello\n", until: "\nhello\n", limit: 8000 });
    const a = await go("-sess_out", file), b = await go("-sess_in", file), end = await s.end;
    const [x, y] = [a, b].map((r) => r.out.toString());
    check(`sessions, server, ${suite} ${more}`, clean(end) && end.err === "" && x.includes("New, TLSv1.3") && y.includes("Reused, TLSv1.3") && y.includes("\nhello\n"), end.err + y.slice(-300) + b.err);
  }
  // Node's client, and a session that another server has made.
  const s = await serve(ids.p256, { count: 3 }), other = await serve(ids.p256, { count: 1 });
  const visit = (port, session) => new Promise((done) => {
    let next, reused;
    const c = tls.connect({ port, host: "127.0.0.1", ca: readFileSync(roots), servername: "localhost", session }, () => { reused = c.isSessionReused(); c.write("hello\n"); });
    c.on("session", (x) => (next = x)).on("data", () => c.end()).on("error", (e) => done({ error: e.message })).on("close", () => done({ reused, next }));
  });
  const one = await visit(s.port), two = await visit(s.port, one.next), three = await visit(s.port, two.next), four = await visit(other.port, two.next);
  check("sessions, server and Node", one.reused === false && two.reused && three.reused && four.reused === false && !four.error, JSON.stringify([one.error, two, three.error, four.error]));
  await s.end; await other.end;
  // Our client and our server.
  const o = await serve(ids.ed25519, { count: 4, protocol: "h2,http/1.1", data: small, mode: "send" });
  const r = await revisit(o.port, { count: 4, protocol: "http/1.1,h2" });
  check("sessions, both ours", clean(r) && r.said === "new h2, resumed h2, resumed h2, resumed h2" && (await o.end).err === "", r.said);
};

const clients = async () => {
  // OpenSSL wants our client's certificate, and says who it was.
  for (const id of Object.values(mine)) await openssl(ids.p256, ["-www", "-Verify", "2", "-verify_return_error", "-CAfile", roots], async (port, p, said) => {
    const r = await revisit(port, { count: 1, me: id });
    check(`clients, OpenSSL and ${id.name}`, clean(r) && r.said === "new", r.said + said().slice(-300));
  });
  await openssl(ids.p256, ["-www", "-Verify", "2", "-groups", "P-256", "-client_sigalgs", "RSA-PSS+SHA384", "-CAfile", roots], async (port) => {
    const r = await revisit(port, { count: 1, me: mine.rsa2048 });
    check("clients, another hello and another hash", clean(r) && r.said === "new", r.said);
    const none = await revisit(port, { count: 1, me: mine.p256 });
    check("clients, a key that the server cannot use", none.said.includes("a certificate is required"), none.said);
  });
  // Our server wants that of others.
  const ask = async (id, how, args = id ? ["-cert", id.chain, "-key", id.key, ...id.rest] : []) => {
    const s = await serve(ids.p256, { asks: roots, ...how });
    const r = await run("openssl", ["s_client", "-connect", `127.0.0.1:${s.port}`, "-CAfile", roots, "-verify_return_error", ...args], { input: "hello\n", until: "\nhello\n", limit: 8000 });
    return { end: await s.end, out: r.out.toString() + r.err };
  };
  for (const id of Object.values(mine)) {
    const { end, out } = await ask(id, { must: "yes" });
    const size = new crypto.X509Certificate(readFileSync(id.chain)).raw.length;
    check(`clients, server and ${id.name}`, clean(end) && end.err === `the client has shown bytes: ${size}\n` && out.includes("\nhello\n"), end.err + out.slice(-300));
  }
  const missing = await ask(null, { must: "yes" });
  check("clients, server refuses who has none", missing.end.err === "handshake: TLS: a certificate is required\n" && missing.out.includes("certificate required"), missing.end.err + missing.out.slice(-200));
  const free = await ask(null, {});
  check("clients, server lets in who has none", free.end.err === "" && free.out.includes("\nhello\n"), free.end.err);
  const wrong = (name, o, ...more) => keep(name, pair("P-256", 7), leaf({ key: pair("P-256", 7), exts: forClients, ...o }), ...more);
  for (const [what, id, reason] of [
    ["for servers", ids.p256, "may not be used for this"], ["expired", wrong("my-old", { from: now - 2 * day, to: now - day }, between), "expired"], ["from nobody", wrong("my-own", { subject: "me", issuer: "me", by: pair("P-256", 7) }), "nobody who is trusted"],
  ]) for (const must of ["", "yes"]) {
    const { end } = await ask(id, { must });
    check(`clients, server refuses one ${what}`, clean(end) && end.err.startsWith("handshake: ") && end.err.includes(reason), end.err);
  }
};

const answers = async () => {
  // 3.0.13 is 3.00, and 3.6.1 is 3.06; LibreSSL has no `s_server` that sends answers and is not used here.
  const [, major, minor] = /^OpenSSL (\d+)\.(\d+)/.exec((await run("openssl", ["version"])).out.toString()) ?? [0, 0, 0], version = Number(major) + Number(minor) / 100;
  const says = (o) => put("answer", ocsp(leafs, "Middle", middle, { now, ...o }));
  const leafs = leaf(), forced = leaf({ exts: [...good, staple()] });
  const id = keep("status", pair("P-256", 3), leafs, between), must = keep("must", pair("P-256", 3), forced, between);
  const about = (cert, o) => put("answer", ocsp(cert, "Middle", middle, { now, ...o }));
  const REVOKED = "handshake: the certificate was revoked", NOTHING = "handshake: nothing was said about whether the certificate was revoked";
  for (const [what, server, file, strict, want] of [
    ["good", id, () => says({}), "", "new"], ["good, and it has to be", id, () => says({}), "yes", "new"], ["good, by SHA-256", id, () => says({ hash: "sha256" }), "yes", "new"], ["revoked", id, () => says({ status: "revoked" }), "", REVOKED],
    ["none", id, null, "", "new"], ["none, and there has to be one", id, null, "yes", NOTHING], ["old", id, () => says({ to: now - 1000 }), "", "new"], ["old, and there has to be one", id, () => says({ to: now - 1000 }), "yes", NOTHING],
    ["the certificate wants one", must, () => about(forced, {}), "", "new"], ["the certificate wants one, and there is none", must, null, "", NOTHING], ["the certificate wants one, and it is of another", must, () => says({}), "", NOTHING],
  ]) {
    const args = file ? ["-status_file", file()] : [];
    // From 3.6 on `openssl s_server` looks for the certificate by its hash with SHA-1, and does not send an answer that names it by another.
    if (what !== "good, by SHA-256" || version < 3.06) await openssl(server, ["-www", ...args], async (port) => {
      const r = await revisit(port, { count: 1, strict });
      check(`answers, client: ${what}`, clean(r) && r.said === want, r.said);
    });
    if (!file) continue;
    const s = await serve(server, { status: file() });
    const r = await revisit(s.port, { count: 1, strict });
    check(`answers, both ours: ${what}`, clean(r) && r.said === want, r.said + (await s.end).err);
    if (want !== "new") continue;
    // A session keeps what the answer said, and so does the one after it.
    const again = await serve(server, { status: file(), count: 3 });
    const seen = await revisit(again.port, { count: 3, strict });
    check(`answers, sessions: ${what}`, clean(seen) && seen.said.replaceAll(" ,", ",").trimEnd() === "new, resumed, resumed", seen.said + (await again.end).err);
  }
  // Nobody is told who has not asked.
  for (const [args, want] of [[["-status"], "OCSP Response Status: successful"], [[], ""]]) {
    const s = await serve(id, { status: says({}) });
    const r = await run("openssl", ["s_client", "-connect", `127.0.0.1:${s.port}`, "-CAfile", roots, "-verify_return_error", ...args], { input: "hello\n", until: "\nhello\n", limit: 8000 });
    const out = r.out.toString(), end = await s.end;
    check(`answers, server ${args}`, end.err === "" && out.includes("\nhello\n") && (want ? out.includes(want) && out.includes("Cert Status: good") : !out.includes("OCSP")), end.err + out.slice(0, 300));
  }
};

// Between a client and a server: what `side` sends (0: the client) goes on in pieces of the sizes that `cut()` gives for each connection, and what
// comes after these as it is. There is a pause after each piece, so that the other side reads it alone.
const chopper = (port, side, cut) => new Promise((done) => {
  const seen = { bytes: 0 };
  const server = net.createServer({ allowHalfOpen: true }, (a) => {
    const b = net.connect({ port, host: "127.0.0.1", allowHalfOpen: true });
    [[a, b], [b, a]].forEach(([from, to], i) => {
      const sizes = i === side ? cut() : [];
      let left = sizes.shift(), queue = Promise.resolve(), first = i === side;
      to.setNoDelay(true);
      from.on("data", (d) => {
        if (first) { seen.bytes = d.length; first = false; }
        queue = queue.then(async () => {
          while (d.length > 0) {
            const n = Math.min(left ?? d.length, d.length);
            to.write(d.subarray(0, n));
            d = d.subarray(n);
            if (left !== undefined) { left = left > n ? left - n : sizes.shift(); await (sizes.length > 9 ? new Promise(setImmediate) : sleep(1)); }
          }
        });
      });
      from.on("end", () => { queue = queue.then(() => to.end()); });
      from.on("error", () => to.destroy());
    });
  });
  server.listen(0, "127.0.0.1", () => done({ port: server.address().port, seen, stop: () => server.close() }));
});
// The ways to cut `n` bytes in two, at every `by`th place, and all of them in pieces of one size.
const ways = (n, by) => [...[1, 2, 3, 5, 17, 100, 255, 256, 257, 1000].map((k) => [`pieces of ${k}`, Array(Math.ceil(n / k)).fill(k)]), ...Array.from({ length: Math.ceil((n - 1) / by) }, (_, k) => [`cut at ${k * by + 1}`, [k * by + 1]])];

// Key exchange with ML-KEM: Node has it from OpenSSL 3.5 on. Its hello and the answer are longer than one packet, so they are cut in all places.
const hybrid = async () => {
  let groups = "X25519MLKEM768";
  try { tls.createSecureContext({ ecdhCurve: groups }); } catch { console.log(`skipped: this Node has no ${groups}, so X25519 stands for it`); groups = "X25519"; }
  const theirs = async (ecdhCurve) => {
    const server = tls.createServer({ cert: readFileSync(ids.p256.chain), key: readFileSync(ids.p256.key), ecdhCurve }, (c) => { c.on("error", () => {}); c.end("hello from Node\n"); });
    await new Promise((done) => server.listen(0, "127.0.0.1", done));
    return server;
  };
  // Some versions of Node (22.23.5 does, 22.24.0 does not) close without the goodbye of TLS, which our client has to say. OpenSSL's client tells which it is.
  const judge = await theirs("X25519");
  const told = await run("openssl", ["s_client", "-connect", `127.0.0.1:${judge.address().port}`, "-CAfile", roots, "-quiet"], { until: "\n", limit: 8000 });
  judge.close();
  const rude = /unexpected eof/.test(told.err);
  check("hybrid, what OpenSSL hears of Node", told.out.toString() === "hello from Node\n", told.err);
  if (rude) console.log("skipped: the goodbye of this Node's server, which sends none");
  const want = rude ? "connected\nread: the connection was cut off\n" : "connected\n";
  const fine = (r) => r.signal === null && (rude || r.code === 0) && r.err === want && r.out.toString() === "hello from Node\n";
  const ask = (port, ecdhCurve) => new Promise((done) => {
    let text = "";
    const c = tls.connect({ port, host: "127.0.0.1", ca: readFileSync(roots), servername: "localhost", ecdhCurve }, () => c.write("hello\n"));
    c.on("data", (d) => { text += d; c.end(); }).on("error", (e) => done(e.message)).on("close", () => done(text));
  });
  const server = await theirs(groups);
  for (const curve of [groups, `P-256:${groups}`]) {
    const r = await client(server.address().port, { data: small });
    check("hybrid, client", fine(r), r.err);
    const s = await serve(ids.p256);
    const got = await ask(s.port, curve);
    const end = await s.end;
    check(`hybrid, server, ${curve}`, clean(end) && end.err === "" && got === "hello\n", end.err + got);
  }
  // Runs `one` for each way, some at a time, behind a chopper each. The first try tells how long it is.
  const all = async (what, side, by, port, one) => {
    const probe = await chopper(await port(), side, () => []);
    check(`${what} in one piece`, await one(probe.port, "whole"), "");
    probe.stop();
    const list = ways(probe.seen.bytes, by);
    check(`${what}: longer than nothing`, probe.seen.bytes > 200, probe.seen.bytes);
    let next = 0;
    await Promise.all(Array.from({ length: WIDTH }, async () => {
      let sizes = [];
      const c = await chopper(await port(), side, () => [...sizes]);
      while (next < list.length) {
        const [name, cut] = list[next++];
        sizes = cut;
        check(`${what}, ${name}`, await one(c.port, name), "");
      }
      c.stop();
    }));
  };
  const servers = [];
  await all("hybrid, the hello of Node", 0, step, async () => { const s = await serve(ids.p256, { count: 1000000, limit: 30000 }); servers.push(s); return s.port; }, async (port) => (await ask(port, groups)) === "hello\n");
  for (const s of servers) { check("hybrid, no complaint", s.said() === "", s.said()); s.stop(); }
  await all("hybrid, the answer of Node", 1, 5 * step, () => server.address().port, async (port) => fine(await client(port, { data: small, limit: 30000 })));
  server.close();
};

// ----- Attacks on the bytes of a connection -----

// Goes between a client and a server. `change` gets each side's bytes in the order in which they come, with
// the place of the first, and gives those that go on; null cuts the connection.
const relay = (port, change) => new Promise((done) => {
  const server = net.createServer({ allowHalfOpen: true }, (a) => {
    const b = net.connect({ port, host: "127.0.0.1", allowHalfOpen: true });
    let gone = 0;
    const join = (from, to, side) => {
      let at = 0;
      from.setNoDelay(true);
      from.on("data", (d) => {
        const r = change(side, at, d);
        at += d.length;
        if (r === null) { a.destroy(); b.destroy(); } else for (const x of Array.isArray(r) ? r : [r]) to.write(x);
      });
      from.on("end", () => to.end());
      from.on("error", () => to.destroy());
      from.on("close", () => { if (++gone === 2) server.close(); });
    };
    join(a, b, 0);
    join(b, a, 1);
  });
  server.listen(0, "127.0.0.1", () => done(server.address().port));
});

// The records of one side: where each begins, and its kind.
const records = (bytes) => {
  const r = [];
  for (let at = 0; at + 5 <= bytes.length; at += 5 + bytes.readUInt16BE(at + 3)) r.push({ at, kind: bytes[at] });
  return r;
};

const attacks = async () => {
  let seed = Number(SEED);
  const random = (n) => (seed = (seed * 48271) % 2147483647) % n;
  const servers = await Promise.all(Array.from({ length: WIDTH }, () => serve(ids.p256, { count: 1000000, mode: "send", data: small, limit: 400 })));
  // On a busy machine the short time of these may be over before the change, and that of their stand-ins is not.
  // Each has one of its own, since a server has one connection at a time, and some changes make both sides wait.
  const patient = await Promise.all(servers.map(() => serve(ids.p256, { count: 1000000, mode: "send", data: small, limit: 10000 })));
  // What goes over the wire in a connection that nobody changes.
  const sides = [[], []];
  const through = await relay(patient[0].port, (side, at, d) => (sides[side].push(d), d));
  const r = await client(through, { data: small });
  check("a relay that changes nothing", clean(r) && r.err === "connected\n" && r.out.toString() === "hello\n", r.err);
  const bytes = sides.map((x) => Buffer.concat(x));
  const free = new Set();
  for (const side of [0, 1]) for (const { at, kind } of records(bytes[side])) {
    // The version in a record that is not encrypted says nothing, and nobody may look at it (RFC 8446, 5.1).
    if (kind !== 23) free.add(`${side} ${at + 1}`).add(`${side} ${at + 2}`);
  }
  // Of what the client sends its handshake, which is three records; the server does not read what comes then.
  const ends = [records(bytes[0])[3].at, bytes[1].length];
  const jobs = [];
  for (const side of [0, 1]) for (let at = random(step); at < ends[side]; at += step) {
    jobs.push({ side, at, by: 1 + random(255), what: "flip" });
    jobs.push({ side, at, by: 1 + random(40), what: ["cut", "insert", "lose"][random(3)] });
  }
  const attempt = async (port, limit, { side, at, by, what }) => {
    let reached = false;
    const through = await relay(port, (from, start, d) => {
      const i = at - start;
      if (from !== side || i < 0 || i >= d.length) return d;
      reached = true;
      if (what === "cut") return null;
      const middle = what === "insert" ? Buffer.concat([crypto.randomBytes(by), d.subarray(i, i + 1)]) : what === "lose" ? [] : [d[i] ^ by];
      return Buffer.concat([d.subarray(0, i), Buffer.from(middle), d.subarray(i + 1)]);
    });
    const r = await client(through, { data: small, limit });
    const name = `${what} ${at} by ${by} from the ${side ? "server" : "client"}`;
    check(`${name}: a clean end`, clean(r) && /^(|connected\n|connected\nread: .*\n|handshake: .*\n)$/.test(r.err), `${r.code} ${r.signal} ${r.err}`);
    const same = r.err === "connected\n" && r.out.toString() === "hello\n";
    // A signature may be a few bytes shorter than in the first connection, and so all that the server sends.
    const there = reached || (side === 1 && at >= ends[1] - 8);
    return { name, same, right: there && same === (!reached || (what === "flip" && free.has(`${side} ${at}`))), err: r.err };
  };
  let next = 0;
  await Promise.all(servers.map(async (s, i) => {
    while (next < jobs.length) {
      const job = jobs[next++];
      let r = await attempt(s.port, 400, job);
      if (!r.right && !r.same) r = await attempt(patient[i].port, 10000, job);
      check(`${r.name}: is noticed`, r.right, r.err);
    }
    const still = (r) => r.err === "connected\n" && r.out.toString() === "hello\n";
    let r = await client(s.port, { limit: 2000 });
    for (let i = 0; i < 9 && !still(r); i++) r = await client(s.port, { limit: 2000 });
    check("the server still answers", still(r), r.err);
    const said = s.said().split("\n").filter((x) => !/^(|(handshake|write|close): .*)$/.test(x));
    check("the server says what is wrong, and nothing else", said.length === 0, said);
    s.stop();
  }));
  patient.forEach((s) => s.stop());
  // In pieces of every size, and the first messages in records of a few bytes: nothing is wrong with that.
  for (const size of [1, 2, 3, 5, 7, 11, 100, 1000]) for (const split of [false, true]) {
    const s = await serve(ids.p256);
    const through = await relay(s.port, (side, start, d) => {
      const parts = [];
      if (split && d[0] === 22) {
        const n = d.readUInt16BE(3), body = d.subarray(5, 5 + n);
        for (let i = 0; i < n; i += size) { const x = body.subarray(i, i + size); parts.push(Buffer.from([22, 3, 1, x.length >> 8, x.length & 255]), x); }
        d = Buffer.concat([...parts, d.subarray(5 + n)]);
        parts.length = 0;
      }
      for (let i = 0; i < d.length; i += size) parts.push(d.subarray(i, i + size));
      return parts;
    });
    const c = tls.connect({ port: through, host: "127.0.0.1", ca: readFileSync(roots), servername: "localhost" }, () => c.end("hello\n"));
    let out = "";
    c.on("data", (d) => (out += d));
    await new Promise((done) => c.on("close", done).on("error", (e) => (out = e.message)));
    const end = await s.end;
    check(`pieces of ${size}${split ? ", and records, too" : ""}`, clean(end) && end.err === "" && out === "hello\n", end.err + out);
  }
};

// ----- Data before the handshake is over -----

// A hello by hand. `early`: it says that data follows at once; `shares`: whether it has a key.
const hello = ({ early = false, shares = true } = {}) => {
  const be = (n, x) => Buffer.from([...Array(n).keys()].map((i) => (x >> (8 * (n - 1 - i))) & 255));
  const put = (n, ...parts) => { const b = Buffer.concat(parts.map((p) => Buffer.from(p))); return Buffer.concat([be(n, b.length), b]); };
  const ext = (kind, ...parts) => Buffer.concat([be(2, kind), put(2, ...parts)]);
  const share = shares ? [Buffer.from([0, 29]), put(2, crypto.randomBytes(32))] : [];
  const exts = [ext(10, put(2, [0, 29])), ext(13, put(2, [4, 3])), ext(43, [2, 3, 4]), ext(51, put(2, ...share)), ...(early ? [ext(42)] : [])];
  const body = Buffer.concat([Buffer.from([3, 3]), crypto.randomBytes(32), put(1, crypto.randomBytes(32)), put(2, [19, 3]), put(1, [0]), put(2, ...exts)]);
  return Buffer.concat([Buffer.from([22, 3, 1]), put(2, [1], put(3, body))]);
};
const sealed = (n) => Buffer.concat([Buffer.from([23, 3, 3, n >> 8, n & 255]), crypto.randomBytes(n)]);

// We take no such data, so it has to be passed over, and the handshake goes on as if it was not there.
const early = async () => {
  // OpenSSL's client first gets a ticket from OpenSSL's server, and then sends data at once to ours.
  const ticket = `${DIR}/ticket`, talk = ["-CAfile", roots, "-verify_return_error", "-servername", "localhost"];
  const data = put("early", "e".repeat(16000));
  await openssl(ids.p256, ["-www", "-max_early_data", "16384"], async (port) => {
    const r = await run("openssl", ["s_client", "-connect", `127.0.0.1:${port}`, ...talk, "-sess_out", ticket], { input: "GET / HTTP/1.0\n\n", until: "200 ok" });
    check("a ticket for early data", clean(r) && readFileSync(ticket).includes("SSL SESSION"), r.err);
  });
  for (const [what, args] of [["", []], [", with a second hello", ["-groups", "P-521:X25519"]]]) {
    const s = await serve(ids.p256);
    const r = await run("openssl", ["s_client", "-connect", `127.0.0.1:${s.port}`, ...talk, "-sess_in", ticket, "-early_data", data, ...args], { input: "hello\n", until: "\nhello\n" });
    const end = await s.end, out = r.out.toString();
    check(`early data${what}`, clean(end) && end.err === "" && out.includes("Early data was rejected") && out.includes("\nhello\n"), end.err + out.slice(-300) + r.err);
  }
  // Noise in its place: up to a limit it is skipped, and the server waits for the client. Without the word that there
  // is some, the first of it is an error; and a second hello must not have that word.
  const noise = async (limit, first, records, second) => {
    const s = await serve(ids.p256, { limit });
    const c = net.connect(s.port, "127.0.0.1", () => c.write(Buffer.concat([first, Buffer.from([20, 3, 3, 0, 1, 1]), ...records, ...(second ? [second] : [])])));
    c.on("data", () => {}).on("error", () => {}).on("end", () => c.end());
    const end = await s.end;
    c.destroy();
    return clean(end) ? end.err : `status ${end.code}`;
  };
  const LATE = "handshake: timed out\n", BAD = "handshake: TLS: a record was changed on the way\n", ORDER = "handshake: TLS: a message came at the wrong time\n", VALUE = "handshake: TLS: a value is not allowed\n";
  const some = Array.from({ length: 4 }, () => sealed(16384)), over = [...some, sealed(17)];
  const yes = { early: true }, again = { early: true, shares: false };
  for (const [what, want, ...how] of [
    ["none was announced", BAD, hello(), [sealed(100)]], ["none was announced, second hello", ORDER, hello({ shares: false }), [sealed(100)]],
    ["as much as may be", LATE, hello(yes), some], ["too much", BAD, hello(yes), over], ["small ones", LATE, hello(yes), Array.from({ length: 500 }, () => sealed(17))],
    ["as much as may be, second hello", LATE, hello(again), some, hello()], ["too much, second hello", ORDER, hello(again), over, hello()],
    ["announced again", VALUE, hello(again), [sealed(100)], hello(yes)], ["after the second hello", BAD, hello(again), [sealed(100)], Buffer.concat([hello(), sealed(100)])],
  ]) {
    const got = await noise(want === LATE ? 700 : 20000, ...how);
    check(`early data, ${what}`, got === want, got);
  }
};

// ----- Time -----

const waits = async () => {
  // Silence ends a handshake after the time for one read, not only after that for all of it.
  {
    const quiet = net.createServer((c) => c.on("error", () => {}));
    await new Promise((done) => quiet.listen(0, "127.0.0.1", done));
    let start = Date.now();
    const r = await client(quiet.address().port, { limit: 60000, wait: 400 });
    check("client, one read", r.err === "handshake: timed out\n" && Date.now() - start < 15000, r.err);
    quiet.close();
    const s = await serve(ids.p256, { limit: 60000, wait: 400 });
    start = Date.now();
    const c = net.connect(s.port, "127.0.0.1").on("error", () => {});
    const end = await s.end;
    check("server, one read", clean(end) && end.err === "handshake: timed out\n" && Date.now() - start < 15000, end.err);
    c.destroy();
  }
  // Somebody who says nothing, and somebody who sends one byte after the other.
  for (const slow of [false, true]) {
    const drip = (c) => {
      c.on("error", () => {});
      const hello = Buffer.from([22, 3, 1, 2, 0, 1, 0, 1, 252, ...Buffer.alloc(600)]);
      let i = 0;
      const timer = slow ? setInterval(() => (i < hello.length ? c.write(hello.subarray(i, ++i)) : 0), 30) : 0;
      c.on("close", () => clearInterval(timer));
    };
    const server = net.createServer(drip);
    await new Promise((done) => server.listen(0, "127.0.0.1", done));
    let start = Date.now();
    const r = await client(server.address().port, { limit: 500 });
    let took = Date.now() - start;
    check(`client, the server ${slow ? "is slow" : "says nothing"}`, r.err === "handshake: timed out\n" && took >= 450 && took < 2500, `${took} ${r.err}`);
    server.close();
    const s = await serve(ids.p256, { limit: 500 });
    start = Date.now();
    drip(net.connect(s.port, "127.0.0.1"));
    const end = await s.end;
    took = Date.now() - start;
    check(`server, the client ${slow ? "is slow" : "says nothing"}`, clean(end) && end.err === "handshake: timed out\n" && took >= 450 && took < 2500, `${took} ${end.err}`);
  }
  // One side's `Finished` arrives changed, then nothing more comes, and nobody closes: ours says why and goes, as client and as
  // server, and a server with one thread goes on with the next client.
  {
    // Passes on what comes, but not that a side has closed. `side` is the one whose first encrypted record is changed; for a
    // client that is its `Finished`.
    const between = async (to, side) => {
      const open = [];
      const server = net.createServer({ allowHalfOpen: true }, (a) => {
        const b = net.connect({ port: to, host: "127.0.0.1", allowHalfOpen: true });
        open.push(a, b);
        const pass = (from, into, change) => {
          let rest = Buffer.alloc(0);
          from.on("error", () => {}).on("data", (d) => {
            rest = Buffer.concat([rest, d]);
            while (rest.length >= 5 && rest.length >= 5 + rest.readUInt16BE(3)) {
              const record = Buffer.from(rest.subarray(0, 5 + rest.readUInt16BE(3)));
              rest = rest.subarray(record.length);
              if (change && record[0] === 23) { change = false; record[record.length - 1] ^= 1; into.write(record); from.removeAllListeners("data").pause(); return; }
              into.write(record);
            }
          });
        };
        pass(a, b, side === "client");
        pass(b, a, side === "server");
      });
      await new Promise((done) => server.listen(0, "127.0.0.1", done));
      return { port: server.address().port, end: () => { open.forEach((c) => c.destroy()); server.close(); } };
    };
    const others = (port) => tls.connect({ port, host: "127.0.0.1", servername: "localhost", ca: readFileSync(roots) }).on("error", () => {}).on("data", () => {});

    const theirs = tls.createServer({ cert: readFileSync(ids.p256.chain), key: readFileSync(ids.p256.key) }, (c) => c.on("error", () => {})).on("tlsClientError", () => {});
    await new Promise((done) => theirs.listen(0, "127.0.0.1", done));
    let way = await between(theirs.address().port, "server"), start = Date.now();
    const r = await client(way.port, { limit: 1000 });
    check("client, a changed record of the handshake and then nothing", r.err.startsWith("handshake: TLS: ") && Date.now() - start < 15000, `${Date.now() - start} ${r.err}`);
    way.end();
    theirs.close();

    const s = await serve(ids.p256, { limit: 1000 });
    way = await between(s.port, "client");
    start = Date.now();
    let c = others(way.port);
    const end = await s.end;
    check("server, a changed Finished and then nothing", clean(end) && end.err.startsWith("handshake: TLS: ") && Date.now() - start < 15000, `${Date.now() - start} ${end.err}`);
    c.destroy();
    way.end();

    const p = spawn(PEER, ["hurried", ids.p256.chain, ids.p256.key, "3000", "60000"]);
    const port = await new Promise((up) => p.stdout.once("data", (d) => up(Number(d))));
    way = await between(port, "client");
    start = Date.now();
    c = others(way.port);
    await new Promise((done) => c.once("secureConnect", done));
    const text = await new Promise((done) => {
      let text = "";
      const next = others(port).on("data", (d) => (text += d)).on("close", () => done(text));
      next.on("secureConnect", () => next.write("GET / HTTP/1.1\r\nhost: localhost\r\nconnection: close\r\n\r\n"));
    });
    check("https: the next client after a changed Finished", text.startsWith("HTTP/1.1 200 ") && Date.now() - start < 15000, `${Date.now() - start} ${text}`);
    c.destroy();
    way.end();
    p.kill();
  }
  // Something that is no TLS at all.
  for (const text of ["GET / HTTP/1.1\r\nhost: localhost\r\n\r\n", "\x16\x03\x01\xff\xff", "\x16\x03\x01\x00\x00", "\x80\x2e\x01\x03\x01", "\x14\x03\x03\x00\x01\x01", "\x17\x03\x03\x00\x01\x00", "\x16\x03\x01\x00\x04\x01\xff\xff\xff"]) {
    const s = await serve(ids.p256, { limit: 1000 });
    const c = net.connect(s.port, "127.0.0.1", () => c.write(Buffer.from(text, "latin1")));
    const parts = [];
    c.on("data", (d) => parts.push(d)).on("error", () => {}).on("end", () => c.end());
    const end = await s.end;
    const got = Buffer.concat(parts);
    check(`server, ${JSON.stringify(text.slice(0, 20))}`, clean(end) && end.err.startsWith("handshake: TLS: ") && got.length === 7 && got[0] === 21 && got[5] === 2, end.err + got.toString("hex"));
  }
};

// ----- `std/http.vow` over TLS: the examples `https_server.vow` (`SERVER`) and `fetch.vow` (`FETCH`) -----

// Whoever sends a record byte by byte, and so never pauses for long, still has only the time for one request, and
// then the connection ends and the only thread goes on with others. Here it is 300 milliseconds for a read and 900 for a request.
// On a busy machine the bytes may pause for longer than a read may take, so there are three tries.
const drips = async (left = 3) => {
  const p = spawn(PEER, ["hurried", ids.p256.chain, ids.p256.key, "300", "900"]);
  const port = await new Promise((up) => p.stdout.once("data", (d) => up(Number(d))));
  let slow = false;
  const between = net.createServer((a) => {
    const b = net.connect(port, "127.0.0.1");
    b.on("data", (d) => a.write(d)).on("close", () => a.end()).on("error", () => {});
    a.on("error", () => {}).on("close", () => b.destroy());
    a.on("data", async (d) => { if (!slow) b.write(d); else for (const x of d) { if (b.destroyed) break; b.write(Buffer.from([x])); await sleep(20); } });
  });
  await new Promise((done) => between.listen(0, "127.0.0.1", done));
  const talk = (port, prepare) => new Promise((done) => {
    const start = Date.now();
    const c = tls.connect({ port, host: "127.0.0.1", servername: "localhost", ca: readFileSync(roots) }, () => {
      prepare();
      c.write(`GET / HTTP/1.1\r\nhost: localhost\r\nconnection: close\r\nx: ${"y".repeat(2000)}\r\n\r\n`);
    });
    let text = "";
    c.on("data", (d) => (text += d)).on("error", () => {}).on("close", () => done({ text, took: Date.now() - start }));
  });
  const first = talk(between.address().port, () => (slow = true));
  await sleep(300);
  const second = talk(port, () => {});
  const [a, b] = [await first, await second];
  between.close();
  p.kill();
  if (a.took < 900 && left > 1) return drips(left - 1);
  check("https: a request byte by byte", a.text === "" && a.took >= 900 && a.took < 20000, `${a.took} ${a.text}`);
  check("https: the next client after it", b.text.startsWith("HTTP/1.1 200 ") && b.text.endsWith("here\n"), b.text);
};

// Whoever connects and says nothing has the only thread as long as one read may take, and not as long as a request.
const silence = async () => {
  const p = spawn(PEER, ["hurried", ids.p256.chain, ids.p256.key, "300", "60000"]);
  const port = await new Promise((up) => p.stdout.once("data", (d) => up(Number(d))));
  const start = Date.now();
  await new Promise((done) => net.connect(port, "127.0.0.1").on("error", () => {}).on("data", () => {}).on("close", done));
  check("https: silence instead of a handshake", Date.now() - start < 15000, Date.now() - start);
  p.kill();
};

const bytes = (n) => crypto.createHash("shake256", { outputLength: n }).update(`${SEED} ${n}`).digest();

const web = async () => {
  const noise = bytes;
  await drips();
  await silence();
  const { SERVER: OURS, FETCH } = process.env;
  const site = async (id, use) => {
    const p = spawn(OURS, [id.chain, id.key]);
    let out = "", err = "";
    p.stderr.on("data", (d) => (err += d));
    const end = new Promise((ended) => p.on("close", (code, signal) => { ended({ code, signal, err }); }));
    await new Promise((up) => p.stdout.on("data", (d) => { out += d; if (out.endsWith("\n")) up(); }));
    // Only `POST /stop` ends it, and that may not have arrived.
    if (!await use(Number(out.match(/:(\d+)\n/)[1]))) p.kill();
    return end;
  };
  const trust = readFileSync(roots);
  const ask = (port, path, { method = "GET", body, headers = {}, agent, pieces = [body], ...rest } = {}) => new Promise((done) => {
    const q = https.request({ host: "127.0.0.1", port, path, method, headers, agent, ca: trust, servername: "localhost", ...rest }, (r) => {
      const parts = [];
      r.on("data", (d) => parts.push(d)).on("end", () => done({ status: r.statusCode, body: Buffer.concat(parts), from: q.socket.localPort }));
    });
    q.on("error", (e) => done({ status: 0, body: Buffer.from(String(e.code)) }));
    (async () => { for (const p of pieces) if (p !== undefined) { q.write(p); await sleep(5); } q.end(); })();
  });
  const million = noise(1 << 20), much = put("much", million);

  // The signatures that curl says it can check: the extension 13 of its first message.
  const offered = await new Promise((done) => {
    const s = net.createServer((c) => {
      let b = Buffer.alloc(0);
      c.on("error", () => {}).on("data", (d) => {
        b = Buffer.concat([b, d]);
        if (b.length < 5 || b.length < 5 + b.readUInt16BE(3)) return;
        c.destroy();
        s.close();
        let at = 5 + 4 + 2 + 32;
        at += 1 + b[at];
        at += 2 + b.readUInt16BE(at);
        at += 1 + b[at] + 2;
        while (b.readUInt16BE(at) !== 13) at += 4 + b.readUInt16BE(at + 2);
        done(Array.from({ length: b.readUInt16BE(at + 4) / 2 }, (_, i) => b.readUInt16BE(at + 6 + 2 * i)));
      });
    }).listen(0, "127.0.0.1", () => run("curl", ["-sS", `https://localhost:${s.address().port}/`]));
  });
  const version = (await run("curl", ["--version"])).out.toString().split("\n")[0];
  const checksEd25519 = offered.includes(0x0807);
  // The curl of macOS has LibreSSL and that of Windows has Schannel, which have no Ed25519 in TLS.
  check("https: which signatures curl knows", offered.includes(0x0403) && offered.includes(0x0804) && (checksEd25519 || /LibreSSL|Schannel/.test(version)), `${version}: ${offered.map((n) => n.toString(16))}`);

  // Our server; one kind of key after the other.
  for (const id of Object.values(ids)) {
    const end = await site(id, async (port) => {
      const url = `https://localhost:${port}`;
      // The curl of Windows also asks who made the certificate whether it still holds, and nobody answers here.
      const windows = process.platform === "win32" ? ["--ssl-no-revoke"] : [];
      const curl = (...args) => run("curl", ["-sS", ...windows, "--cacert", roots, ...args]);
      const hello = await curl("-w", "%{ssl_verify_result} %{http_version} %{num_connects}\n", `${url}/`, `${url}/`);
      if (id === ids.ed25519 && !checksEd25519) {
        // The server has no other certificate, so it has to refuse, and the next client gets its answer.
        check("https, ed25519: a client that does not know it is refused", hello.code === 35 && !hello.out.includes("Hello") && /alert handshake failure|SEC_E_ILLEGAL_MESSAGE/.test(hello.err), `${hello.code} ${hello.out}${hello.err}`);
        const next = await ask(port, "/", { agent: false });
        check("https, ed25519: the next client", next.status === 200 && next.body.toString() === "Hello from Vow, over TLS.\n", next.status);
        return;
      }
      check(`https, ${id.name}: curl`, clean(hello) && hello.out.toString() === "Hello from Vow, over TLS.\n0 1.1 1\nHello from Vow, over TLS.\n0 1.1 0\n", hello.out + hello.err);
      if (id !== ids.p256) return;
      const echo = await curl("--data-binary", `@${much}`, `${url}/echo`);
      check("https: curl sends and gets 1 MiB", clean(echo) && echo.out.equals(million), echo.err);
      const large = await curl("-w", "%{http_code}", "--data-binary", `@${put("more", Buffer.concat([million, million]))}`, `${url}/echo`);
      check("https: too much", large.out.toString().endsWith("413"), large.out.subarray(0, 100) + large.err);
      const fetched = `${DIR}/fetched`;
      const own = await run(FETCH, [`${url}/`, fetched, roots]);
      check("https: our client and our server", clean(own) && own.out.toString() === "26 bytes\n" && readFileSync(fetched).toString() === "Hello from Vow, over TLS.\n", own.err);
      const none = await run(FETCH, [`${url}/none`, fetched, roots]);
      check("https: a page that is not there", none.code === 1 && none.err === "the server says 404 Not Found\n", none.err);

      const agent = new https.Agent({ keepAlive: true, maxSockets: 1 });
      const from = new Set();
      let well = 0;
      for (let i = 0; i < 40; i++) {
        const body = noise(i * 977);
        const r = await ask(port, "/echo", { method: "POST", agent, body, headers: { "content-length": body.length } });
        from.add(r.from); well += r.status === 200 && r.body.equals(body);
      }
      agent.destroy();
      check("https: many requests on one connection", from.size === 1 && well === 40, `${from.size} ${well}`);
      const several = await Promise.all(Array.from({ length: 24 }, (_, i) => ask(port, "/echo", { method: "POST", agent: false, body: noise(40000 + i) })));
      check("https: many connections", several.every((r, i) => r.status === 200 && r.body.equals(noise(40000 + i))), several.map((r) => r.status));
      const pieces = Array.from({ length: 12 }, (_, i) => noise(1 + i * 1500));
      const cut = await ask(port, "/echo", { method: "POST", pieces, agent: false });
      check("https: a body in pieces", cut.status === 200 && cut.body.equals(Buffer.concat(pieces)), cut.status);

      // The goodbye of TLS comes at the end, and others who do not know how to talk harm nobody.
      const talkTo = (bytes, trusted = true) => new Promise((done) => {
        const c = tls.connect({ port, host: "127.0.0.1", servername: "localhost", ca: trusted ? trust : undefined }, () => c.write(bytes));
        const parts = [];
        let ended = false;
        c.on("data", (d) => parts.push(d)).on("end", () => (ended = true)).on("error", (e) => parts.push(Buffer.from(`error ${e.code}`)));
        c.on("close", () => done({ text: Buffer.concat(parts).toString(), ended }));
      });
      const last = await talkTo("GET / HTTP/1.1\r\nhost: localhost\r\nconnection: close\r\n\r\n");
      check("https: the end of a connection", last.ended && last.text.startsWith("HTTP/1.1 200 OK\r\n") && last.text.endsWith("Hello from Vow, over TLS.\n"), JSON.stringify(last));
      const wild = await talkTo("something else\r\n\r\n");
      check("https: no request", wild.ended && wild.text.startsWith("HTTP/1.1 400 "), JSON.stringify(wild));
      const doubt = await talkTo("GET / HTTP/1.1\r\nhost: localhost\r\n\r\n", false);
      check("https: a client that does not trust us", doubt.text.startsWith("error "), doubt.text);
      for (const text of ["", "GET / HTTP/1.1\r\nhost: localhost\r\n\r\n", "\x16\x03\x01", "\x16\x03\x01\x00\x04\x01\xff\xff\xff"]) await new Promise((done) => {
        const c = net.connect(port, "127.0.0.1", () => c.end(Buffer.from(text, "latin1")));
        c.on("data", () => {}).on("error", () => {}).on("close", done);
      });
      const after = await ask(port, "/", { agent: false });
      check("https: the server goes on", after.status === 200, after.body);
      const stop = await ask(port, "/stop", { method: "POST", agent: false });
      check("https: the end of the server", stop.status === 200 && stop.body.toString() === "Good bye.\n", stop.body);
      return stop.status === 200;
    });
    check(`https, ${id.name}: the server`, id === ids.p256 ? clean(end) && end.err === "" : end.err === "", end.err + end.code);
  }

  await fetching();
};

// Our client `FETCH`, and servers of Node's.
const fetching = async () => {
  const { FETCH } = process.env, million = bytes(1 << 20);
  const seen = [];
  let cutting;
  const pages = {
    "/": (r) => r.end("hello\n"),
    "/length": (r) => { r.setHeader("content-length", million.length); r.end(million); },
    "/chunks": (r) => { for (let i = 0; i < million.length; i += 50000) r.write(million.subarray(i, i + 50000)); r.end(); },
    "/moved": (r) => { r.writeHead(302, { location: "http://localhost/other" }); r.end(); },
    // No length: the document ends where the connection ends, so the end must be the server's word.
    "/end": (r) => { const c = r.socket; c.write("HTTP/1.1 200 OK\r\n\r\nall of it\n"); c.end(); },
    "/cut": (r) => r.socket.write("HTTP/1.1 200 OK\r\n\r\npart of", () => setTimeout(() => cutting.raw.destroy(), 50)),
    "/short": (r) => { const c = r.socket; c.write("HTTP/1.1 200 OK\r\ncontent-length: 20\r\n\r\npart of"); c.end(); },
  };
  const node = async (id, use) => {
    const sockets = new Set();
    const server = https.createServer({ cert: readFileSync(id.chain), key: readFileSync(id.key), ALPNProtocols: ["h2", "http/1.1"] }, (q, r) => {
      seen.push({ url: q.url, host: q.headers.host, name: q.socket.servername, protocol: q.socket.alpnProtocol, version: q.socket.getProtocol() });
      (pages[q.url] ?? pages["/"])(r);
    });
    server.on("connection", (c) => { sockets.add(c); c.on("error", () => {}); server.raw = c; }).on("tlsClientError", () => {});
    await new Promise((done) => server.listen(0, "127.0.0.1", done));
    await use(server.address().port, server);
    sockets.forEach((c) => c.destroy());
    server.close();
  };
  const target = `${DIR}/target`;
  for (const id of Object.values(ids)) await node(id, async (port, server) => {
    cutting = server;
    const get = (path, host = "localhost", trusted = roots) => run(FETCH, [`https://${host}:${port}${path}`, target, ...(trusted ? [trusted] : [])]);
    const r = await get("/");
    check(`fetch, ${id.name}`, clean(r) && readFileSync(target).toString() === "hello\n", r.err);
    const s = seen.at(-1);
    check(`fetch, ${id.name}: what the server saw`, s.url === "/" && s.host === `localhost:${port}` && s.name === "localhost" && s.protocol === "http/1.1" && s.version === "TLSv1.3", JSON.stringify(s));
    if (id !== ids.p256) return;
    for (const path of ["/length", "/chunks"]) {
      const r = await get(path);
      check(`fetch ${path}`, clean(r) && readFileSync(target).equals(million), r.err);
    }
    const byAddress = await get("/", "127.0.0.1");
    check("fetch by address", clean(byAddress) && !seen.at(-1).name, byAddress.err + seen.at(-1).name);
    const all = await get("/end");
    check("fetch, ends with the connection", clean(all) && readFileSync(target).toString() === "all of it\n", all.err);
    writeFileSync(target, "as before");
    const cases = {
      "cut off": ["/cut", "fetching: the connection was cut off\n"], "shorter than it says": ["/short", "fetching: "], "moved": ["/moved", "the server says 302 Found: http://localhost/other\n"],
    };
    for (const [what, [path, says]] of Object.entries(cases)) {
      const r = await get(path);
      check(`fetch, ${what}`, r.code === 1 && r.signal === null && r.err.startsWith(says) && readFileSync(target).toString() === "as before", r.err);
    }
    // Nothing is asked of a server that is not the right one.
    const before = seen.length;
    const name = await get("/", "localhost.");
    const nobody = await get("/", "localhost", null);
    const another = await get("/", "localhost", put("another.pem", file(self("Another", other))));
    check("fetch, the machine does not trust it", nobody.code === 1 && nobody.err.includes("nobody who is trusted"), nobody.err);
    check("fetch, others are trusted", another.code === 1 && another.err.includes("nobody who is trusted"), another.err);
    check("fetch, nothing was asked", seen.length === before + (name.code === 0), `${seen.length - before} ${name.err}`);
  });
  for (const [what, o, says] of [["expired", { from: now - 2 * day, to: now - day }, "expired"], ["another name", { exts: [names("other.test"), usage(128), purposes(SERVER)] }, "for another name"]]) {
    await node(keep("web", pair("P-256", 3), leaf(o), between), async (port) => {
      const before = seen.length;
      const r = await run(FETCH, [`https://localhost:${port}/`, target, roots]);
      check(`fetch, ${what}`, r.code === 1 && r.err.includes(says) && seen.length === before, r.err);
    });
  }
  // A server without TLS, and nobody.
  const plain = http.createServer((q, r) => r.end("plain\n"));
  await new Promise((done) => plain.listen(0, "127.0.0.1", done));
  const port = plain.address().port;
  const r = await run(FETCH, [`https://localhost:${port}/`, target, roots]);
  check("fetch, no TLS there", r.code === 1 && r.err.startsWith("fetching: TLS: "), r.err);
  const bare = await run(FETCH, [`http://localhost:${port}/`, target]);
  check("fetch without TLS", clean(bare) && readFileSync(target).toString() === "plain\n", bare.err);
  plain.closeAllConnections();
  plain.close();
  const nobody = await run(FETCH, [`https://localhost:${port}/`, target, roots]);
  check("fetch, nobody is there", nobody.code === 1 && nobody.err === "fetching: connection refused\n", nobody.err);
};

// Servers with the right keys that say something wrong with them.
const lies = async () => {
  for (const [kind, scheme, tells] of [["P-256", 0x0403, true], ["2048", 0x0804, true], ["Ed25519", 0x0807, false]]) {
    const key = pair(kind, 3), chain = [leaf({ key }), between];
    const list = [...Object.entries(honest).map(([what, lie]) => [what, lie, true]), ...(tells ? Object.entries(liesOf(pair(kind, 5), kind === "2048")).map(([what, lie]) => [what, lie, false]) : [])];
    // A few at a time.
    await Promise.all([0, 1, 2, 3].map(async (n) => {
      for (const [what, lie, fine] of list.filter((_, i) => i % 4 === n)) {
        const s = await liar(chain, key, scheme, lie);
        for (let turn = 0; turn < (what.includes("another connection") ? 2 : 1); turn++) {
          const r = await client(s.port, { limit: 20000 });
          const lines = r.err.trim().split("\n"), in_ = lines[0] === "connected", after = Object.keys(lie).join() === "sent";
          check(`a server with ${kind}: ${what}`, clean(r) && (fine ? r.err === "connected\n" && r.out.toString() === "hello" : in_ === after && lines.at(-1).includes(": ")), `${r.code} ${r.signal} ${r.err} ${r.out}`);
          if (process.env.LOUD) console.error(`${kind}: ${what}: ${lines.join("; ")}`);
        }
        s.stop();
      }
    }));
  }
};

const all = { withServers, refusals, withClients, big, memory, sessions, clients, answers, hybrid, lies, attacks, early, waits, web, fetching };
for (const part of (process.env.PARTS ?? Object.keys(all).filter((p) => p !== "fetching" && (p !== "web" || process.env.SERVER)).join(",")).split(",")) await all[part]();
console.log(`${checks} checks, ${wrong} wrong`);
process.exit(wrong ? 1 : 0);
