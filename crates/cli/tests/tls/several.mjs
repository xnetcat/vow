// A server with several certificates, their exchange while it runs, and lists of revoked certificates in connections: `several.vow` against OpenSSL and
// Node. `node several.mjs PROGRAM DIR`. Everything is on this machine. Prints one line per check that fails, and at the end how many there were.
import crypto from "node:crypto";
import { readFileSync, writeFileSync } from "node:fs";
import http2 from "node:http2";
import https from "node:https";
import net from "node:net";
import tls from "node:tls";
import { ca, certificate, file, names, ocsp, pair, usage } from "../crypto/certs.mjs";
import { crl } from "../crypto/crls.mjs";
import { spawn } from "../outside/children.mjs";

const [PROGRAM, DIR] = process.argv.slice(2);
let checks = 0, wrong = 0;
const check = (what, ok, more = "") => {
  checks++;
  if (!ok) { wrong++; console.log(`wrong: ${what} ${String(more).slice(0, 400)}`); }
};
const sleep = (ms) => new Promise((done) => setTimeout(done, ms));

// ----- Certificates -----

const now = Math.floor(Date.now() / 1000), day = 86400;
const times = { from: now - day, to: now + 3 * day };
const top = pair("P-256", 1);
const root = certificate({ ...times, subject: "Root", issuer: "Root", key: top, exts: [ca(), usage(6)] });
const put = (name, text) => { const path = `${DIR}/${name}`; writeFileSync(path, text); return path; };
const roots = put("roots.pem", file(root));
let serial = 1;
const made = {};
const make = (name, kind, hosts, o = {}) => {
  const key = pair(kind, name), number = [++serial];
  const der = certificate({ ...times, subject: name, issuer: "Root", key, by: top, serial: number, exts: [hosts.length ? names(...hosts) : usage(128), usage(128)].slice(hosts.length ? 0 : 1), ...o });
  return (made[name] = { name, der, number, chain: put(`${name}.pem`, file(der)), key: put(`${name}.key`, key.privateKey.export({ format: "pem", type: "pkcs8" })) });
};
make("main", "P-256", ["main.test"]);
make("shop", "P-256", ["shop.test", "www.shop.test"]);
make("shop-rsa", "2048", ["shop.test"]);
make("wild", "Ed25519", ["*.wild.test"]);
make("exact", "P-384", ["exact.wild.test"]);
make("renewed", "P-256", ["main.test"]);
make("shop-renewed", "P-256", ["shop.test"]);
make("nameless", "P-256", []);
make("gone", "P-256", ["localhost"]);
make("fine", "P-256", ["localhost"]);
const answers = put("answer", ocsp(made.shop.der, "Root", top, { now }));
const plan = (name, ...list) => put(name, list.map((c) => { const [n, answer = "-"] = [].concat(c); return `${made[n].chain}\n${made[n].key}\n${answer}\n`; }).join(""));
// The one with a star stands before the one with the very name.
const first = plan("first", "main", ["shop", answers], "shop-rsa", "wild", "exact"), second = plan("second", "renewed", "shop-renewed");

// ----- Programs -----

const run = (command, args, { input = "", until = "", limit = 20000 } = {}) => new Promise((done) => {
  const p = spawn(command, args);
  let out = "";
  const timer = setTimeout(() => p.kill("SIGKILL"), limit);
  for (const s of [p.stdout, p.stderr]) s.on("data", (d) => { out += d.toString("latin1"); if (until && out.includes(until)) p.stdin.end(); });
  p.stdin.on("error", () => {});
  p.stdin.write(input);
  if (!until) p.stdin.end();
  p.on("close", (code, signal) => { clearTimeout(timer); done({ code, signal, out }); });
});
// Our program as a server: its port, and `end`, which gives what it says at its end.
const serve = (...args) => new Promise((done) => {
  const p = spawn(PROGRAM, args);
  let out = "", err = "";
  const timer = setTimeout(() => p.kill("SIGKILL"), 90000);
  p.stderr.on("data", (d) => (err += d));
  const end = new Promise((ended) => p.on("close", (code, signal) => { clearTimeout(timer); ended({ code, signal, err }); }));
  end.then((r) => done({ port: 0, ...r, end }));
  p.stdout.on("data", (d) => { out += d; if (out.endsWith("\n")) done({ port: Number(out), end, said: () => err, stop: () => p.kill("SIGKILL") }); });
});
const anyName = () => undefined;
const get = (port, path, { servername = "main.test", ...options } = {}) => new Promise((done) => {
  const q = https.get({ port, host: "127.0.0.1", path, servername, ca: readFileSync(roots), checkServerIdentity: anyName, agent: false, ...options }, (r) => {
    const seen = r.socket.getPeerCertificate()?.subject?.CN, from = r.socket.localPort;
    let body = "";
    r.on("data", (d) => (body += d));
    r.on("end", () => done({ status: r.statusCode, body, seen, from }));
  });
  q.on("error", (e) => done({ error: e.message }));
});
const ended = async (s, what) => {
  const last = await get(s.port, "/end");
  const r = await s.end;
  check(`${what}: the server ends well`, last.status === 200 && r.code === 0 && r.signal === null && r.err === "", JSON.stringify([last, r]));
};
const client = (port, ...args) => run("openssl", ["s_client", "-connect", `127.0.0.1:${port}`, "-CAfile", roots, "-verify_return_error", ...args], { input: "GET /x HTTP/1.0\r\n\r\n", until: "GET /x\n" });
const seen = (out) => /^subject=(?:CN ?= ?)?(.*)$/m.exec(out)?.[1];

// ----- Which certificate -----

const choice = async () => {
  const any = await serve("server", "any", first, second), named = await serve("server", "named", first, second);
  const rsa = ["-sigalgs", "RSA-PSS+SHA256"], both = ["-sigalgs", "RSA-PSS+SHA256:ECDSA+SHA256"];
  // The name, the certificate, and what the client can check. `null`: it asks for none.
  const cases = [
    ["main.test", "main"], ["shop.test", "shop"], ["www.shop.test", "shop"], ["SHOP.Test", "shop"], ["shop.test.", "shop"], ["sho.test", undefined], ["shop.test.x", undefined], ["xshop.test", undefined],
    ["a.wild.test", "wild"], ["A.WILD.TEST.", "wild"], ["exact.wild.test", "exact"], ["a.b.wild.test", undefined], ["wild.test", undefined], [".wild.test", undefined], ["*.wild.test", undefined], [null, undefined], ["127.0.0.1", undefined],
    ["a_b.wild.test", "wild"], ["other.test", undefined], ["shop.test:443", undefined], ["shop.test ", undefined],
    ["shop.test", "shop-rsa", rsa], ["shop.test", "shop", both], ["exact.wild.test", "wild", ["-sigalgs", "ed25519"]],
    // Nobody is given a certificate for another name because of the kind of its key, but for the one who asks for none that is known.
    ["main.test", null, rsa], ["www.shop.test", null, rsa], ["other.test", "shop-rsa", rsa], [null, "shop-rsa", rsa],
  ];
  await Promise.all([0, 1, 2, 3].map(async (part) => {
    for (const [name, want, how = []] of cases.filter((_, i) => i % 4 === part)) for (const s of [any, named]) {
      const known = want !== undefined && !(want === "shop-rsa" && name !== "shop.test");
      const { out } = await client(s.port, ...(name === null ? ["-noservername"] : ["-servername", name]), ...how);
      const what = `${s === any ? "any" : "named"}: ${name} ${how}`;
      if (want === null) check(what, /alert handshake failure|alert number 40/.test(out) && seen(out) === undefined, out);
      else if (s === named && !known) check(what, /unrecognized name|alert number 112/.test(out) && seen(out) === undefined, out);
      else check(what, seen(out) === (want ?? "main") && out.includes("GET /x\n"), `${want}: ${out.slice(0, 300)}`);
    }
  }));
  // Each comes with its own answer about whether it was revoked.
  const said = await client(any.port, "-servername", "shop.test", "-status"), none = await client(any.port, "-servername", "main.test", "-status");
  check("an answer of OCSP", said.out.includes("Cert Status: good") && none.out.includes("OCSP response: no response sent"), said.out.slice(0, 300) + none.out.slice(0, 300));

  // Sessions stay with a name and a certificate.
  const path = `${DIR}/session`;
  const go = async (s, how, name, ...args) => (await client(s.port, how, path, ...(name ? ["-servername", name] : ["-noservername"]), ...args)).out;
  for (const [a, b, same, args = []] of [
    ["shop.test", "shop.test", true], ["shop.test", "SHOP.test.", true], [null, null, true], ["shop.test", "main.test", false], ["shop.test", "www.shop.test", false], ["main.test", "a.wild.test", false], ["a.wild.test", "b.wild.test", false],
    ["other.test", "another.test", false], ["shop.test", null, false], [null, "main.test", false], ["shop.test", "shop.test", false, rsa],
  ]) {
    await go(any, "-sess_out", a);
    const out = await go(any, "-sess_in", b, ...args);
    check(`a session of ${a} for ${b} ${args}`, out.includes(same ? "Reused, TLSv1.3" : "New, TLSv1.3") && out.includes("GET /x\n"), out);
  }
  await go(any, "-sess_out", "shop.test");
  const foreign = await go(named, "-sess_in", "shop.test");
  check("a session of another server", foreign.includes("New, TLSv1.3"), foreign);

  // HTTP/2, and many at once.
  const two = (servername) => new Promise((done) => {
    const c = http2.connect(`https://127.0.0.1:${any.port}`, { ca: readFileSync(roots), servername, checkServerIdentity: anyName });
    c.on("error", (e) => done(e.message));
    const q = c.request({ ":path": `/${servername}` });
    let body = "";
    q.on("data", (d) => (body += d)).on("end", () => { done(`${c.alpnProtocol} ${c.socket.getPeerCertificate().subject.CN} ${body.trim()}`); c.close(); }).on("error", (e) => done(e.message));
  });
  const wants = [["main.test", "main"], ["shop.test", "shop"], ["a.wild.test", "wild"], ["exact.wild.test", "exact"]];
  const all = await Promise.all(Array.from({ length: 40 }, (_, i) => two(wants[i % 4][0])));
  all.forEach((r, i) => check("HTTP/2", r === `h2 ${wants[i % 4][1]} GET /${wants[i % 4][0]}`, r));

  await odd(any.port, named.port);
  for (const s of [any, named]) await ended(s, "names");
  for (const [what, ...list] of [["without a name", "main", "nameless"], ["that is not there", "main"]]) {
    const s = await serve("server", "any", what === "that is not there" ? put("bad", `${made.main.chain}\n${made.main.key}\n-\n${made.main.chain}\n${made.shop.key}\n-\n`) : plan("bad", ...list), second);
    check(`a certificate ${what}`, s.port === 0 && s.code === 0 && s.err.startsWith("identity: "), JSON.stringify(s));
  }
};

// ----- Names that nobody has -----

const u16 = (n) => [n >> 8, n & 255], block = (width, b) => Buffer.concat([Buffer.from(width === 1 ? [b.length] : width === 2 ? u16(b.length) : [b.length >> 16, ...u16(b.length & 65535)]), b]);
const extension = (kind, body) => Buffer.concat([Buffer.from(u16(kind)), block(2, body)]);
const plain = (...names) => block(2, Buffer.concat(names.map((n) => Buffer.concat([Buffer.from([0]), block(2, Buffer.from(n, "latin1"))]))));
// A hello with this in the extensions for the name, in records of `size` bytes: the first byte of the answer and its alert.
const hello = (port, contents, size = 16384) => new Promise((done) => {
  const exts = Buffer.concat([...contents.map((c) => extension(0, c)), extension(10, block(2, Buffer.from(u16(29)))), extension(13, block(2, Buffer.from([4, 3, 8, 7, 8, 4]))), extension(43, Buffer.from([2, 3, 4])), extension(51, block(2, Buffer.concat([Buffer.from(u16(29)), block(2, crypto.randomBytes(32))])))]);
  const body = Buffer.concat([Buffer.from([3, 3]), crypto.randomBytes(32), Buffer.from([0]), block(2, Buffer.from([0x13, 1, 0x13, 3])), Buffer.from([1, 0]), block(2, exts)]);
  const m = Buffer.concat([Buffer.from([1]), block(3, body)]), parts = [];
  for (let i = 0; i < m.length; i += size) parts.push(Buffer.from([22, 3, 1]), block(2, m.subarray(i, i + size)));
  const c = net.connect(port, "127.0.0.1", () => c.write(Buffer.concat(parts)));
  const timer = setTimeout(() => { c.destroy(); done("nothing"); }, 10000);
  c.on("data", (d) => { clearTimeout(timer); done(d[0] === 22 ? "hello" : d[0] === 21 ? `alert ${d[6]}` : `${d[0]}`); c.destroy(); });
  c.on("error", (e) => done(e.message)).on("close", () => done("closed"));
});
const odd = async (any, named) => {
  const labels = (n) => Array(n).fill("a").join(".");
  for (const [what, contents, one, other] of [
    ["a good one", [plain("shop.test")], "hello", "hello"],
    ["no extension", [], "hello", "alert 112"],
    ["with a NUL", [plain("shop.test\0")], "hello", "alert 112"], ["with a NUL and more", [plain("shop.test\0.evil.test")], "hello", "alert 112"], ["only a NUL", [plain("\0")], "hello", "alert 112"], ["bytes that are no letters", [plain("\xff\xfe.wild.test")], "hello", "alert 112"],
    ["256 parts", [plain(labels(256))], "hello", "alert 112"], ["127 parts", [plain(labels(127))], "hello", "alert 112"], ["256 parts below a star", [plain(`${labels(256)}.wild.test`)], "hello", "alert 112"], ["256 dots", [plain(".".repeat(256))], "hello", "alert 112"],
    ["a part of 63 letters", [plain(`${"a".repeat(63)}.wild.test`)], "hello", "hello"], ["a part of 64 letters", [plain(`${"a".repeat(64)}.wild.test`)], "hello", "alert 112"],
    ["60,000 letters", [plain("a".repeat(60000))], "hello", "alert 112"], ["an empty part", [plain("a..wild.test")], "hello", "alert 112"], ["two dots at the end", [plain("shop.test..")], "hello", "alert 112"], ["an address", [plain("127.0.0.1")], "hello", "alert 112"], ["an address of version 6", [plain("::1")], "hello", "alert 112"],
    ["two names", [plain("shop.test", "main.test")], "alert 47", "alert 47"], ["one name twice", [plain("shop.test", "shop.test")], "alert 47", "alert 47"], ["two extensions", [plain("shop.test"), plain("main.test")], "alert 47", "alert 47"],
    ["10,000 names", [plain(...Array(10000).fill("ab"))], "alert 47", "alert 47"],
    ["no names", [plain()], "alert 50", "alert 50"], ["an empty name", [plain("")], "alert 50", "alert 50"], ["an empty extension", [Buffer.alloc(0)], "alert 50", "alert 50"], ["half a length", [Buffer.from([0])], "alert 50", "alert 50"],
    ["a list that is too long", [Buffer.from([0, 9, 0, 0, 1, 97])], "alert 50", "alert 50"], ["a list that is too short", [Buffer.from([0, 3, 0, 0, 1, 97])], "alert 50", "alert 50"], ["a name that is too long", [Buffer.from([0, 4, 0, 0, 2, 97])], "alert 50", "alert 50"], ["a name without a length", [Buffer.from([0, 2, 0, 0])], "alert 50", "alert 50"], ["something after the list", [Buffer.concat([plain("shop.test"), Buffer.from([0])])], "alert 50", "alert 50"],
    ["another kind of name", [block(2, Buffer.concat([Buffer.from([7]), block(2, Buffer.from("x"))]))], "hello", "alert 112"], ["another kind, and one", [block(2, Buffer.concat([Buffer.from([7]), block(2, Buffer.from("x")), Buffer.from([0]), block(2, Buffer.from("shop.test"))]))], "hello", "hello"],
  ]) {
    const [x, y, z] = await Promise.all([hello(any, contents), hello(named, contents), contents[0]?.length > 1000 ? "" : hello(any, contents, 7)]);
    check(`a name: ${what}`, x === one && y === other && (z === "" || z === one), [x, y, z]);
  }
};

// ----- Exchange -----

const exchange = async () => {
  const s = await serve("server", "any", first, second);
  // A connection that stays, one with HTTP/2 that stays, and a handshake that stops in the middle of its first message, and one after the server's answer.
  // Node keeps no connection for which it was given another check of the name.
  const agent = new https.Agent({ keepAlive: true, maxSockets: 1 }), stays = () => get(s.port, "/stays", { agent, checkServerIdentity: tls.checkServerIdentity });
  const before = await stays();
  const two = http2.connect(`https://127.0.0.1:${s.port}`, { ca: readFileSync(roots), servername: "shop.test" });
  const ask = () => new Promise((done) => { let b = ""; two.request({ ":path": "/two" }).on("data", (d) => (b += d)).on("end", () => done(b.trim())).on("error", (e) => done(e.message)); });
  const early = await ask();
  // Lets through `n` bytes of what the client sends, and the rest when `go` is called.
  const slow = (n) => {
    let go;
    const wait = new Promise((done) => (go = done));
    let half;
    const stopped = new Promise((done) => (half = done));
    const proxy = net.createServer((c) => {
      const up = net.connect(s.port, "127.0.0.1");
      let left = n;
      c.on("data", async (d) => {
        const now = d.subarray(0, left);
        left -= now.length;
        if (now.length) up.write(now);
        if (now.length < d.length) { half(); await wait; up.write(d.subarray(now.length)); }
      });
      up.on("data", (d) => c.write(d)).on("close", () => c.destroy()).on("error", () => {});
      c.on("close", () => up.destroy()).on("error", () => {});
    });
    return new Promise((done) => proxy.listen(0, "127.0.0.1", () => done({ port: proxy.address().port, go, stopped, close: () => proxy.close() })));
  };
  const a = await slow(100), b = await slow(1600);
  const waits = [get(a.port, "/a", { servername: "shop.test" }), get(b.port, "/b", { servername: "main.test" })];
  await a.stopped;
  // The second one stops where the first message is through and the last one is not: the hello has over 1200 bytes with ML-KEM, and else fewer.
  await Promise.race([b.stopped, sleep(500)]);
  await sleep(200);
  const file = `${DIR}/before`;
  await client(s.port, "-servername", "shop.test", "-sess_out", file);
  const changed = await get(s.port, "/next");
  check("exchange", changed.body === "changed\n", JSON.stringify(changed));
  a.go(); b.go();
  const [x, y] = await Promise.all(waits);
  check("a handshake from before ends with what it began", x.seen === "shop" && y.seen === "main" && x.body === "GET /a\n" && y.body === "GET /b\n", JSON.stringify([x, y]));
  a.close(); b.close();
  const after = await stays(), late = await ask();
  check("connections go on", before.seen === "main" && after.seen === "main" && after.from === before.from && after.body === "GET /stays\n" && early === "GET /two" && late === early, JSON.stringify([before, after, early, late]));
  agent.destroy(); two.close();
  const [m, n] = await Promise.all([get(s.port, "/m"), get(s.port, "/n", { servername: "shop.test" })]);
  check("new clients see the new ones", m.seen === "renewed" && n.seen === "shop-renewed", JSON.stringify([m, n]));
  const old = await client(s.port, "-servername", "shop.test", "-sess_in", file);
  check("a session from before", old.out.includes("New, TLSv1.3") && old.out.includes("GET /x\n") && seen(old.out) === "shop-renewed", old.out);
  // A file that cannot be used changes nothing.
  writeFileSync(second, "nothing\n");
  const bad = await get(s.port, "/next"), still = await get(s.port, "/m");
  check("an exchange that fails", bad.status === 500 && still.seen === "renewed", JSON.stringify([bad, still]));
  plan("second", "renewed", "shop-renewed");
  // Clients come all the time while it is exchanged again and again.
  let over = false, count = 0;
  const turns = (async () => { for (let i = 0; i < 30; i++) { const r = await get(s.port, i % 2 ? "/next" : "/first"); check("exchange again", r.status === 200, JSON.stringify(r)); } over = true; })();
  await Promise.all([turns, ...Array.from({ length: 6 }, async (_, i) => {
    const [servername, ...good] = i % 2 ? ["shop.test", "shop", "shop-renewed"] : ["main.test", "main", "renewed"];
    while (!over) { const r = await get(s.port, "/busy", { servername }); count++; check("while it is exchanged", good.includes(r.seen) && r.body === "GET /busy\n", JSON.stringify(r)); }
  })]);
  check("clients came meanwhile", count > 20, count);
  await ended(s, "exchange");
};

// ----- Lists of revoked certificates -----

const REVOKED = "the certificate was revoked", UNLISTED = "no list that is good now says whether a certificate was revoked";
const lists = async () => {
  const list = (name, o) => put(name, crl({ by: top, issuer: "Root", from: now - 3600, to: now + 3600, ...o }));
  const none = list("none.crl", { entries: [[99]] }), gone = list("gone.crl", { entries: [made.gone.number] }), old = list("old.crl", { entries: [[99]], from: now - 7200, to: now - 3600 }), older = list("older.crl", { entries: [[98]] });
  const soon = list("soon.crl", { entries: [[99]], from: now + 3600, to: now + 7200 }), theirs = put("theirs.crl", crl({ by: pair("P-256", 77), issuer: "Root", from: now - 3600, to: now + 3600 }));
  // Our client, with OpenSSL's server. It comes back with the session, and only with the same lists it can use it.
  const visit = async (id, want, ...files) => {
    let r;
    for (let attempt = 0; attempt < 20 && !r; attempt++) {
      const port = 31000 + Math.floor(Math.random() * 1700);
      const p = spawn("openssl", ["s_server", "-accept", `127.0.0.1:${port}`, "-cert", id.chain, "-key", id.key, "-tls1_3", "-www"]);
      let said = "", over = false;
      for (const s of [p.stdout, p.stderr]) s.on("data", (d) => (said += d));
      p.on("close", () => (over = true));
      for (let i = 0; i < 1000 && !over && !said.includes("ACCEPT"); i++) await sleep(10);
      if (!over) r = await run(PROGRAM, ["client", String(port), "localhost", roots, ...files]);
      p.kill("SIGKILL");
    }
    check(`${id.name} with ${files.map((f) => f.split("/").pop())}`, r?.code === 0 && r.out.trim() === want.join("\n"), r?.out);
  };
  await visit(made.fine, ["new", "resumed", "resumed"], none, none, none);
  await visit(made.fine, ["new", "new"], none, older);
  await visit(made.fine, ["new", "new", "resumed"], ` -${none}`, none, none);
  await visit(made.fine, ["new", "resumed"], " -", " -");
  await visit(made.gone, [REVOKED, REVOKED], gone, ` -${gone}`);
  await visit(made.gone, ["new", REVOKED], none, gone);
  await visit(made.fine, [UNLISTED, "new"], old, ` -${old}`);
  await visit(made.fine, [UNLISTED], soon);
  await visit(made.fine, ["the signature of the list of revoked certificates is wrong, or of a kind that is not known", UNLISTED], theirs);
  // Certificates of clients at our server.
  const come = async (which, name, want) => {
    const s = await serve("asks", made.main.chain, made.main.key, roots, which);
    for (let i = 0; i < 3; i++) await run("openssl", ["s_client", "-connect", `127.0.0.1:${s.port}`, "-CAfile", roots, "-cert", made[name].chain, "-key", made[name].key], { input: "x\n" });
    const r = await s.end;
    check(`a client's certificate, ${name} with ${which.split("/").pop()}`, r.code === 0 && r.err === `${want}\n`.repeat(3), r.err);
  };
  await Promise.all([come(none, "fine", "welcome"), come(gone, "gone", `handshake: ${REVOKED}`), come(gone, "fine", "welcome"), come(old, "fine", `handshake: ${UNLISTED}`)]);
};

// ----- examples/two_names.vow -----

const example = async () => {
  for (const [n, name] of [["one", "main"], ["two", "shop"]]) { writeFileSync(`${DIR}/${n}.pem`, readFileSync(made[name].chain)); writeFileSync(`${DIR}/${n}.key`, readFileSync(made[name].key)); }
  const p = spawn(process.env.EXAMPLE, ["0", "1"], { cwd: DIR });
  const end = new Promise((done) => p.on("close", (code, signal) => done(code ?? signal)));
  const port = await new Promise((done) => p.stdout.on("data", (d) => done(Number(/port (\d+)/.exec(d)?.[1]))));
  const [a, b, c] = [await get(port, "/a"), await get(port, "/b", { servername: "shop.test", headers: { host: "shop.test" } }), await get(port, "/c", { servername: "other.test" })];
  check("two names", a.seen === "main" && b.seen === "shop" && b.body === "You asked shop.test for /b.\n" && /unrecognized name/i.test(c.error), JSON.stringify([a, b, c]));
  writeFileSync(`${DIR}/two.key`, readFileSync(made["shop-renewed"].key));
  writeFileSync(`${DIR}/two.pem`, readFileSync(made["shop-renewed"].chain));
  let last;
  for (let i = 0; i < 200 && last?.seen !== "shop-renewed"; i++) { await sleep(50); last = await get(port, "/d", { servername: "shop.test" }); }
  check("new files are shown", last.seen === "shop-renewed", JSON.stringify(last));
  p.kill("SIGINT");
  // Windows has no such signal: there the program is ended.
  const code = await end;
  check("Ctrl-C", code === 0 || process.platform === "win32", code);
};

const parts = { choice, exchange, lists, example };
for (const part of (process.env.PARTS ?? Object.keys(parts).join(",")).split(",")) await parts[part]();
console.log(`${checks} checks, wrong: ${wrong}`);
process.exit(wrong ? 1 : 0);
