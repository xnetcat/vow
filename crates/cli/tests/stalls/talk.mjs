// node talk.mjs PEER: clients that stop in the middle, against `peer.vow`. PARTS chooses among stalls, drips, cuts, end, goodbye, memory and fields. DIR: an empty directory,
// for a certificate.
import { execFileSync } from "node:child_process";
import fs from "node:fs";
import net from "node:net";
import tls from "node:tls";
import { Duplex } from "node:stream";
import { begin, memory, spawn } from "../outside/children.mjs";

const [peer] = process.argv.slice(2);
const parts = (process.env.PARTS ?? "stalls,drips,cuts,end,goodbye,memory,fields").split(",");
const dir = process.env.DIR;
let checks = 0, wrong = 0;
const check = (what, yes, saw) => { checks++; if (process.env.LOUD) console.error(what, JSON.stringify(saw)?.slice(0, 200)); if (!yes) { wrong++; console.log(`WRONG ${what}: ${JSON.stringify(saw)}`.slice(0, 1200)); } };
const sleep = (ms) => new Promise((r) => setTimeout(r, ms));

const windows = process.platform === "win32";
const cert = `${dir}/cert.pem`, key = `${dir}/key.pem`;
execFileSync("openssl", ["req", "-x509", "-newkey", "ec", "-pkeyopt", "ec_paramgen_curve:prime256v1", "-nodes", "-days", "30", "-subj", "/CN=localhost", "-addext", "subjectAltName=DNS:localhost", "-keyout", key, "-out", cert], { stdio: "ignore" });

async function serve({ threads = 2, wait = 20000, total = 60000, secure = false, until = false } = {}) {
  const { p, port } = await begin((port) => spawn(peer, [port, threads, wait, total, ...(secure ? [cert, key] : [])].map(String), { stdio: ["ignore", "pipe", "inherit"], env: { ...process.env, ...(until ? { UNTIL: "1" } : {}) } }));
  return { p, port, secure, over: new Promise((r) => p.on("exit", r)), stop: () => p.kill() };
}

// A connection by hand: `had` is what came, `over` settles when it ends.
function open(port, first) {
  const s = net.connect(port, "127.0.0.1");
  const c = { s, had: Buffer.alloc(0), ended: 0, over: null };
  const start = Date.now();
  c.over = new Promise((r) => s.on("close", () => { c.ended = Date.now() - start; r(c.ended); }));
  s.setNoDelay(true).on("error", () => {}).on("data", (d) => { c.had = Buffer.concat([c.had, d]); });
  c.ready = new Promise((r) => s.on("connect", r));
  if (first?.length) s.write(first);
  return c;
}

// TLS whose bytes go over a socket of ours. While `held` is a list, what the client sends goes there.
async function openTls(port, { alpn = "http/1.1", hold = false } = {}) {
  const c = open(port);
  await c.ready;
  c.held = hold ? [] : null;
  const wire = new Duplex({ read() {}, write(d, _, done) { if (c.held) c.held.push(d); else c.s.write(d); done(); } });
  c.s.on("data", (d) => wire.push(d)).on("end", () => wire.push(null));
  c.t = tls.connect({ socket: wire, servername: "localhost", ca: fs.readFileSync(cert), ALPNProtocols: [alpn] });
  c.said = Buffer.alloc(0);
  c.t.on("error", () => {}).on("data", (d) => { c.said = Buffer.concat([c.said, d]); });
  c.secure = new Promise((r) => c.t.on("secureConnect", r));
  return c;
}
// The bytes that this text becomes. They are not sent.
async function sealed(c, text) {
  c.held = [];
  c.t.write(text);
  while (!c.held.length) await sleep(1);
  await sleep(2);
  return Buffer.concat(c.held);
}

const frame = (kind, flags, id, body = Buffer.alloc(0)) => { const h = Buffer.alloc(9); h.writeUIntBE(body.length, 0, 3); h[3] = kind; h[4] = flags; h.writeUInt32BE(id, 5); return Buffer.concat([h, Buffer.from(body)]); };
const fields = (o) => Buffer.concat(Object.entries(o).map(([k, v]) => { const [a, b] = [Buffer.from(k), Buffer.from(v)]; return Buffer.concat([Buffer.from([0, a.length]), a, Buffer.from([b.length]), b]); }));
const GET2 = { ":method": "GET", ":scheme": "http", ":path": "/two", ":authority": "a" }, POST2 = { ...GET2, ":method": "POST" };
const PREFACE = Buffer.from("PRI * HTTP/2.0\r\n\r\nSM\r\n\r\n"), HELLO = Buffer.concat([PREFACE, frame(4, 0, 0)]);
const HEAD = "POST /b HTTP/1.1\r\nhost: a\r\n";

// One request, and how long its answer takes.
async function ask(s) {
  const start = Date.now();
  let had;
  if (s.secure) {
    const c = await openTls(s.port);
    await c.secure;
    c.t.write("GET /ok HTTP/1.1\r\nhost: a\r\nconnection: close\r\n\r\n");
    await Promise.race([c.over, sleep(15000)]);
    had = c.said;
    c.s.destroy();
  } else {
    const c = open(s.port, "GET /ok HTTP/1.1\r\nhost: a\r\nconnection: close\r\n\r\n");
    while (!c.had.includes("GET /ok 0 0\n") && Date.now() - start < 15000 && !c.ended) await sleep(2);
    had = c.had;
    c.s.destroy();
  }
  return [String(had).startsWith("HTTP/1.1 200") && had.includes("GET /ok 0 0\n"), Date.now() - start];
}
// What we promise is an answer in well under a second; a machine that is busy with other tests gets two.
const SOON = 2000;

// [what, how a client gets there]. The connection then stays open and silent.
const plain = [
  ["nothing at all", ""],
  ["one byte", "G"],
  ["half a first line", "GET /a HT"],
  ["half a field", "GET /a HTTP/1.1\r\nhost: a\r\nx-a"],
  ["fields without an end", "GET /a HTTP/1.1\r\nhost: a\r\nx-a: b\r\n"],
  ["half a body", `${HEAD}content-length: 10\r\n\r\nabcd`],
  ["no body", `${HEAD}content-length: 10\r\n\r\n`],
  ["a body that nobody has asked for", `${HEAD}expect: 100-continue\r\ncontent-length: 10\r\n\r\n`],
  ["half the size of a chunk", `${HEAD}transfer-encoding: chunked\r\n\r\n1`],
  ["half a chunk", `${HEAD}transfer-encoding: chunked\r\n\r\n10\r\nabc`],
  ["no end after a chunk", `${HEAD}transfer-encoding: chunked\r\n\r\n3\r\nabc`],
  ["half a trailer", `${HEAD}transfer-encoding: chunked\r\n\r\n3\r\nabc\r\n0\r\nx-a: `],
  ["half the preface of HTTP/2", PREFACE.subarray(0, 20)],
  ["half the head of a frame", Buffer.concat([HELLO, frame(1, 5, 1, fields(GET2)).subarray(0, 5)])],
  ["half a frame", Buffer.concat([HELLO, frame(1, 5, 1, fields(GET2)).subarray(0, 20)])],
  ["half a block of fields", Buffer.concat([HELLO, frame(1, 1, 1, fields(GET2))])],
  ["no body in HTTP/2", Buffer.concat([HELLO, frame(1, 4, 1, fields(POST2))])],
  ["half a body in HTTP/2", Buffer.concat([HELLO, frame(1, 4, 1, fields(POST2)), frame(0, 0, 1, Buffer.from("abc"))])],
  ["half a frame of a body", Buffer.concat([HELLO, frame(1, 4, 1, fields(POST2)), frame(0, 0, 1, Buffer.from("abc")).subarray(0, 10)])],
  ["a wrong request, and no end", "nonsense\r\n\r\n"],
  ["a request that is over, and no end", "GET /a HTTP/1.1\r\nhost: a\r\nconnection: close\r\n\r\n"],
].map(([what, first]) => [what, async (port) => { const c = open(port, first); await c.ready; return c; }]);

const HELLO1 = "GET /a HTTP/1.1\r\nhost: a\r\n\r\n";
const cutSealed = (text, n, alpn) => async (port) => { const c = await openTls(port, { alpn }); await c.secure; const b = await sealed(c, text); c.s.write(n < 0 ? b.subarray(0, b.length + n) : b.subarray(0, n)); return c; };
const cutHello = (n) => async (port) => { const c = await openTls(port, { hold: true }); while (!c.held.length) await sleep(1); const b = Buffer.concat(c.held); c.s.write(n < 0 ? b : b.subarray(0, n)); return c; };
const secure = [
  ["TLS: nothing at all", async (port) => { const c = open(port); await c.ready; return c; }],
  ["TLS: one byte", cutHello(1)],
  ["TLS: half a hello", cutHello(100)],
  ["TLS: a hello, and no answer to ours", cutHello(-1)],
  ["TLS: a handshake, and nothing", async (port) => { const c = await openTls(port); await c.secure; return c; }],
  ["TLS: half the head of a record", cutSealed(HELLO1, 3)],
  ["TLS: half a record", cutSealed(HELLO1, 20)],
  ["TLS: a record without its last byte", cutSealed(HELLO1, -1)],
  ["TLS: whole records with half a head", cutSealed("GET /a HT", 1e6)],
  ["TLS: whole records with half a body", cutSealed(`${HEAD}content-length: 10\r\n\r\nabcd`, 1e6)],
  ["TLS: half a record of a body", cutSealed(`${HEAD}content-length: 40000\r\n\r\n${"x".repeat(40000)}`, 30000)],
  ["TLS: half a frame", cutSealed(Buffer.concat([HELLO, frame(1, 5, 1, fields(GET2)).subarray(0, 20)]), 1e6, "h2")],
  ["TLS: half a record of HTTP/2", cutSealed(Buffer.concat([HELLO, frame(1, 5, 1, fields(GET2))]), 40, "h2")],
];

if (parts.includes("stalls")) {
  // Four times as many as there are threads, of one kind on one server after the other, and at the end all together.
  await Promise.all([[false, plain], [true, secure]].map(async ([tls, list]) => {
    const s = await serve({ secure: tls });
    const all = [];
    for (const [what, stall] of list) {
      all.push(...await Promise.all(Array.from({ length: 8 }, () => stall(s.port))));
      await sleep(50);
      const [good, ms] = await ask(s);
      check(`next to ${what}`, good && ms < SOON, [good, ms]);
    }
    const [good, ms] = await ask(s);
    check(`next to ${all.length} that stopped somewhere`, good && ms < SOON, [good, ms]);
    for (const c of all) c.s.destroy();
    s.stop();
  }));
}

if (parts.includes("drips")) {
  // A byte comes every 300 ms, well before the 3000 ms after which silence is too long. After 4000 ms the request is over all the same.
  const every = 300, total = 4000;
  const drip = (first, rest) => async (port) => { const c = open(port, first); await c.ready; let i = 0; const t = setInterval(() => c.s.write(rest(i++)), every); c.over.then(() => clearInterval(t)); return c; };
  const bytes = (b) => (i) => Buffer.from(b).subarray(i % b.length, i % b.length + 1);
  const dripTls = (text, n) => async (port) => { const c = await openTls(port); await c.secure; const b = await sealed(c, text); c.s.write(b.subarray(0, n)); let i = n; const t = setInterval(() => c.s.write(b.subarray(i++, i)), every); c.over.then(() => clearInterval(t)); return c; };
  // With HTTP/2 only the request is over then: it hears why, and the connection answers the next one, while the bytes still come.
  const dripTwo = (first, rest) => async (port) => {
    const c = await drip(first, rest)(port), from = Date.now();
    const has = async (what) => { while (!c.had.includes(what)) { if (Date.now() - from > 9000) return 9000; await sleep(5); } return Date.now() - from; };
    return Object.assign(c, { over: has("408").then(async (ms) => { c.s.write(frame(1, 5, 3, fields(GET2))); return (await has("GET /two 0 ")) < 9000 ? ms : 9000; }) });
  };
  const list = [
    [false, "a head", drip("", bytes(HEAD.repeat(9))), "408"],
    [false, "fields", drip(HEAD, bytes("x-a: b\r\n")), "408"],
    [false, "an empty line and a head", drip("\r\n", bytes(HEAD.repeat(9))), "408"],
    [false, "a block of fields", drip(Buffer.concat([HELLO, frame(1, 1, 1, fields(GET2))]), () => frame(9, 0, 1, Buffer.from("\0"))), ""],
    [false, "a body", drip(`${HEAD}content-length: 999\r\n\r\n`, bytes("abc")), "408"],
    [false, "chunks", drip(`${HEAD}transfer-encoding: chunked\r\n\r\n`, () => "1\r\nx\r\n"), "408"],
    [false, "trailers", drip(`${HEAD}transfer-encoding: chunked\r\n\r\n0\r\n`, bytes("x-a: b\r\n")), "408"],
    [false, "the preface of HTTP/2 and a frame", drip("", bytes(Buffer.concat([PREFACE, frame(4, 0, 0, Buffer.alloc(600))]))), ""],
    [false, "a frame", drip(HELLO, bytes(frame(1, 5, 1, Buffer.alloc(900)))), ""],
    [false, "a body in HTTP/2", dripTwo(Buffer.concat([HELLO, frame(1, 4, 1, fields(POST2))]), () => frame(0, 0, 1, Buffer.from("x"))), "408"],
    [true, "TLS: a hello", async (port) => { const c = await openTls(port, { hold: true }); while (!c.held.length) await sleep(1); const b = Buffer.concat(c.held); let i = 0; const t = setInterval(() => c.s.write(b.subarray(i++, i)), every); c.over.then(() => clearInterval(t)); return c; }, ""],
    [true, "TLS: a record", dripTls(HELLO1 + "x".repeat(100), 3), ""],
  ];
  // All servers first: to start one stops this program for a moment.
  const servers = await Promise.all(list.map(([secure]) => serve({ secure, wait: 3000, total })));
  await Promise.all(list.map(async ([, what, start, why], i) => {
    const s = servers[i];
    const all = await Promise.all(Array.from({ length: 6 }, () => start(s.port)));
    // Normal ones all the while.
    const times = [];
    let going = true;
    const asks = (async () => { while (going) { times.push(await ask(s)); await sleep(100); } })();
    const ends = await Promise.all(all.map((c) => Promise.race([c.over, sleep(9000).then(() => 9000)])));
    going = false;
    await asks;
    check(`${what} byte by byte ends in time`, ends.every((ms) => total - 400 < ms && ms < total + 2500), ends);
    check(`next to ${what} byte by byte`, times.every(([good, ms]) => good && ms < SOON), times);
    if (why) check(`${what} byte by byte: the client hears why`, all.every((c) => c.had.includes(why)), all.map((c) => c.had.toString("latin1").slice(0, 200)));
    s.stop();
  }));
}

if (parts.includes("cuts")) {
  // Requests that come one behind the other, cut in two at every byte. The connection is given back at the cut, and nothing may be lost.
  const text = "GET /1 HTTP/1.1\r\nhost: a\r\nx-a: b\r\n\r\nPOST /2 HTTP/1.1\r\nhost: a\r\ncontent-length: 11\r\n\r\nhello world"
    + "POST /3 HTTP/1.1\r\nhost: a\r\ntransfer-encoding: chunked\r\n\r\n5\r\nabcde\r\n2;x=y\r\nfg\r\n0\r\nx-t: u\r\n\r\n\r\nGET /4 HTTP/1.1\r\nhost: a\r\nconnection: close\r\n\r\n";
  const two = Buffer.concat([HELLO, frame(1, 5, 1, fields({ ...GET2, ":path": "/1" })), frame(1, 0, 3, fields({ ...POST2, ":path": "/2" }).subarray(0, 9)), frame(9, 4, 3, fields({ ...POST2, ":path": "/2" }).subarray(9)), frame(0, 0, 3, Buffer.from("hello ")),
    frame(6, 0, 0, Buffer.alloc(8)), frame(0, 1, 3, Buffer.from("world")), frame(1, 5, 5, fields({ ...GET2, ":path": "/4" }))]);
  const bodies = (b) => [...b.toString("latin1").matchAll(/(GET|POST) \/\d \d+ \d+\n/g)].map((m) => m[0].trim());
  const [s, t] = await Promise.all([serve(), serve({ secure: true })]);
  const kinds = [
    ["HTTP/1.1", s, async (cuts) => { const c = open(s.port); await c.ready; return [c, Buffer.from(text), () => c.had, cuts]; }, 4],
    ["HTTP/2", s, async (cuts) => { const c = open(s.port); await c.ready; return [c, two, () => c.had, cuts]; }, 3],
    ["TLS", t, async (cuts) => { const c = await openTls(t.port); await c.secure; return [c, await sealed(c, text), () => c.said, cuts]; }, 4],
    ["HTTP/2 over TLS", t, async (cuts) => { const c = await openTls(t.port, { alpn: "h2" }); await c.secure; const b = await sealed(c, two.subarray(0, 60)); const d = await sealed(c, two.subarray(60)); return [c, Buffer.concat([b, d]), () => c.said, cuts]; }, 3],
  ];
  const wants = {};
  const run = async ([name, , start, count], cuts) => {
    const [c, raw, had] = await start(cuts);
    let at = 0;
    for (const k of [...cuts(raw.length), raw.length]) { c.s.write(raw.subarray(at, k)); at = k; if (k < raw.length) await sleep(4); }
    const from = Date.now();
    while (bodies(had()).length < count && !c.ended && Date.now() - from < 10000) await sleep(2);
    const got = bodies(had());
    c.s.destroy();
    return [got, raw.length];
  };
  await Promise.all(kinds.map(async (kind) => {
    const [name, , , count] = kind;
    const [want, n] = await run(kind, () => []);
    wants[name] = want;
    check(`${name}: whole`, want.length === count, want);
    const bad = [];
    // Every place, and every byte alone.
    const places = Array.from({ length: n - 1 }, (_, i) => () => [i + 1]).concat([(m) => Array.from({ length: Math.min(m, 500) - 1 }, (_, i) => i + 1)]);
    for (let i = 0; i < places.length; i += 24) {
      const got = await Promise.all(places.slice(i, i + 24).map((p) => run(kind, p)));
      got.forEach(([g], k) => { if (JSON.stringify(g) !== JSON.stringify(want)) bad.push([i + k + 1, g]); });
    }
    check(`${name}: cut at each of ${n - 1} places`, bad.length === 0, bad);
  }));
  check("the same over all four", new Set(Object.values(wants).map((w) => JSON.stringify(w.filter((x) => !x.includes("/3"))))).size === 1, wants);
  // One empty line may come before a request, wherever the bytes are cut, and two may not.
  for (const [what, text, want] of [["one empty line", `\r\n${HELLO1}`, "HTTP/1.1 200"], ["two empty lines", `\r\n\r\n${HELLO1}`, "HTTP/1.1 400"]]) {
    const got = await Promise.all([null, 1, 2, 3, 4, 5, 6].map(async (k) => {
      const c = open(s.port);
      await c.ready;
      if (k !== null) { c.s.write(text.slice(0, k)); await sleep(60); }
      c.s.write(text.slice(k ?? 0));
      for (const from = Date.now(); c.had.length < 12 && !c.ended && Date.now() - from < 8000;) await sleep(2);
      c.s.destroy();
      return c.had.toString("latin1").slice(0, 12);
    }));
    check(`${what}, cut at each byte`, got.every((g) => g === want), got);
  }
  // The handshake, too.
  const bad = [];
  const cutAt = async (k) => { const c = await openTls(t.port, { hold: true }); while (!c.held.length) await sleep(1); const b = Buffer.concat(c.held); c.held = null; c.s.write(b.subarray(0, k)); await sleep(4); c.s.write(b.subarray(k)); await Promise.race([c.secure, sleep(8000)]); c.t.write(text); const from = Date.now(); while (bodies(c.said).length < 4 && Date.now() - from < 8000) await sleep(2); if (bodies(c.said).length !== 4) bad.push(k); c.s.destroy(); };
  const at = Array.from({ length: 120 }, (_, i) => 1 + (i < 20 ? i : i * 4));
  for (let i = 0; i < at.length; i += 20) await Promise.all(at.slice(i, i + 20).map(cutAt));
  check("TLS: a hello in two parts", bad.length === 0, bad);
  s.stop(); t.stop();
}

if (parts.includes("end")) {
  // A server that ends still answers a request that had begun, and does not wait for those that had not.
  for (const secure of [false, true]) {
    const s = await serve({ secure, wait: 1500, total: 2500 });
    const start = secure ? async (text) => { const c = await openTls(s.port); await c.secure; c.t.write(text); return c; } : async (text) => { const c = open(s.port, text); await c.ready; return c; };
    const half = await start(`${HEAD}content-length: 4\r\n\r\nab`);
    const never = await start("GET /never HT");
    const silent = open(s.port);
    await sleep(100);
    const stop = await start("GET /stop HTTP/1.1\r\nhost: a\r\n\r\n");
    await sleep(200);
    (secure ? half.t : half.s).write("cd");
    const ended = await Promise.race([s.over, sleep(9000).then(() => "never")]);
    const say = (c) => String(secure ? c.said : c.had);
    check(`${secure ? "TLS: " : ""}the end of a server`, ended === 0, ended);
    check(`${secure ? "TLS: " : ""}what had begun gets its answer`, say(half).includes("POST /b 4 ") && say(stop).includes("GET /stop"), [say(half), say(stop)]);
    check(`${secure ? "TLS: " : ""}what never comes does not`, say(never).includes(" 408 ") && silent.had.length === 0, [say(never), silent.had.length]);
  }
}

if (parts.includes("goodbye")) {
  // The frames that a server sent, and what its last GOAWAY says.
  const frames = (b) => { const all = []; for (let at = 0; at + 9 <= b.length;) { const n = b.readUIntBE(at, 3); all.push([b[at + 3], b.subarray(at + 9, at + 9 + n)]); at += 9 + n; } return all; };
  const goodbye = (b) => frames(b).filter(([kind]) => kind === 7).map(([, x]) => [x.readUInt32BE(0), x.readUInt32BE(4)]).pop();
  // Clients of HTTP/2 that wait for nothing hear that the connection ends: when their time is over, and when the server is stopped.
  const idle = async (port) => { const c = open(port, Buffer.concat([HELLO, frame(4, 1, 0), frame(1, 5, 1, fields(GET2))])); while (!c.had.includes("GET /two 0 0") && !c.ended) await sleep(2); return c; };
  await Promise.all([
    (async () => {
      const s = await serve({ wait: 800 });
      const all = await Promise.all(Array.from({ length: 5 }, () => idle(s.port)));
      await Promise.race([Promise.all(all.map((c) => c.over)), sleep(8000)]);
      check("silence for too long: goodbye", all.every((c) => c.ended && String(goodbye(c.had)) === "1,0"), all.map((c) => [c.ended, goodbye(c.had)]));
      s.stop();
    })(),
    (async () => {
      const s = await serve({ secure: true, wait: 800 });
      const c = await openTls(s.port, { alpn: "h2" });
      await c.secure;
      c.t.write(Buffer.concat([HELLO, frame(4, 1, 0), frame(1, 5, 1, fields(GET2))]));
      await Promise.race([c.over, sleep(8000)]);
      check("TLS: silence for too long: goodbye", c.ended && String(goodbye(c.said)) === "1,0", [c.ended, goodbye(c.said)]);
      s.stop();
    })(),
    (async () => {
      // On Windows this ends the program at once: it has no signal that one program sends to another.
      if (windows) return;
      const s = await serve({ until: true });
      const all = await Promise.all(Array.from({ length: 5 }, () => idle(s.port)));
      const old = open(s.port, HELLO1), blank = open(s.port, "\r\n");
      while (!old.had.includes("GET /a 0 0")) await sleep(2);
      await blank.ready;
      await sleep(100);
      const from = Date.now();
      s.p.kill("SIGTERM");
      const code = await Promise.race([s.over, sleep(9000).then(() => "never")]);
      const ms = Date.now() - from;
      check("the end of a server: goodbye", all.every((c) => String(goodbye(c.had)) === "1,0"), all.map((c) => goodbye(c.had)));
      check("and it waits for nobody", code === 0 && ms < 4000, [code, ms]);
    })(),
    (async () => {
      // A block of fields in many frames.
      const s = await serve();
      const many = async (n) => { const c = open(s.port, Buffer.concat([HELLO, frame(1, 1, 1, fields(GET2)), ...Array.from({ length: n - 1 }, () => frame(9, 0, 1)), frame(9, 4, 1)])); for (const t = Date.now(); !c.ended && !c.had.includes("GET /two 0 0") && Date.now() - t < 8000;) await sleep(2); c.s.destroy(); return [c.had.includes("GET /two 0 0"), goodbye(c.had)?.[1]]; };
      const got = [await many(20), await many(60)];
      check("so many pieces of a block", String(got) === "true,,false,11", got);
      s.stop();
    })(),
  ]);
}

// The most memory that a server has while `run` goes on.
async function peak(s, run) {
  let most = 0;
  const t = setInterval(() => { most = Math.max(most, memory(s.p)); }, windows ? 1000 : 50); // asking takes long there
  await run();
  clearInterval(t);
  return Math.max(most, memory(s.p));
}
// Sends all of them `bytes`, and waits until the server has read what it wants to read.
async function flood(s, n, bytes) {
  const all = await Promise.all(Array.from({ length: n }, async () => { const c = open(s.port); await c.ready; return c; }));
  for (const c of all) c.s.write(bytes);
  for (let from = Date.now(), last = -1, still = 0; Date.now() - from < 40000 && still < 12;) {
    await sleep(100);
    const now = all.reduce((sum, c) => sum + (c.ended ? 0 : c.s.writableLength + 1), 0);
    still = now === last ? still + 1 : 0;
    last = now;
  }
  return all;
}

if (parts.includes("fields")) {
  // What fields hold, which can be much more than what was sent: a byte names a field of the table, and the server has a copy for each.
  const post = fields(POST2), field = (k, v) => Buffer.concat([Buffer.from([64, k.length]), Buffer.from(k), v.length < 127 ? Buffer.from([v.length]) : Buffer.from([127, 128 | ((v.length - 127) & 127), (v.length - 127) >> 7]), Buffer.from(v)]);
  const named = (value, times) => Buffer.concat([HELLO, frame(1, 4, 1, Buffer.concat([post, field("x", value)])), ...Array.from({ length: 99 }, (_, i) => frame(1, 4, 3 + 2 * i, Buffer.concat([post, Buffer.alloc(times, 128 | 62)])))]);
  const refused = (b) => { let n = 0; for (let at = 0; at + 9 <= b.length; at += 9 + b.readUIntBE(at, 3)) if (b[at + 3] === 3 && b.readUInt32BE(at + 9) === 7) n++; return n; };
  for (const [what, n, bytes, most] of [
    ["one long field, 15 times in each of 100 streams", 200, named("y".repeat(3900), 15), 250000],
    ["one short field, 94 times in each of 100 streams", 400, named("y", 94), 400000],
    ["heads without their end", 1500, Buffer.from(`${HEAD}${Array.from({ length: 95 }, (_, i) => `x-${i}: ${"v".repeat(640)}\r\n`).join("")}`), 180000],
  ]) {
    const s = await serve({ wait: 90000, total: 90000 });
    let all;
    const rss = await peak(s, async () => { all = await flood(s, n, bytes); });
    if (process.env.LOUD) console.error(what, rss, all.filter((c) => c.ended).length);
    check(`${what}: the memory`, rss < most, rss);
    check(`${what}: some are closed`, all.some((c) => c.ended) && !all.every((c) => c.ended), all.filter((c) => c.ended).length);
    // A connection has room for 1 MiB of them, and the other streams go elsewhere.
    if (bytes.length < 13000 && n === 200) { const c = all.find((c) => !c.ended); check(`${what}: streams of one connection`, refused(c.had) > 50 && refused(c.had) < 90, refused(c.had)); }
    const [good, ms] = await ask(s);
    check(`next to ${what}`, good && ms < SOON, [good, ms]);
    for (const c of all) c.s.destroy();
    s.stop();
  }
}

if (parts.includes("memory")) {
  // 100 bodies of 1 MB without their last byte: the server keeps 64 MB and one for each thread, and closes the others.
  const s = await serve({ wait: 90000, total: 90000 });
  const body = Buffer.alloc(1048575, 120);
  const all = await Promise.all(Array.from({ length: 100 }, async () => { const c = open(s.port, `${HEAD}content-length: 1048576\r\n\r\n`); await c.ready; c.s.write(body); return c; }));
  const from = Date.now();
  while (all.filter((c) => c.ended).length < 30 && Date.now() - from < 40000) await sleep(50);
  await sleep(1200);
  const rss = memory(s.p);
  const left = all.filter((c) => !c.ended);
  check("unfinished bodies are limited together", left.length >= 40 && left.length <= 70, left.length);
  check("and the memory", rss < 200000, rss);
  const [good, ms] = await ask(s);
  check("next to them", good && ms < SOON, [good, ms]);
  for (const c of left) c.s.write("x");
  const heard = (c) => c.had.includes("POST /b 1048576 ");
  for (const t = Date.now(); !left.every(heard) && Date.now() - t < 40000;) await sleep(50);
  check("those that are left get their answers", left.every(heard), left.map((c) => c.had.toString("latin1").slice(0, 40)));
  for (const c of all) c.s.destroy();
  s.stop();
  // More of them at once: the limit holds at every moment, and not once in a while.
  const u = await serve({ wait: 90000, total: 90000 });
  const bytes = Buffer.concat([Buffer.from(`${HEAD}content-length: 1048576\r\n\r\n`), body]);
  let many;
  const most = await peak(u, async () => { many = await flood(u, 400, bytes); });
  if (process.env.LOUD) console.error("400 bodies", most);
  check("400 unfinished bodies: the most memory", most < 200000, most);
  for (const c of many) c.s.destroy();
  u.stop();
}

console.log(`${parts.join(",")}: ${checks} checked, ${wrong} wrong`);
process.exit(wrong ? 1 : 0);
