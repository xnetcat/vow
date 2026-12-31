// `std/websocket.vow` against others: Node's client, and frames made here by hand, right and wrong ones. `node talk.mjs PEER DIR`: `PEER` is the
// program made from `peer.vow`, `DIR` a directory for files. The part with a page is skipped where there is no Chromium. Everything is on this machine.
// `PARTS` says what is done; "chat" takes the program and the page of `examples/chat.vow` from `CHAT` and `SITE`. Prints a line for each check that fails, and at the end how many there were.
import crypto from "node:crypto";
import { writeFileSync } from "node:fs";
import http from "node:http";
import https from "node:https";
import net from "node:net";
import { ca, certificate, file, names, pair, purposes, usage, SERVER } from "../crypto/certs.mjs";
import { Browser, findBrowser } from "../browser/cdp.mjs";
import { spawn } from "../outside/children.mjs";

const [PEER, DIR] = process.argv.slice(2);
let checks = 0, wrong = 0;
const check = (what, ok, more = "") => {
  checks++;
  if (!ok) { wrong++; console.log(`wrong: ${what} ${String(more).slice(0, 400)}`); }
};
const same = (what, got, want) => check(what, JSON.stringify(got) === JSON.stringify(want), `${JSON.stringify(got)} for ${JSON.stringify(want)}`);
const sleep = (ms) => new Promise((done) => setTimeout(done, ms));

const start = (args) => {
  const p = spawn(PEER, args);
  p.out = ""; p.err = "";
  p.stdout.on("data", (d) => (p.out += d));
  p.stderr.on("data", (d) => (p.err += d));
  p.end = new Promise((done) => p.on("close", done));
  return p;
};
const server = async ({ threads = 16, wait = 5000, total = 5000, body = 1 << 22, tls = [] } = {}) => {
  const p = start(["server", threads, wait, total, body, ...tls].map(String));
  while (!p.out.endsWith("\n")) await sleep(2);
  return Object.assign(p, { port: Number(p.out) });
};

// ----- Frames made by hand -----

const frame = (first, content = "", { mask = crypto.randomBytes(4), form = 0 } = {}) => {
  const b = Buffer.from(content), n = b.length;
  const kind = form || (n < 126 ? 1 : n < 65536 ? 2 : 3);
  const long = kind === 1 ? Buffer.of(n) : kind === 2 ? Buffer.alloc(3) : Buffer.alloc(9);
  if (kind === 2) { long[0] = 126; long.writeUInt16BE(n, 1); }
  if (kind === 3) { long[0] = 127; long.writeBigUInt64BE(BigInt(n), 1); }
  if (mask) long[0] |= 128;
  return Buffer.concat([Buffer.of(first), long, mask || Buffer.alloc(0), mask ? b.map((x, i) => x ^ mask[i & 3]) : b]);
};
// Frames of the other side, which must not be masked, or must be when `masked`. `rest`: how many bytes behind the last whole frame belong to one that is not.
const parse = (b, masked = false) => {
  const out = [];
  let at = 0;
  while (at + 2 <= b.length) {
    const first = b[at], second = b[at + 1];
    let n = second & 127, p = at + 2;
    if (b.length < p + (n === 126 ? 2 : n === 127 ? 8 : 0)) break;
    if (n === 126) { n = b.readUInt16BE(p); p += 2; if (n < 126) out.push({ wrong: "long form" }); }
    else if (n === 127) { n = Number(b.readBigUInt64BE(p)); p += 8; if (n < 65536) out.push({ wrong: "long form" }); }
    if ((second >= 128) !== masked) out.push({ wrong: "mask" });
    const mask = masked ? b.subarray(p, p + 4) : null;
    if (masked) p += 4;
    if (b.length < p + n) break;
    const content = Buffer.from(b.subarray(p, p + n));
    if (masked) for (let i = 0; i < n; i++) content[i] ^= mask[i & 3];
    out.push({ first, content, mask });
    at = p + n;
  }
  out.rest = b.length - at;
  return out;
};
const goodbye = (code, why = "") => { const b = Buffer.alloc(2); b.writeUInt16BE(code); return Buffer.concat([b, Buffer.from(why)]); };
const KEY = "dGhlIHNhbXBsZSBub25jZQ==";
const hello = (path, more = {}, port = 1) => {
  const fields = { Host: `127.0.0.1:${port}`, Upgrade: "websocket", Connection: "Upgrade", "Sec-WebSocket-Key": KEY, "Sec-WebSocket-Version": "13", ...more };
  return `GET ${path} HTTP/1.1\r\n${Object.entries(fields).filter(([, v]) => v !== null).map(([n, v]) => `${n}: ${v}\r\n`).join("")}\r\n`;
};

// Sends `parts`, each `gap` ms after the one before, and reads until the end. `head` and `frames` are what came.
const raw = (port, parts, { gap = 0, half = false, limit = 9000, until } = {}) => new Promise((done) => {
  const s = net.connect(port, "127.0.0.1"), got = [];
  const started = Date.now();
  let over = false;
  // The first reason is the one: after an error comes `close` as well.
  const finish = (cut) => {
    if (over) return;
    over = true;
    clearTimeout(timer);
    s.destroy();
    const b = Buffer.concat(got), at = b.indexOf("\r\n\r\n");
    const frames = at < 0 ? [] : parse(b.subarray(at + 4));
    // Whatever the other side sends has to be whole frames. Only a connection that breaks may lose the end of one on the way, and `until` ends it anywhere.
    if (frames.rest && b.includes(" 101 ") && cut !== "error" && cut !== "until") { frames.push({ wrong: `${frames.rest} bytes of a frame that does not end` }); check("whole frames", false, b.toString("hex").slice(-200)); }
    done({ head: b.subarray(0, at < 0 ? b.length : at).toString("latin1"), frames, cut, ms: Date.now() - started });
  };
  const timer = setTimeout(() => finish("time"), limit);
  s.on("data", (d) => { got.push(d); if (until && until(Buffer.concat(got))) finish("until"); });
  s.on("error", () => finish("error"));
  s.on("close", () => finish("close"));
  s.setNoDelay(true);
  s.on("connect", async () => {
    for (const p of parts) { if (s.destroyed) return; s.write(p); if (gap) await sleep(gap); }
    if (half) s.end();
  });
});
const last = (r) => { const f = r.frames.at(-1); return f && f.first === 0x88 ? (f.content.length ? f.content.readUInt16BE(0) : 0) : null; };

// ----- Parts -----

const handshakes = async (s) => {
  const status = async (text) => Number((await raw(s.port, [text], { half: true, limit: 3000 })).head.split(" ")[1]);
  const ok = await raw(s.port, [hello("/echo", {}, s.port), frame(0x88, goodbye(1000))]);
  check("answer of RFC 6455, 1.3", /\r\nsec-websocket-accept: s3pPLMBiTxaQ9kYGzzhZRbK\+xOo=\r\n/i.test(`${ok.head}\r\n`), ok.head);
  check("101", ok.head.startsWith("HTTP/1.1 101 "), ok.head);
  const p = (o, path = "/echo") => hello(path, o, s.port);
  await Promise.all([
    [101, p({ Origin: `http://127.0.0.1:${s.port}` })], [403, p({ Origin: "http://elsewhere.test" })], [403, p({ Origin: "null" })],
    // Under a name that the server was not told it could be the site of that page.
    [403, p({ Host: `elsewhere.test:${s.port}`, Origin: `http://elsewhere.test:${s.port}` })], [403, p({ Host: "elsewhere.test" })], [101, p({ Host: "localhost:1" })],
    [101, p({ Host: "shop.test", Origin: "http://shop.test" }, "/named")], [403, p({ Host: "shop.test", Origin: "http://elsewhere.test" }, "/named")], [403, p({}, "/named")],
    [101, p({ Host: "elsewhere.test" }, "/any")],
    [101, p({ Origin: "http://elsewhere.test" }, "/any")], [426, p({ "Sec-WebSocket-Version": "8" })], [426, p({ "Sec-WebSocket-Version": null })],
    [400, p({ "Sec-WebSocket-Key": null })], [400, p({ "Sec-WebSocket-Key": "c2hvcnQ=" })], [400, p({ "Sec-WebSocket-Key": `${KEY}\r\nSec-WebSocket-Key: ${KEY}` })],
    [426, p({ Upgrade: "h2c" })], [426, p({ Upgrade: null })], [426, p({ Connection: "keep-alive" })], [101, p({ Connection: "keep-alive, Upgrade", Upgrade: "WebSocket" })],
    [400, p({}).replace("HTTP/1.1", "HTTP/1.0")], [400, p({ "Content-Length": "2" }) + "hi"], [400, p({ "Content-Length": "0" }).replace("GET", "POST")],
  ].map(async ([want, text]) => same(`status of ${text.slice(0, 200)}`, await status(text), want)));
  // The connection goes on with HTTP after a refusal.
  const on = await raw(s.port, [p({ Upgrade: null }), `GET /seen HTTP/1.1\r\nHost: a\r\nConnection: close\r\n\r\n`]);
  check("HTTP after a refusal", on.head.startsWith("HTTP/1.1 426"), on.head);
};

const wrongFrames = async (s) => {
  const h = hello("/echo", {}, s.port), T = 0x81, B = 0x82, F = 0x80;
  const cases = [
    ["not masked", [frame(T, "hi", { mask: null })], 1002],
    ["reserved bit 1", [frame(T | 0x40, "hi")], 1002], ["reserved bit 2", [frame(T | 0x20, "hi")], 1002], ["reserved bit 3", [frame(T | 0x10, "hi")], 1002],
    ...[3, 4, 5, 6, 7, 11, 12, 13, 14, 15].map((op) => [`kind ${op}`, [frame(F | op, "")], 1002]),
    ["length in 2 bytes without need", [frame(T, "hi", { form: 2 })], 1002], ["length in 8 bytes without need", [frame(T, "hi", { form: 3 })], 1002],
    ["length in 8 bytes for 300", [frame(T, "x".repeat(300), { form: 3 })], 1002],
    ["length below zero", [Buffer.of(T, 255, 128, 0, 0, 0, 0, 0, 0, 0, 1, 2, 3, 4)], 1002],
    ["the largest length", [Buffer.of(T, 255, 127, 255, 255, 255, 255, 255, 255, 255, 1, 2, 3, 4)], 1009],
    ["over the limit", [Buffer.of(B, 255, 0, 0, 0, 0, 0, 64, 0, 1, 1, 2, 3, 4)], 1009],
    ["over the limit in pieces", [frame(2, Buffer.alloc(3 << 20)), frame(0, Buffer.alloc(1 << 20)), frame(F, "x")], 1009],
    ["rest without a beginning", [frame(F, "hi")], 1002], ["a beginning inside", [frame(1, "a"), frame(T, "b")], 1002], ["bytes inside of text", [frame(1, "a"), frame(B, "b")], 1002],
    ["long ping", [frame(0x89, "x".repeat(126))], 1002], ["ping in pieces", [frame(9, "x")], 1002], ["goodbye in pieces", [frame(8, goodbye(1000))], 1002],
    ["wrong text", [frame(T, Buffer.of(0xc3, 0x28))], 1007], ["text cut in a character", [frame(T, Buffer.of(0xe2, 0x82))], 1007], ["half of a pair", [frame(T, Buffer.of(0xed, 0xa0, 0x80))], 1007],
    ["wrong text in pieces", [frame(1, "a"), frame(F, Buffer.of(0xff))], 1007],
    ["goodbye of one byte", [frame(0x88, "x")], 1002], ["goodbye with wrong text", [frame(0x88, Buffer.concat([goodbye(1000), Buffer.of(0xff)]))], 1007],
    ...[0, 999, 1004, 1005, 1006, 1015, 1016, 2999, 5000, 65535].map((c) => [`goodbye ${c}`, [frame(0x88, goodbye(c))], 1002]),
  ];
  await Promise.all(cases.map(async ([what, frames, want]) => {
    const r = await raw(s.port, [h, Buffer.concat(frames)], { limit: 25000 });
    same(`${what}: goodbye`, [last(r), r.cut, r.frames.length], [want, "close", 1]);
  }));
  await Promise.all([1000, 1001, 1002, 1003, 1007, 1008, 1011, 1012, 1013, 1014, 3000, 4999].map(async (c) => {
    const r = await raw(s.port, [h, frame(0x88, goodbye(c, "why"))]);
    same(`goodbye ${c}`, last(r), c);
  }));
  same("goodbye without a code", last(await raw(s.port, [h, frame(0x88)])), 0);
};

const rightFrames = async (s) => {
  const h = hello("/echo", {}, s.port), end = frame(0x88, goodbye(1000));
  // One byte at a time, and all at once.
  const say = Buffer.concat([frame(1, "one "), frame(0x89, "p1"), frame(0, "\u20ac".slice(0)), frame(0, ""), frame(0x8a, "nobody asked"), frame(0x89, ""), frame(0x80, " two"), frame(0x82, Buffer.of(0, 255)), frame(0x81, "")]);
  const want = [[0x8a, "7031"], [0x8a, ""], [0x81, Buffer.from("one \u20ac two").toString("hex")], [0x82, "00ff"], [0x81, ""], [0x88, "03e8"]];
  const seen = (r) => r.frames.map((f) => [f.first, f.content?.toString("hex")]);
  same("pieces with pings between them", seen(await raw(s.port, [h, Buffer.concat([say, end])])), want);
  same("one byte at a time", seen(await raw(s.port, [...h + "", ...[...Buffer.concat([say, end])].map((b) => Buffer.of(b))].map((x) => x), { gap: 0 })), want);
  // A character cut by the end of a piece is no error of the message.
  const euro = Buffer.from("\u20ac");
  same("a character in two pieces", seen(await raw(s.port, [h, frame(1, euro.subarray(0, 1)), frame(0x80, euro.subarray(1)), end]))[0], [0x81, euro.toString("hex")]);
  for (const mask of [Buffer.alloc(4), Buffer.of(1, 2, 3, 4), Buffer.of(255, 0, 128, 7)]) {
    const all = [0, 1, 2, 3, 4, 5, 7, 8, 9, 15, 16, 17, 31, 63, 64, 65, 125, 126, 127, 128, 1000, 65534, 65535, 65536, 65537, 200001].map((n) => crypto.randomBytes(n));
    const r = await raw(s.port, [h, ...all.map((b) => frame(0x82, b, { mask })), end]);
    check(`masks ${mask.toString("hex")}`, r.frames.length === all.length + 1 && all.every((b, i) => r.frames[i].content.equals(b)), r.frames.length);
  }
  const big = crypto.randomBytes(4 << 20);
  const r = await raw(s.port, [h, frame(0x82, big), end]);
  check("a message as long as the limit", r.frames[0]?.content?.equals(big), r.cut);
  const pieces = parse(Buffer.concat((await raw(s.port, [hello("/pieces", {}, s.port), frame(0x81, "y".repeat(2500)), end])).frames.map((f) => frame(f.first, f.content, { mask: null }))));
  same("sent in pieces", pieces.map((f) => [f.first, f.content.length]), [[1, 1000], [0, 1000], [0, 500], [0x80, 0], [0x88, 2]]);
  const left = await raw(s.port, [hello("/leave", {}, s.port), frame(0x81, "on its way"), frame(0x89, "p"), frame(0x88, goodbye(4001))]);
  same("after our goodbye nothing is sent", seen(left), [[0x88, goodbye(4001, "enough").toString("hex")]]);
};

const silence = async () => {
  const s = await server({ wait: 1000, total: 2300 });
  const h = hello("/echo", {}, s.port);
  await Promise.all([
    raw(s.port, [h]).then((r) => { same("a ping, then the end", r.frames.map((f) => f.first), [0x89]); check("in time", 1700 < r.ms && r.ms < 6000, r.ms); }),
    // Whoever answers stays.
    new Promise((done) => {
      const c = net.connect(s.port, "127.0.0.1"); let pings = 0, over = false;
      c.write(h);
      c.on("data", (d) => { if (d[0] === 0x89) { pings++; c.write(frame(0x8a)); } if (pings === 5) { over = true; c.destroy(); done(check("answers to pings", true)); } });
      c.on("error", () => {});
      c.on("close", () => { if (!over) { check("answers to pings", false, pings); done(); } });
    }),
    raw(s.port, [h, frame(1, "a"), ...Array(60).fill(frame(0, "b"))], { gap: 50 }).then((r) => check("a message that does not end", r.cut !== "time" && r.ms < 7000, r.ms)),
    raw(s.port, [h, frame(0x81, "abc").subarray(0, 5)]).then((r) => check("half a frame", r.cut !== "time" && r.ms < 7000, r.ms)),
    raw(s.port, [hello("/leave", {}, s.port)]).then((r) => check("no answer to a goodbye", r.cut !== "time" && r.ms < 7000, r.ms)),
  ]);
  s.kill();
};

// Random, cut and changed input for `seconds`: the server lives on, and says nothing that is no frame.
const noise = async (s, seconds) => {
  const until = Date.now() + seconds * 1000, h = hello("/echo", {}, s.port);
  let runs = 0, open = 0;
  const one = async () => {
    // Each is a connection of its own, and its port is not free again for half a minute: macOS has 16,384 for all tests together.
    while (Date.now() < until && runs + open < 1500) {
      open++;
      const good = [frame(1, "abc"), frame(0x89, "p"), frame(0x80, "def"), frame(0x82, crypto.randomBytes(crypto.randomInt(300))), frame(0x88, goodbye(1000))];
      let b = Buffer.concat(crypto.randomInt(4) === 0 ? [crypto.randomBytes(crypto.randomInt(1, 200))] : good.sort(() => Math.random() - 0.5));
      for (let k = crypto.randomInt(4); k > 0; k--) b[crypto.randomInt(b.length)] = crypto.randomInt(256);
      if (crypto.randomInt(3) === 0) b = b.subarray(0, crypto.randomInt(b.length + 1));
      const r = await raw(s.port, [h, b], { half: true, limit: 15000 });
      runs++; open--;
      if (r.cut === "time" || r.frames.some((f) => f.wrong || ![0x81, 0x82, 0x88, 0x89, 0x8a].includes(f.first))) check(`noise ${b.toString("hex")}`, false, r.cut);
    }
  };
  await Promise.all(Array.from({ length: 8 }, one));
  check("noise", runs > 20 && s.exitCode === null, runs);
  return runs;
};

const talk = (url, messages, { protocols = [], close = [1000, "done"] } = {}) => new Promise((done) => {
  const w = new WebSocket(url, protocols), got = [];
  w.binaryType = "arraybuffer";
  const timer = setTimeout(() => done({ got, cut: true }), 15000);
  w.onopen = () => messages.forEach((m) => w.send(m));
  w.onmessage = (e) => { got.push(typeof e.data === "string" ? e.data : Buffer.from(e.data)); if (got.length === messages.length) w.close(...close); };
  w.onerror = (e) => { clearTimeout(timer); done({ got, error: String(e.message ?? e.type) }); };
  w.onclose = (e) => { clearTimeout(timer); done({ got, code: e.code, why: e.reason, clean: e.wasClean, protocol: w.protocol }); };
});

const withNode = async (s, scheme) => {
  const sizes = [0, 1, 125, 126, 127, 65535, 65536, 1000000];
  const messages = sizes.flatMap((n) => [crypto.randomBytes(n), "\u00e9".repeat(n >> 1)]);
  const url = `${scheme}://localhost:${s.port}`;
  for (const path of ["/echo", "/pieces"]) {
    const r = await talk(url + path, messages, { protocols: ["zero", "two", "one"] });
    check(`Node: ${scheme} ${path}`, r.clean && r.code === 1000 && r.why === "" | r.why === "done" && r.got.length === messages.length && r.got.every((m, i) => typeof m === "string" ? m === messages[i] : m.equals(messages[i])), JSON.stringify({ ...r, got: r.got.length }));
    same("the protocol that the server likes best", r.protocol, "one");
  }
  const many = await Promise.all(Array.from({ length: 10 }, (_, k) => talk(`${url}/echo`, Array.from({ length: 50 }, (_, i) => `${k} ${i}`))));
  check("ten at once", many.every((r, k) => r.got.length === 50 && r.got.every((m, i) => m === `${k} ${i}`) && r.clean));
  // Two threads send while a third waits and answers.
  const pushed = await new Promise((done) => {
    const w = new WebSocket(`${url}/push`), got = { 1: 0, 2: 0, back: 0 };
    let order = true, asked = 0;
    const timer = setTimeout(() => done({ time: true, ...got }), 15000);
    w.onmessage = (e) => {
      const [who, i] = e.data.split(":");
      if (who === "back") got.back++; else { order &&= Number(i) === got[who]; got[who]++; }
      if (asked < 100) { asked++; w.send(`back:${asked}`); }
      if (got[1] > 100 && got[2] > 100 && got.back === 100) w.close(1000);
    };
    w.onclose = (e) => { clearTimeout(timer); done({ order, clean: e.wasClean, ...got }); };
  });
  check(`messages from other threads, ${scheme}`, pushed.order && pushed.clean, JSON.stringify(pushed));
};

// The other side asks for new keys while two threads send and a third reads: the one that reads hears it, and those that send have to do it.
const newKeys = async (s, roots) => {
  const p = spawn("openssl", ["s_client", "-connect", `localhost:${s.port}`, "-servername", "localhost", "-CAfile", roots, "-msg"]);
  let out = Buffer.alloc(0), err = "";
  p.stdout.on("data", (d) => (out = Buffer.concat([out, d])));
  p.stderr.on("data", (d) => (err += d));
  const text = () => out.toString("latin1");
  const count = (what) => text().split(what).length - 1;
  const until = async (test) => { for (let i = 0; i < 1000 && !test(); i++) await sleep(5); return test(); };
  await until(() => text().includes("Verify return code"));
  p.stdin.write(hello("/push", {}, s.port));
  const begun = await until(() => count("1:") > 20);
  for (let i = 1; i <= 3; i++) {
    p.stdin.write("K\n");
    await until(() => count("<<< TLS 1.3, Handshake [length 0005], KeyUpdate") >= i);
  }
  const before = out.length;
  const goes = await until(() => out.length > before + 20000);
  const updates = count("<<< TLS 1.3, Handshake [length 0005], KeyUpdate");
  p.kill("SIGKILL");
  check("new keys while others send", begun && goes && updates === 3, `${begun} ${goes} ${updates} ${text().slice(-200)} ${s.err.slice(-200)}`);
};

// Two threads send while the third answers in pieces: between the pieces of a message there is no other one, and nothing that was sent is lost.
const mixed = async () => {
  const s = await server({ total: 20000 });
  const count = 200, long = "x".repeat(3000);
  const texts = Array.from({ length: count }, (_, i) => `t${i}${long}`);
  const r = await raw(s.port, [hello("/mixed", {}, s.port), ...texts.map((t) => frame(0x81, t)), frame(0x88, goodbye(4000, "enough"))], { gap: 1, limit: 30000 });
  const got = { t: [], 1: [], 2: [] };
  let part = null, pieces = 0, between = 0;
  for (const f of r.frames) {
    if (f.first === undefined || f.first >= 0x88 || (f.first & 0x7f) >= 8) continue;
    if ((f.first & 15) === 0) { part += f.content; pieces++; } else { if (part !== null) between++; part = String(f.content); }
    if (f.first >= 0x80) { got[part[0]]?.push(part); part = null; }
  }
  check("messages were sent in pieces beside others", pieces > count && got[1].length > 10 && got[2].length > 10, `${pieces} ${got[1].length} ${got[2].length}`);
  same("messages between the pieces of another", between, 0);
  same("answers in pieces beside other senders", got.t, texts);
  for (const name of ["1", "2"]) {
    // As many as the thread says, also those that waited for the last answer.
    let sent;
    for (let i = 0; i < 4000 && !sent; i++) { sent = new RegExp(`thread ${name} sent (\\d+)\\.`).exec(s.err)?.[1]; await sleep(5); }
    same(`what thread ${name} sent beside pieces`, got[name], Array.from({ length: Number(sent) }, (_, i) => `${name}:${i}`));
  }
};

// Two threads send while the one that reads answers pings and messages, and then the goodbye: every frame is whole, each sender's are in order,
// and behind the goodbye there is none. The senders hear that it is over, also when the other side is gone without a word.
const beside = async (path = "/push") => {
  const s = await server({ total: 20000 });
  const count = 400, ends = () => s.err.split("pushed until").length - 1;
  const until = async (test) => { for (let i = 0; i < 4000 && !test(); i++) await sleep(5); return test(); };
  const all = Buffer.concat(Array.from({ length: count }, (_, i) => Buffer.concat([frame(0x89, `p${i}`), frame(0x81, `t${i}`)])));
  const parts = [hello(path, {}, s.port)];
  for (let at = 0; at < all.length;) { const n = crypto.randomInt(1, 200); parts.push(all.subarray(at, at + n)); at += n; }
  const r = await raw(s.port, [...parts, frame(0x88, goodbye(4000, "enough"))], { limit: 30000 });
  const of = (first, begins) => r.frames.filter((f) => f.first === first && f.content.toString()[0] === begins).map((f) => f.content.toString());
  const row = (n, name) => Array.from({ length: n }, (_, i) => name + i);
  same("answers to pings beside other senders", of(0x8a, "p"), row(count, "p"));
  same("answers to messages beside other senders", of(0x81, "t"), row(count, "t"));
  for (const name of ["1", "2"]) { const got = of(0x81, name); same(`what thread ${name} sent`, got, row(got.length, `${name}:`)); }
  check("all frames are whole", !r.frames.some((f) => f.wrong) && r.frames.length === 2 * count + of(0x81, "1").length + of(0x81, "2").length + 1, r.frames.length);
  same("the goodbye comes last", [last(r), r.cut], [4000, "close"]);
  check("both senders hear of the goodbye", await until(() => ends() === 2), s.err);
  same("with the error that the page names", s.err.split("pushed until 32").length - 1, 2);
  await Promise.all(Array.from({ length: 20 }, (_, i) => new Promise((done) => {
    const c = net.connect(s.port, "127.0.0.1");
    c.on("error", () => {});
    c.on("close", done);
    c.write(Buffer.concat([Buffer.from(hello(path, {}, s.port)), frame(0x89, "p"), frame(0x81, "t")]));
    let n = 0;
    c.on("data", (d) => { n += d.length; if (n > 150 + 20 * i) { if (i % 2) c.resetAndDestroy(); else c.destroy(); } });
  })));
  check("and of a connection that is cut", await until(() => ends() === 42), `${ends()} ${s.err.slice(-300)}`);
  await fetch(`http://127.0.0.1:${s.port}/stop`).then((r) => r.text());
  same("that server ends", await s.end, 0);
};

// Our client against a server made here.
const withClient = async (tls, roots) => {
  const serve = (behave) => new Promise((done) => {
    const s = tls ? https.createServer(tls) : http.createServer();
    s.on("request", (q, r) => { r.statusCode = 404; r.end(); });
    s.on("upgrade", (q, socket, first) => behave(q, socket, first));
    s.listen(0, "127.0.0.1", () => done(s));
  });
  const accept = (key) => crypto.createHash("sha1").update(`${key}258EAFA5-E914-47DA-95CA-C5AB0DC85B11`).digest("base64");
  const head = (q, more = "Sec-WebSocket-Protocol: one\r\n", key = accept(q.headers["sec-websocket-key"])) => `HTTP/1.1 101 Fine\r\nUpgrade: WebSocket\r\nConnection: upgrade\r\nSec-WebSocket-Accept: ${key}\r\n${more}\r\n`;
  const masks = new Set(), keys = new Set();
  const run = async (behave, count, size) => {
    const s = await serve(behave);
    const c = start(["client", `${tls ? "wss" : "ws"}://localhost:${s.address().port}/x?y=1`, String(count), String(size), ...(tls ? [roots] : [])]);
    const code = await c.end;
    s.closeAllConnections(); s.close();
    return [code, c.out.trim(), c.err];
  };
  let trouble = "";
  const echo = (q, socket) => {
    keys.add(q.headers["sec-websocket-key"]);
    if (q.url !== "/x?y=1" || q.headers["sec-websocket-version"] !== "13" || q.headers["sec-websocket-protocol"] !== "one") trouble ||= JSON.stringify(q.headers);
    let b = Buffer.alloc(0), done = 0;
    socket.write(head(q));
    socket.on("error", () => {});
    socket.on("data", (d) => {
      b = Buffer.concat([b, d]);
      const frames = parse(b, true);
      for (const f of frames.slice(done)) {
        if (f.wrong) { trouble ||= f.wrong; continue; }
        masks.add(f.mask.toString("hex"));
        socket.write(Buffer.concat([frame(0x89, "are you there", { mask: null }), frame(f.first, f.content, { mask: null })]).subarray(f.first === 0x8a ? 1e9 : f.first === 0x88 ? 15 : 0));
        if (f.first === 0x88) socket.end();
      }
      done = frames.length;
    });
  };
  for (const [count, size] of [[200, 5], [3, 125], [3, 126], [2, 65536], [2, 300001]]) same(`our client, ${count} of ${size}`, await run(echo, count, size), [0, "closed", ""]);
  check("our client's frames", trouble === "", trouble);
  check("masks are not the same", masks.size > 400, masks.size);
  check("keys are not the same", keys.size === 5, keys.size);
  const answer = (text) => (q, socket) => { socket.on("error", () => {}); socket.end(text(q)); };
  const reply = (...frames) => (q, socket) => { socket.on("error", () => {}); socket.write(Buffer.concat([Buffer.from(head(q)), ...frames])); socket.on("data", () => {}); setTimeout(() => socket.end(), 1000); };
  await Promise.all([
    ["another key", answer((q) => head(q, undefined, accept("x"))), "error 71"], ["no key", answer((q) => head(q).replace(/Sec-WebSocket-Accept.*\r\n/, "")), "error 71"],
    ["a protocol nobody named", answer((q) => head(q, "Sec-WebSocket-Protocol: two\r\n")), "error 71"], ["an extension", answer((q) => head(q, "Sec-WebSocket-Extensions: permessage-deflate\r\n")), "error 71"],
    ["no upgrade", answer((q) => head(q).replace("Upgrade: WebSocket\r\n", "")), "error 71"], ["a refusal", answer(() => "HTTP/1.1 401 No\r\nContent-Length: 0\r\n\r\n"), "refused 401"],
    ["elsewhere", answer(() => "HTTP/1.1 302 Found\r\nLocation: /b\r\nContent-Length: 0\r\n\r\n"), "refused 302"], ["no HTTP", answer(() => "hello\r\n"), "error 71"],
    ["a masked answer", reply(frame(0x81, "hi")), "error 71"], ["a cut answer", answer((q) => `${head(q)}\x81`), "error 104"],
    ["a goodbye", reply(frame(0x88, goodbye(1012, "again"), { mask: null })), "closed 1012 again"], ["over the limit", reply(Buffer.of(0x82, 127, 0, 0, 0, 1, 0, 0, 0, 0)), "error 90"],
  ].map(async ([what, behave, want]) => { const r = await run(behave, 1, 5); same(`our client and ${what}`, r[1], want); }));
};

// Chromium's own WebSocket, from a page of this server and from one of another site.
const inPage = async (s) => {
  const browser = await Browser.start(`${DIR}/browser`);
  try {
    const ask = async (url, script) => {
      const page = await browser.page();
      await page.goto(url);
      const r = await page.eval(script);
      await page.close();
      return r;
    };
    const own = `new Promise((done) => {
      const w = new WebSocket("ws://127.0.0.1:${s.port}/echo", ["two"]), got = [];
      w.binaryType = "arraybuffer";
      w.onopen = () => { w.send("h\u00e9"); w.send(Uint8Array.of(0, 1, 255)); w.send("x".repeat(70000)); };
      w.onmessage = (e) => {
        got.push(typeof e.data !== "string" ? [...new Uint8Array(e.data)].join() : e.data.length > 9 ? e.data.length : e.data);
        if (got.length === 3) w.close(1000);
      };
      w.onclose = (e) => done({ got, protocol: w.protocol, code: e.code, clean: e.wasClean });
    })`;
    same("a page of this server", await ask(`http://127.0.0.1:${s.port}/seen`, own), { got: ["h\u00e9", "0,1,255", 70000], protocol: "two", code: 1000, clean: true });
    const open = (path) => `new Promise((done) => { const w = new WebSocket("ws://127.0.0.1:${s.port}${path}"); w.onopen = () => { done("open"); w.close(); }; w.onerror = () => done("refused"); })`;
    // `localhost` is another site than `127.0.0.1`.
    same("a page of another site", await ask(`http://localhost:${s.port}/seen`, open("/echo")), "refused");
    same("a page of another site where all may come", await ask(`http://localhost:${s.port}/seen`, open("/any")), "open");
  } finally {
    await browser.close();
  }
};

// `examples/chat.vow` with two pages, and what a page does when the server goes and comes again.
const chat = async ({ CHAT, SITE }) => {
  const open = async (port) => {
    const p = spawn(CHAT, [SITE, String(port)], { stdio: ["ignore", "pipe", "inherit"] });
    const line = String(await new Promise((done) => { p.stdout.once("data", done); p.once("close", () => done("it ended")); }));
    return [p, line.trim().slice("Open ".length)];
  };
  let [p, base] = await open(0);
  const browser = await Browser.start(`${DIR}/browser`);
  try {
    const pages = [await browser.page(), await browser.page()];
    const lines = "[...document.querySelectorAll('li')].map((e) => e.textContent)", note = "document.querySelector('[role=status]').textContent";
    for (const [i, page] of pages.entries()) { await page.goto(base); await page.until(`${lines}.length === 1`); if (i) await pages[0].until(`${lines}.length === 2`); }
    await pages[1].click("input");
    await pages[1].type("h<i>llo");
    await pages[1].click("button");
    for (const page of pages) await page.until(`${lines}.at(-1) === "h<i>llo"`);
    same("the field is empty again", await pages[1].eval("document.querySelector('input').value"), "");
    const gone = new Promise((done) => p.once("close", done));
    p.kill("SIGKILL");
    await gone;
    for (const page of pages) await page.until(`${note} === "Not connected (1006)."`);
    [p] = await open(Number(new URL(base).port));
    for (const page of pages) await page.until(`${note} === ""`);
    // What is sent before the connection is made waits: it takes four seconds on this way.
    const slow = net.createServer((from) => {
      const to = net.connect(new URL(base).port, "127.0.0.1");
      from.on("error", () => to.destroy()).on("close", () => to.destroy());
      to.on("error", () => from.destroy()).pipe(from);
      from.once("data", (d) => setTimeout(() => { to.write(d); from.pipe(to); }, d.includes("GET /room") ? 4000 : 0));
    });
    await new Promise((done) => slow.listen(0, "127.0.0.1", done));
    await pages[1].goto(`http://127.0.0.1:${slow.address().port}/`);
    // That the browser does not send the form itself says that the program runs.
    await pages[1].submitTaken();
    await pages[1].click("input");
    await pages[1].type("early");
    await pages[1].click("button");
    check("not connected yet", await pages[1].eval(`${lines}.length === 0`));
    slow.close();
    for (const page of pages) await page.until(`${lines}.includes("early")`);
    await pages[1].close();
    await pages[0].until(`${lines}.at(-1) === "Somebody has left."`);
    check("no errors in the pages", pages.every((page) => page.errors.every((e) => /WebSocket/.test(String(e)))), pages.map((page) => page.errors));
  } finally {
    await browser.close();
    p.kill();
  }
};

// ----- Everything -----

const now = Math.floor(Date.now() / 1000), day = 86400, times = { from: now - day, to: now + day };
const root = pair("P-256", 1), key = pair("P-256", 3);
const top = certificate({ ...times, subject: "Root", issuer: "Root", key: root, exts: [ca(), usage(6)] });
const leaf = certificate({ ...times, subject: "leaf", issuer: "Root", key, by: root, exts: [names("localhost", "127.0.0.1"), usage(128), purposes(SERVER)] });
const put = (name, text) => { const path = `${DIR}/${name}`; writeFileSync(path, text); return path; };
const pem = { key: key.privateKey.export({ format: "pem", type: "pkcs8" }), cert: file(leaf) };
const tls = [put("chain.pem", pem.cert), put("key.pem", pem.key)], roots = put("roots.pem", file(top));

const parts = (process.env.PARTS ?? "plain,tls,noise").split(",");
if (parts.includes("plain")) {
  // A machine that is busy with other tests takes seconds for the four megabytes of "over the limit in pieces".
  const s = await server({ total: 20000 });
  // On its own: the megabytes of the others keep this program from answering pings.
  await silence();
  await beside();
  await mixed();
  await Promise.all([handshakes(s), wrongFrames(s)]);
  await rightFrames(s);
  await withNode(s, "ws");
  await withClient();
  if (findBrowser()) await inPage(s); else console.log("skipped: no Chromium");
  await fetch(`http://127.0.0.1:${s.port}/stop`).then((r) => r.text());
  same("the server ends", await s.end, 0);
}
if (parts.includes("tls")) {
  const s = await server({ tls });
  // Node's WebSocket cannot be told whom to trust; that certificates are checked is for the tests of TLS.
  process.env.NODE_TLS_REJECT_UNAUTHORIZED = "0";
  process.removeAllListeners("warning");
  await withNode(s, "wss");
  // On Windows `openssl s_client` looks at its input only after a second in which nothing came, and this server is never silent for so long.
  if (process.platform !== "win32") await newKeys(s, roots);
  await withClient(pem, roots);
  s.kill();
}
if (parts.includes("chat")) { if (findBrowser()) await chat(process.env); else console.log("skipped: no Chromium"); }
if (parts.includes("noise")) {
  const s = await server({ threads: 8, wait: 2000 });
  console.log(`noise: ${await noise(s, Number(process.env.SECONDS ?? 5))} connections`);
  s.kill();
}
console.log(`${checks} checks, ${wrong} wrong`);
process.exit(wrong ? 1 : 0);
