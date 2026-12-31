// node talk.mjs PEER: talks HTTP/2 with `peer.vow`: with the client and the server of Node, with curl, and with frames made by hand.
// PARTS chooses among blocks, server, tls, client, wrong, floods, slow, drips, silent, beside, cuts, limits, away and noise (NOISE_MS long, SEEDS at the same time). DIR: an empty directory, for a
// certificate.
import { execFile, execFileSync, spawnSync } from "node:child_process";
import fs from "node:fs";
import http2 from "node:http2";
import net from "node:net";
import readline from "node:readline";
import tls from "node:tls";
import { promisify } from "node:util";
import { begin, memory, spawn } from "../outside/children.mjs";

const [peer] = process.argv.slice(2);
const parts = (process.env.PARTS ?? "blocks,server,tls,client,wrong,floods,slow,drips").split(",");
const dir = process.env.DIR;
let checks = 0, wrong = 0;
const check = (what, yes, saw) => { checks++; if (process.env.LOUD) console.error(what); if (!yes) { wrong++; console.log(`WRONG ${what}: ${JSON.stringify(saw)}`.slice(0, 1200)); } };
const same = (what, got, want) => check(what, JSON.stringify(got) === JSON.stringify(want), { got, want });
const listen = (s) => new Promise((r) => s.listen(0, "127.0.0.1", () => r(s.address().port)));
const sleep = (ms) => new Promise((r) => setTimeout(r, ms));
const bytes = (n) => { const b = Buffer.alloc(n); for (let i = 0; i < n; i++) b[i] = (i * 7) % 251; return b; };
const windows = process.platform === "win32";
// The curl that comes with Windows speaks HTTP/1.1 only; the one of Git speaks both.
const curlHasTwo = !windows || execFileSync("curl", ["-V"], { encoding: "latin1" }).includes("HTTP2");
const versions = (two) => ["--http1.1", ...(curlHasTwo ? [two] : [])];
const sum = (b, x = 0) => { for (const c of b) x = (x * 31 + c + 1) % 1000000007; return x; };

async function serve({ threads = 4, wait = 5000, total = 6 * wait, secure = false, old = false, loop = 0 } = {}) {
  const { p, port, said } = await begin((port) => spawn(peer, ["serve", port, threads, ...(secure ? [`${dir}/cert.pem`, `${dir}/key.pem`] : [])], { stdio: ["ignore", "pipe", "inherit"], env: { ...process.env, WAIT: String(wait), TOTAL: String(total), ...(old ? { OLD: "1" } : {}), LOOP: String(loop) } }));
  const over = new Promise((r) => p.on("exit", r));
  return { p, port, said, over };
}
function certificate() {
  if (!fs.existsSync(`${dir}/cert.pem`))
    execFileSync("openssl", ["req", "-x509", "-newkey", "ec", "-pkeyopt", "ec_paramgen_curve:prime256v1", "-nodes", "-days", "30", "-subj", "/CN=localhost", "-addext", "subjectAltName=DNS:localhost",
      "-keyout", `${dir}/key.pem`, "-out", `${dir}/cert.pem`], { stdio: "ignore" });
}

// One request with Node. `pieces`: the body as several writes.
function send(c, headers, body, trailers) {
  return new Promise((ok) => {
    const q = c.request({ ":method": body === undefined ? "GET" : "POST", ...headers }, { endStream: body === undefined, waitForTrailers: !!trailers });
    if (trailers) q.on("wantTrailers", () => q.sendTrailers(trailers));
    const all = [], early = [];
    let h, last = {};
    q.on("headers", (x) => early.push(x[":status"]));
    q.on("response", (x) => { h = x; });
    q.on("trailers", (x) => { last = x; });
    q.on("data", (d) => all.push(d));
    q.on("error", (e) => ok({ error: e.code, reset: q.rstCode, status: h?.[":status"] }));
    q.on("close", () => ok({ status: h?.[":status"], h, body: Buffer.concat(all), trailers: last, reset: q.rstCode, early }));
    if (body !== undefined) q.end(body);
  });
}
const connect = (url, more = {}) => new Promise((ok, bad) => { const c = http2.connect(url, more); c.on("error", bad); c.once("remoteSettings", () => { c.removeAllListeners("error"); c.on("error", () => {}); ok(c); }); });
const done = (c) => new Promise((r) => { if (c.destroyed) return r(); c.on("close", r); if (!c.closed) c.close(); return undefined; });

async function talkTo(name, url, more, server) {
  const c = await connect(url, more);
  const host = new URL(url).host;
  let r = await send(c, { ":path": "/what?a=1", "x-a": "b", cookie: ["a=1", "b=2"] });
  same(`${name}: a request`, [r.status, r.body?.toString()], [200, `h2 GET /what?a=1 ${host} [a=1; b=2] [b] 0`]);
  check(`${name}: a date`, /GMT$/.test(r.h?.date ?? ""), r.h);
  r = await send(c, { ":path": "/echo" }, bytes(3000000));
  check(`${name}: 3 MB there and back`, r.body?.equals(bytes(3000000)), [r.status, r.body?.length, r.error, r.reset]);
  r = await send(c, { ":path": "/count" }, bytes(2500000), { "x-last": "z" });
  same(`${name}: a body in pieces, and trailers`, r.body?.toString(), `2500000 ${sum(bytes(2500000))} z`);
  r = await send(c, { ":path": "/count/all" }, bytes(200000));
  same(`${name}: a body that was there, in pieces`, r.body?.toString(), `200000 ${sum(bytes(200000))} -`);
  r = await send(c, { ":path": "/drip?n=5" });
  same(`${name}: an answer in pieces`, [r.body?.toString(), r.trailers["x-sum"], r.h?.["content-type"]], ["piece 0\npiece 1\npiece 2\npiece 3\npiece 4\n", "7", "text/plain"]);
  r = await send(c, { ":path": "/bytes?n=5000", ":method": "HEAD" });
  same(`${name}: HEAD`, [r.status, r.h?.["content-length"], r.body?.length], [200, "5000", 0]);
  for (const n of [204, 304]) { r = await send(c, { ":path": `/status?n=${n}` }); same(`${name}: ${n}`, [r.status, r.h?.["content-length"], r.body?.length], [n, undefined, 0]); }
  r = await send(c, { ":path": "/status?n=99" });
  same(`${name}: a status that is none`, r.status, 500);
  r = await send(c, { ":path": "/wrong" });
  same(`${name}: a field that cannot be sent`, [r.status, r.h?.["x-b"]], [500, undefined]);
  r = await send(c, { ":path": "/what", expect: "100-continue" }, Buffer.from("hello"));
  same(`${name}: 100-continue`, [r.status, r.body?.toString().endsWith(" 5")], [200, true]);
  r = await send(c, { ":path": "/unread" }, bytes(300000));
  same(`${name}: an answer before the body`, r.status, 403);
  r = await send(c, { ":path": "/echo" }, Buffer.alloc(0));
  same(`${name}: an empty body`, [r.status, r.body?.length], [200, 0]);
  // The body is too large: only this stream ends.
  r = await send(c, { ":path": "/echo", "content-length": "30000000" }, bytes(100));
  same(`${name}: too large`, r.status, 413);
  // All at once, with sizes that do not fit into the windows.
  const many = await Promise.all(Array.from({ length: 90 }, (_, i) => (i % 3 ? send(c, { ":path": `/bytes?n=${i * 3001}` }) : send(c, { ":path": "/echo" }, bytes(i * 997)))));
  many.forEach((r, i) => check(`${name}: ${i} of 90 at once`, r.status === 200 && r.body.equals(bytes(i % 3 ? i * 3001 : i * 997)), [r.status, r.body?.length, r.error, r.reset]));
  // A slow upload that is given up leaves the others alone.
  const lost = c.request({ ":method": "POST", ":path": "/echo" });
  lost.on("error", () => {});
  lost.write(bytes(1000));
  await sleep(50);
  lost.close(http2.constants.NGHTTP2_CANCEL);
  r = await send(c, { ":path": "/what" });
  same(`${name}: after an upload that was given up`, r.status, 200);
  // The client goes away from an answer without an end.
  const q = c.request({ ":path": "/drip?n=100000&ms=5" });
  q.on("error", () => {});
  await new Promise((r) => q.once("data", r));
  q.close(http2.constants.NGHTTP2_CANCEL);
  for (let i = 0; i < 100 && !server.said.some((l) => l.startsWith("gone")); i++) await sleep(20);
  check(`${name}: the server hears that nobody listens`, server.said.some((l) => l.startsWith("gone")), server.said);
  const ping = await new Promise((r) => c.ping((e, ms, b) => r(e ?? b.length)));
  same(`${name}: a ping`, ping, 8);
  same(`${name}: still one connection`, [c.closed, c.destroyed], [false, false]);
  // The client may change how much it takes in the middle.
  c.settings({ initialWindowSize: 70, headerTableSize: 0, maxFrameSize: 20000 });
  await sleep(30);
  r = await send(c, { ":path": "/bytes?n=20000" });
  check(`${name}: small windows and no table`, r.body?.equals(bytes(20000)), [r.status, r.body?.length]);
  c.settings({ initialWindowSize: 1000000, headerTableSize: 4096 });
  await sleep(30);
  for (let i = 0; i < 3; i++) { r = await send(c, { ":path": "/bytes?n=200000" }); check(`${name}: large ones again`, r.body?.equals(bytes(200000)), [r.status, r.body?.length]); }
  const bye = new Promise((r) => c.on("goaway", (code) => r(code)));
  r = await send(c, { ":path": "/close" });
  same(`${name}: connection: close`, [r.body?.toString(), r.h?.connection, await bye], ["bye", undefined, 0]);
  await done(c);
}

if (parts.includes("server")) {
  const s = await serve();
  const url = `http://127.0.0.1:${s.port}`;
  await talkTo("plain", url, {}, s);
  await talkTo("small windows", url, { settings: { initialWindowSize: 1000 } }, s);
  const old = await fetch(`${url}/what`);
  check("HTTP/1.1 at the same door", (await old.text()).startsWith("http/1.1 GET"), old.status);
  const curl = async (...a) => (await promisify(execFile)("curl", ["-s", "-m", "20", ...a])).stdout;
  if (!curlHasTwo) console.log("curl has no HTTP/2 here: only HTTP/1.1 is tried with it");
  if (curlHasTwo) check("curl", (await curl("--http2-prior-knowledge", `${url}/what`)).startsWith("h2 GET /what"), "");
  same("events over HTTP/1.1", await (await fetch(`${url}/events?n=3`)).text(), "data: 0\n\ndata: 1\n\ndata: 2\n\n");
  // A proxy with TLS may be in front of a server without it, so both forms of the name are its own.
  for (const [from, want] of [[url, "own"], [url.replace("http:", "https:"), "own"], ["http://other.test", "another"], ["null", "another"]])
    for (const v of versions("--http2-prior-knowledge")) same(`${v}: a page from ${from}`, await curl(v, "-H", `origin: ${from}`, `${url}/own`), want);
  // Under a name that the server was not told it could be the site of that page: with its `origin` and without one.
  for (const [host, own, named] of [["other.test", "another", "another"], ["127.0.0.1", "own", "another"], ["shop.test", "another", "own"], ["localhost.other.test", "another", "another"]])
    for (const more of [[], ["-H", `origin: http://${host}:${s.port}`]])
      for (const v of versions("--http2-prior-knowledge")) {
        same(`${v}: asked as ${host} ${more}`, await curl(v, "-H", `host: ${host}:${s.port}`, ...more, `${url}/own`), own);
        same(`${v}: asked as ${host} ${more}, by a server with a name`, await curl(v, "-H", `host: ${host}:${s.port}`, ...more, `${url}/named`), named);
      }
  // What a browser says of a page of another site, of one of another part of this site, and of a link that somebody follows.
  const fetched = (site, mode, to) => ["-H", `sec-fetch-site: ${site}`, "-H", `sec-fetch-mode: ${mode}`, "-H", `sec-fetch-dest: ${to}`];
  for (const [what, more, want] of [
    ["a picture of this site", fetched("same-origin", "no-cors", "image"), "own"], ["an address that was typed", fetched("none", "navigate", "document"), "own"],
    ["a picture in another site", fetched("cross-site", "no-cors", "image"), "another"], ["a picture in a part of this site", fetched("same-site", "no-cors", "image"), "another"],
    ["a frame in another site", fetched("cross-site", "navigate", "iframe"), "another"], ["a link", fetched("cross-site", "navigate", "document"), "own"],
    ["a link in a part of this site", fetched("same-site", "navigate", "document"), "own"], ["a form of another site", ["-d", "a=b", ...fetched("cross-site", "navigate", "document")], "another"],
    ["a WebSocket of another site", fetched("cross-site", "websocket", "empty"), "another"], ["a WebSocket of this site", ["-H", `origin: ${url}`, ...fetched("same-origin", "websocket", "empty")], "own"],
    ["a word that nobody knows", fetched("near", "no-cors", "image"), "another"], ["two words", ["-H", "sec-fetch-site: same-origin", ...fetched("cross-site", "no-cors", "image")], "another"],
    ["a link that says another origin", ["-H", "origin: http://other.test", ...fetched("cross-site", "navigate", "document")], "another"],
  ]) for (const v of versions("--http2-prior-knowledge")) same(`${v}: ${what}`, await curl(v, ...more, `${url}/own`), want);
  // Some proxies write the port of the scheme behind the name, and a browser never does.
  for (const [host, from, want] of [
    ["shop.test:443", "https://shop.test", "own"], ["shop.test:80", "http://shop.test", "own"], ["shop.test", "https://shop.test:443", "own"], ["[::1]:443", "https://[::1]", "own"],
    ["shop.test:80", "https://shop.test", "another"], ["shop.test:443", "http://shop.test", "another"], ["shop.test:4430", "https://shop.test", "another"], ["shop.test:443", "https://", "another"],
  ]) for (const v of versions("--http2-prior-knowledge")) same(`${v}: ${from} at ${host}`, await curl(v, "-H", `host: ${host}`, "-H", `origin: ${from}`, `${url}/named`), want);
  const nowhere = windows ? "NUL" : "/dev/null";
  if (curlHasTwo) same("curl: two on one connection", await curl("--http2-prior-knowledge", "-w", "%{http_version} %{num_connects};", "-o", nowhere, `${url}/a`, "-o", nowhere, `${url}/b`), "2 1;2 0;");
  fs.writeFileSync(`${dir}/big`, bytes(2000000));
  if (curlHasTwo) same("curl: an upload", await curl("--http2-prior-knowledge", "--data-binary", `@${dir}/big`, `${url}/count`), `2000000 ${sum(bytes(2000000))} -`);
  // Events keep their connection for themselves: the client is sent to another one, and hears them to the end.
  const e = await connect(url);
  const away = new Promise((r) => e.on("goaway", (code, last) => r([code, last])));
  const early = [send(e, { ":path": "/events?n=5" }), send(e, { ":path": "/what" })];
  check("events: a goodbye", (await away)[0] === 0, await away);
  const later = await connect(url);
  same("events: another connection", (await send(later, { ":path": "/what" })).status, 200);
  const [heard, back] = await Promise.all(early);
  same("events: all of them", heard.body?.toString(), "data: 0\n\ndata: 1\n\ndata: 2\n\ndata: 3\n\ndata: 4\n\n");
  same("events: the other request is given back", [back.status, back.reset], [undefined, 7]);
  later.destroy();
  // An answer that waits for room does not hold up the next request.
  const c = await connect(url, { settings: { initialWindowSize: 0 } });
  const q = c.request({ ":path": "/bytes?n=50000" });
  q.on("error", () => {});
  await new Promise((r) => q.once("response", r));
  const h = await new Promise((r) => { const p = c.request({ ":path": "/what" }); p.on("error", () => {}); p.once("response", r); });
  same("another answer goes past one that waits", h[":status"], 200);
  c.destroy();
  const last = await connect(url);
  const r = await send(last, { ":path": "/stop" });
  same("the last answer", r.body?.toString(), "stopped");
  same("the server ends", await s.over, 0);
}

if (parts.includes("tls")) {
  certificate();
  const s = await serve({ secure: true });
  const ca = fs.readFileSync(`${dir}/cert.pem`);
  await talkTo("tls", `https://localhost:${s.port}`, { ca }, s);
  const curl = async (...a) => (await promisify(execFile)("curl", ["-s", "-m", "20", "--cacert", `${dir}/cert.pem`, ...(windows ? ["--ssl-no-revoke"] : []), ...a])).stdout;
  if (curlHasTwo) check("curl chooses HTTP/2", (await curl(`https://localhost:${s.port}/what`)).startsWith("h2 GET /what"), "");
  check("curl with HTTP/1.1", (await curl("--http1.1", `https://localhost:${s.port}/what`)).startsWith("http/1.1 GET /what"), "");
  // A page of the same name without TLS is another's: anybody on the way could have written it.
  for (const [from, want] of [["https:", "own"], ["http:", "another"], ["HTTPS:", "another"]])
    for (const v of versions("--http2")) same(`${v}: a page from ${from}`, await curl(v, "-H", `origin: ${from}//localhost:${s.port}`, `https://localhost:${s.port}/own`), want);
  s.p.kill();
}

// ----- Our client -----

async function asked(port, lines, ca, env = {}) {
  const p = spawn(peer, ["ask", port, ...(ca ? [ca] : [])], { stdio: ["pipe", "pipe", "inherit"], env: { ...process.env, ...env } });
  const out = [];
  readline.createInterface({ input: p.stdout }).on("line", (l) => out.push(l));
  for (const l of lines) {
    if (typeof l === "function") { while (out.filter((x) => x !== "another connection").length < lines.filter((x) => typeof x === "string").length - lines.slice(lines.indexOf(l)).filter((x) => typeof x === "string").length) await sleep(5); await l(); } else p.stdin.write(`${l}\n`);
  }
  p.stdin.end();
  // Not "exit": what it said may still be on its way then.
  await new Promise((r) => p.on("close", r));
  return out;
}

if (parts.includes("client")) {
  certificate();
  for (const secure of [false, true]) {
    const name = secure ? "client, tls" : "client";
    const opts = { settings: { initialWindowSize: 3000, maxConcurrentStreams: 10 } };
    const s = secure ? http2.createSecureServer({ ...opts, key: fs.readFileSync(`${dir}/key.pem`), cert: fs.readFileSync(`${dir}/cert.pem`) }) : http2.createServer(opts);
    const sessions = [], seen = [];
    let open = 0, most = 0;
    s.on("session", (x) => { sessions.push(x); x.on("error", () => {}); });
    s.on("stream", (q, h) => {
      q.on("error", () => {});
      seen.push(h);
      open++; most = Math.max(most, open);
      q.on("close", () => { open--; });
      const path = h[":path"];
      const all = [];
      q.on("data", (d) => all.push(d));
      q.on("end", () => {
        const body = Buffer.concat(all);
        if (path === "/reset" || (path.startsWith("/half") && path.at(-1) % 2)) return q.close(http2.constants.NGHTTP2_INTERNAL_ERROR);
        if (path === "/refused") return q.close(http2.constants.NGHTTP2_REFUSED_STREAM);
        if (path === "/cut") { q.respond({ ":status": 200, "content-length": "100" }); q.write("half"); return setTimeout(() => q.close(http2.constants.NGHTTP2_CANCEL), 20); }
        if (path === "/short") { q.respond({ ":status": 200, "content-length": "100" }, { endStream: false }); return q.end("half"); }
        if (path === "/silent") return undefined;
        if (path === "/early") { q.additionalHeaders({ ":status": 103, link: "</a>" }); q.additionalHeaders({ ":status": 103, link: "</b>" }); }
        if (path === "/bye") { q.session.goaway(0); }
        if (path === "/none") { q.respond({ ":status": 204 }, { endStream: true }); return undefined; }
        q.respond({ ":status": 200, "content-type": "x/y" }, { waitForTrailers: true });
        q.on("wantTrailers", () => q.sendTrailers({ "x-sum": String(sum(body)) }));
        q.end(path === "/big" ? bytes(3000000) : h[":method"] === "HEAD" ? undefined : body);
        return undefined;
      });
    });
    const port = await listen(s);
    const all = (n) => `200 ${n} ${sum(bytes(n))} ${sum(bytes(n))} x/y`;
    const pieces = sum(Buffer.concat(Array.from({ length: 12 }, () => bytes(5000))));
    const got = await asked(port, ["GET /a 0", "POST /b 500000", "PUT /c +60000", "HEAD /d 0", "GET /big 0", "GET /early 0", "GET /none 0"], secure ? `${dir}/cert.pem` : undefined);
    same(`${name}: requests`, got, [all(0), all(500000), `200 60000 ${pieces} ${pieces} x/y`, "200 0 0 - x/y", `200 3000000 ${sum(bytes(3000000))} 0 x/y`, all(0), "204 0 0 - -"]);
    same(`${name}: one connection`, sessions.length, 1);
    same(`${name}: fields`, [seen[0][":authority"], seen[0][":scheme"], seen[0]["x-a"], seen[1]["content-length"], seen[2]["content-length"]],
      [secure ? `localhost:${port}` : `127.0.0.1:${port}`, secure ? "https" : "http", "from a client", "500000", undefined]);
    const many = (n) => `all${Array.from({ length: n }, (_, i) => ` 200:${i % 2 ? i * 1000 : 0}:${sum(bytes(i % 2 ? i * 1000 : 0))}`).join("")}`;
    same(`${name}: many at once`, await asked(port, ["all /m 40", "GET /a 0", "all /m 3"], secure ? `${dir}/cert.pem` : undefined), [many(40), all(0), many(3)]);
    check(`${name}: more than one at a time`, most > 1 && most <= 10, most);
    same(`${name}: some of them go wrong`, (await asked(port, ["all /half 6"], secure ? `${dir}/cert.pem` : undefined))[0].replace(/:\d+:\d+/g, ""), "all 200 error104 200 error104 200 error104");
    const bad = await asked(port, ["GET /reset 0", "GET /refused 0", "GET /cut 0", "GET /short 0", "GET /a 0"], secure ? `${dir}/cert.pem` : undefined);
    check(`${name}: streams that are cut off`, bad.length === 5 && bad.slice(0, 4).every((l) => l.startsWith("error")) && bad[4] === all(0), bad);
    const after = await asked(port, ["GET /bye 0", () => sleep(50), "GET /a 0"], secure ? `${dir}/cert.pem` : undefined);
    same(`${name}: a server that says goodbye`, after, [all(0), "another connection", all(0)]);
    // The server closes a connection that waits.
    const closed = await asked(port, ["GET /a 0", async () => { sessions.at(-1).close(); await sleep(50); }, "GET /a 0"], secure ? `${dir}/cert.pem` : undefined);
    same(`${name}: a connection that was closed meanwhile`, closed, [all(0), "another connection", all(0)]);
    if (secure) {
      const t = Date.now();
      const late = await asked(port, ["GET /silent 0"], `${dir}/cert.pem`);
      check(`${name}: no answer`, /^error/.test(late[0]) && Date.now() - t < 9000, [late, Date.now() - t]);
    }
    for (const x of sessions) x.destroy();
    s.close();
  }
}

// ----- Fields in blocks: RFC 7541, appendix C -----

if (parts.includes("blocks")) {
  const read = (limit, blocks) => execFileSync(peer, ["blocks", limit], { input: blocks.map((b) => b.replace(/ /g, "")).join("\n") + "\n" }).toString().trim().split("\n");
  const q = [":method=GET|:scheme=http|:path=/|:authority=www.example.com|", ":method=GET|:scheme=http|:path=/|:authority=www.example.com|cache-control=no-cache|",
    ":method=GET|:scheme=https|:path=/index.html|:authority=www.example.com|custom-key=custom-value|", "3 in the table, 164 bytes"];
  same("C.3", read(4096, ["828684410f7777772e6578616d706c652e636f6d", "828684be58086e6f2d6361636865", "828785bf400a637573746f6d2d6b65790c637573746f6d2d76616c7565"]), q);
  same("C.4", read(4096, ["828684418cf1e3c2e5f23a6ba0ab90f4ff", "828684be5886a8eb10649cbf", "828785bf408825a849e95ba97d7f8925a849e95bb8e8b4bf"]), q);
  const r = [":status=302|cache-control=private|date=Mon, 21 Oct 2013 20:13:21 GMT|location=https://www.example.com|", ":status=307|cache-control=private|date=Mon, 21 Oct 2013 20:13:21 GMT|location=https://www.example.com|",
    ":status=200|cache-control=private|date=Mon, 21 Oct 2013 20:13:22 GMT|location=https://www.example.com|content-encoding=gzip|set-cookie=foo=ASDJKHQKBZXOQWEOPIUAXQWEOIU; max-age=3600; version=1|", "3 in the table, 215 bytes"];
  same("C.5", read(256, ["4803333032580770726976617465611d4d6f6e2c203231204f637420323031332032303a31333a323120474d546e1768747470733a2f2f7777772e6578616d706c652e636f6d", "4803333037c1c0bf",
    "88c1611d4d6f6e2c203231204f637420323031332032303a31333a323220474d54c05a04677a69707738666f6f3d4153444a4b48514b425a584f5157454f50495541585157454f49553b206d61782d6167653d333630303b2076657273696f6e3d31"]), r);
  same("C.6", read(256, ["488264025885aec3771a4b6196d07abe941054d444a8200595040b8166e082a62d1bff6e919d29ad171863c78f0b97c8e9ae82ae43d3", "4883640effc1c0bf",
    "88c16196d07abe941054d444a8200595040b8166e084a62d1bffc05a839bd9ab77ad94e7821dd7f2e6c7b335dfdfcd5b3960d5af27087f3672c1ab270fb5291f9587316065c003ed4ee5b1063d5007"]), r);
  // One block each, so that the table is new.
  for (const [what, b, want] of [
    ["entry 0", "80", "bad"], ["an entry that is not there", "be", "bad"], ["a name that is not there", "7e0161", "bad"], ["a number without an end", "ffffffffffffffff", "bad"],
    ["a number that is too large", "ff8080808010", "bad"], ["a text that is cut off", "00056162", "bad"], ["a name without a value", "000161", "bad"], ["a table that is larger than allowed", "3fe21f", "bad"],
    ["a new size after a field", "823f00", "bad"], ["two new sizes", "203fe11f82", ":method=GET|"], ["padding of a byte", "00016181ff", "bad"], ["padding with a zero", "000161811e", "bad"],
    ["the end inside a text", "00016184ffffffff", "bad"], ["an empty name", "00000161", "=a|"], ["ones as padding", "000161811f", "a=a|"], ["ten fields", "82".repeat(10), ":method=GET|".repeat(10)],
    ["eleven", "82".repeat(11), "too much"], ["1000 bytes", `0001617fff06${"61".repeat(1022)}`, "too much"],
  ]) same(`a block: ${what}`, read(4096, [b])[0], want);
}

// ----- Frames made by hand -----

const frame = (kind, flags, id, body = Buffer.alloc(0), length = body.length) => { const h = Buffer.alloc(9); h.writeUIntBE(length, 0, 3); h[3] = kind; h[4] = flags; h.writeUInt32BE(id, 5); return Buffer.concat([h, Buffer.from(body)]); };
const u32 = (...x) => { const b = Buffer.alloc(4 * x.length); x.forEach((v, i) => b.writeUInt32BE(v >>> 0, 4 * i)); return b; };
const fields = (o) => Buffer.concat((Array.isArray(o) ? o : Object.entries(o)).map(([k, v]) => { const [a, b] = [Buffer.from(k), Buffer.from(v)]; return Buffer.concat([Buffer.from([0, a.length]), a, Buffer.from([b.length]), b]); }));
const get = { ":method": "GET", ":scheme": "http", ":path": "/what", ":authority": "a" };
const post = { ...get, ":method": "POST", ":path": "/echo" };
const PREFACE = Buffer.from("PRI * HTTP/2.0\r\n\r\nSM\r\n\r\n");
const HELLO = Buffer.concat([PREFACE, frame(4, 0, 0)]);
const setting = (name, value) => { const b = Buffer.alloc(6); b.writeUInt16BE(name); b.writeUInt32BE(value, 2); return b; };

// Sends `raw` and collects frames until the end, or until `enough`.
function hand(port, raw, { enough = () => false, ms = 3000, then, ca } = {}) {
  return new Promise((ok) => {
    const s = ca ? tls.connect({ port, host: "127.0.0.1", servername: "localhost", ca, ALPNProtocols: ["h2"] }) : net.connect(port, "127.0.0.1");
    let had = Buffer.alloc(0);
    const out = { frames: [], ended: false, from: 0 };
    s.on("connect", () => { out.from = s.localPort; });
    const over = (why) => { clearTimeout(t); s.destroy(); ok({ ...out, why }); };
    const t = setTimeout(() => over("time"), ms);
    s.on("error", () => over("error"));
    s.on("close", () => { out.ended = true; over("end"); });
    s.on("end", () => { out.ended = true; over("end"); });
    s.on("data", (d) => {
      had = Buffer.concat([had, d]);
      while (had.length >= 9 && had.length >= 9 + had.readUIntBE(0, 3)) {
        const n = had.readUIntBE(0, 3);
        const f = { kind: had[3], flags: had[4], id: had.readUInt32BE(5), body: had.subarray(9, 9 + n) };
        had = had.subarray(9 + n);
        out.frames.push(f);
        if (then) then(f, s);
        if (enough(f, out)) return over("enough");
      }
      return undefined;
    });
    for (const r of [raw].flat()) s.write(r);
  });
}
const goodbye = (r) => { const f = r.frames.find((f) => f.kind === 7); return f && f.body.readUInt32BE(4); };
const resets = (r) => r.frames.filter((f) => f.kind === 3).map((f) => [f.id, f.body.readUInt32BE(0)]);
const status = (f) => f.body[0] === 0x88 ? 200 : /\d{3}/.exec(f.body.toString("latin1"))?.[0] ?? { 0x8c: 400, 0x8d: 404, 0x8e: 500 }[f.body[0]];
const texts = (r, id) => Buffer.concat(r.frames.filter((f) => f.kind === 0 && f.id === id).map((f) => f.body)).toString();

if (parts.includes("wrong")) {
  const s = await serve({ threads: 8 });
  const ask = frame(1, 5, 1, fields(get));
  // [what, the bytes after the hello, the code of the goodbye]
  const ends = [
    ["DATA on no stream", frame(0, 0, 0, Buffer.from("a")), 1], ["HEADERS on no stream", frame(1, 5, 0, fields(get)), 1], ["an even stream", frame(1, 5, 2, fields(get)), 1],
    ["DATA on a stream that has not begun", frame(0, 0, 5, Buffer.from("a")), 1], ["RST_STREAM on one", frame(3, 0, 5, u32(8)), 1], ["WINDOW_UPDATE on one", frame(8, 0, 5, u32(8)), 1],
    ["RST_STREAM on none", frame(3, 0, 0, u32(8)), 1], ["RST_STREAM of 5 bytes", [ask, frame(3, 0, 1, Buffer.alloc(5))], 6], ["a frame of 16385 bytes", frame(0, 0, 1, Buffer.alloc(16385)), 6],
    ["a frame that says it has 16 MB", frame(1, 5, 1, Buffer.alloc(10), 16777215), 6], ["SETTINGS of 5 bytes", frame(4, 0, 0, Buffer.alloc(5)), 6], ["SETTINGS on a stream", frame(4, 0, 1), 1],
    ["an answer to SETTINGS with content", frame(4, 1, 0, setting(1, 1)), 6], ["PING of 7 bytes", frame(6, 0, 0, Buffer.alloc(7)), 6], ["PING on a stream", frame(6, 0, 1, Buffer.alloc(8)), 1],
    ["GOAWAY on a stream", frame(7, 0, 1, Buffer.alloc(8)), 1], ["GOAWAY of 4 bytes", frame(7, 0, 0, Buffer.alloc(4)), 6], ["PUSH_PROMISE", [ask, frame(5, 4, 1, Buffer.concat([u32(2), fields(get)]))], 1],
    ["CONTINUATION after nothing", frame(9, 4, 1, fields(get)), 1], ["another frame inside a block", [frame(1, 1, 1, fields(get)), frame(6, 0, 0, Buffer.alloc(8))], 1],
    ["a block that goes on elsewhere", [frame(1, 1, 1, fields(get)), frame(9, 4, 3)], 1], ["a frame nobody knows inside a block", [frame(1, 1, 1, fields(get)), frame(77, 0, 1)], 1],
    ["more padding than frame", frame(1, 13, 1, Buffer.concat([Buffer.from([200]), fields(get)])), 1], ["padding of DATA", [frame(1, 4, 1, fields(post)), frame(0, 8, 1, Buffer.from([4, 1, 2, 3]))], 1],
    ["padding without its length", [frame(1, 4, 1, fields(post)), frame(0, 8, 1)], 1], ["no block", frame(1, 5, 1, Buffer.from([0x80])), 9], ["a table that is too large", frame(1, 5, 1, Buffer.from([0x3f, 0xe2, 0x1f])), 9],
    ["a window of 0", frame(8, 0, 0, u32(0)), 1], ["a window over the largest number", frame(8, 0, 0, u32(0x7fffffff)), 3], ["WINDOW_UPDATE of 3 bytes", frame(8, 0, 0, Buffer.alloc(3)), 6],
    // The setting counts for the streams that are there, too.
    ["INITIAL_WINDOW_SIZE that makes the window of a stream too large", [frame(1, 4, 1, fields(post)), frame(8, 0, 1, u32(0x7fffffff - 65535)), frame(4, 0, 0, setting(4, 65536))], 3],
    ["INITIAL_WINDOW_SIZE that makes it too large later", [frame(4, 0, 0, setting(4, 0)), frame(1, 4, 1, fields(post)), frame(8, 0, 1, u32(0x7ffffff0)), frame(4, 0, 0, setting(4, 16))], 3],
    ["INITIAL_WINDOW_SIZE too large", frame(4, 0, 0, setting(4, 0x80000000)), 3], ["MAX_FRAME_SIZE too small", frame(4, 0, 0, setting(5, 100)), 1], ["MAX_FRAME_SIZE too large", frame(4, 0, 0, setting(5, 16777216)), 1],
    ["ENABLE_PUSH 2", frame(4, 0, 0, setting(2, 2)), 1], ["PRIORITY of 4 bytes", frame(2, 0, 1, Buffer.alloc(4)), 6],
  ];
  await Promise.all(ends.map(async ([what, raw, code]) => {
    const r = await hand(s.port, [HELLO, raw].flat());
    // The server reads what still comes until nothing has come for a fifth of a second. The rest of a large frame can be later than that on a busy machine.
    const late = r.why === "error" && [raw].flat().some((b) => b.length > 16384);
    same(`wrong: ${what}`, [goodbye(r), late ? "end" : r.why], [code, "end"]);
  }));
  for (const [what, raw] of [["a preface that is none", Buffer.from("PRI * HTTP/2.0\r\n\r\nXX\r\n\r\n")], ["no SETTINGS first", Buffer.concat([PREFACE, ask])], ["an answer to SETTINGS first", Buffer.concat([PREFACE, frame(4, 1, 0)])]])
    same(`wrong: ${what}`, goodbye(await hand(s.port, raw)), 1);
  // [what, frames on stream 1, the code of its reset, or [status]]. The connection goes on: stream 101 gets its answer.
  const field = (o) => frame(1, 5, 1, fields(o));
  const streams = [
    ["a name in upper case", field({ ...get, "X-A": "1" }), [400]], ["connection", field({ ...get, connection: "close" }), [400]], ["transfer-encoding", field({ ...get, "transfer-encoding": "chunked" }), [400]],
    ["upgrade", field({ ...get, upgrade: "websocket" }), [400]], ["te: gzip", field({ ...get, te: "gzip" }), [400]], ["te: trailers", field({ ...get, te: "trailers" }), [200]],
    ["no path", field({ ":method": "GET", ":scheme": "http", ":authority": "a" }), [400]], ["an empty path", field({ ...get, ":path": "" }), [400]], ["a path without a slash", field({ ...get, ":path": "http://b/" }), [400]],
    ["no method", field({ ":scheme": "http", ":path": "/", ":authority": "a" }), [400]], ["no scheme", field({ ":method": "GET", ":path": "/", ":authority": "a" }), [400]],
    ["no host", field({ ":method": "GET", ":scheme": "http", ":path": "/" }), [400]], ["only the older field for the host", field({ ":method": "GET", ":scheme": "http", ":path": "/", host: "a" }), [200]],
    ["two hosts that differ", field({ ...get, host: "b" }), [400]], ["the same host twice", field({ ...get, host: "a" }), [200]], ["a field twice", field([...Object.entries(get), [":path", "/b"]]), [400]],
    ["a field with a colon after the others", field([["x-a", "1"], ...Object.entries(get)]), [400]], ["a field with a colon nobody knows", field({ ...get, ":protocol": "websocket" }), [400]], [":status in a request", field({ ...get, ":status": "200" }), [400]],
    ["a line end in a value", field({ ...get, "x-a": "1\r\nx-b: 2" }), [400]], ["a zero byte in a value", field({ ...get, "x-a": "1\0" }), [400]], ["a space at the end of a value", field({ ...get, "x-a": "1 " }), [400]],
    ["a space in a name", field({ ...get, "x a": "1" }), [400]], ["an empty name", field({ ...get, "": "1" }), [400]], ["a space in the path", field({ ...get, ":path": "/a b" }), [400]], ["CONNECT", field({ ...get, ":method": "CONNECT" }), [501]],
    ["a length that is none", field({ ...post, "content-length": "+0" }), [400]], ["two lengths", field([...Object.entries(post), ["content-length", "0"], ["content-length", "0"]]), [400]],
    ["a length without its body", field({ ...post, "content-length": "5" }), [400]], ["more body than the length", [frame(1, 4, 1, fields({ ...post, "content-length": "2" })), frame(0, 1, 1, Buffer.from("abc"))], [400]],
    ["trailers that do not end", [frame(1, 4, 1, fields(post)), frame(1, 4, 1, fields({ "x-a": "1" }))], 1], ["trailers with a colon", [frame(1, 4, 1, fields(post)), frame(1, 5, 1, fields({ ":path": "/" }))], [400]],
    ["a window of 0 for a stream", [frame(1, 4, 1, fields(post)), frame(8, 0, 1, u32(0))], 1], ["a window over the largest number for a stream", [frame(1, 4, 1, fields(post)), frame(8, 0, 1, u32(0x7fffffff))], 3],
    ["the largest window for a stream", [frame(1, 4, 1, fields(post)), frame(8, 0, 1, u32(0x7fffffff - 65535)), frame(4, 0, 0, setting(4, 65535)), frame(0, 1, 1)], [200]],
    ["padding, and a priority", frame(1, 45, 1, Buffer.concat([Buffer.from([3]), u32(0x80000003), Buffer.from([16]), fields(get), Buffer.alloc(3)])), [200]],
    ["frames nobody knows", [frame(77, 255, 1, Buffer.from("abc")), frame(1, 5, 1, fields(get))], [200]], ["a block in three pieces", [frame(1, 1, 1, fields(get).subarray(0, 10)), frame(9, 0, 1, fields(get).subarray(10, 20)), frame(9, 4, 1, fields(get).subarray(20))], [200]],
    ["fields of 70000 bytes", [frame(1, 1, 1, fields(get)), ...Array.from({ length: 4 }, (_, i) => frame(9, i === 3 ? 4 : 0, 1, Buffer.concat(Array.from({ length: 60 }, () => fields({ "x-a": "a".repeat(120) }))))), ], [431]],
    ["101 fields", frame(1, 5, 1, fields([...Object.entries(get), ...Array.from({ length: 97 }, () => ["x", "y"])])), [431]],
  ];
  await Promise.all(streams.map(async ([what, raw, want]) => {
    const r = await hand(s.port, [HELLO, raw, frame(1, 5, 101, fields(get))].flat(), { enough: (f) => f.id === 101 && f.kind === 0 });
    const head = r.frames.find((f) => f.kind === 1 && f.id === 1);
    const got = Array.isArray(want) ? [Number(head && statusOf(head))] : resets(r).find(([id]) => id === 1)?.[1];
    same(`one stream: ${what}`, [got, r.why], [want, "enough"]);
  }));
  // Frames in pieces of one byte.
  const whole = Buffer.concat([HELLO, ask]);
  const slow = await new Promise((ok) => {
    const c = net.connect(s.port, "127.0.0.1"); let n = "";
    c.on("data", (d) => { n += d.toString("latin1"); if (n.includes("h2 GET /what a")) { c.destroy(); ok(true); } });
    c.on("close", () => ok(false)); c.setNoDelay(true);
    (async () => { for (const b of whole) { c.write(Buffer.from([b])); await sleep(1); } })();
  });
  check("a byte at a time", slow, slow);
  // More than the window of a stream that nobody reads yet.
  const over = await hand(s.port, [HELLO, frame(1, 4, 1, fields({ ...post, ":path": "/slow?ms=300" })), frame(1, 5, 3, fields({ ...get, ":path": "/slow?ms=300" })), frame(1, 4, 5, fields(post)), ...Array.from({ length: 5 }, () => frame(0, 0, 5, Buffer.alloc(16000)))],
    { enough: (f) => f.kind === 3 && f.id === 5 });
  same("more than the window", resets(over).find(([id]) => id === 5), [5, 3]);
  // 120 streams at one time: 100 of them are taken.
  const crowd = await hand(s.port, [HELLO, ...Array.from({ length: 120 }, (_, i) => frame(1, 4, 1 + 2 * i, fields(post)))], { ms: 700 });
  same("120 streams at one time", [resets(crowd).length, resets(crowd).every(([, c]) => c === 7)], [20, true]);
  const still = await hand(s.port, [HELLO, ask], { enough: (f) => f.kind === 0 });
  same("the server goes on", texts(still, 1), "h2 GET /what a [-] [-] 0");
  s.p.kill();
}
// The status of a block that our server has made with a new table.
function statusOf(f) {
  const b = f.body;
  const fixed = { 0x88: 200, 0x89: 204, 0x8b: 304, 0x8c: 400, 0x8d: 404, 0x8e: 500 }[b[0]];
  if (fixed) return fixed;
  // A literal with the name of entry 8; the text is short, so it is in the other code.
  const n = b[1] & 127, bits = [...b.subarray(2, 2 + n)].map((x) => x.toString(2).padStart(8, "0")).join("");
  if (!(b[1] & 128)) return b.subarray(2, 2 + n).toString();
  const codes = { "00000": 0, "00001": 1, "00010": 2, "011001": 3, "011010": 4, "011011": 5, "011100": 6, "011101": 7, "011110": 8, "011111": 9 };
  let out = "", at = 0;
  while (out.length < 3) { const n = codes[bits.slice(at, at + 5)] !== undefined ? 5 : 6; out += codes[bits.slice(at, at + n)]; at += n; }
  return out;
}

if (parts.includes("wrong")) {
  // Without `http.with_known_two` a server without TLS speaks no HTTP/2.
  const s = await serve({ old: true });
  const c = net.connect(s.port, "127.0.0.1").on("error", () => {});
  let had = "";
  c.on("data", (d) => { had += d.toString("latin1"); });
  c.write(Buffer.concat([HELLO, frame(1, 5, 1, fields(get))]));
  await Promise.race([new Promise((r) => c.on("close", r)), sleep(3000)]);
  check("HTTP/2 where nobody allowed it", /^HTTP\/1\.1 505 /.test(had) && !had.includes("h2 GET"), had);
  check("and HTTP/1.1 goes on", (await (await fetch(`http://127.0.0.1:${s.port}/what`)).text()).startsWith("http/1.1 GET /what"), 0);
  c.destroy();
  s.p.kill();
}

if (parts.includes("floods")) {
  const s = await serve({ threads: 2 });
  const before = memory(s.p);
  const many = (n, f) => Buffer.concat(Array.from({ length: n }, (_, i) => f(i)));
  const list = [
    ["pings", many(5000, () => frame(6, 0, 0, Buffer.alloc(8)))], ["settings", many(5000, () => frame(4, 0, 0))], ["resets", many(5000, (i) => Buffer.concat([frame(1, 5, 1 + 2 * i, fields(get)), frame(3, 0, 1 + 2 * i, u32(8))]))],
    ["empty DATA", Buffer.concat([frame(1, 4, 1, fields(post)), many(5000, () => frame(0, 0, 1))])], ["priorities", many(5000, () => frame(2, 0, 1, Buffer.alloc(5)))],
    ["pieces of a block without content", Buffer.concat([frame(1, 1, 1, fields(get)), many(5000, () => frame(9, 0, 1))])], ["a block without an end", Buffer.concat([frame(1, 1, 1, fields(get)), many(100, () => frame(9, 0, 1, Buffer.alloc(16000)))])],
    ["streams that the server has to reset", many(5000, (i) => Buffer.concat([frame(1, 4, 1 + 2 * i, fields(post)), frame(8, 0, 1 + 2 * i, u32(0))]))], ["windows", many(5000, () => frame(8, 0, 0, u32(1)))],
    ["frames nobody knows", many(5000, () => frame(99, 0, 0))],
  ];
  const got = await Promise.all(list.map(async ([what, raw]) => [what, await hand(s.port, [HELLO, raw], { ms: 8000 })]));
  // On macOS a client whose bytes nobody takes any more is not always told that the server has closed. The system knows it.
  const closed = (port) => {
    if (windows) return !execFileSync("netstat", ["-ano", "-p", "TCP"], { encoding: "latin1" }).split("\r\n").some((l) => l.includes(`:${port} `) && l.endsWith(` ${s.p.pid}`) && /ESTABLISHED|CLOSE_WAIT/.test(l));
    const r = spawnSync("lsof", ["-a", "-nP", "-p", String(s.p.pid), `-iTCP:${port}`], { encoding: "latin1" }); return r.status === 1 && r.stdout === "";
  };
  for (const [what, r] of got) check(`a flood of ${what}`, (goodbye(r) === 11 || goodbye(r) === undefined) && (r.why !== "time" || closed(r.from)), [goodbye(r), r.why]);
  check("floods: most hear why", got.filter(([, r]) => goodbye(r) === 11).length >= 5, got.map(([w, r]) => [w, goodbye(r), r.why]));
  // An entry of 4000 bytes, and then many references to it, each a byte: 64 MB in 16 KB.
  const bomb = Buffer.concat([Buffer.from([0x40, 1, 0x61, 0x7f, 0xa1, 0x1e]), Buffer.alloc(4000, 0x62), Buffer.alloc(12000, 0xbe)]);
  const r = await hand(s.port, [HELLO, ...Array.from({ length: 20 }, (_, i) => frame(1, 5, 1 + 2 * i, bomb)), frame(1, 5, 101, fields(get))], { enough: (f) => f.id === 101 && f.kind === 0 });
  same("a block that would be 48 MB", [resets(r).length, r.why, Number(statusOf(r.frames.find((f) => f.kind === 1 && f.id === 1)))], [0, "enough", 431]);
  const after = memory(s.p);
  check("floods: memory", after - before < 40000, [before, after]);
  const still = await hand(s.port, [HELLO, frame(1, 5, 1, fields(get))], { enough: (f) => f.kind === 0 });
  same("after the floods", texts(still, 1), "h2 GET /what a [-] [-] 0");
  s.p.kill();
}

if (parts.includes("slow")) {
  // Clients that take nothing, that say nothing, and that only ping hold up nobody.
  const s = await serve({ threads: 2, wait: 700 });
  const big = [HELLO, frame(4, 0, 0, setting(4, 0)), ...Array.from({ length: 100 }, (_, i) => frame(1, 5, 1 + 2 * i, fields({ ...get, ":path": "/bytes?n=400000" })))];
  const none = await hand(s.port, big, { ms: 6000 });
  check("a client that takes nothing", none.why === "end" && none.frames.filter((f) => f.kind === 0).length === 0, [none.why, none.frames.length]);
  const held = memory(s.p);
  check("and what waits for it is limited", held < 60000, held);
  // One that takes a byte after the other has as much time as over HTTP/1.1: six times 700 ms for each 64 KiB.
  const start = Date.now();
  const sip = (n) => net.connect(s.port, "127.0.0.1").on("error", () => {}).on("connect", function () {
    this.write(Buffer.concat([HELLO, frame(4, 0, 0, setting(4, 0)), frame(1, 5, 1, fields({ ...get, ":path": `/bytes?n=${n}` }))]));
    const t = setInterval(() => this.write(frame(8, 0, 1, u32(1))), 300);
    this.on("close", () => clearInterval(t)); this.resume();
  });
  const sips = [50000, 3000000].map((n) => new Promise((r) => sip(n).on("close", () => r(Date.now() - start))));
  const took = await Promise.all(sips.map((x) => Promise.race([x, sleep(8000).then(() => 8000)])));
  check("clients that take a byte at a time", took.every((ms) => ms < 7000), took);
  const pingers = Array.from({ length: 6 }, () => { const c = net.connect(s.port, "127.0.0.1"); c.on("error", () => {}); c.write(HELLO); const t = setInterval(() => c.write(frame(6, 0, 0, Buffer.alloc(8))), 200); return { c, t }; });
  await sleep(500);
  const t = Date.now();
  const r = await hand(s.port, [HELLO, frame(1, 5, 1, fields(get))], { enough: (f) => f.kind === 0 });
  // They would hold the two threads for four seconds.
  const ms = Date.now() - t;
  check("next to six that only ping", r.why === "enough" && ms < 2000, [r.why, ms]);
  for (const { c, t } of pingers) { clearInterval(t); c.destroy(); }
  const quiet = await hand(s.port, [HELLO], { ms: 4000 });
  same("silence ends the connection", quiet.why, "end");
  const half = await hand(s.port, [HELLO, frame(1, 4, 1, fields(post)), frame(0, 0, 1, Buffer.from("a"))], { ms: 6000, enough: (f) => f.id === 1 && f.kind === 1 });
  same("half a body", half.frames.filter((f) => f.kind === 1).map((f) => Number(statusOf(f))), [408]);
  s.p.kill();
}

if (parts.includes("silent")) {
  // A server that says everything in one write and then nothing. `after(h, body)`: what it writes when so many requests are there as a whole; a function: it is
  // given the socket. `many`: how many requests it waits for, and `heads`: only for their fields. The client would wait for 20 seconds.
  const slow = { WAIT: "20000" };
  const ok = Buffer.from([0x88]), HI = frame(4, 0, 0), NO = Buffer.concat([ok, fields({ "content-length": "100" })]);
  const quiet = async (lines, many, answer, { heads = false, hello = HI, env = slow, on = () => {} } = {}) => {
    const sockets = [];
    const s = net.createServer((c) => {
      sockets.push(c);
      let had = Buffer.alloc(0), n = 0, first = true;
      c.on("error", () => {}).write(hello);
      c.on("data", (d) => {
        had = Buffer.concat([had, d]);
        if (first) { if (had.length < 24) return; had = had.subarray(24); first = false; }
        while (had.length >= 9 && had.length >= 9 + had.readUIntBE(0, 3)) {
          const f = { kind: had[3], flags: had[4], id: had.readUInt32BE(5), body: Buffer.from(had.subarray(9, 9 + had.readUIntBE(0, 3))) };
          had = had.subarray(9 + f.body.length);
          on(f, c);
          if ((f.kind === 1 && (heads || f.flags & 1)) || (f.kind === 0 && !heads && f.flags & 1)) if (++n === many) { if (typeof answer === "function") answer(c); else c.write(Buffer.concat([answer].flat())); }
        }
      });
    });
    const port = await listen(s);
    const got = await asked(port, lines, undefined, env);
    for (const c of sockets) c.destroy();
    s.close();
    return got;
  };
  const data = (id, flags, text = "") => frame(0, flags, id, Buffer.from(text));
  const x = (t) => `200:${t.length}:${sum(Buffer.from(t))}`;
  // [what, the line, how many requests, the answer, what the client says]
  const list = [
    ["fields alone", "all /a 1", 1, frame(1, 5, 1, ok), `all ${x("")}`],
    ["fields and a body", "all /a 1", 1, [frame(1, 4, 1, ok), data(1, 1, "abc")], `all ${x("abc")}`],
    ["a body in pieces and an empty end", "all /a 1", 1, [frame(1, 4, 1, ok), data(1, 0, "ab"), data(1, 0, "c"), data(1, 1)], `all ${x("abc")}`],
    ["trailers", "all /a 1", 1, [frame(1, 4, 1, ok), data(1, 0, "abc"), frame(1, 5, 1, fields({ "x-sum": "7" }))], `all ${x("abc")}`],
    ["trailers and no body", "all /a 1", 1, [frame(1, 4, 1, ok), frame(1, 5, 1, fields({ "x-sum": "7" }))], `all ${x("")}`],
    ["four at once, mixed", "all /a 4", 4, [frame(1, 4, 7, ok), frame(1, 4, 1, ok), data(7, 0, "s"), frame(1, 4, 3, ok), data(1, 1, "first"), data(3, 1, "second"), frame(1, 4, 5, ok), data(7, 1, "even"), data(5, 1, "third")],
      `all ${x("first")} ${x("second")} ${x("third")} ${x("seven")}`],
    ["an answer, and that the rest is not needed", "all /a 2", 2, [frame(1, 4, 1, ok), data(1, 1, "abc"), frame(3, 0, 1, u32(0)), frame(1, 5, 3, ok), frame(3, 0, 3, u32(0))], `all ${x("abc")} ${x("")}`],
    ["an answer, and a goodbye", "all /a 1", 1, [frame(1, 4, 1, ok), data(1, 1, "abc"), frame(7, 0, 0, u32(1, 0))], `all ${x("abc")}`],
    ["one at a time", "GET /a 0", 1, [frame(1, 4, 1, ok), data(1, 1, "abc")], `200 3 ${sum(Buffer.from("abc"))} - -`],
    // An answer to HEAD says how long the body would be, and has none.
    ["HEAD", "heads /a 1", 1, frame(1, 5, 1, NO), `all ${x("")}`], ["HEAD, and an empty end", "heads /a 1", 1, [frame(1, 4, 1, NO), data(1, 1)], `all ${x("")}`],
    ["HEAD with a body", "heads /a 1", 1, [frame(1, 4, 1, NO), data(1, 1, "a".repeat(100))], "all error71"], ["HEAD with a body that has no end", "heads /a 1", 1, [frame(1, 4, 1, NO), data(1, 0, "a")], "all error71"],
    ["one HEAD", "HEAD /a 0", 1, [frame(1, 4, 1, NO), data(1, 1)], "200 0 0 - -"], ["one HEAD with a body", "HEAD /a 0", 1, [frame(1, 4, 1, NO), data(1, 1, "a".repeat(100))], /^error .* after 200 0$/],
    ["204 with a body", "all /a 1", 1, [frame(1, 4, 1, Buffer.from([0x89])), data(1, 1, "a")], "all error71"], ["more than the length", "all /a 1", 1, [frame(1, 4, 1, NO), data(1, 0, "a".repeat(101))], "all error71"],
    // Only what nobody has looked at can be sent again: error 32.
    ["given back", "all /a 2", 2, [frame(3, 0, 1, u32(7)), frame(1, 5, 3, ok)], `all error32 ${x("")}`], ["a goodbye before the second", "all /a 2", 2, [frame(7, 0, 0, u32(1, 0)), frame(1, 5, 1, ok)], `all ${x("")} error32`],
    ["given back after its beginning", "all /a 1", 1, [frame(1, 4, 1, ok), frame(3, 0, 1, u32(7))], "all error104"], ["cut off", "all /a 1", 1, frame(3, 0, 1, u32(2)), "all error104"],
    ["one that is given back", "GET /a 0", 1, frame(3, 0, 1, u32(7)), "error broken pipe"], ["a goodbye before one", "POST /a 10", 1, frame(7, 0, 0, u32(0, 0)), "error broken pipe"],
    ["one that is cut off", "GET /a 0", 1, frame(3, 0, 1, u32(2)), /^error (?!broken pipe)/],
  ];
  for (const secs of [list.slice(0, 12), list.slice(12)])
    await Promise.all(secs.map(async ([what, line, many, answer, want]) => {
      const [got] = await quiet([line], many, answer);
      if (want instanceof RegExp) check(`silent: ${what}`, want.test(got), got); else same(`silent: ${what}`, got, want);
    }));
  // A body that is larger than the window: the rest goes out as the client allows it.
  const whole = bytes(300000);
  let room = 65535, at = 0;
  const pour = (c) => { while (at < whole.length && room > 0) { const n = Math.min(16384, room, whole.length - at); c.write(frame(0, at + n === whole.length ? 1 : 0, 1, whole.subarray(at, at + n))); at += n; room -= n; } };
  same("silent: a body larger than the window", (await quiet(["all /a 1"], 1, (c) => { c.write(frame(1, 4, 1, ok)); pour(c); }, { on: (f, c) => { if (f.kind === 8 && f.id === 1) { room += f.body.readUInt32BE(0); if (at) pour(c); } } }))[0], `all 200:300000:${sum(whole)}`);
  // The answer comes while the body still goes out, and the server does not need the rest.
  check("silent: an answer before the end of the body", (await quiet(["POST /a +500000"], 1, [frame(1, 4, 1, ok), data(1, 1, "enough"), frame(3, 0, 1, u32(0))], { heads: true }))[0].startsWith("200 6 "), 0);
  // The server has the fields of a request, and goes away without a word while the body is on its way. It may have done what was asked.
  const open = Buffer.concat([frame(4, 0, 0, setting(4, 2 ** 30)), frame(8, 0, 0, u32(2 ** 30))]);
  const dies = (c) => { c.pause(); setTimeout(() => { c.end(); setTimeout(() => c.destroy(), 100); }, 200); };
  for (const [what, line] of [["all at once", "posts /a 2"], ["one", "POST /a 10000000"], ["one in pieces", "POST /a +10000000"]]) {
    const [got] = await quiet([line], 1, dies, { heads: true, hello: open });
    check(`a server that goes away: ${what}`, /error/.test(got) && !/error(32| broken pipe)/.test(got), got);
  }
  // The same with HTTP/1.1, where only the fields are awaited, too.
  const old = net.createServer((c) => { c.on("error", () => {}).once("data", () => dies(c)); });
  const door = await listen(old);
  for (const line of ["POST /a 10000000", "POST /a +10000000"]) {
    const [got] = await asked(door, [line], undefined, { ...slow, OLD: "1" });
    check(`HTTP/1.1, a server that goes away: ${line}`, /^error (?!broken pipe)/.test(got), got);
  }
  old.close();
}

if (parts.includes("beside")) {
  // A body that does not come holds up no other request of its connection. Whoever waited for it would do so for a minute.
  const s = await serve({ threads: 2, wait: 60000 });
  const many = (id) => frame(1, 5, id, fields(get)), begin = (id, more = {}) => frame(1, 4, id, fields({ ...post, ...more }));
  const done = (...ids) => { const left = new Set(ids); return (f) => { if (f.kind === 0 && f.flags & 1) left.delete(f.id); return left.size === 0; }; };
  const r = await hand(s.port, [HELLO, begin(1), frame(0, 0, 1, Buffer.from("a"))], {
    ms: 20000, enough: done(3, 5, 1),
    // Each answer lets the next one begin, and at last the first body ends.
    then: (f, c) => { if (f.kind === 4 && f.flags === 0) c.write(many(3)); if (f.kind === 0 && f.id === 3) c.write(Buffer.concat([frame(0, 0, 1, Buffer.from("b")), many(5)])); if (f.kind === 0 && f.id === 5) c.write(frame(0, 1, 1, Buffer.from("c"))); },
  });
  same("beside a body that does not come", [r.why, texts(r, 3), texts(r, 1)], ["enough", "h2 GET /what a [-] [-] 0", "abc"]);
  // Of a hundred that wait none is lost, and each is what it was.
  const ids = Array.from({ length: 99 }, (_, i) => 1 + 2 * i);
  const all = await hand(s.port, [HELLO, ...ids.map((id) => begin(id)), ...ids.map((id) => frame(0, 0, id, Buffer.from(`${id};`))), many(199)], {
    ms: 20000, enough: done(...ids), then: (f, c) => { if (f.kind === 0 && f.id === 199) c.write(Buffer.concat(ids.toReversed().map((id) => frame(0, 1, id, Buffer.from("end"))))); },
  });
  check("99 bodies that wait", all.why === "enough" && ids.every((id) => texts(all, id) === `${id};end`), [all.why, resets(all)]);
  // What is wrong with one of them is said at once, and the others go on.
  const bad = await hand(s.port, [HELLO, begin(1), begin(3, { "content-length": "3" }), frame(0, 0, 3, Buffer.from("abcd")), begin(5, { "content-length": "30000000" }), begin(7, { expect: "100-continue" }), begin(9), frame(3, 0, 9, u32(8)), many(11)], {
    ms: 20000, enough: done(3, 5, 7, 11, 1),
    then: (f, c) => { if (f.id === 7 && f.kind === 1 && Number(statusOf(f)) === 100) c.write(frame(0, 1, 7, Buffer.from("go"))); if (f.id === 11 && f.kind === 0) c.write(frame(0, 1, 1, Buffer.from("last"))); },
  });
  same("what is wrong beside a body that waits", [bad.why, texts(bad, 1), texts(bad, 3).slice(0, 3), texts(bad, 5).slice(0, 3), texts(bad, 7)], ["enough", "last", "400", "413", "go"]);
  // Large bodies come next to some that stand still: of the smaller ones many, and of the largest one at least.
  const c = await connect(`http://127.0.0.1:${s.port}`, { maxSessionMemory: 200 });
  const still = [1, 2].map(() => { const q = c.request({ ":method": "POST", ":path": "/echo" }); q.write(bytes(60000)); return q; });
  const ends = still.map((q) => new Promise((ok) => { const got = []; q.on("data", (d) => got.push(d)).on("end", () => ok(Buffer.concat(got))).on("error", (e) => ok(e.code)); }));
  const large = [300000, 3000000, 100000, 12000000, 700000, 2000000];
  const back = await Promise.race([Promise.all(large.map((n) => send(c, { ":path": "/echo" }, bytes(n)))), sleep(40000)]);
  same("large bodies beside two that stand still", back?.map((r, i) => r.status === 200 && r.body.equals(bytes(large[i]))), large.map(() => true));
  for (const q of still) q.end("z");
  same("and those come to their end", (await Promise.all(ends)).map((b) => b.length), [60001, 60001]);
  c.destroy();
  s.p.kill();
  // Each has the time of a message. One whose time is over hears it, and the connection goes on.
  const t = await serve({ threads: 2, wait: 60000, total: 700 });
  const late = await hand(t.port, [HELLO, begin(1), frame(0, 0, 1, Buffer.from("a"))], {
    ms: 20000, enough: done(3, 7),
    then: (f, c) => { if (f.id === 1 && f.kind === 0) c.write(Buffer.concat([many(3), begin(5)])); if (f.id === 5 && f.kind === 0) c.write(many(7)); },
  });
  same("each body has a time of its own", [late.why, texts(late, 1).slice(0, 3), texts(late, 5).slice(0, 3), texts(late, 7), goodbye(late)], ["enough", "408", "408", "h2 GET /what a [-] [-] 0", undefined]);
  t.p.kill();
  // When the client ends its side, no body can come any more.
  const h = await serve({ threads: 2, wait: 60000 });
  const half = await hand(h.port, [HELLO, begin(1), begin(3), many(5)], { ms: 20000, then: (f, c) => { if (f.id === 5 && f.kind === 0) c.end(); } });
  same("bodies that cannot come", [half.frames.filter((f) => f.kind === 1).map((f) => Number(statusOf(f))).sort()], [[200, 400, 400]]);
  h.p.kill();
}

if (parts.includes("cuts")) {
  // The time of one body is over while a frame has come in part. Whoever goes on with the connection then has to know where the next frame begins: what is inside of this one
  // looks like frames itself, and none of them may be answered.
  certificate();
  const ca = fs.readFileSync(`${dir}/cert.pem`);
  const inner = Buffer.concat(Array.from({ length: 30 }, () => frame(1, 5, 9, fields({ ...get, ":path": "/inside" }))));
  const long = fields({ ...get, ":path": "/third", "x-long": inner.toString("latin1").replace(/[^ -~]/g, "-").slice(0, 100) });
  const padded = Buffer.concat([Buffer.of(200), Buffer.from("abc"), inner.subarray(0, 200)]);
  // [what, the frames before, the frame that is cut, where, what stream 3 gets or null for none, and its body in bytes]
  const start = frame(1, 4, 3, fields({ ...post, ":path": "/count" })), many = (b) => `${b.length} ${sum(b)} -`;
  const list = [
    ["DATA", start, frame(0, 1, 3, inner), [1, 5, 8, 9, 10, 9 + inner.length / 30, 700, 8 + inner.length], many(inner), inner.length],
    ["DATA wanted whole", frame(1, 4, 3, fields({ ...post, ":path": "/echo" })), frame(0, 1, 3, inner), [4, 9, 9 + 2 * inner.length / 30], inner.toString()],
    ["DATA with padding", start, frame(0, 9, 3, padded), [9, 10, 12, 13, 100], many(Buffer.from("abc")), 3],
    ["HEADERS", Buffer.alloc(0), frame(1, 5, 3, long), [3, 9, 30], "h2 GET /third a [-] [-] 0"],
    ["CONTINUATION", frame(1, 1, 3, long.subarray(0, 20)), frame(9, 4, 3, long.subarray(20)), [0, 6, 9, 40], "h2 GET /third a [-] [-] 0"],
    ["trailers", Buffer.concat([start, frame(0, 0, 3, Buffer.from("abc"))]), frame(1, 5, 3, fields({ "x-last": "z" })), [2, 9, 12], `3 ${sum(Buffer.from("abc"))} z`, 3],
    ["PING", Buffer.alloc(0), frame(6, 0, 0, Buffer.alloc(8, 1)), [7, 9, 12], null], ["SETTINGS", Buffer.alloc(0), frame(4, 0, 0, setting(4, 70000)), [8, 11], null],
    ["WINDOW_UPDATE", Buffer.alloc(0), frame(8, 0, 0, u32(77)), [9, 11], null], ["a kind that nobody knows", Buffer.alloc(0), frame(77, 0, 0, inner), [5, 9, 9 + inner.length / 30], null],
  ];
  const all = list.flatMap(([what, before, f, places, want, size]) => places.map((k) => ({ what: `${what}, cut after ${k}`, before, first: f.subarray(0, k), rest: f.subarray(k), want, size })));
  const kinds = [["http.serve_open", {}], ["http.next", { loop: 1 }], ["http.next with tokens", { loop: 2 }], ["http.serve_open, tls", { secure: true }], ["http.next, tls", { loop: 1, secure: true }]];
  const servers = await Promise.all(kinds.map(([, o]) => serve({ threads: o.loop ? all.length : 4, wait: 60000, total: 3000, ...o })));
  await Promise.all(kinds.map(([name, o], n) => Promise.all(all.map(async ({ what, before, first, rest, want, size }) => {
    let begun = false, over = false;
    const r = await hand(servers[n].port, [HELLO, frame(1, 4, 1, fields(post)), frame(0, 0, 1, Buffer.from("a"))], {
      ms: 30000, ca: o.secure ? ca : undefined, enough: (f) => f.id === 5 && f.kind === 0 && f.flags & 1,
      then: (f, c) => {
        // The body of stream 1 is waited for, and in the middle of its time the frame begins.
        if (f.kind === 4 && f.flags === 0 && !begun) { begun = true; setTimeout(() => c.write(Buffer.concat([before, first])), 1200); }
        if (f.id === 1 && f.kind === 0 && !over) { over = true; c.write(Buffer.concat([rest, frame(1, 5, 5, fields(get))])); }
      },
    });
    // `http.next` gives a program the whole body, and `/count` then answers like any other place.
    if (o.loop && size !== undefined) want = `h2 POST /count a [-] [-] ${size}`;
    const got = texts(r, 3), ids = [...new Set(r.frames.filter((f) => f.kind === 1).map((f) => f.id))].sort();
    // On a machine that stands still for long, stream 3 may be late as well.
    const right = want === null ? got === "" : got === want || got.startsWith("408");
    check(`${name}: ${what}`, r.why === "enough" && right && texts(r, 1).startsWith("408") && texts(r, 5) === "h2 GET /what a [-] [-] 0" && !ids.includes(9), [r.why, ids, got.slice(0, 100), texts(r, 1), goodbye(r)]);
  }))));
  // The frame begins as soon as the body is waited for (with that the server gives a window), so that both have the same end. And a system that ends each read before its limit: that is no silence. A second body,
  // which comes later, is still waited for then.
  const [, before, f, , want] = list[1], down = (id) => frame(1, 4, id, fields(post));
  await Promise.all(kinds.map(async ([name, o], n) => {
    await Promise.all([4, 9, 200].map(async (k) => {
      let over = false, begun = false;
      const r = await hand(servers[n].port, [HELLO, down(1)], {
        ms: 30000, ca: o.secure ? ca : undefined, enough: (f) => f.id === 5 && f.kind === 0 && f.flags & 1,
        then: (g, c) => { if (g.kind === 8 && g.id === 1 && !begun) { begun = true; c.write(Buffer.concat([before, f.subarray(0, k)])); } if (g.id === 1 && g.kind === 0 && !over) { over = true; c.write(Buffer.concat([f.subarray(k), frame(1, 5, 5, fields(get))])); } },
      });
      check(`${name}: a frame that has to end with the body, cut after ${k}`, r.why === "enough" && [want, "408 Request Timeout\n"].includes(texts(r, 3)) && texts(r, 1).startsWith("408"), [r.why, texts(r, 1), texts(r, 3).slice(0, 100), goodbye(r)]);
    }));
    if (o.loop !== 1) return;
    let over = false;
    const r = await hand(servers[n].port, [HELLO, down(1), frame(1, 5, 7, fields({ ...get, ":path": "/early" }))], {
      ms: 30000, ca: o.secure ? ca : undefined, enough: (f) => f.id === 11 && f.kind === 0 && f.flags & 1,
      then: (g, c) => {
        if (g.id === 7 && g.kind === 0) setTimeout(() => c.write(Buffer.concat([down(9), frame(1, 5, 11, fields(get)).subarray(0, 12)])), 1000);
        if (g.id === 1 && g.kind === 0 && !over) { over = true; c.write(frame(1, 5, 11, fields(get)).subarray(12)); }
      },
    });
    check(`${name}: reads that end early`, r.why === "enough" && texts(r, 1).startsWith("408") && texts(r, 11) === "h2 GET /what a [-] [-] 0", [r.why, r.frames.filter((f) => f.kind === 1).map((f) => f.id), texts(r, 1), goodbye(r)]);
  }));
  // The same in the middle of a record of TLS: a relay keeps the last bytes of it until the time of the first body is over.
  const kept = new Map(), relays = [];
  await Promise.all([[3, 1], [3, 10], [4, 1], [4, 300], [4, 1900]].map(async ([n, k]) => {
    const relay = net.createServer((c) => {
      const up = net.connect(servers[n].port, "127.0.0.1");
      const state = { hold: false, left: Buffer.alloc(0), up };
      kept.set(c.remotePort, state);
      c.on("data", (d) => { if (state.hold && d.length > k) { up.write(d.subarray(0, d.length - k)); state.left = d.subarray(d.length - k); state.hold = false; } else up.write(d); });
      up.on("data", (d) => c.write(d)).on("error", () => {}).on("close", () => c.destroy());
      c.on("error", () => {}).on("close", () => up.destroy());
    });
    relays.push(relay);
    let begun = false, over = false;
    const f = Buffer.concat([frame(1, 4, 3, fields(post)), frame(0, 1, 3, inner)]);
    const r = await hand(await listen(relay), [HELLO, frame(1, 4, 1, fields(post))], {
      ms: 30000, ca, enough: (f) => f.id === 5 && f.kind === 0 && f.flags & 1,
      then: (g, c) => {
        if (g.kind === 4 && g.flags === 0 && !begun) { begun = true; setTimeout(() => { kept.get(c.localPort).hold = true; c.write(f); }, 1200); }
        if (g.id === 1 && g.kind === 0 && !over) { over = true; const { up, left } = kept.get(c.localPort); up.write(left); c.write(frame(1, 5, 5, fields(get))); }
      },
    });
    const got = texts(r, 3), ids = r.frames.filter((f) => f.kind === 1).map((f) => f.id);
    check(`${kinds[n][0]}: a record without its last ${k} bytes`, r.why === "enough" && (got.startsWith("408") || got === inner.toString()) && texts(r, 1).startsWith("408") && texts(r, 5) === "h2 GET /what a [-] [-] 0" && !ids.includes(9), [r.why, ids, got.slice(0, 100), goodbye(r)]);
  }));
  for (const s of relays) s.close();
  for (const s of servers) s.p.kill();
  // The client gives up an answer in the middle of a frame. The rest comes later, and nothing of it may be an answer to the next request, which goes over another connection.
  const inside = Buffer.concat(Array.from({ length: 20 }, (_, i) => Buffer.concat([frame(1, 4, 3 + 2 * (i % 2), Buffer.from([0x88])), frame(0, 1, 3 + 2 * (i % 2), Buffer.from("inside"))])));
  const answers = [["HEADERS", Buffer.alloc(0), frame(1, 4, 1, fields({ ":status": "200", "x-long": "y".repeat(90) }))], ["DATA", frame(1, 4, 1, Buffer.from([0x88])), frame(0, 1, 1, inside)],
    ["DATA with padding", frame(1, 4, 1, Buffer.from([0x88])), frame(0, 9, 1, Buffer.concat([Buffer.of(100), Buffer.from("abc"), inside.subarray(0, 100)]))], ["PING", frame(1, 4, 1, Buffer.from([0x88])), frame(6, 0, 0, Buffer.alloc(8))]];
  await Promise.all(answers.flatMap(([what, before, f]) => [5, 9, 9 + 16, f.length - 1].filter((k, i, a) => k < f.length && a.indexOf(k) === i).flatMap((k) => ["GET /a 0", "all /a 1"].map(async (line) => {
    const sockets = [];
    const s = net.createServer((c) => {
      const nth = sockets.push(c);
      let had = Buffer.alloc(0), said = false;
      c.on("error", () => {}).write(frame(4, 0, 0));
      c.on("data", (d) => {
        had = Buffer.concat([had, d]);
        for (let at = 24; !said && had.length >= at + 9 && had.length >= at + 9 + had.readUIntBE(at, 3); at += 9 + had.readUIntBE(at, 3)) if (had[at + 3] === 1) {
          said = true;
          c.write(nth === 1 ? Buffer.concat([before, f.subarray(0, k)]) : Buffer.concat([frame(1, 4, 1, Buffer.from([0x88])), frame(0, 1, 1, Buffer.from("right"))]));
        }
      });
    });
    const port = await listen(s);
    const got = await asked(port, [line, () => { sockets[0].write(f.subarray(k)); }, line], undefined, { WAIT: "700" });
    for (const c of sockets) c.destroy();
    s.close();
    const right = line.startsWith("all") ? `all 200:5:${sum(Buffer.from("right"))}` : `200 5 ${sum(Buffer.from("right"))} - -`;
    check(`${line}: ${what}, cut after ${k}`, got.length === 2 && /^(all )?error/.test(got[0]) && got[1] === right && sockets.length === 2, [got, sockets.length]);
  }))));
}

if (parts.includes("limits")) {
  // What a client may do beside bodies that are waited for, without more time or more memory for them. None of these asks how fast something was, only whether it came at all or
  // before something else.
  const start = (id, path = "/echo") => frame(1, 4, id, fields({ ...post, ":path": path })), ask = (id, path = "/what") => frame(1, 5, id, fields({ ...get, ":path": path }));
  const late = (r, id) => r.frames.findIndex((f) => f.kind === 3 && f.id === id), some = (id, n) => Array.from({ length: Math.ceil(n / 16000) }, (_, i) => frame(0, 0, id, bytes(Math.min(16000, n - i * 16000))));
  const kinds = [["http.serve_open", {}], ["http.next", { loop: 1 }], ["http.next with tokens", { loop: 2 }]];
  await Promise.all(kinds.map(async ([name, o]) => {
    const s = await serve({ threads: 8, wait: 60000, total: 1000, ...o });
    const flood = Buffer.concat(Array.from({ length: 1000 }, () => frame(0, 0, 3, Buffer.from("x"))));
    await Promise.all([
      // Frames without a pause. The body that they are for begins later: when its time is over as well, the server ends the connection, and what it has said may be lost.
      (async () => {
        const r = await hand(s.port, [HELLO, start(1)], {
          ms: 20000, enough: (f) => f.kind === 3 && f.id === 1,
          then: (f, c) => { if (f.kind === 4 && f.flags === 0) { const more = () => { if (!c.destroyed) c.write(flood, () => setImmediate(more)); }; setTimeout(() => { c.write(start(3)); more(); }, 500); } },
        });
        same(`${name}: a body that does not come, and many small frames`, [r.why, texts(r, 1).slice(0, 3)], ["enough", "408"]);
      })(),
      // Requests without a pause that are answered at once: they take the server no time that counts.
      (async () => {
        let turn = 1;
        const r = await hand(s.port, [HELLO, start(1), ...[3, 5, 7].map((id) => ask(id))], {
          ms: 20000, enough: (f) => f.kind === 3 && f.id === 1, then: (f, c) => { if (f.id > 1 && f.kind === 0 && f.flags & 1) { turn += 2; c.write(Buffer.concat([ask(turn + 6), frame(8, 0, 0, u32(1000))])); } },
        });
        same(`${name}: a body that does not come, and requests that do`, [r.why, texts(r, 1).slice(0, 3)], ["enough", "408"]);
      })(),
      // While the server answers long ones nobody listens, and the body has its time after them.
      (async () => {
        const ids = Array.from({ length: 30 }, (_, i) => 3 + 2 * i);
        const r = await hand(s.port, [HELLO, start(1), ...ids.map((id) => ask(id, "/slow?ms=60"))], { ms: 20000, enough: (f) => f.kind === 3 && f.id === 1 });
        same(`${name}: a body that does not come, and long answers`, [r.why, texts(r, 1).slice(0, 3)], ["enough", "408"]);
      })(),
      // Over HTTP/1.1 a body that does not come is late after the same time.
      (async () => {
        const got = await new Promise((ok) => {
          const c = net.connect(s.port, "127.0.0.1", () => c.write("POST /echo HTTP/1.1\r\nhost: a\r\ncontent-length: 5\r\n\r\nab"));
          let all = "";
          const t = setTimeout(() => c.destroy(), 20000);
          c.on("data", (d) => { all += d.toString("latin1"); }).on("error", () => {}).on("close", () => { clearTimeout(t); ok(all); });
        });
        same(`${name}: a body that does not come over HTTP/1.1`, got.slice(0, 12), "HTTP/1.1 408");
      })(),
    ]);
    s.p.kill();
    // Nine bodies take all the room, and there is none for the tenth, stream 19. It may still send `left` bytes. Then the first ends, and there is room again. With enough left the
    // time of the tenth has gone on, so it is late before one that began later; with little left it has stood still.
    const t = await serve({ threads: 4, wait: 60000, total: 3000, ...o });
    await Promise.all([[30000, true], [3000, false]].map(async ([left, first]) => {
      const nine = Array.from({ length: 9 }, (_, i) => 1 + 2 * i);
      let gave = 0, asked = false;
      const r = await hand(t.port, [HELLO, ...nine.map((id) => start(id))], {
        ms: 30000, enough: (f) => f.id === 23 && f.kind === 0 && f.flags & 1,
        then: (f, c) => {
          if (f.kind === 8 && f.id > 0 && f.id < 19 && ++gave === 9) { c.write(Buffer.concat([start(19), ...some(19, 65535 - left), start(21)])); setTimeout(() => c.write(frame(0, 1, 1, Buffer.from("a"))), 1200); }
          if (!asked && f.kind === 3 && [19, 21].includes(f.id) && (asked = asked === false && c.seen === true, c.seen = true, asked)) c.write(ask(23));
        },
      });
      same(`${name}: the time of a body with ${left} bytes left`, [r.why, texts(r, 1), late(r, 19) < late(r, 21), texts(r, 23).slice(0, 7), goodbye(r)], ["enough", "a", first, "h2 GET ", undefined]);
    }));
    t.p.kill();
    // The client takes nothing of a large answer, and sends as many bodies as there may be. All of them count, also those that are there and wait for their turn.
    const m = await serve({ threads: 4, wait: 60000, total: 60000, ...o });
    const ids = Array.from({ length: 95 }, (_, i) => 1 + 2 * i), size = 1000000, left = new Map(ids.map((id) => [id, size])), window = new Map(ids.map((id) => [id, 65535]));
    let room = 65535, sent = 0, held, taken = false, asked = false, waits = false;
    const push = (c) => {
      for (const [id, n] of left) {
        let more = n;
        while (more > 0 && Math.min(window.get(id), room) > 0) {
          const k = Math.min(16384, more, window.get(id), room);
          more -= k; room -= k; sent += k; window.set(id, window.get(id) - k);
          c.write(frame(0, more === 0 ? 1 : 0, id, Buffer.alloc(k, 65)));
        }
        if (more) left.set(id, more); else left.delete(id);
      }
      // Nothing more was allowed for two seconds: now the client takes the answers.
      clearTimeout(held);
      if (!taken) held = setTimeout(() => { taken = sent; c.write(Buffer.concat([frame(4, 0, 0, setting(4, 0x7fffffff)), frame(8, 0, 0, u32(0x7fff0000))])); }, 2000);
    };
    const wants = new Set([191, ...ids]);
    const r = await hand(m.port, [PREFACE, frame(4, 0, 0, setting(4, 0)), ...ids.map((id) => start(id, "/size"))], {
      ms: 50000, enough: (f) => { if (f.kind === 0 && f.flags & 1) wants.delete(f.id); return wants.size === 0; },
      then: (f, c) => {
        if (f.kind === 8) { if (f.id === 0) room += f.body.readUInt32BE(0); else window.set(f.id, window.get(f.id) + f.body.readUInt32BE(0)); }
        // The first bodies may come. The answer is asked for before any of them does.
        if (f.kind === 8 && f.id && !asked) { asked = true; c.write(ask(191, "/bytes?n=2000000")); }
        if (f.kind === 1 && f.id === 191) waits = true;
        if (waits && (f.kind === 8 || f.kind === 1)) push(c);
      },
    });
    clearTimeout(held);
    check(`${name}: 95 bodies of a megabyte while an answer waits`, r.why === "enough" && taken > 0 && taken < 16 * 1048576 && sent === 95 * size, [r.why, taken, sent, wants.size, goodbye(r), resets(r).length]);
    m.p.kill();
  }));
}

if (parts.includes("away")) {
  // The time of a body runs while the server listens to its connection: not while a request of the same connection is answered, and not while no thread is free. An answer takes
  // three times as long as a message may. A body that comes meanwhile is in time, one that does not come is late as long after it as it had left.
  certificate();
  const ca = fs.readFileSync(`${dir}/cert.pem`), wide = [PREFACE, frame(4, 0, 0, setting(4, 0x7fffffff)), frame(8, 0, 0, u32(0x7fff0000))], late = "408 Request Timeout\n";
  const start = (id) => frame(1, 4, id, fields(post)), ask = (id, path = "/what") => frame(1, 5, id, fields({ ...get, ":path": path }));
  const big = bytes(1000000), pieces = (b, n) => Array.from({ length: Math.ceil(b.length / n) }, (_, i) => frame(0, (i + 1) * n >= b.length ? 1 : 0, 1, b.subarray(i * n, i * n + n)));
  const slow = [ask(3, "/slow?ms=3000")], whole = (r, id) => Buffer.concat(r.frames.filter((f) => f.kind === 0 && f.id === id).map((f) => f.body)).toString("latin1");
  const ended = (r) => r.frames.filter((f) => f.kind === 0 && f.flags & 1).map((f) => f.id), upTo = (...ids) => { const left = new Set(ids); return (f) => { if (f.kind === 0 && f.flags & 1) left.delete(f.id); return left.size === 0; }; };
  // When this program did not run for 200 ms the last time. If the machine stood still, a body may have been late, and the case says nothing: it is tried again.
  let stood = -1, last = performance.now();
  const clock = setInterval(() => { const now = performance.now(); if (now - last > 200) stood = now; last = now; }, 20);
  const steady = async (what, run) => {
    for (let i = 1; ; i++) {
      const from = performance.now();
      const [yes, saw] = await run();
      await sleep(50);
      if (yes || i === 5 || stood < from) return check(what, yes, saw);
    }
  };
  // [what, what is asked for, what comes while that is answered, the answer to stream 1, what else is answered]
  const list = [
    ["a body that comes whole", slow, pieces(big, 16384), big.toString("latin1"), []],
    ["a body in many small frames", slow, pieces(big.subarray(0, 40000), 1), big.subarray(0, 40000).toString("latin1"), []],
    ["a body before two long answers", [...slow, ask(5, "/slow?ms=3000")], pieces(big, 16384), big.toString("latin1"), [5]],
    ["a body and one that begins meanwhile", slow, [start(5), frame(0, 1, 5, Buffer.from("whole")), ...pieces(big, 16384)], big.toString("latin1"), [5]],
    ["a body without its last byte", slow, [...pieces(big, 16384).slice(0, -1), frame(0, 0, 1, big.subarray(61 * 16384, -1)), ask(7)], late, [7]],
    ["a body that does not go on", slow, [ask(7, "/slow?ms=1500"), ask(9)], late, [7, 9]],
  ];
  const kinds = [["http.serve_open", {}], ["http.serve", { loop: 3 }], ["http.next", { loop: 1 }], ["http.next with tokens", { loop: 2 }]].flatMap(([name, o]) => [[name, o], [`${name}, tls`, { ...o, secure: true }]]);
  await Promise.all(kinds.map(async ([name, o]) => {
    const more = { ms: 20000, ca: o.secure ? ca : undefined }, all = [];
    const server = async (x) => { const s = await serve({ wait: 60000, total: 1000, ...o, ...x }); all.push(s); return s; };
    // Runs `then` when the server has begun to wait for the body: with that it gives a window.
    const waited = (then) => { let begun = false; return (f, c) => { if (f.kind === 8 && f.id === 1 && !begun) { begun = true; then(c); } }; };
    const s = await server({ threads: 2 * list.length }), trials = list.map(([what, asks, then, want, others]) => steady(`${name}: ${what}`, async () => {
      const r = await hand(s.port, [...wide, start(1), frame(0, 0, 1, Buffer.alloc(0))], { ...more, enough: upTo(1, 3, ...others), then: waited((c) => { c.write(Buffer.concat(asks)); setTimeout(() => c.write(Buffer.concat(then)), 500); }) });
      return [r.why === "enough" && whole(r, 1) === want && goodbye(r) === undefined, [r.why, ended(r), whole(r, 1).length, whole(r, 1).slice(0, 40), goodbye(r)]];
    }));
    // Bodies that do not come end together, and hold up nothing before that.
    trials.push(steady(`${name}: twenty bodies that do not come`, async () => {
      const ids = Array.from({ length: 20 }, (_, i) => 11 + 2 * i), at = [];
      const r = await hand(s.port, [...wide, ...ids.map(start), ask(51, "/slow?ms=3000")], { ...more, ms: 10000, enough: upTo(51, 53, ...ids), then: (f, c) => { if (f.kind === 0 && f.id === 51) c.write(ask(53)); if (f.kind === 3) at.push(performance.now()); } });
      return [r.why === "enough" && ids.every((id) => texts(r, id) === late) && ended(r).slice(0, 2).join() === "51,53" && at.at(-1) - at[0] < 1000 && goodbye(r) === undefined, [r.why, ended(r), at.at(-1) - at[0], goodbye(r)]];
    }));
    // A limit that is shorter than a second. (With TLS the handshake would have no more time than that, too.)
    const brief = await server({ threads: 4, total: 300 });
    if (!o.secure) trials.push(steady(`${name}: a time of 300 ms`, async () => {
      const r = await hand(brief.port, [...wide, start(1), frame(0, 0, 1, Buffer.from("a"))], { ...more, enough: upTo(1, 3, 5), then: (f, c) => { waits(f, c); if (f.kind === 3 && f.id === 1) c.write(Buffer.concat([frame(0, 1, 1, Buffer.from("b")), ask(5)])); } });
      return [r.why === "enough" && texts(r, 1) === late && goodbye(r) === undefined, [r.why, ended(r), texts(r, 1), goodbye(r)]];
    }));
    const waits = (f, c) => { if (f.kind === 8 && f.id === 1 && !c.asked) { c.asked = true; c.write(ask(3, "/slow?ms=1000")); } };
    // A frame in pieces does not make a body wait: that is late before the frame ends, which has its own time.
    const slowly = await server({ threads: 4, total: 2000 });
    trials.push(steady(`${name}: a frame byte by byte`, async () => {
      const f = Buffer.concat([ask(3)]);
      let k = 0, first = false, t;
      const r = await hand(slowly.port, [...wide, start(1), frame(0, 0, 1, Buffer.from("a"))], {
        ...more, enough: upTo(1, 3),
        then: (x, c) => { if (x.kind === 3 && x.id === 1) first = k < f.length; waited((c) => { t = setTimeout(() => { const from = performance.now(); t = setInterval(() => {
          // All of it takes 1.6 s, also where each pause is longer than it should be.
          const due = Math.min(f.length, Math.ceil((performance.now() - from) / 1600 * f.length));
          if (k < due) c.write(f.subarray(k, k = due));
          if (k === f.length) clearInterval(t);
        }, 1600 / f.length); }, 1200); })(x, c); },
      });
      clearInterval(t);
      return [r.why === "enough" && texts(r, 1) === late && first && goodbye(r) === undefined, [r.why, ended(r), texts(r, 1), first, goodbye(r)]];
    }));
    // A frame has its time also when nobody waits for a body yet: the fields come in one piece with the beginning of the next frame, and nothing after that.
    const silent = await server({ threads: 4, wait: 8000 });
    trials.push(steady(`${name}: a frame without its end, behind the fields`, async () => {
      const from = performance.now(), r = await hand(silent.port, Buffer.concat([...wide, start(1), frame(0, 0, 1, Buffer.from("all of it")).subarray(0, 12)]), more);
      const ms = performance.now() - from;
      return [r.why === "end" && ms > 900 && ms < 5000, [r.why, ms, texts(r, 1), goodbye(r)]];
    }));
    // The only thread is busy with another connection. What comes for this one meanwhile is in time.
    if (name.startsWith("http.serve")) {
      const busy = (s, ms) => hand(s.port, [HELLO, ask(1, `/slow?ms=${ms}`)], { ...more, enough: (f) => f.kind === 0 });
      const one = await Promise.all(Array.from({ length: 5 }, () => server({ threads: 1 }))), wait = async (list) => { for (const [ms, f] of list) { await sleep(ms); f(); } };
      const alone = (what, s, first, then, want) => steady(`${name}: ${what}, and no thread is free`, async () => {
        const r = await hand(s.port, [...wide, ...first], { ...more, enough: upTo(...Object.keys(want).map(Number)), then });
        await sleep(100);
        return [r.why === "enough" && Object.entries(want).every(([id, x]) => texts(r, +id) === x) && goodbye(r) === undefined, [r.why, ended(r), Object.keys(want).map((id) => texts(r, +id)), goodbye(r)]];
      });
      const up = (id) => Buffer.concat([start(id), frame(0, 0, id, Buffer.from("a"))]), rest = (id) => frame(0, 1, id, Buffer.from("rest"));
      const on = (id, go) => { let done = false; return (f, c) => { if (f.kind === 0 && f.id === id && !done) { done = true; go(c); } }; };
      const both = (...fs) => { let own; return (f, c) => { if (c !== own) { own = c; for (const x of fs) x.now = x(); } for (const x of fs) x.now(f, c); }; };
      trials.push(
        alone("a body in pieces", one[0], [start(1), frame(0, 0, 1, Buffer.alloc(0))], both(() => waited((c) => wait([[0, () => busy(one[0], 3000)], [500, () => c.write(Buffer.concat(pieces(Buffer.from("all of it"), 4)))]]))), { 1: "all of it" }),
        alone("a body after a long answer", one[1], [up(1), ask(3, "/slow?ms=2500")], both(() => on(3, (c) => wait([[100, () => busy(one[1], 1500)], [100, () => c.write(rest(1))]]))), { 1: "arest" }),
        // Stream 1 has less time left than stream 3, and is late.
        alone("two bodies after a long answer", one[2], [up(1)], both(() => waited((c) => wait([[600, () => c.write(up(3))], [50, () => c.write(ask(5, "/slow?ms=1500"))]])), () => on(5, (c) => wait([[50, () => busy(one[2], 2000)], [100, () => c.write(rest(3))]]))), { 1: late, 3: "arest" }),
        alone("a frame in two pieces", one[3], [], both(() => { let done = false; return (f, c) => { if (f.kind === 4 && !done) { done = true; wait([[0, () => c.write(ask(3).subarray(0, 20))], [200, () => busy(one[3], 2500)], [100, () => c.write(ask(3).subarray(20))]]); } }; }), { 3: "h2 GET /what a [-] [-] 0" }),
      );
      if (!o.secure) trials.push(steady(`${name}: a request over HTTP/1.1 in two pieces, and no thread is free`, async () => {
        const got = await new Promise((ok) => {
          let all = "";
          const c = net.connect(one[4].port, "127.0.0.1", () => c.write("GET /what HTTP/1.1\r\nho")), t = setTimeout(() => c.destroy(), 20000);
          c.on("data", (d) => { all += d; c.destroy(); }).on("error", () => {}).on("close", () => { clearTimeout(t); ok(all); });
          wait([[200, () => busy(one[4], 2500)], [100, () => c.write("st: a\r\n\r\n")]]);
        });
        return [got.startsWith("HTTP/1.1 200"), got.slice(0, 100)];
      }));
    }
    await Promise.all(trials);
    for (const s of all) s.p.kill();
  }));
  clearInterval(clock);
}

if (parts.includes("drips")) {
  // Three times as many clients as there are threads send something every 200 ms that never ends. That holds up nobody, and after six times 1000 ms they hear why it ends.
  const cut = (b) => (i) => b.subarray(i, i + 1);
  const start = (h, flags = 4) => Buffer.concat([HELLO, frame(1, flags, 1, fields(h))]);
  const ping = frame(6, 0, 0, Buffer.alloc(8)), window = frame(8, 0, 0, u32(1)), one = frame(0, 0, 1, Buffer.from("x"));
  const padded = frame(0, 8, 1, Buffer.concat([Buffer.from([200, 120]), Buffer.alloc(200)])), long = fields({ ...get, "x-long": "y".repeat(4000) });
  const list = [
    ["a body", start(post), () => one, 408],
    ["a body with padding", start(post), () => padded, 408],
    ["a body and pings", start(post), (i) => (i % 2 ? one : ping), 408],
    ["pings in a body", start(post), () => ping, 408],
    ["windows in a body", start(post), () => window, 408],
    ["requests that are not complete", start(post), (i) => frame(1, 4, 3 + 2 * i, fields(post)), 408],
    ["a block in pieces", Buffer.concat([HELLO, frame(1, 1, 1, Buffer.alloc(0))]), (i) => frame(9, 0, 1, long.subarray(i, i + 1))],
    ["a frame in pieces", HELLO, cut(frame(1, 5, 1, long))],
    ["the first bytes", Buffer.alloc(0), cut(Buffer.concat([PREFACE, frame(4, 0, 0, Buffer.alloc(600))]))],
    ["a body in HTTP/1.1", Buffer.from("POST /echo HTTP/1.1\r\nhost: a\r\ntransfer-encoding: chunked\r\n\r\n"), () => Buffer.from("1\r\nx\r\n")],
  ];
  // All servers first: to start one stops this program for so long that a server could find its clients silent.
  const servers = await Promise.all(list.map(() => serve({ threads: 2, wait: 1000 })));
  await Promise.all(list.map(async ([what, first, piece, status], i) => {
    const s = servers[i];
    const slow = Array.from({ length: 6 }, () => {
      const got = [];
      let c, timer, stopped = false;
      const over = new Promise((r) => {
        const begin = (tries) => {
          let i = 0;
          c = net.connect(s.port, "127.0.0.1");
          timer = setInterval(() => c.write(piece(i++)), 200);
          c.on("error", () => {}).on("data", (d) => got.push(d)).on("close", () => {
            clearInterval(timer);
            // On a busy machine the system may open the connection a second before this program writes to it, and then it was a silent one.
            if (got.length === 0 && tries > 0 && !stopped && first.length > 0) begin(tries - 1); else r();
          });
          c.setNoDelay(true).write(first);
        };
        begin(4);
      });
      return { got, over, stop: () => { stopped = true; clearInterval(timer); c.destroy(); } };
    });
    // An answer comes in well under a second; a machine that is busy with other tests gets two.
    for (const ms of [300, 1200]) {
      await sleep(ms);
      const t = Date.now();
      const r = await hand(s.port, [HELLO, frame(1, 5, 1, fields(get))], { ms: 11000, enough: (f) => f.kind === 0 });
      check(`${what} byte by byte`, r.why === "enough" && Date.now() - t < 2000, [r.why, Date.now() - t]);
    }
    if (status) await Promise.race([Promise.all(slow.map((x) => x.over)), sleep(12000)]);
    if (status) check(`${what}: the client hears why`, slow.some((x) => Buffer.concat(x.got).includes(String(status))), slow.map((x) => Buffer.concat(x.got).toString("latin1")));
    for (const x of slow) x.stop();
    s.p.kill();
  }));
  // And the other way round: the client has six seconds for each answer. A server that goes on for longer than that, but sends enough, is waited for.
  const s = http2.createServer();
  s.on("session", (x) => x.on("error", () => {}));
  s.on("stream", (q, h) => {
    q.on("error", () => {}).resume();
    q.respond({ ":status": 200, "content-type": "x/y" });
    const much = h[":path"].startsWith("/much");
    let i = 0;
    const timer = setInterval(() => { if (much && i++ === 20) { clearInterval(timer); q.end(); } else q.write(much ? bytes(70000) : "x"); }, much ? 400 : 200);
    q.on("close", () => clearInterval(timer));
  });
  const port = await listen(s);
  const t = Date.now();
  const all = await Promise.all(["whole /x 0", "all /x 3", "all /much 2"].map(async (l) => [(await asked(port, [l]))[0], Date.now() - t]));
  check("an answer byte by byte", /^error/.test(all[0][0]) && all[0][1] < 9000, all[0]);
  check("answers byte by byte", /^all( error\d+){3}$/.test(all[1][0]) && all[1][1] < 9000, all[1]);
  const x = sum(Buffer.concat(Array.from({ length: 20 }, () => bytes(70000))));
  same("answers that take long", all[2][0], `all 200:1400000:${x} 200:1400000:${x}`);
  s.close();
}

if (parts.includes("noise")) {
  const ms = process.env.NOISE_MS ?? "5000";
  const seeds = (process.env.SEEDS ?? "1,2,3").split(",");
  await Promise.all(seeds.map(async (seed) => { const r = await promisify(execFile)(peer, ["noise", seed, ms]).catch((e) => e); check(`noise ${seed}`, /, 0 wrong/.test(r.stdout), r.stdout); console.log(`seed ${seed}: ${r.stdout.trim()}`); }));
}

console.log(`${parts.join(",")}: ${checks} asked, ${wrong} wrong`);
process.exit(wrong ? 1 : 0);
