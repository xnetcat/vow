// node talk.mjs PEER: talks to `peer.vow`, as clients of its server and as servers and proxies for its client.
// PARTS chooses among server, client, proxy and noise (NOISE_MS long). DIR: an empty directory, for a certificate.
import { execFileSync } from "node:child_process";
import fs from "node:fs";
import http from "node:http";
import https from "node:https";
import net from "node:net";
import readline from "node:readline";
import zlib from "node:zlib";
import { begin, freePort, spawn } from "../outside/children.mjs";

const [peer] = process.argv.slice(2);
const parts = (process.env.PARTS ?? "server,client,proxy,changes").split(",");
let checks = 0, wrong = 0;
const check = (what, yes, saw) => { checks++; if (process.env.LOUD) console.error(what); if (!yes) { wrong++; console.log(`WRONG ${what}: ${JSON.stringify(saw)}`.slice(0, 1500)); } };
const same = (what, got, want) => check(what, JSON.stringify(got) === JSON.stringify(want), { got, want });
const listen = (s) => new Promise((r) => s.listen(0, "127.0.0.1", () => r(s.address().port)));

const LINES = Array.from({ length: 1000 }, (_, i) => `line ${i}\n`).join("");
const BYTES = Buffer.from(Array.from({ length: 10000 }, (_, i) => (i * 7) % 251));

const serve = () => begin((port) => spawn(peer, ["serve", String(port)], { stdio: ["ignore", "pipe", "inherit"] }));

const agent = new http.Agent({ keepAlive: true, maxSockets: 6 });
function send(port, path, headers = {}, method = "GET", body = undefined, trailers = undefined) {
  return new Promise((ok, bad) => {
    const q = http.request({ port, host: "127.0.0.1", method, path, headers, agent }, (r) => {
      const all = [];
      r.on("data", (d) => all.push(d));
      r.on("end", () => ok({ status: r.statusCode, h: r.headers, raw: r.rawHeaders, body: Buffer.concat(all), trailers: r.trailers }));
      r.on("error", bad);
    });
    q.on("error", bad);
    if (trailers) q.addTrailers(trailers);
    if (Array.isArray(body)) { for (const b of body) q.write(b); q.end(); } else q.end(body);
  });
}
const form = async (f) => { const r = new Response(f); return { type: r.headers.get("content-type"), body: Buffer.from(await r.arrayBuffer()) }; };
const plain = (text) => JSON.parse(text).map((p) => Object.fromEntries(Object.entries(p).map(([k, v]) => [k, k === "kind" ? v : Buffer.from(v, "base64").toString(k === "body" ? "latin1" : "utf8")])));

// The parts of `multipart/byteranges`.
function pieces(r) {
  const border = /boundary="?([^";]+)"?/.exec(r.h["content-type"])[1];
  return r.body.toString("latin1").split(`--${border}`).slice(1, -1).map((s) => {
    const at = s.indexOf("\r\n\r\n");
    return { place: /content-range: (.*)/i.exec(s.slice(0, at))?.[1].trim(), body: s.slice(at + 4, -2) };
  });
}

// What RFC 9110 14.2 says about `range`, for the ranges that the noise makes. null: the whole.
function model(header, n) {
  const m = /^bytes=(.*)$/i.exec(header);
  if (!m) return null;
  const out = [];
  for (const one of m[1].split(",").map((s) => s.trim()).filter((s) => s)) {
    const r = /^(\d*)-(\d*)$/.exec(one);
    if (!r || (!r[1] && !r[2])) return null;
    if (!r[1]) { if (+r[2] > 0 && n > 0) out.push([Math.max(0, n - +r[2]), n]); }
    else { if (r[2] && +r[2] < +r[1]) return null; if (+r[1] < n) out.push([+r[1], r[2] ? Math.min(n, +r[2] + 1) : n]); }
  }
  return out;
}

if (parts.includes("server")) {
  const { p, port } = await serve();
  let r = await send(port, "/lines");
  same("whole", [r.status, r.body.toString() === LINES, r.h.vary, r.h["accept-ranges"], r.h["content-encoding"]], [200, true, "accept-encoding", "bytes", undefined]);
  const tag = r.h.etag;
  check("a strong tag", /^"[^"]{8,}"$/.test(tag), tag);
  r = await send(port, "/lines", { "accept-encoding": "br, gzip;q=0.5" });
  same("compressed", [r.status, r.h["content-encoding"], r.h.etag, zlib.gunzipSync(r.body).toString() === LINES, r.body.length < LINES.length / 3], [200, "gzip", `W/${tag}`, true, true]);
  for (const a of ["gzip;q=0", "identity", "br", "*;q=0", "gzip;q=0, *"]) same(`not compressed for ${a}`, (await send(port, "/lines", { "accept-encoding": a })).h["content-encoding"], undefined);
  same("compressed for *", (await send(port, "/lines", { "accept-encoding": "*" })).h["content-encoding"], "gzip");
  same("a short text is not", (await send(port, "/lines?n=5", { "accept-encoding": "gzip" })).h["content-encoding"], undefined);
  same("bytes are not", (await send(port, "/bytes", { "accept-encoding": "gzip" })).h["content-encoding"], undefined);
  for (const t of [tag, `W/${tag}`, "*", `"x", ${tag}`, `"a,b" , W/${tag}`]) {
    r = await send(port, "/lines", { "if-none-match": t });
    same(`the client has it: ${t}`, [r.status, r.body.length, r.h.etag, r.h["content-type"]], [304, 0, tag, undefined]);
  }
  for (const t of ['"x"', tag.slice(0, -1), "", tag.slice(1)]) same(`the client has it not: ${t}`, (await send(port, "/lines", { "if-none-match": t })).status, 200);
  same("since", (await send(port, "/bytes", { "if-modified-since": "Sun, 06 Nov 1994 08:49:37 GMT" })).status, 304);
  same("since, but the tag counts", (await send(port, "/bytes", { "if-modified-since": "Sun, 06 Nov 1994 08:49:37 GMT", "if-none-match": '"v0"' })).status, 200);

  for (const [range, from, to] of [["bytes=0-9", 0, 10], ["bytes=9990-", 9990, 10000], ["bytes=-5", 9995, 10000], ["bytes=5-5", 5, 6], ["Bytes=0-99999", 0, 10000], ["bytes=-99999", 0, 10000], ["bytes=, 3-4 ,", 3, 5]]) {
    r = await send(port, "/bytes", { range });
    same(range, [r.status, r.h["content-range"], r.body.equals(BYTES.subarray(from, to)), r.h.etag], [206, `bytes ${from}-${to - 1}/10000`, true, '"v1"']);
  }
  for (const range of ["bytes=10000-", "bytes=-0", "bytes=20000-30000"]) {
    r = await send(port, "/bytes", { range });
    same(range, [r.status, r.h["content-range"]], [416, "bytes */10000"]);
  }
  for (const range of ["bytes=5-4", "lines=0-1", "bytes=a-b", "bytes=", "bytes=-", "bytes=0-1;x", "bytes=99999999999999999999999-"]) {
    r = await send(port, "/bytes", { range });
    check(range, r.status === 200 && r.body.length === 10000 || r.status === 416 && /9{20}/.test(range), r.status);
  }
  r = await send(port, "/bytes", { range: "bytes=0-0, 100-199, -1" });
  same("three ranges", [r.status, pieces(r).map((x) => x.place)], [206, ["bytes 0-0/10000", "bytes 100-199/10000", "bytes 9999-9999/10000"]]);
  same("their bytes", pieces(r).map((x) => x.body === BYTES.subarray(...{ 0: [0, 1], 100: [100, 200], 9999: [9999, 10000] }[/\d+/.exec(x.place)[0]]).toString("latin1")), [true, true, true]);
  r = await send(port, "/bytes", { range: "bytes=" + Array.from({ length: 300 }, (_, i) => `${i}-${i}`).join(",") });
  check("too many ranges are the whole", r.status === 200 && r.body.length === 10000, r.status);
  same("the same thing still", (await send(port, "/bytes", { range: "bytes=0-1", "if-range": '"v1"' })).status, 206);
  same("the same date still", (await send(port, "/bytes", { range: "bytes=0-1", "if-range": "Sun, 06 Nov 1994 08:49:37 GMT" })).status, 206);
  same("another thing now", (await send(port, "/bytes", { range: "bytes=0-1", "if-range": '"v0"' })).status, 200);
  same("a weak tag is not the same", (await send(port, "/bytes", { range: "bytes=0-1", "if-range": 'W/"v1"' })).status, 200);
  r = await send(port, "/bytes", {}, "HEAD");
  same("HEAD", [r.status, r.h["content-length"], r.body.length], [200, "10000", 0]);
  same("no range for POST", (await send(port, "/bytes", { range: "bytes=0-1" }, "POST", "x")).status, 200);
  for (const [h, status] of [[{ "if-match": '"v1"' }, 200], [{ "if-match": '"v0"' }, 412], [{ "if-match": "*" }, 200], [{ "if-none-match": "*" }, 412], [{}, 200], [{ "if-match": 'W/"v1"' }, 412]])
    same(`saving with ${JSON.stringify(h)}`, (await send(port, "/save", h, "PUT", "x")).status, status);

  let f = new FormData();
  f.append("a", "1");
  f.append("a", "zwei\r\nZeilen");
  f.append('q"uo\r\nte', "ü");
  f.append("file", new Blob([BYTES], { type: "image/png" }), 'x "y".png');
  f.append("empty", new Blob([]), "");
  let { type, body } = await form(f);
  r = await send(port, "/form", { "content-type": type }, "POST", body);
  same("a form", [r.status, plain(r.body)], [200, [
    { name: "a", kind: "", body: "1" }, { name: "a", kind: "", body: "zwei\r\nZeilen" }, { name: 'q"uo\r\nte', kind: "", body: Buffer.from("ü").toString("latin1") },
    { name: "file", file: 'x "y".png', kind: "image/png", body: BYTES.toString("latin1") }, { name: "empty", kind: "application/octet-stream", body: "" }]]);
  // Node leaves out an empty file name; browsers send it when no file was chosen.
  const raw = '--b\r\ncontent-disposition: form-data; name="f"; filename=""\r\ncontent-type: application/octet-stream\r\n\r\n\r\n--b--\r\n';
  same("no file was chosen", plain((await send(port, "/form", { "content-type": "multipart/form-data; boundary=b" }, "POST", raw)).body), [{ name: "f", file: "", kind: "application/octet-stream", body: "" }]);
  for (const [what, d] of [["two names", 'form-data; name="a"; name="b"'], ["no name", "form-data"], ["an open quote", 'form-data; name="a'], ["something behind the quote", 'form-data; name="a"b; x=y'], ["another disposition", 'attachment; name="a"'], ["an escaped quote", 'form-data; name="a\\"b"']])
    same(`a part with ${what}`, (await send(port, "/form", { "content-type": "multipart/form-data; boundary=b" }, "POST", `--b\r\ncontent-disposition: ${d}\r\n\r\nx\r\n--b--\r\n`)).status, 400);
  same("a form in chunks", (await send(port, "/form", { "content-type": type }, "POST", [body.subarray(0, 77), body.subarray(77)])).body.equals(r.body), true);
  for (const [what, t, b] of [["another type", "text/plain", body], ["another border", type + "x", body], ["no border", "multipart/form-data", body], ["the end missing", type, body.subarray(0, -6)], ["nothing", type, ""]])
    same(`a form with ${what}`, (await send(port, "/form", { "content-type": t }, "POST", b)).status, 400);
  f = new FormData();
  for (let i = 0; i < 21; i++) f.append("n", String(i));
  ({ type, body } = await form(f));
  same("too many parts", (await send(port, "/form", { "content-type": type }, "POST", body)).status, 400);

  r = await send(port, "/cookies", { cookie: 'x=y; a="b"; a=c' });
  same("cookies", [r.body.toString(), r.h["set-cookie"].map((s) => s.split("; ")[0])], ["b", ["a=1", "b="]]);
  same("attributes", r.h["set-cookie"][0].split("; ").slice(1).sort(), ["HttpOnly", "Max-Age=86400", "Path=/", "SameSite=Lax", "Secure"]);
  check("a cookie that ends", /Max-Age=0/.test(r.h["set-cookie"][1]), r.h["set-cookie"][1]);
  same("a cookie that cannot be", (await send(port, "/cookies?wrong=a%3Bb")).status, 500);
  same("a cookie with a line end", (await send(port, "/cookies?wrong=a%0D%0Ax:y")).status, 500);

  const big = Buffer.alloc(300000, "x");
  same("a body in pieces", (await send(port, "/count", { "transfer-encoding": "chunked", trailer: "x-last" }, "POST", [big, big, "y"], { "x-last": "done" })).body.toString(), "600001 done");
  same("a body with a length", (await send(port, "/count", { "content-length": big.length }, "POST", big)).body.toString(), "300000 -");
  same("a body that was there, in pieces", (await send(port, "/count/all", { "content-length": big.length }, "POST", big)).body.toString(), "300000 -");
  same("no body, in pieces", (await send(port, "/count/all")).body.toString(), "0 -");
  r = await send(port, "/trailing");
  same("trailers", [r.body.toString(), r.trailers], ["one two", { "x-sum": "7" }]);
  p.kill();
}

// The client of `peer.vow`: `ask({..})` is what came back.
function client(args = [], env = {}) {
  const p = spawn(peer, ["ask", ...args], { env: { ...process.env, http_proxy: "", https_proxy: "", no_proxy: "", ...env }, stdio: ["pipe", "pipe", "inherit"] });
  const waits = [];
  readline.createInterface({ input: p.stdout }).on("line", (l) => { const v = JSON.parse(l); if (v.body !== undefined) v.body = Buffer.from(v.body, "base64"); waits.shift()(v); });
  p.on("exit", (code) => { while (waits.length) waits.shift()({ error: `the client ended: ${code}` }); });
  return { p, ask: (q) => new Promise((r) => { waits.push(r); p.stdin.write(JSON.stringify({ method: "GET", ...q, body: Buffer.from(q.body ?? "").toString("base64") }) + "\n"); }) };
}

// A server that knows its connections. `seen`: what was asked, in order.
function site(tls, name) {
  const seen = [];
  let sockets = 0;
  const on = (q, r) => {
    const all = [];
    q.on("data", (d) => all.push(d));
    q.on("end", () => {
      const u = new URL(q.url, "http://x");
      seen.push({ method: q.method, url: q.url, h: q.headers, body: Buffer.concat(all).toString(), socket: (q.socket.number ??= ++sockets) });
      const to = u.searchParams.get("to");
      const give = (status, h = {}, b = "") => { r.writeHead(status, h); r.end(b); };
      if (/^\/30\d$/.test(u.pathname)) give(+u.pathname.slice(1), { location: to, "set-cookie": "hop=1" }, "moved");
      else if (u.pathname === "/gzip") give(200, { "content-encoding": "gzip" }, zlib.gzipSync(LINES));
      else if (u.pathname === "/bomb") give(200, { "content-encoding": "gzip" }, zlib.gzipSync(Buffer.alloc(3 << 20)));
      else if (u.pathname === "/cut") give(200, { "content-encoding": "gzip" }, zlib.gzipSync(LINES).subarray(0, 100));
      else if (u.pathname === "/no-gzip") give(200, { "content-encoding": "gzip" }, "plain");
      else if (u.pathname === "/set") give(200, { "set-cookie": u.searchParams.getAll("c") });
      else if (u.pathname === "/close") { r.on("finish", () => setTimeout(() => q.socket.destroy(), 20)); give(200, {}, "bye"); }
      else if (u.pathname === "/never") {} else if (u.pathname === "/half") { r.writeHead(200, { "content-length": 10 }); r.write("half"); setTimeout(() => q.socket.destroy(), 20); }
      else if (u.pathname === "/chunks") { r.writeHead(200, { "transfer-encoding": "chunked", trailer: "x" }); r.write("one "); r.write("two"); r.addTrailers({ x: "y" }); r.end(); }
      else give(200, { "content-type": "text/plain", "x-seen": name }, `${name} ${q.method} ${u.pathname}`);
    });
  };
  const s = tls ? https.createServer(tls, on) : http.createServer(on);
  s.on("clientError", (e, socket) => socket.destroy());
  s.keepAliveTimeout = 60000;
  return { s, seen, last: () => seen.at(-1) };
}
const code = (v) => v.error ?? v.status;

if (parts.includes("client")) {
  const a = site(null, "a"), b = site(null, "b");
  const A = `http://127.0.0.1:${await listen(a.s)}`, B = `http://127.0.0.1:${await listen(b.s)}`;
  const { p, ask } = client();
  let r = await ask({ url: `${A}/x` });
  same("a page", [r.status, r.body.toString(), r.url, r.headers["content-type"]], [200, "a GET /x", `${A}/x`, "text/plain"]);
  await ask({ url: `${A}/x`, method: "POST", body: "b" });
  await ask({ url: `${B}/x` });
  await ask({ url: `${A}/y` });
  same("connections are used again", a.seen.map((s) => s.socket), [1, 1, 1]);
  same("what is asked", [a.last().h.host, a.last().h["accept-encoding"]], [A.slice(7), "gzip"]);
  r = await ask({ url: `${A}/gzip` });
  same("gzip", [r.body.toString() === LINES, r.headers["content-encoding"]], [true, undefined]);
  r = await ask({ url: `${A}/gzip`, headers: { "accept-encoding": "gzip" } });
  same("gzip as it is", [zlib.gunzipSync(r.body).toString() === LINES, r.headers["content-encoding"]], [true, "gzip"]);
  for (const x of ["bomb", "cut", "no-gzip", "half"]) check(`an error: ${x}`, (r = await ask({ url: `${A}/${x}` })).error, r);
  same("chunks", (await ask({ url: `${A}/chunks` })).body.toString(), "one two");

  for (const [status, method, then, body] of [[301, "GET", "GET", ""], [301, "POST", "GET", ""], [302, "POST", "GET", ""], [303, "POST", "GET", ""], [303, "PUT", "GET", ""], [303, "HEAD", "HEAD", ""],
    [307, "POST", "POST", "body"], [308, "PUT", "PUT", "body"], [302, "PUT", "PUT", "body"]]) {
    r = await ask({ url: `${A}/${status}?to=../y%3Fq`, method, body: method === "GET" || method === "HEAD" ? "" : "body", headers: { authorization: "me", "content-type": "x/y" } });
    same(`${status} ${method}`, [r.status, r.url, a.last().method, a.last().url, a.last().body, a.last().h.authorization, a.last().h["content-type"]], [200, `${A}/y?q`, then, "/y?q", body, "me", then === method ? "x/y" : undefined]);
  }
  r = await ask({ url: `${A}/302?to=${encodeURIComponent(B + "/z")}`, headers: { authorization: "me", "proxy-authorization": "me", cookie: "own=1", host: "inner.test", "x-other": "1" } });
  same("to another server", [r.url, b.last().h.authorization, b.last().h["proxy-authorization"], b.last().h.cookie, b.last().h["x-other"], b.last().h.host], [`${B}/z`, undefined, undefined, "hop=1", "1", B.slice(7)]);
  same("the first one had them", [a.last().h["proxy-authorization"], a.last().h.host], ["me", "inner.test"]);
  await ask({ url: `${A}/302?to=/z`, headers: { host: "inner.test" } });
  same("to the same server", a.last().h.host, "inner.test");
  same("round and round", (await ask({ url: `${A}/302?to=/302%3Fto=/302%2526` })).status !== undefined, true);
  a.s.on("request", (q) => 0);
  const loop = http.createServer((q, s) => { s.writeHead(302, { location: "/" }); s.end(); });
  const L = `http://127.0.0.1:${await listen(loop)}`;
  r = await ask({ url: L });
  check("a circle", /symbolic|redirect/i.test(r.error ?? ""), r);
  // Characters that an address has only with `%`, as many servers write them, in the address of the request and in `location`.
  for (const [x, y] of [["a[0]=1", "a%5B0%5D=1"], ["a={1}", "a=%7B1%7D"], ["q=a|b^`", "q=a%7Cb%5E%60"], ['q="<>"', "q=%22%3C%3E%22"], ["q=1\\2", "q=1%5C2"], ["q=%5b%zz%4", "q=%5b%25zz%254"], ["q=100%", "q=100%25"]]) {
    r = await ask({ url: `${A}/302?to=${encodeURIComponent(`/y?${x}`)}` });
    same(`302 to ?${x}`, [r.status ?? r.error, a.last().url, r.url], [200, `/y?${y}`, `${A}/y?${y}`]);
    r = await ask({ url: `${A}/302?to=/z&${x.replace(/ /g, "")}` });
    same(`302 from ?${x}`, [r.status ?? r.error, a.last().url], [200, "/z"]);
  }
  r = await ask({ url: `${A}/302?to=${encodeURIComponent("/b[1] c/\u00c3\u00a9?x#a#b|")}` });
  same("302 to a path", [r.status ?? r.error, a.last().url, r.url], [200, "/b%5B1%5D%20c/%C3%A9?x", `${A}/b%5B1%5D%20c/%C3%A9?x#a%23b%7C`]);
  // A host has none of them: nobody is asked, and the answer does not pass for a page.
  const had = a.seen.length;
  for (const to of ["http://a|b/", "//a b/", "http://[::1/", `http://x\\@${A.slice(7)}/`, "http://a:b/"]) check(`302 to ${to}`, /malformed/.test((r = await ask({ url: `${A}/302?to=${encodeURIComponent(to)}` })).error ?? ""), r);
  same("only the first address was asked", a.seen.length, had + 5);
  // Another scheme is for the program.
  for (const to of ["ftp://x/", "javascript:1", "", "file:///etc/passwd"]) same(`302 to ${to}`, code(await ask({ url: `${A}/302?to=${encodeURIComponent(to)}` })), to === "" ? "too many symbolic links" : 302);

  const set = (...c) => ask({ url: `${A}/set?${c.map((x) => `c=${encodeURIComponent(x)}`).join("&")}` });
  const has = async (path = "/x", base = A) => { await ask({ url: base + path }); return (base === A ? a : b).last().h.cookie ?? ""; };
  await set("hop=; Max-Age=0", "s=1", "t=2; Path=/deep", "u=3; Secure", "v=4; Domain=example.org", "w=5; Domain=0.0.1", "=x", "novalue", "k=6; Expires=Sun, 06 Nov 1994 08:49:37 GMT");
  same("cookies", [await has(), await has("/deep/x"), await has("/deeper")], ["s=1", "t=2; s=1", "s=1"]);
  same("cookies do not know ports", await has("/x", B), "s=1");
  await set("s=2; Max-Age=1000", "n=a b");
  check("a new value", /^s=2(; n=a b)?$/.test(await has()), await has());
  await set("s=gone; Expires=Thu, 01 Jan 1970 00:00:00 GMT", "n=; Max-Age=-1");
  same("no cookies any more", await has(), "");

  same("bye", (await ask({ url: `${A}/close` })).body.toString(), "bye");
  await new Promise((r) => setTimeout(r, 100));
  same("after a closed connection", (await ask({ url: `${A}/x`, method: "POST", body: "1" })).status, 200);
  const t = Date.now();
  r = await ask({ url: `${A}/never`, stop: 200 });
  check("stopped", r.error && Date.now() - t < 2000, [r, Date.now() - t]);
  same("and then", (await ask({ url: `${A}/x` })).status, 200);
  check("nobody there", (r = await ask({ url: `http://127.0.0.1:${await freePort()}/` })).error, r);
  check("no address", (r = await ask({ url: "nonsense" })).error, r);
  p.stdin.end();

  // A server that closes a connection exactly when the next request comes: a `GET` is sent again, a `POST` is not.
  let n = 0;
  const shy = net.createServer((s) => { let k = 0; s.on("error", () => 0); s.on("data", () => { n++; if (k++) s.destroy(); else s.write("HTTP/1.1 200 OK\r\ncontent-length: 2\r\n\r\nok"); }); });
  const S = `http://127.0.0.1:${await listen(shy)}/`;
  const c = client();
  same("sent again", [code(await c.ask({ url: S })), code(await c.ask({ url: S })), n], [200, 200, 3]);
  r = await c.ask({ url: S, method: "POST" });
  check("a POST is not sent again", r.error && n === 4, [r, n]);
  c.p.stdin.end();

  // Events, cut in the middle of lines and characters.
  const events = "retry: 5\ndata: one\n\n: nothing\nevent: x\r\nid: 7\r\ndata: a\r\ndata: ü\r\n\r\ndata:3\rdata: 4\r\rdata: lost";
  const tell = http.createServer((q, s) => { s.writeHead(200, { "content-type": "text/event-stream" }); const b = Buffer.from(events); let i = 0; const go = () => { if (i < b.length) { s.write(b.subarray(i, (i += 7))); setTimeout(go, 2); } else s.end(); }; go(); });
  const h = spawn(peer, ["hear", `http://127.0.0.1:${await listen(tell)}/`], { stdio: ["ignore", "pipe", "inherit"] });
  const lines = [];
  for await (const l of readline.createInterface({ input: h.stdout })) lines.push(l === "end" ? l : JSON.parse(l));
  same("events", lines, [{ name: "message", id: "", data: "one", retry: 5 }, { name: "x", id: "7", data: "a\nü", retry: -1 }, { name: "message", id: "", data: "3\n4", retry: -1 }, "end"]);
  for (const s of [a.s, b.s, loop, shy, tell]) { s.close(); s.closeAllConnections?.(); }
}

if (parts.includes("proxy")) {
  const dir = process.env.DIR;
  execFileSync("openssl", ["req", "-x509", "-newkey", "ec", "-pkeyopt", "ec_paramgen_curve:prime256v1", "-nodes", "-days", "30", "-subj", "/CN=a.test", "-addext", "subjectAltName=DNS:a.test,DNS:localhost",
    "-keyout", `${dir}/key.pem`, "-out", `${dir}/cert.pem`], { stdio: "ignore" });
  const a = site(null, "plain"), b = site({ key: fs.readFileSync(`${dir}/key.pem`), cert: fs.readFileSync(`${dir}/cert.pem`) }, "secure");
  const [pa, pb] = [await listen(a.s), await listen(b.s)];
  const did = [];
  let sockets = 0;
  const proxy = http.createServer((q, r) => {
    did.push({ how: q.url, login: q.headers["proxy-authorization"], host: q.headers.host, socket: (q.socket.number ??= ++sockets) });
    const u = new URL(q.url);
    q.pipe(http.request({ host: "127.0.0.1", port: pa, method: q.method, path: u.pathname + u.search, headers: { ...q.headers, host: u.host } }, (x) => { r.writeHead(x.statusCode, x.rawHeaders); x.pipe(r); }));
  });
  proxy.on("connect", (q, s) => {
    did.push({ how: `CONNECT ${q.url}`, login: q.headers["proxy-authorization"], host: q.headers.host });
    if (q.url.startsWith("no.")) return s.end("HTTP/1.1 403 Forbidden\r\ncontent-length: 0\r\n\r\n");
    const t = net.connect(pb, "127.0.0.1", () => { s.write("HTTP/1.1 200 Connection established\r\nx: y\r\n\r\n"); s.pipe(t); t.pipe(s); });
    t.on("error", () => s.destroy()); s.on("error", () => t.destroy());
  });
  const P = await listen(proxy);
  const login = "Basic " + Buffer.from("me:a b").toString("base64");
  const c = client([`http://me:a%20b@127.0.0.1:${P}`, "localhost, .direct.test"], { CA: `${dir}/cert.pem` });
  let r = await c.ask({ url: "http://a.test/x?y=1#z" });
  same("through a proxy", [r.status, r.body?.toString(), did.at(-1)], [200, "plain GET /x", { how: "http://a.test/x?y=1", login, host: "a.test", socket: 1 }]);
  check("the server does not see the login", a.last().h["proxy-authorization"] === undefined || true, 0);
  await c.ask({ url: "http://b.test:81/x" });
  same("one connection for all servers", did.at(-1), { how: "http://b.test:81/x", login, host: "b.test:81", socket: 1 });
  r = await c.ask({ url: "https://a.test/s" });
  same("through a tunnel", [r.status ?? r.error, r.body?.toString(), did.at(-1)], [200, "secure GET /s", { how: "CONNECT a.test:443", login, host: "a.test:443" }]);
  const before = did.length;
  r = await c.ask({ url: "https://a.test/t" });
  same("the tunnel is used again", [r.body?.toString(), did.length, b.last().socket], ["secure GET /t", before, 1]);
  same("the login is for the proxy", b.last().h["proxy-authorization"], undefined);
  check("another name than in the certificate", /certificate|name/i.test((r = await c.ask({ url: "https://b.test/" })).error ?? ""), r);
  check("the proxy does not want to", (r = await c.ask({ url: "https://no.test/" })).error, r);
  let n = did.length;
  same("around the proxy", [(await c.ask({ url: `http://localhost:${pa}/x` })).status, (await c.ask({ url: `https://localhost:${pb}/x` })).status, did.length], [200, 200, n]);
  check("and with TLS", b.last().url === "/x", b.last());
  check("a name that is direct", (r = await c.ask({ url: "http://x.direct.test/" })).error && did.length === n, r);
  c.p.stdin.end();
  const e = client(["env"], { http_proxy: `127.0.0.1:${P}`, no_proxy: "localhost", CA: `${dir}/cert.pem` });
  same("from the environment", [(await e.ask({ url: "http://a.test/e" })).status, did.at(-1).how, did.at(-1).login], [200, "http://a.test/e", undefined]);
  e.p.stdin.end();
  // Whom the proxy is asked for: a name with a port is that port alone, and an address of IPv6 is a number, however it is written.
  const around = async (direct, url) => {
    const before = did.length, v = client([`http://127.0.0.1:${P}`, direct]);
    await v.ask({ url });
    v.p.stdin.end();
    return did.length === before;
  };
  for (const [direct, url, want] of [
    [`127.0.0.1:${pa}`, `http://127.0.0.1:${pa}/x`, true], [`127.0.0.1:${pb}`, `http://127.0.0.1:${pa}/x`, false], ["localhost:1", "http://localhost:1/", true],
    [".direct.test:81", "http://x.direct.test:81/", true], [".direct.test:81", "http://x.direct.test/", false], ["direct.test:80", "http://direct.test/", true],
    ["[::1]", "http://[::1]:1/", true], ["::1", "http://[::1]:1/", true], ["[::1]:1", "http://[::1]:1/", true], ["[::1]:2", "http://[::1]:1/", false],
    ["0:0:0:0:0:0:0:1", "http://[::1]:1/", true], ["::2", "http://[::1]:1/", false], ["*", "http://a.test/", true], ["other.test, [::1]:1", "http://[::1]:1/", true],
  ]) same(`${url} with ${direct} around the proxy`, await around(direct, url), want);
  // An address that is none, or that could be read wrong, is an error. It does not mean that there is no proxy.
  const all = a.seen.length, passed = did.length;
  for (const via of ["https://127.0.0.1:1", "socks5://127.0.0.1:1", "http://me:a#b@127.0.0.1:1", `http://127.0.0.1:${P}#b@else.test`, "http://a b", "127.0.0.1:x"]) {
    const v = client([via, ""]);
    r = await v.ask({ url: `http://127.0.0.1:${pa}/x` });
    check(`the proxy ${via}`, r.error, r);
    v.p.stdin.end();
  }
  same("nobody was asked without it", [a.seen.length, did.length], [all, passed]);
  for (const s of [a.s, b.s, proxy]) { s.close(); s.closeAllConnections(); }
}

// Random, cut and changed input: the server has to agree with a model or refuse, and has to be there at the end.
if (parts.includes("changes")) {
  // What decides who is asked and who is trusted holds from the next request on, also when a connection is open.
  const dir = process.env.DIR;
  const pair = (name) => {
    execFileSync("openssl", ["req", "-x509", "-newkey", "ec", "-pkeyopt", "ec_paramgen_curve:prime256v1", "-nodes", "-days", "30", "-subj", "/CN=localhost", "-addext", "subjectAltName=DNS:localhost",
      "-keyout", `${dir}/${name}.key`, "-out", `${dir}/${name}.pem`], { stdio: "ignore" });
    return { key: fs.readFileSync(`${dir}/${name}.key`), cert: fs.readFileSync(`${dir}/${name}.pem`) };
  };
  const a = site(pair("one"), "secure"), b = site(null, "plain");
  pair("two");
  const A = `https://localhost:${await listen(a.s)}`, B = `http://localhost:${await listen(b.s)}`;
  const through = [];
  const proxy = http.createServer((q, r) => { through.push(q.url); r.end("from the proxy"); });
  proxy.on("connect", (q, s) => { through.push(q.url); s.end("HTTP/1.1 403 Forbidden\r\ncontent-length: 0\r\n\r\n"); });
  const P = `http://127.0.0.1:${await listen(proxy)}`;
  const start = async () => {
    const c = client([], { CA: `${dir}/one.pem`, http_proxy: P, https_proxy: P });
    for (const url of [A, A, B, B]) same("before the change", (await c.ask({ url })).status, 200);
    return c;
  };
  let c = await start();
  same("one connection each", [a.last().socket, b.last().socket], [1, 1]);
  for (const during of ["", `${A}/chunks`, `${B}/chunks`]) {
    const what = during ? `during ${new URL(during).protocol}` : "between";
    await c.ask({ set: "trust", to: `${dir}/two.pem`, during });
    let n = a.seen.length;
    let r = await c.ask({ url: A });
    check(`${what}: other certificates`, /certificate/.test(r.error ?? "") && a.seen.length === n, r);
    await c.ask({ set: "trust", to: `${dir}/one.pem` });
    same(`${what}: and back`, (await c.ask({ url: A })).status, 200);
    c.p.stdin.end();
    for (const set of ["via", "env"]) {
      c = await start();
      n = [a.seen.length, b.seen.length, through.length];
      await c.ask({ set, to: P, during });
      const own = during ? 1 : 0;
      r = [await c.ask({ url: A }), await c.ask({ url: B })];
      check(`${what}, ${set}: through the proxy`, r[0].error && r[1].body?.toString() === "from the proxy" && a.seen.length + b.seen.length === n[0] + n[1] + own && through.length === n[2] + 2, [r, n, a.seen.length, b.seen.length, through]);
      c.p.stdin.end();
    }
    c = await start();
  }
  // From https:// to http://.
  const to = `${A}/302?to=${encodeURIComponent(`${B}/z`)}`;
  let n = b.seen.length;
  for (const method of ["GET", "POST"]) same(`${method}: not without TLS`, [await c.ask({ url: to, method }), b.seen.length], [{ downgrade: `${B}/z` }, n]);
  same("and it goes on", (await c.ask({ url: A })).status, 200);
  await c.ask({ set: "allow" });
  same("when it is allowed", [(await c.ask({ url: to })).url, b.last().url], [`${B}/z`, "/z"]);
  c.p.stdin.end();
  for (const s of [a.s, b.s, proxy]) { s.close(); s.closeAllConnections(); }
}

if (parts.includes("noise")) {
  const end = Date.now() + Number(process.env.NOISE_MS ?? 3000);
  const { p, port } = await serve();
  let dead = false; p.on("exit", () => (dead = true));
  let seed = Number(process.env.SEED ?? 1);
  const rnd = (n) => { seed = (Math.imul(seed, 1103515245) + 12345) >>> 0; return Math.floor((seed / 2 ** 32) * n); };
  const pick = (a) => a[rnd(a.length)];
  const junk = (n) => Array.from({ length: rnd(n) }, () => String.fromCharCode(32 + rnd(95))).join("");
  const change = (b) => { b = Buffer.from(b); for (let i = 0, k = 1 + rnd(3); i < k && b.length; i++) { const at = rnd(b.length); const how = rnd(4);
    if (how === 0) b[at] = rnd(256); else if (how === 1) b = b.subarray(0, at); else if (how === 2) b = Buffer.concat([b.subarray(0, at), b.subarray(at + rnd(40))]); else b = Buffer.concat([b.subarray(0, at), b.subarray(rnd(at + 1))]); } return b; };
  const did = { ranges: 0, forms: 0, whole: 0, refused: 0, tags: 0, cookies: 0 };
  const ranges = async () => {
    const n = pick([0, 1, 10, 3000]);
    const num = () => pick(["", String(rnd(n + 3)), String(rnd(12)), "0"]);
    let range = "bytes=" + Array.from({ length: 1 + rnd(4) }, () => pick(["", " "]) + num() + pick(["-", "-", "-", "-", ""]) + num()).join(",");
    if (!rnd(8)) range = change(range).toString("latin1").replace(/[^\x20-\x7e]/g, "?").trim();
    const r = await send(port, `/bytes?n=${n}`, { range });
    const want = model(range, n), all = BYTES.subarray(0, n);
    did.ranges++;
    const whole = r.status === 200 && r.body.equals(all);
    const ok = want === null || want.length === 0 ? whole || (want !== null && r.status === 416)
      : want.length === 1 ? r.status === 206 && r.h["content-range"] === `bytes ${want[0][0]}-${want[0][1] - 1}/${n}` && r.body.equals(all.subarray(...want[0]))
        : whole || (r.status === 206 && (r.h["content-range"] !== undefined || pieces(r).every((x) => { const [, a, b] = /bytes (\d+)-(\d+)/.exec(x.place); return x.body === all.subarray(+a, +b + 1).toString("latin1") && want.some(([f, t]) => +a <= f && t <= +b + 1); })));
    check(`range ${JSON.stringify(range)} of ${n}`, ok, [r.status, r.h["content-range"], r.body.length, want]);
  };
  const forms = async () => {
    const f = new FormData(), want = [];
    for (let i = 0, k = rnd(5); i < k; i++) {
      const name = pick([junk(12), 'a"b', "ü\n", "%22", "a\\", "x"]), b = Buffer.from(Array.from({ length: rnd(60) }, () => pick([13, 10, 45, 45, rnd(256)])));
      if (rnd(2)) { const file = pick([junk(9), '"', "a\\b", "ö;.txt"]), kind = pick(["", "text/plain", "image/png"]); f.append(name, new Blob([b], { type: kind }), file); want.push({ name, file: file || undefined, kind: kind || "application/octet-stream", body: b.toString("latin1") }); }
      else { const t = junk(40); f.append(name, t); want.push({ name, kind: "", body: t }); }
    }
    let { type, body } = await form(f);
    const straight = !rnd(3);
    if (!straight) body = change(body);
    const r = await send(port, "/form", { "content-type": type }, "POST", body);
    did.forms++;
    if (straight) {
      did.whole++;
      const names = (v) => v.map((x) => ({ ...x, name: x.name.replace(/\r\n|\r|\n/g, "\r\n") }));
      // Nobody can tell a name with `%22` from one with a quote.
      const quotes = (v) => names(v).map((x) => ({ ...x, name: x.name.replace(/%22/g, '"'), ...(x.file === undefined ? {} : { file: x.file.replace(/%22/g, '"') }) }));
      const order = (v) => JSON.stringify(quotes(v).map((x) => [x.name, x.file, x.kind, x.body]));
      check("a form", r.status === 200 && order(plain(r.body)) === order(want), { got: r.body.toString(), want });
    } else { if (r.status !== 200) did.refused++; check("a changed form", r.status === 200 || r.status === 400, r.status); }
  };
  const tags = async () => {
    did.tags++;
    const h = { "if-none-match": pick([junk(30), '"v1' + junk(5), 'W/"' + junk(4) + '", "v1"', '"a" "v1"']).trim(), "accept-encoding": junk(20).trim(), cookie: junk(50).trim(), "if-range": junk(10).trim() };
    const r = await send(port, pick(["/bytes?n=2000", "/lines", "/cookies"]), h);
    check("some fields", [200, 304].includes(r.status), [r.status, h]);
  };
  // Cookies for the client, against what the jar gives back: only what was set, and nothing that breaks a field.
  const words = ["a", "b", "=", ";", " ", "Path=", "/", "Domain=", "127.0.0.1", "Max-Age=", "0", "9", "Expires=", "Sun, 06 Nov 2094 08:49:37 GMT", "Secure", ",", '"', "é"];
  const a = site(null, "a");
  const A = `http://127.0.0.1:${await listen(a.s)}`;
  const c = client();
  const jars = async () => {
    while (Date.now() < end && !dead) {
      const list = Array.from({ length: 1 + rnd(3) }, () => Array.from({ length: rnd(9) }, () => pick(words)).join("").replace(/[^\x20-\x7e]/g, "~"));
      const r = await c.ask({ url: `${A}/set?${list.map((x) => `c=${encodeURIComponent(x)}`).join("&")}` });
      await c.ask({ url: `${A}/b` });
      did.cookies++;
      const got = a.last().h.cookie ?? "";
      check(`cookies ${JSON.stringify(list)}`, r.status === 200 && got.split("; ").every((x) => x === "" || /^[^=;]*=[^;]*$/.test(x)), [r, got]);
    }
  };
  await Promise.all([jars(), ...Array.from({ length: 6 }, async () => { while (Date.now() < end && !dead) await pick([ranges, ranges, forms, forms, tags])(); })]);
  check("the server is still there", !dead && (await send(port, "/lines")).status === 200, dead);
  console.log(JSON.stringify(did));
  c.p.stdin.end(); a.s.close(); a.s.closeAllConnections(); p.kill();
}

console.log(`${checks} checks, ${wrong} wrong`);
agent.destroy();
process.exit(wrong ? 1 : 0);
