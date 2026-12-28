// node talk.mjs PEER: talks to `peer.vow` as a client and as a server of the Model Context Protocol, by the letter of its revisions.
// PARTS chooses among http, stdio, client, noise (NOISE_MS long), and tools: `vow mcp`, with the compiler in VOW and an empty directory in DIR.
import { execFileSync } from "node:child_process";
import fs from "node:fs";
import http from "node:http";
import net from "node:net";
import readline from "node:readline";
import { begin, spawn } from "../outside/children.mjs";

const [peer] = process.argv.slice(2);
const parts = (process.env.PARTS ?? "http,stdio,client").split(",");
const NOW = "2026-07-28", P = "io.modelcontextprotocol/";
let checks = 0, wrong = 0;
const check = (what, yes, saw) => { checks++; if (process.env.LOUD) console.error(what); if (!yes) { wrong++; console.log(`WRONG ${what}: ${JSON.stringify(saw)}`); } };
const same = (what, got, want) => check(what, JSON.stringify(got) === JSON.stringify(want), { got, want });

const serve = () => begin((port) => {
  const p = spawn(peer, ["serve", String(port)]);
  p.err = ""; p.stderr.on("data", (d) => (p.err += d));
  return p;
});
const meta = (more = {}) => ({ [P + "protocolVersion"]: NOW, [P + "clientCapabilities"]: {}, ...more });

function post(port, body, headers = {}, method = "POST", path = "/mcp", agent = false) {
  return new Promise((ok, bad) => {
    const q = http.request({ port, host: "127.0.0.1", method, path, agent, headers: { "content-type": "application/json", accept: "application/json, text/event-stream", ...headers } }, (r) => {
      let text = "";
      r.setEncoding("utf8");
      r.on("data", (d) => (text += d));
      r.on("end", () => {
        const events = (r.headers["content-type"] ?? "").startsWith("text/event-stream");
        const all = events ? text.split("\n\n").filter((e) => /^data:/m.test(e)).map((e) => JSON.parse(e.split("\n").filter((l) => l.startsWith("data:")).map((l) => l.slice(5)).join("\n")))
          : text && (r.headers["content-type"] ?? "").includes("json") ? [JSON.parse(text)] : [];
        ok({ status: r.statusCode, headers: r.headers, all, last: all.at(-1), text });
      });
    });
    q.on("error", bad);
    q.end(typeof body === "string" ? body : JSON.stringify(body));
  });
}
// A request of the revision of today, with the headers that it needs.
const modern = (port, method, params = {}, headers = {}, more = {}, agent = false) => post(port,
  { jsonrpc: "2.0", id: 7, method, params: { ...params, _meta: meta(more) } },
  { "mcp-protocol-version": NOW, "mcp-method": method, ...(params.name ?? params.uri ? { "mcp-name": params.name ?? params.uri } : {}), ...headers }, "POST", "/mcp", agent);

if (parts.includes("http")) {
  const { p, port } = await serve();
  let r = await modern(port, "server/discover");
  same("discover", [r.status, r.last.result.serverInfo?.name ?? r.last.result._meta?.[P + "serverInfo"]?.name, r.last.result.supportedVersions.includes(NOW), r.last.result.resultType], [200, "peer", true, "complete"]);
  r = await modern(port, "tools/list");
  same("tools", r.last.result.tools.map((t) => t.name), ["add", "slow", "repeat", "greet"]);
  const add = r.last.result.tools[0];
  same("a schema", add.inputSchema.properties.a, { type: "integer", minimum: 0, maximum: 1000, description: "The first one.", "x-mcp-header": "First" });
  same("its results", [add.outputSchema.type, add.annotations.readOnlyHint, r.last.result.cacheScope !== undefined, r.last.result.ttlMs >= 0], ["object", true, true, true]);
  r = await modern(port, "tools/call", { name: "add", arguments: { a: 2, b: 3 } }, { "mcp-param-first": "2" });
  same("a call", [r.status, r.last.id, r.last.result.structuredContent, r.last.result.isError ?? false], [200, 7, { sum: 5 }, false]);
  r = await modern(port, "tools/call", { name: "add", arguments: { a: 2000, b: 3 } }, { "mcp-param-first": "2000" });
  same("arguments out of range", [r.status, r.last.result.isError, /wrong/.test(r.last.result.content[0].text)], [200, true, true]);

  // Headers that say something else than the body.
  for (const [what, headers] of [["no revision", { "mcp-protocol-version": "" }], ["another revision", { "mcp-protocol-version": "2025-11-25" }], ["another method", { "mcp-method": "tools/list" }],
    ["another name", { "mcp-name": "slow" }], ["another argument", { "mcp-param-first": "3" }], ["two names", { "mcp-name": ["add", "add"] }]]) {
    r = await modern(port, "tools/call", { name: "add", arguments: { a: 2, b: 3 } }, { "mcp-param-first": "2", ...headers });
    same(what, [r.status, r.last?.error?.code], [400, -32020]);
  }
  r = await modern(port, "tools/call", { name: "add", arguments: { a: 2, b: 3 } });
  same("an argument without its header", [r.status, r.last.error.code], [400, -32020]);
  const word = "schön ", coded = `=?base64?${Buffer.from(word).toString("base64")}?=`;
  r = await modern(port, "tools/call", { name: "repeat", arguments: { s: word, times: 2 } }, { "mcp-param-word": coded });
  same("a coded header", r.last.result?.content[0].text, word + word);
  r = await modern(port, "tools/call", { name: "repeat", arguments: { s: word, times: 2 } }, { "mcp-param-word": "=?base64?!!?=" });
  same("a header coded wrong", [r.status, r.last.error.code], [400, -32020]);

  // Who may ask, and how.
  same("another host", (await modern(port, "tools/list", {}, { host: "evil.example" })).status, 403);
  same("a name that points here", (await modern(port, "tools/list", {}, { host: `localhost:${port}` })).status, 200);
  same("a page of another site", (await modern(port, "tools/list", {}, { origin: "https://evil.example" })).status, 403);
  same("a page of this one", (await modern(port, "tools/list", {}, { origin: `http://127.0.0.1:${port}` })).status, 200);
  r = await post(port, "", {}, "GET");
  same("GET", [r.status, r.headers.allow], [405, "POST"]);
  same("DELETE", (await post(port, "", {}, "DELETE")).status, 405);
  same("another place", (await post(port, "{}", {}, "POST", "/other")).status, 404);
  same("a form", (await post(port, "{}", { "content-type": "text/plain" })).status, 415);
  same("a media type with more", (await modern(port, "tools/list", {}, { "content-type": "application/json; charset=utf-8" })).status, 200);
  r = await post(port, "{");
  same("no JSON", [r.status, r.last.error.code, r.last.id], [400, -32700, null]);
  r = await post(port, "[]");
  same("a list", [r.status, r.last.error.code], [400, -32600]);
  r = await post(port, { jsonrpc: "2.0", method: "notifications/initialized" });
  same("a notice", [r.status, r.text], [202, ""]);
  r = await modern(port, "tools/none");
  same("an unknown method", [r.status, r.last.error.code], [404, -32601]);
  r = await post(port, { jsonrpc: "2.0", id: 1, method: "tools/list", params: { _meta: { ...meta(), [P + "protocolVersion"]: "2099-01-01" } } }, { "mcp-protocol-version": "2099-01-01", "mcp-method": "tools/list" });
  same("a revision of the future", [r.status, r.last.error.code, r.last.error.data.supported.includes(NOW)], [400, -32022, true]);
  r = await modern(port, "resources/read", { uri: "test:///one" });
  same("a resource", r.last.result.contents[0].text, "eins");
  r = await modern(port, "resources/read", { uri: "test:///two" });
  same("no resource", [r.last.error.code], [-32602]);
  r = await modern(port, "prompts/get", { name: "ask", arguments: { name: "Eva" } });
  same("a prompt", r.last.result.messages[0].content.text, "Who is Eva?");

  // Asking the person.
  r = await modern(port, "tools/call", { name: "greet", arguments: {} });
  same("a client that cannot ask", [r.status, r.last.error.code], [400, -32021]);
  const can = { [P + "clientCapabilities"]: { elicitation: { form: {} } } };
  r = await modern(port, "tools/call", { name: "greet", arguments: {} }, {}, can);
  same("a question", [r.last.result.resultType, Object.keys(r.last.result.inputRequests), r.last.result.requestState], ["input_required", ["name"], "asked once"]);
  r = await modern(port, "tools/call", { name: "greet", arguments: {}, requestState: "asked once", inputResponses: { name: { action: "accept", content: { name: "Eva" } } } }, {}, can);
  same("the answer", r.last.result.content[0].text, "Good day, Eva (asked once)");

  // Progress, and a client that goes away.
  r = await modern(port, "tools/call", { name: "slow", arguments: { n: 5 } }, {}, { progressToken: "t" });
  same("progress", [r.headers["content-type"], r.all.length, r.all[4].params, r.last.result.content[0].text], ["text/event-stream", 6, { progressToken: "t", progress: 5, total: 5 }, "done"]);
  check("no buffers between", r.headers["x-accel-buffering"] === "no", r.headers);
  r = await modern(port, "tools/call", { name: "slow", arguments: { n: 5 } });
  same("without a token", [r.headers["content-type"], r.all.length], ["application/json", 1]);
  await new Promise((ok) => {
    const q = http.request({ port, host: "127.0.0.1", method: "POST", path: "/mcp", headers: { "content-type": "application/json", accept: "text/event-stream", "mcp-protocol-version": NOW, "mcp-method": "tools/call", "mcp-name": "slow" } },
      (r) => { r.once("data", () => { q.destroy(); ok(); }); });
    q.on("error", () => {});
    q.end(JSON.stringify({ jsonrpc: "2.0", id: 9, method: "tools/call", params: { name: "slow", arguments: { n: 2000 }, _meta: meta({ progressToken: 1 }) } }));
  });
  for (let i = 0; i < 100 && !p.err; i++) await new Promise((r) => setTimeout(r, 50));
  check("a call that nobody wants ends", /^stopped at \d{1,3}\n/.test(p.err), p.err);

  // Older revisions: there are no such headers, and no session.
  r = await post(port, { jsonrpc: "2.0", id: 1, method: "initialize", params: { protocolVersion: "2025-06-18", capabilities: {}, clientInfo: { name: "t", version: "1" } } });
  same("initialize", [r.status, r.last.result.protocolVersion, r.last.result.serverInfo.name], [200, "2025-06-18", "peer"]);
  r = await post(port, { jsonrpc: "2.0", id: 2, method: "tools/call", params: { name: "add", arguments: { a: 1, b: 1 } } }, { "mcp-protocol-version": "2025-06-18" });
  same("a call of an older client", [r.status, r.last.result.structuredContent, "resultType" in r.last.result], [200, { sum: 2 }, false]);
  p.kill();
}

if (parts.includes("stdio")) {
  const p = spawn(peer, ["stdio"]);
  let err = ""; p.stderr.on("data", (d) => (err += d));
  const got = new Map(), waits = new Map(), notes = [];
  readline.createInterface({ input: p.stdout }).on("line", (l) => {
    const m = JSON.parse(l);
    if (m.method) return notes.push(m);
    if (waits.has(m.id)) { waits.get(m.id)(m); waits.delete(m.id); } else got.set(m.id, m);
  });
  const answer = (id) => new Promise((r) => (got.has(id) ? r(got.get(id)) : waits.set(id, r)));
  const say = (m) => p.stdin.write((typeof m === "string" ? m : JSON.stringify({ jsonrpc: "2.0", ...m })) + "\n");
  say({ id: 1, method: "initialize", params: { protocolVersion: "1999-01-01", capabilities: {}, clientInfo: { name: "t", version: "1" } } });
  same("a revision that never was", (await answer(1)).result.protocolVersion, "2025-11-25");
  say({ method: "notifications/initialized" });
  // A slow call does not hold up a quick one.
  say({ id: "slow", method: "tools/call", params: { name: "slow", arguments: { n: 60 }, _meta: { progressToken: 5 } } });
  say({ id: 2, method: "tools/call", params: { name: "add", arguments: { a: 1, b: 2 } } });
  same("side by side", (await answer(2)).result.structuredContent, { sum: 3 });
  check("the slow one still works", !got.has("slow"), 0);
  same("and ends", (await answer("slow")).result.content[0].text, "done");
  same("with its progress", [notes.length, notes[0].params.progressToken], [60, 5]);
  say({ id: 3, method: "tools/call", params: { name: "slow", arguments: { n: 5000 } } });
  await new Promise((r) => setTimeout(r, 60));
  say({ method: "notifications/cancelled", params: { requestId: 3, reason: "enough" } });
  say({ id: 4, method: "ping" });
  same("ping", (await answer(4)).result, {});
  for (let i = 0; i < 100 && !err; i++) await new Promise((r) => setTimeout(r, 20));
  check("a call that was cancelled ends", /^stopped at \d{1,3}\n/.test(err), err);
  check("and is not answered", !got.has(3), got.get(3));
  say("nonsense");
  same("no JSON", (await answer(undefined)).error.code, -32700);
  got.delete(undefined);
  say('{"jsonrpc":"2.0","id":1.5,"method":"ping"}');
  same("a number that is not whole", (await answer(undefined)).error.code, -32600);
  // The largest text of a tool goes through whole.
  say({ id: 5, method: "tools/call", params: { name: "repeat", arguments: { s: "äö\n\u2028", times: 100000 } } });
  same("a long answer", (await answer(5)).result.content[0].text.length, 400000);
  const over = new Promise((r) => p.on("exit", r));
  say({ id: 6, method: "tools/call", params: { name: "slow", arguments: { n: 5000 } } });
  p.stdin.end();
  same("the end of the input ends it", await over, 0);
}

// Runs the client of `peer.vow` with these lines, and gives what it prints.
const ask = (args, lines) => new Promise((ok) => {
  const p = spawn(peer, args);
  let out = "", err = "";
  p.stdout.on("data", (d) => (out += d)); p.stderr.on("data", (d) => (err += d));
  p.on("close", (code) => ok({ out: out.trimEnd().split("\n"), err, code }));
  p.stdin.on("error", () => {});
  p.stdin.end(lines.map((l) => l + "\n").join(""));
});
const value = (line) => JSON.parse(line.slice(line.indexOf("{") < 0 ? line.indexOf("[") : Math.min(...["{", "["].map((c) => line.indexOf(c)).filter((i) => i >= 0))));

if (parts.includes("client")) {
  const { p, port } = await serve();
  let r = await ask(["ask", `http://127.0.0.1:${port}/mcp`], ["tools", 'tools/call {"name":"add","arguments":{"a":4,"b":5}}', 'tools/call {"name":"repeat","arguments":{"s":"ü ","times":2}}',
    'tools/call {"name":"none","arguments":{}}', 'resources/read {"uri":"test:///one"}', 'prompts/get {"name":"ask","arguments":{"name":"Eva"}}', "no/such"]);
  same("to itself", [r.code, r.err, r.out.length], [0, "", 8]);
  check("connected", r.out[0].startsWith("connected: " + NOW), r.out[0]);
  same("tools", value(r.out[1]).map((t) => t.name), ["add", "slow", "repeat", "greet"]);
  same("add", value(r.out[2]).structuredContent, { sum: 9 });
  same("repeat", value(r.out[3]).content[0].text, "ü ü ");
  check("no such tool", r.out[4].startsWith("tools/call: refused -32602"), r.out[4]);
  same("a resource", value(r.out[5]).contents[0].text, "eins");
  same("a prompt", value(r.out[6]).messages[0].content.text, "Who is Eva?");
  check("no such method", r.out[7].startsWith("no/such: refused -32601"), r.out[7]);
  // The arguments are in the headers without a list of the tools having been asked for.
  r = await ask(["ask", `http://127.0.0.1:${port}/mcp`], ['tools/call {"name":"add","arguments":{"a":4,"b":5}}']);
  same("a call at once", value(r.out[1]).structuredContent, { sum: 9 });
  p.kill();

  // A server of an older revision, with a session, whose answers are streams, and whose list comes in pages.
  const seen = [];
  const old = http.createServer((q, a) => {
    let body = "";
    q.on("data", (d) => (body += d)).on("end", () => {
      const m = body ? JSON.parse(body) : {};
      seen.push([q.method, m.method, q.headers["mcp-session-id"], q.headers["mcp-protocol-version"], q.headers.authorization, m.params?._meta]);
      const stream = (...all) => { a.writeHead(200, { "content-type": "text/event-stream" }); a.write(": hello\n\n"); for (const e of all) a.write(`event: message\r\nid: 1\r\ndata: ${JSON.stringify(e)}\r\n\r\n`); a.end(); };
      if (q.method === "DELETE") return a.writeHead(200).end();
      if (m.method === "initialize") { a.setHeader("mcp-session-id", "S1"); return stream({ jsonrpc: "2.0", id: m.id, result: { protocolVersion: "2025-06-18", capabilities: {}, serverInfo: { name: "old", version: "0" } } }); }
      if (q.headers["mcp-session-id"] !== "S1") return a.writeHead(400).end("Bad Request: No session");
      if (m.id === undefined) return a.writeHead(202).end();
      if (m.method === "tools/list") return stream({ jsonrpc: "2.0", id: m.id, result: m.params.cursor ? { tools: [{ name: "b", inputSchema: { type: "object" } }] } : { tools: [{ name: "a", inputSchema: { type: "object" } }], nextCursor: "2" } });
      if (m.method === "tools/call") return stream({ jsonrpc: "2.0", method: "notifications/progress", params: {} }, { jsonrpc: "2.0", id: 99, result: {} }, { jsonrpc: "2.0", id: m.id, result: { content: [{ type: "text", text: "yes" }] } });
      a.writeHead(200, { "content-type": "application/json" }).end(JSON.stringify({ jsonrpc: "2.0", id: m.id, error: { code: -5, message: "no" } }));
    });
  });
  await new Promise((r) => old.listen(0, "127.0.0.1", r));
  r = await ask(["ask", `http://127.0.0.1:${old.address().port}/mcp`], ["tools", 'tools/call {"name":"a","arguments":{}}', "other"]);
  check("an older server", r.out[0].startsWith("connected: 2025-06-18"), r.out);
  same("its pages", value(r.out[1]).map((t) => t.name), ["a", "b"]);
  same("its answer", value(r.out[2]).content[0].text, "yes");
  same("its error", r.out[3], "other: refused -5 no");
  same("what it saw", seen.map((s) => s.slice(0, 4)), [["POST", "server/discover", undefined, NOW], ["POST", "initialize", undefined, undefined], ["POST", "notifications/initialized", "S1", "2025-06-18"],
    ["POST", "tools/list", "S1", "2025-06-18"], ["POST", "tools/list", "S1", "2025-06-18"], ["POST", "tools/call", "S1", "2025-06-18"], ["POST", "other", "S1", "2025-06-18"], ["DELETE", null, "S1", "2025-06-18"]].map((x) => x.map((y) => y ?? undefined)));
  check("the key of the caller", seen.every((s) => s[4] === "Bearer x"), seen);
  old.close(); old.closeAllConnections();

  // A server whose list never ends, or ends when it is too large.
  for (const [what, size, most, last] of [["many pages", 1, 1000, 1100], ["large pages", 1000000, 68, 1100], ["large pages up to the last", 1000000, 68, 68]]) {
    let pages = 0;
    const endless = http.createServer((q, a) => {
      let body = "";
      q.on("data", (d) => (body += d)).on("end", () => {
        const m = body ? JSON.parse(body) : {};
        if (m.method !== "tools/list") return a.writeHead(200, { "content-type": "application/json" }).end(JSON.stringify({ jsonrpc: "2.0", id: m.id, result: { supportedVersions: [NOW], capabilities: {} } }));
        pages++;
        a.writeHead(200, { "content-type": "application/json" }).end(JSON.stringify({ jsonrpc: "2.0", id: m.id, result: { tools: [{ name: `t${pages}`, description: "x".repeat(size), inputSchema: { type: "object" } }], nextCursor: pages < last ? `${pages}` : undefined } }));
      });
    });
    await new Promise((r) => endless.listen(0, "127.0.0.1", r));
    r = await ask(["ask", `http://127.0.0.1:${endless.address().port}/mcp`], ["tools"]);
    check(`a list that is too long, ${what}`, r.code === 0 && r.out[1].startsWith("tools: lost") && most - 2 <= pages && pages <= most, `${pages} ${r.out.join(" ").slice(0, 200)} ${r.err}`);
    endless.close(); endless.closeAllConnections();
  }

  // Servers that break the protocol, over lines.
  const lines = async (answer, say) => {
    const s = net.createServer((c) => { readline.createInterface({ input: c }).on("line", (l) => answer(JSON.parse(l), c)); c.on("error", () => {}); });
    await new Promise((r) => s.listen(0, "127.0.0.1", r));
    const r = await ask(["lines", String(s.address().port)], say);
    s.close();
    return r;
  };
  const put = (c, m) => c.write(JSON.stringify({ jsonrpc: "2.0", ...m }) + "\n");
  const tool = (name, inputSchema) => ({ name, inputSchema });
  const text = (header, type = "string") => ({ type, "x-mcp-header": header });
  const wide = (n) => ({ type: "object", properties: Object.fromEntries(Array.from({ length: n }, (_, i) => [`p${i}`, text(`H${i}`)])) });
  r = await lines((m, c) => {
    if (m.method === "server/discover") { put(c, { method: "notifications/message", params: {} }); c.write("nonsense\n"); return put(c, { id: m.id, result: { supportedVersions: [NOW], capabilities: {} } }); }
    if (m.method === "tools/list") return put(c, { id: m.id, result: { tools: [
      tool("many", wide(100)), tool("too many", wide(20000)), tool("good", { type: "object", properties: { a: text("A"), b: { type: "object", properties: { c: text("C", "integer") } } } }), tool("twice", { type: "object", properties: { a: text("A"), b: text("a") } }),
      tool("space", { type: "object", properties: { a: text("A b") } }), tool("list", { type: "object", properties: { a: { type: "array", items: text("A") } } }), tool("number", { type: "object", properties: { a: text("A", "number") } })] } });
    if (m.method === "kind") return put(c, { id: m.id, result: { resultType: "surprise" } });
    if (m.method === "bare") return put(c, { id: m.id, result: 5 });
    c.end();
  }, ["tools", "kind", "bare", "bye", "never"]);
  same("tools whose headers cannot be", value(r.out[1]).map((t) => t.name), ["many", "good"]);
  check("a kind of result that nobody knows", r.out[2].startsWith("kind: refused -32603"), r.out);
  check("a result that is no object", r.out[3].startsWith("bare: refused -32603"), r.out);
  check("a server that goes", r.out[4].startsWith("bye: lost") && r.out.length === 5, r.out);
  r = await lines((m, c) => (m.method === "initialize" ? put(c, { id: m.id, result: { protocolVersion: "2024-11-05", capabilities: {} } }) : m.id !== undefined && put(c, { id: m.id, error: { code: -32601, message: "Method not found" } })), ["x"]);
  same("an old server over lines", [r.out[0].startsWith("connected: 2024-11-05"), r.out[1]], [true, "x: refused -32601 Method not found"]);
  r = await lines((m, c) => put(c, { id: m.id, error: { code: -32022, message: "too new", data: { supported: ["2027-01-01"] } } }), ["x"]);
  same("a server that speaks something else", r.out, ["refused -32022 too new"]);
}

// A program behind stdin and stdout: `call` waits for the answer to a request.
const program = (exe, args) => {
  const p = spawn(exe, args), waits = new Map();
  // Far from the numbers in the noise, whose answers can come late.
  let id = 1_000_000, last;
  p.notes = []; p.err = "";
  p.stderr.on("data", (d) => (p.err += d));
  p.over = new Promise((r) => p.on("exit", (code, signal) => r(code ?? signal)));
  readline.createInterface({ input: p.stdout }).on("line", (l) => { const m = JSON.parse(l); (waits.get(m.id) ?? ((m) => p.notes.push(m)))(m); waits.delete(m.id); });
  p.write = (s) => p.stdin.write(s);
  p.say = (m) => p.write(JSON.stringify({ jsonrpc: "2.0", ...m }) + "\n");
  p.call = (method, params) => new Promise((r) => { last = ++id; waits.set(last, r); p.say({ id: last, method, params }); });
  p.tool = async (name, args) => { const m = await p.call("tools/call", { name, arguments: args }); return m.error ? m : { text: m.result.content[0].text, failed: m.result.isError ?? false }; };
  p.last = () => last;
  return p;
};

if (parts.includes("tools")) {
  const dir = process.env.DIR;
  const put = (name, text) => fs.writeFileSync(`${dir}/${name}`, text);
  put("good.vow", 'fn double(n: i64) -> i64 where 0 <= n && n < 100 { n + n }\nproc test.four() -> Bool { double(2) == 4 }\nproc test.five() -> Bool { double(2) == 5 }\ntype P { p(x: i64) } derive (eq)\n');
  put("bad.vow", "fn double(n: i64) -> i64 where 0 <= n && n < 100 { n + n }\nfn no() -> i64 { double(100) }\n");
  put("ever.vow", "proc test.ever() -> Bool { loop (i: i64 = 0) -> Bool { if i < 0 { break(true) } else { continue(i) } } }\n");
  put("notes.txt", "unspoken\n");
  const v = program(process.env.VOW, ["mcp", dir, "--timeout", "20"]);
  let r = await v.call("initialize", { protocolVersion: "2025-06-18", capabilities: {}, clientInfo: { name: "t", version: "1" } });
  same("vow mcp", [r.result.protocolVersion, r.result.serverInfo.name, /guide/.test(r.result.instructions)], ["2025-06-18", "vow", true]);
  r = await v.call("server/discover", { _meta: meta() });
  same("of today", [r.result.supportedVersions, r.result.resultType, r.result.cacheScope], [[NOW], "complete", "public"]);
  r = await v.call("tools/list", { _meta: { ...meta(), [P + "protocolVersion"]: "2099-01-01" } });
  same("of the future", r.error.code, -32022);
  r = await v.call("tools/list");
  same("its tools", r.result.tools.map((t) => [t.name, t.annotations.readOnlyHint, t.inputSchema.required]), [["check", true, ["file"]], ["query", true, ["file"]], ["expand", true, ["file"]], ["guide", true, []], ["test", false, []]]);
  // All at once, as a client may do it.
  const [good, bad, at, all, library, more, list, code, tests, four] = await Promise.all([v.tool("check", { file: "good.vow" }), v.tool("check", { file: `${dir}/bad.vow` }), v.tool("query", { file: "good.vow", line: 2, column: 28 }),
    v.tool("query", { file: "good.vow" }), v.tool("query", { file: "std/vec.vow" }), v.tool("expand", { file: "good.vow" }), v.tool("guide"), v.tool("guide", { topics: ["E2035"] }), v.tool("test", { file: "good.vow" }), v.tool("test", { file: "good.vow", filter: "four" })]);
  check("check", !good.failed && good.text.startsWith("ok: "), good);
  check("check with errors", !bad.failed && /^bad\.vow:2:.*E2035/.test(bad.text), bad);
  check("query at a place", !at.failed && at.text.includes("fn double(n: i64) -> i64 where 0 <= n"), at);
  check("query a file", !all.failed && all.text.split("\n")[0] === "1: fn double(n: i64) -> i64 where 0 <= n && n < 100", all);
  check("query the library", !library.failed && library.text.includes("vec.push"), library.text.slice(0, 300));
  check("expand", !more.failed && more.text.includes("P.eq"), more);
  check("the parts of the guide", !list.failed && list.text.includes("vow guide proofs"), list);
  check("the code of an error", !code.failed && code.text.startsWith("## E2035"), code);
  check("test", !tests.failed && /1 passed, 1 failed/.test(tests.text), tests);
  check("one test", !four.failed && /1 passed, 0 failed/.test(four.text), four);
  for (const [name, args, why] of [["check", {}, "missing"], ["check", { file: 5 }, "text"], ["check", { file: "gone.vow" }, "cannot read"], ["check", { file: "notes.txt" }, "no .vow file"], ["check", { file: "../x.vow" }, ""],
    ["check", { file: process.platform === "win32" ? "C:/Windows/win.ini" : "/etc/passwd" }, "not in the directory"], ["check", { file: "--json" }, "cannot read"], ["query", { file: "good.vow", line: 0 }, "from 1"], ["guide", { topics: ["--list"] }, "no part"], ["test", { file: "good.vow", filter: "--watch" }, "No test has"], ["test", { filter: "-h" }, "No test has"], ["guide", { topics: ["nothing"] }, "nothing"], ["test", { name: "x" }, "no argument `name`"]]) {
    r = await v.tool(name, args);
    check(`wrong use of ${name}: ${JSON.stringify(args)}`, r.failed && r.text.includes(why) && !r.text.includes("unspoken"), r);
  }
  same("no such tool", (await v.tool("rm", {})).error.code, -32602);
  // A call that is cancelled is not answered, and what it started ends.
  v.say({ id: "ever", method: "tools/call", params: { name: "test", arguments: { file: "ever.vow", timeout: 5 } } });
  v.say({ id: "ever2", method: "tools/call", params: { name: "test", arguments: { file: "ever.vow" } } });
  await new Promise((r) => setTimeout(r, 1500));
  v.say({ method: "notifications/cancelled", params: { requestId: "ever2" } });
  const quick = Date.now();
  await v.tool("guide");
  check("others go on", Date.now() - quick < 5000, Date.now() - quick);
  same("no answer after a cancel", v.notes.filter((m) => m.id === "ever2"), []);
  v.write("{\n");
  await v.call("ping", {});
  same("no JSON", v.notes.filter((m) => m.error).map((m) => m.error.code), [-32700]);
  v.say({ id: "ever3", method: "tools/call", params: { name: "test", arguments: { file: "ever.vow" } } });
  await new Promise((r) => setTimeout(r, 300));
  v.stdin.end();
  same("the end of the input ends it", [await v.over, v.err], [0, ""]);
  const w = program(process.env.VOW, ["mcp", dir, "--timeout", "1"]);
  r = await w.tool("test", { file: "ever.vow" });
  check("a call that takes too long", r.failed && r.text.includes("was ended after 1 s"), r);
  w.stdin.end();
  same("and the server goes on", await w.over, 0);
  // Imports that lead out of the directory, by name, through a link, in a package and to one: none is read, and nobody hears whether it is there.
  for (const d of ["in/sub", "in/pack", "out", "above/inner"]) fs.mkdirSync(`${dir}/${d}`, { recursive: true });
  put("out/x.vow", "fn unspoken() -> i64 { true }\n");
  put("in/named.vow", 'import "../out/x.vow";\nproc test.a() -> Bool { true }\n');
  put("in/gone.vow", 'import "../out/gone.vow";\nproc test.a() -> Bool { true }\n');
  fs.symlinkSync(`${dir}/out/x.vow`, `${dir}/in/link.vow`);
  put("in/linked.vow", 'import "sub/deep.vow";\nproc test.a() -> Bool { true }\n');
  put("in/sub/deep.vow", 'import "../link.vow";\n');
  put("in/pack/vow.pkg", 'package inner\nversion 0.1.0\ndep out path "../../out"\n');
  put("out/vow.pkg", "package out\nversion 0.1.0\n");
  execFileSync(process.env.VOW, ["fetch"], { cwd: `${dir}/in/pack` });
  put("out/vow.pkg", "package out\nversion 0.1.0\nunspoken\n");
  put("in/pack/main.vow", 'import "pkg:out/x.vow";\nproc test.a() -> Bool { true }\n');
  put("in/fine.vow", 'import "std/vec.vow";\nimport "sub/../sub/fine.vow";\nproc test.a() -> Bool { four() == 4 }\n');
  put("in/sub/fine.vow", 'import "../../in/four.vow";\n');
  put("in/four.vow", "fn four() -> i64 { 4 }\n");
  const inside = program(process.env.VOW, ["mcp", `${dir}/in`]);
  for (const file of ["named.vow", "gone.vow", "linked.vow", "pack/main.vow"]) {
    for (const [name, args] of [["check", {}], ["expand", {}], ["test", {}], ["query", { line: 2 }]]) {
      r = await inside.tool(name, { file, ...args });
      check(`${name} of ${file}`, !/unspoken|No such/.test(r.text) && (name === "query" || r.text.includes("start `vow mcp` in a directory that has both")), r);
    }
  }
  r = await inside.tool("test", { file: "fine.vow" });
  check("imports in the directory", /1 passed, 0 failed/.test(r.text), r);
  inside.stdin.end();
  // The package around the directory has tests that are outside of it.
  put("above/vow.pkg", "package above\nversion 0.1.0\n");
  put("above/x.vow", "proc test.unspoken() -> Bool { true }\n");
  const inner = program(process.env.VOW, ["mcp", `${dir}/above/inner`]);
  r = await inner.tool("test", {});
  check("test of the package above", r.failed && !r.text.includes("unspoken") && r.text.includes("start `vow mcp`"), r);
  inner.stdin.end();
}

// Messages that are cut, changed and put together: the server answers each request that follows as if nothing had been.
if (parts.includes("noise")) {
  const { p, port } = await serve();
  const seeds = [{ jsonrpc: "2.0", id: 1, method: "tools/call", params: { name: "add", arguments: { a: 1, b: 2 }, _meta: meta({ progressToken: 3 }) } }, { jsonrpc: "2.0", id: "x", method: "initialize", params: { protocolVersion: "2025-06-18", capabilities: {} } },
    { jsonrpc: "2.0", id: 1, method: "tools/call", params: { name: "greet", arguments: {}, requestState: "s", inputResponses: { name: { action: "accept", content: { name: "Eva" } } }, _meta: meta({ [P + "clientCapabilities"]: { elicitation: { form: {} } } }) } },
    { jsonrpc: "2.0", id: 2, method: "resources/read", params: { uri: "test:///one" } }, { jsonrpc: "2.0", method: "notifications/cancelled", params: { requestId: 1 } }, { jsonrpc: "2.0", id: 2, method: "prompts/get", params: { name: "ask", arguments: { name: "E" } } }].map((m) => JSON.stringify(m));
  let state = Number(process.env.SEED ?? 1);
  const rnd = (n) => { state = (state * 1103515245 + 12345) & 0x7fffffff; return (state >>> 8) % n; };
  const values = ["null", "-1", "1e999", "[]", "{}", '""', '"\\ud800"', "9223372036854775808", "true", "[[[[[[[[", '{"":{"":[]}}', "\u0000"];
  const bent = () => {
    let s = seeds[rnd(seeds.length)];
    for (let n = 1 + rnd(3); n > 0; n--) {
      const at = rnd(s.length + 1), k = rnd(6);
      if (k === 0) s = s.slice(0, at);
      else if (k === 1) s = s.slice(0, at) + s.slice(at + 1 + rnd(8));
      else if (k === 2) s = s.slice(0, at) + String.fromCharCode(rnd(128)) + s.slice(at);
      else if (k === 3) s = s.slice(0, at) + seeds[rnd(seeds.length)].slice(rnd(40));
      else { const all = [...s.matchAll(/:("[^"]*"|\d+|\{\})/g)], m = all[rnd(all.length)]; if (m) s = s.slice(0, m.index + 1) + values[rnd(values.length)] + s.slice(m.index + m[0].length); }
    }
    return s;
  };
  const lines = program(peer, ["stdio"]);
  const until = Date.now() + Number(process.env.NOISE_MS ?? 3000);
  // A connection that was closed keeps its port for half a minute, and macOS has 16,384 of them. So the messages go over twenty connections that stay
  // open, and at most 2000 go over one of their own.
  const kept = new http.Agent({ keepAlive: true, maxSockets: 20 });
  let sent = 0, opened = 0, alone = 0;
  const connect = kept.createConnection;
  kept.createConnection = function (...all) { opened++; return connect.apply(this, all); };
  const agent = () => (alone < 2000 && rnd(10) === 0 ? (alone++, false) : kept);
  // What a failure says: is it the ports of this machine, or a server that takes no connections?
  const state_of = async (e) => {
    await new Promise((r) => setTimeout(r, 1000));
    const again = await modern(port, "tools/list").then((r) => `answered with ${r.status}`, (e) => `failed: ${e.message}`);
    return `${e.message} after ${opened + alone} connections (${opened} of them to be kept) and ${sent} messages; the server ${(p.exitCode ?? p.signalCode) === null ? "runs" : `ended with ${p.exitCode ?? p.signalCode}`}, and a new connection a second later ${again}; ${p.err}`;
  };
  try { while (Date.now() < until) {
    const batch = Array.from({ length: 20 }, bent);
    sent += 2 * batch.length;
    for (const s of batch) lines.write(s.replaceAll("\n", " ") + "\n");
    const answers = await Promise.all(batch.map((s) => post(port, s, { "mcp-protocol-version": NOW, "mcp-method": "tools/call", "mcp-name": "add", "mcp-param-first": "1" }, "POST", "/mcp", agent())));
    const odd = answers.find((r) => ![200, 202, 400, 404].includes(r.status));
    if (odd) { check("a status", false, [odd.status, batch]); break; }
    const [a, b] = await Promise.all([modern(port, "tools/call", { name: "add", arguments: { a: 2, b: 3 } }, { "mcp-param-first": "2" }, {}, kept), lines.call("ping", {})]);
    if (a.last?.result?.structuredContent?.sum !== 5 || !b.result) { check("the next request", false, [a.text, b, batch]); break; }
  } } catch (e) { check("a connection", false, await state_of(e)); }
  kept.destroy();
  same("after the noise", [p.exitCode, lines.exitCode, p.err, lines.err], [null, null, "", ""]);
  // Streams of events, for the client: whatever comes, it ends with a result or an error.
  const events = `event: message\nid: 1\ndata: ${JSON.stringify({ jsonrpc: "2.0", id: 1, result: { resultType: "complete", supportedVersions: [NOW], capabilities: {} } })}\n\n: x\r\n\r\ndata: {\ndata: }\n\n`;
  const server = http.createServer((q, a) => { q.resume(); q.on("end", () => {
    let s = events;
    for (let n = 1 + rnd(4); n > 0; n--) { const at = rnd(s.length), k = rnd(3); s = k === 0 ? s.slice(0, at) : k === 1 ? s.slice(0, at) + "\r\n:{}"[rnd(5)] + s.slice(at) : s.slice(at) + s.slice(0, at); }
    a.writeHead(rnd(8) ? 200 : 404, { "content-type": rnd(4) ? "text/event-stream" : "application/json" }).end(s);
  }); });
  await new Promise((r) => server.listen(0, "127.0.0.1", r));
  let odd = 0, asked = 0;
  for (const end = Date.now() + Number(process.env.NOISE_MS ?? 3000) / 3; Date.now() < end; asked += 8)
    for (const r of await Promise.all(Array.from({ length: 8 }, () => ask(["ask", `http://127.0.0.1:${server.address().port}/`], ["tools"])))) if (r.code !== 0 || r.err || !/^(connected|refused|error)/.test(r.out[0])) { odd++; check("a client", false, r); }
  same("clients that heard noise", odd, 0);
  server.close(); server.closeAllConnections(); p.kill(); lines.stdin.end();
  console.log(`${sent} messages, ${opened + alone} connections, ${asked} clients`);
}

console.log(`${parts}: ${checks} checks, ${wrong} wrong`);
process.exit(wrong ? 1 : 0);
