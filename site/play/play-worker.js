/**
 * play-worker.js: the worker that holds the compiler for play.js, which starts it. Not to be loaded by anything else.
 *
 * A request is `{ id, op, .. }`, its answer `{ id, value }`; while a long one is under way, `{ alive }` comes between. The programs of `check`, `build`, `hover` and `complete` are
 * checked in slices of a few milliseconds, between which this worker looks for messages: a newer `check` ends an
 * older one, and what needs no program (`paint`, `format`, `expand`) goes ahead of all.
 *
 * The module can end in the middle: its recursion is on the stack of the engine, which is much smaller than the one
 * that `vow` makes for itself, and a panic of the compiler is a trap. The instance is thrown away then, as nobody knows
 * what state it is in, and a new one starts. What was being checked is remembered, and is never checked
 * again; it has a diagnostic that says so, and the rest of the program is checked as before.
 *
 * You may use, copy and change this file for any purpose, without conditions: web/LICENSE.
 * SPDX-License-Identifier: 0BSD
 */

const node = globalThis.process?.getBuiltinModule?.("node:worker_threads").parentPort;
const post = (message, move = []) => (node ?? globalThis).postMessage(message, move);

const SLICE = 8, SIGN = 500; // milliseconds: between two looks for messages, and between two signs of life
const PLENTY = 384 << 20; // an instance whose memory is larger is replaced when there is nothing to do
const ANSWER = 0, MODULE = 1, BLAMED = 2, NAME = 3, SAID = 4;
const encoder = new TextEncoder(), decoder = new TextDecoder();

let module; // the compiled WebAssembly.Module
let directory; // where the packs of the library's proofs are, a URL that ends with "/"
const packs = new Map(); // the packs that were wanted, by name: a promise of the bytes, null when there are none
let instance;
let opened = null; // the program that the instance has, as text
let panics = null; // for the tests: the name of a declaration at which the compiler fails
/** What is not to be checked: its key -> { name, reason }. */
const refused = new Map();

// ----- The module -----

const text = (which) => decoder.decode(bytes(which));
/** One of the texts that the module shares. */
function bytes(which) {
  const [at, length] = new Uint32Array(instance.exports.memory.buffer, instance.exports.shared(), 10).subarray(2 * which);
  return new Uint8Array(instance.exports.memory.buffer, at, length);
}

function give(data) {
  const at = instance.exports.reserve(data.length);
  new Uint8Array(instance.exports.memory.buffer, at, data.length).set(data);
}

/** Does a request of the module (crates/play/src/abi.rs). */
function ask(request) {
  give(encoder.encode(JSON.stringify(request)));
  instance.exports.request();
  return JSON.parse(text(ANSWER));
}

function fresh() {
  opened = null;
  instance = new WebAssembly.Instance(module, {});
  instance.exports.start();
  for (const bytes of had) useProofs(bytes);
  for (const [key, { name, reason }] of refused) ask({ op: "refuse", key, name, reason });
  if (panics) ask({ op: "panics", name: panics });
}

const had = new Set(); // the packs that every instance gets
function useProofs(bytes) {
  give(bytes);
  instance.exports.proofs();
  return JSON.parse(text(ANSWER));
}

/** Gets the packs `names`. They only make it faster: without them the library is checked here. */
async function bring(names) {
  await Promise.all(names.map(async (name) => {
    if (!packs.has(name)) packs.set(name, unpacked(`${directory}${name}.proofs`).catch((error) => {
      console.error(`play-worker.js: no proofs of ${name}: ${error.message}`);
      return null;
    }));
    const bytes = await packs.get(name);
    if (!bytes || had.has(bytes)) return;
    const problem = useProofs(bytes);
    if (problem) {
      packs.set(name, null);
      console.error(`play-worker.js: ${name}.proofs: ${problem}; what it is for is checked here instead`);
    } else had.add(bytes);
  }));
}

/** Why the instance ended with `error`, what it was checking, and what a panic said. Starts another one. */
function autopsy(error) {
  const found = { reason: "panic", said: "", key: "", name: "" };
  try {
    [found.said, found.key, found.name] = [text(SAID), text(BLAMED), text(NAME)];
  } catch { /* the memory says nothing */ }
  // V8 and JavaScriptCore say the first, Firefox the second.
  if (/call stack|too much recursion/i.test(error?.message)) found.reason = "deep";
  else console.error("play-worker.js: the compiler ended:", found.said || error);
  if (found.key) {
    if (refused.size >= 200) refused.clear();
    refused.set(found.key, { name: found.name, reason: found.reason });
  }
  fresh();
  return found;
}

/** What is said about a program when the instance ended somewhere else than in the check of a declaration. */
function failed({ reason, said }, files, root) {
  const [code, message] = reason === "deep"
    ? ["E2026", "this program is nested too deeply for the stack of this browser; `vow check` has a larger one"]
    : ["E2099", `internal error: the compiler failed${said ? `: ${said.split("\n").pop()}` : ""}`];
  return {
    ok: false,
    diagnostics: [{
      code, message, file: root, from: 0, to: 0, line: 1, col: 1, goal: null, facts: [], counterexample: null, notes: [],
      text: `${root}: error[${code}]: ${message}\n`,
    }],
    declarations: 0, own: 0, laws: [], axioms: [], hash: null,
  };
}

// ----- What there is to do -----

const queue = [];
let current = null, awake = false;

/** Lets the messages that are waiting come in. */
const breath = (() => {
  if (typeof setImmediate === "function") return () => new Promise((go) => setImmediate(go));
  const { port1, port2 } = new MessageChannel(), waiting = [];
  port1.onmessage = () => waiting.shift()();
  return () => new Promise((go) => { waiting.push(go); port2.postMessage(0); });
})();

/** Gives the instance the program of `request`, and what is known about the library's modules in it. */
async function open({ files, root }) {
  const program = JSON.stringify([root, files]);
  if (opened === program) return;
  ask({ op: "open", files, root });
  opened = program;
  instance.exports.step(); // loads it
  await bring(ask({ op: "wants" }));
}

/** Has the program of `request` checked. False when a newer request made this one void. */
async function checked(request) {
  const { careful } = request;
  let since = performance.now(), signed = since;
  for (;;) {
    await open(request);
    if (request.void) return false;
    if (careful) {
      // Something took too long, and this says before each declaration which one it is.
      instance.exports.next();
      post({ next: [text(BLAMED), text(NAME)] });
      await breath();
    }
    try {
      if (instance.exports.step() === 0) return true;
    } catch (error) {
      const found = autopsy(error);
      if (!found.key) throw Object.assign(new Error("the instance ended"), { found });
    }
    if (performance.now() - since > SLICE) {
      await breath();
      if (request.void) return false;
      since = performance.now();
      if (since - signed > SIGN) {
        signed = since;
        post({ alive: true });
      }
    }
  }
}

/** Runs `f`, which is told what went wrong when the instance ends in it. */
async function guarded(f, otherwise) {
  try {
    return await f();
  } catch (error) {
    if (error.found) return otherwise(error.found);
    if (error instanceof WebAssembly.RuntimeError || error instanceof RangeError || /recursion/.test(error?.message)) return otherwise(autopsy(error));
    throw error;
  }
}

const noText = (found) => ({ ...failed(found, {}, "main.vow"), text: null });

/** These need no program, and are done as soon as they come. */
const AT_ONCE = {
  paint: ({ text }) => guarded(() => ask({ op: "paint", text }), () => []),
  format: ({ text }) => guarded(() => ask({ op: "format", text }), noText),
  expand: ({ files, root }) => guarded(() => ask({ op: "expand", files, root }), noText),
};

const IN_TURN = {
  check: (r) => guarded(async () => {
    if (!(await checked(r))) return null;
    const said = ask({ op: "check" });
    // It is only shown, so if it cannot be told the answer is as good as before.
    said.proved = r.proved ? await guarded(() => ask({ op: "proved" }), () => null) : null;
    return said;
  }, (found) => ({ ...failed(found, r.files, r.root), proved: null })),
  build: (r) => guarded(async () => {
    await checked(r);
    const said = ask({ op: "build", page: r.page, vectors: r.vectors, pages: r.pages });
    const wasm = said.ok ? bytes(MODULE).slice() : null;
    return { ...said, wasm };
  }, (found) => ({ ...failed(found, r.files, r.root), wasm: null })),
  hover: (r) => guarded(async () => ((await checked(r)) ? ask({ op: "hover", at: r.at }) : null), () => null),
  complete: (r) => guarded(async () => {
    // The text is being typed, so it need not be checked to the end.
    await open(r);
    return ask({ op: "complete", at: r.at });
  }, () => null),
};

async function answer(request, f) {
  try {
    const value = await f(request);
    post({ id: request.id, value }, value?.wasm ? [value.wasm.buffer] : []);
  } catch (error) {
    post({ id: request.id, error: String(error?.stack ?? error) });
  }
}

async function work() {
  if (awake) return;
  awake = true;
  while ((current = queue.shift())) await answer(current, IN_TURN[current.op]);
  awake = false;
  if (instance.exports.memory.buffer.byteLength > PLENTY) fresh();
}

let ready;
async function receive(message) {
  if (message.op === "start") {
    ready = start(message);
    return;
  }
  if (message.op === "check") {
    // The text that is there now is the only one that counts.
    for (const old of [current, ...queue]) if (old?.op === "check") old.void = true;
    for (let i = queue.length; i-- > 0;) if (queue[i].void) post({ id: queue.splice(i, 1)[0].id, value: null });
  }
  if (message.op in AT_ONCE) {
    await ready;
    await answer(message, AT_ONCE[message.op]);
  } else {
    queue.push(message);
    await ready;
    work();
  }
}

// ----- The start -----

async function load(url) {
  if (node && url.startsWith("file:")) {
    const fs = process.getBuiltinModule("node:fs/promises");
    return new Response(await fs.readFile(new URL(url)), { headers: { "content-type": "application/wasm" } });
  }
  const response = await fetch(url);
  if (!response.ok) throw new Error(`cannot load ${url}: HTTP ${response.status}`);
  return response;
}

/** The pack is compressed in its file, because not every server would do it. */
async function unpacked(url) {
  const { body } = await load(url);
  return new Uint8Array(await new Response(body.pipeThrough(new DecompressionStream("gzip"))).arrayBuffer());
}

async function start({ wasm, proofs, refused: known = [], panics: name = null }) {
  try {
    [directory, panics] = [proofs, name];
    for (const [key, why] of known) refused.set(key, why);
    const response = load(wasm);
    const typed = (await response).headers.get("content-type")?.startsWith("application/wasm");
    module = typed && WebAssembly.compileStreaming ? await WebAssembly.compileStreaming(response) : await WebAssembly.compile(await (await response).arrayBuffer());
    fresh();
    post({ ready: true });
    // Nobody asked for this, but with it the first answer comes sooner.
    queue.push({ id: 0, op: "check", files: { "main.vow": "" }, root: "main.vow" });
    work();
  } catch (error) {
    post({ ready: false, error: String(error?.message ?? error) });
    throw error;
  }
}

if (node) node.on("message", receive);
else globalThis.onmessage = ({ data }) => receive(data);
