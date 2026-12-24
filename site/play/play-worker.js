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
let proofs = null; // the pack of the library's proofs, once it is there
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
  if (proofs) useProofs();
  for (const [key, { name, reason }] of refused) ask({ op: "refuse", key, name, reason });
  if (panics) ask({ op: "panics", name: panics });
}

function useProofs() {
  give(proofs);
  instance.exports.proofs();
  const problem = JSON.parse(text(ANSWER));
  opened = null;
  if (problem) {
    proofs = null;
    console.error(`play-worker.js: ${problem}; the library is checked here instead`);
  }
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

/** Gives the instance the program of `request`, and has it checked. False when a newer request made this one void. */
async function checked(request) {
  const { files, root, careful } = request;
  const program = JSON.stringify([root, files]);
  let since = performance.now(), signed = since;
  for (;;) {
    if (opened !== program) {
      ask({ op: "open", files, root });
      opened = program;
    }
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
  check: (r) => guarded(async () => ((await checked(r)) ? ask({ op: "check" }) : null), (found) => failed(found, r.files, r.root)),
  build: (r) => guarded(async () => {
    await checked(r);
    const said = ask({ op: "build", page: r.page, vectors: r.vectors, pages: r.pages });
    const wasm = said.ok ? bytes(MODULE).slice() : null;
    return { ...said, wasm };
  }, (found) => ({ ...failed(found, r.files, r.root), wasm: null })),
  hover: (r) => guarded(async () => ((await checked(r)) ? ask({ op: "hover", at: r.at }) : null), () => null),
  complete: (r) => guarded(() => {
    // The text is being typed, so it need not be checked to the end.
    const program = JSON.stringify([r.root, r.files]);
    if (opened !== program) ask({ op: "open", files: r.files, root: r.root });
    opened = program;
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

async function start({ wasm, pack, refused: known = [], panics: name = null }) {
  try {
    panics = name;
    for (const [key, why] of known) refused.set(key, why);
    // The proofs only make it faster: without them everything still is checked.
    const coming = unpacked(pack).catch((error) => { console.error(`play-worker.js: no proofs of the library: ${error.message}`); return null; });
    const response = load(wasm);
    const typed = (await response).headers.get("content-type")?.startsWith("application/wasm");
    module = typed && WebAssembly.compileStreaming ? await WebAssembly.compileStreaming(response) : await WebAssembly.compile(await (await response).arrayBuffer());
    proofs = await coming;
    fresh();
    post({ ready: true });
  } catch (error) {
    post({ ready: false, error: String(error?.message ?? error) });
    throw error;
  }
}

if (node) node.on("message", receive);
else globalThis.onmessage = ({ data }) => receive(data);
