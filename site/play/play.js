/**
 * play.js: the compiler and both checkers of Vow in a page or in Node 22, without a server. No dependencies.
 *
 *   import { startPlay } from "./play.js";
 *   const play = startPlay();
 *   const said = await play.check("proc main() -> i64 { 0 }");       // { ok, diagnostics, hash, .. }
 *   if (said) show(said);                                            // null: a newer check took its place
 *   const ran = await play.run(text, { onOutput: (text) => log(text) });  // { code, output, ms, .. }
 *
 * `files` is the text of one file, `main.vow`, or an object with the text of each file by its name, such as
 * `{ "main.vow": "import \"lib/x.vow\"; ..", "lib/x.vow": ".." }`. The program starts with `main.vow`, or
 * with the first file when there is none with that name. Places in a text are units of UTF-16, as in every
 * string of JavaScript. README.md beside this file describes every answer, and play.d.ts its type.
 *
 * The compiler is in one worker, and every program that runs in another, which is stopped when its time is
 * over. This file only passes on what they say; it starts a worker again when it has ended or does not answer.
 * The threads of a program are workers that the page starts itself, see `inPage`.
 *
 * You may use, copy and change this file for any purpose, without conditions: web/LICENSE.
 * SPDX-License-Identifier: 0BSD
 */

const threads = globalThis.process?.getBuiltinModule?.("node:worker_threads");

/** A worker, the same in a page and in Node. */
function startWorker(url, { message, error }) {
  if (threads) {
    const w = new threads.Worker(new URL(url));
    w.on("message", message);
    w.on("error", error);
    return { post: (m) => w.postMessage(m), stop: () => w.terminate(), idle: (is) => (is ? w.unref() : w.ref()) };
  }
  const w = new Worker(url, { type: "module" });
  w.onmessage = ({ data }) => message(data);
  w.onerror = (e) => { e.preventDefault?.(); error(new Error(e.message || `cannot load ${url}`)); };
  return { post: (m) => w.postMessage(m), stop: () => w.terminate(), idle: () => {} };
}

function program(files) {
  const all = typeof files === "string" ? { "main.vow": files } : files;
  const names = Object.keys(all ?? {});
  if (names.length === 0) throw new TypeError("play.js: expected a text or an object with the text of each file by its name");
  for (const name of names) if (typeof all[name] !== "string") throw new TypeError(`play.js: the text of ${name} is not a string`);
  return { files: { ...all }, root: names.includes("main.vow") ? "main.vow" : names[0] };
}

/**
 * Starts the compiler.
 *   base      where the files that `build.py` wrote are: a URL that ends with "/". The directory of this file.
 *   patience  seconds that a declaration may take to check, more or less. After that the compiler is started again,
 *             and the declaration is refused.
 */
export function startPlay({ base = new URL("./", import.meta.url), patience = 20 } = {}) {
  const at = (name) => new URL(name, new URL(base, globalThis.location?.href ?? import.meta.url)).href;

  // ----- The compiler -----

  const START = 120; // seconds that the start may take
  const asked = new Map(); // id -> { message, resolve, reject, tries, slow }
  let id = 0, worker = null, up = false, timer = null, over = null;
  const refused = []; // what took too long: [key, { name, reason }]
  let next = null; // the declaration that a careful worker is about to check
  let isReady, isNot;
  const ready = new Promise((yes, no) => { isReady = yes; isNot = no; });
  ready.catch(() => {}); // who does not ask learns it from the first request

  /** Something was heard of the worker, or it has something new to do. */
  const watch = () => {
    clearTimeout(timer);
    worker?.idle(up && asked.size === 0);
    if (!up || asked.size > 0) timer = setTimeout(late, (up ? patience : START) * 1000);
  };

  function begin() {
    const mine = startWorker(at("play-worker.js"), {
      message: (m) => { if (worker === mine) heard(m); },
      error: (e) => { if (worker === mine) ended(e); },
    });
    [worker, up, next] = [mine, false, null];
    mine.post({ op: "start", wasm: at("vow.wasm"), proofs: at("proofs/"), refused });
    watch();
  }

  /** It cannot go on: `error` is the answer to everything. */
  function end(error) {
    over ??= error;
    clearTimeout(timer);
    worker.stop();
    isNot(over);
    for (const r of asked.values()) r.reject(over);
    asked.clear();
  }

  function heard(m) {
    if (m.ready === false) return end(new Error(`play.js: ${m.error}`));
    if (m.ready) {
      up = true;
      isReady();
    } else if (m.next) next = m.next;
    else if (m.id) {
      const r = asked.get(m.id);
      asked.delete(m.id);
      if (m.error) r?.reject(new Error(`play.js: ${m.error}`));
      else r?.resolve(m.value);
    }
    watch();
  }

  /** The worker is gone or of no use. What it was asked is asked again, but not for ever; `blamed`: something will be different. */
  function again(blamed) {
    worker.stop();
    begin();
    for (const [n, r] of asked) {
      if ((blamed ? ++r.slow > 20 : ++r.tries > 3)) {
        asked.delete(n);
        r.reject(new Error("play.js: the compiler did not get to an answer"));
      } else worker.post(r.message);
    }
    watch();
  }

  function late() {
    if (!up) return end(new Error(`play.js: the compiler did not start within ${START} seconds`));
    const blamed = !!next?.[0];
    if (blamed) refused.push([next[0], { name: next[1], reason: "long" }]);
    for (const r of asked.values()) r.message.careful = true;
    again(blamed);
  }

  function ended(error) {
    if (!up) return end(new Error(`play.js: the compiler did not start: ${error?.message ?? error}`));
    console.error("play.js: the worker of the compiler ended:", error);
    again(false);
  }

  function ask(message) {
    if (over) return Promise.reject(over);
    return new Promise((resolve, reject) => {
      message.id = ++id;
      asked.set(id, { message, resolve, reject, tries: 0, slow: 0 });
      worker.post(message);
      watch();
    });
  }

  let newest = 0; // the last `check`
  /** `proved`: whether the answer tells what was proved, for which the program's own declarations are looked at once more. */
  async function check(files, { proved = true } = {}) {
    const mine = ++newest, start = performance.now();
    const said = await ask({ op: "check", ...program(files), proved });
    return said && mine === newest ? { ...said, ms: performance.now() - start } : null;
  }

  /** `page`: with the exports of a page instead of `main`. `megabytes`: the most memory it may take, null for all. */
  async function build(files, { page = false, megabytes = 1024, vectors = true } = {}) {
    const start = performance.now();
    const said = await ask({ op: "build", ...program(files), page, vectors, pages: megabytes === null ? null : Math.max(1, Math.min(65536, Math.floor(megabytes * 16))) });
    return { ...said, size: said.wasm?.length ?? 0, ms: performance.now() - start };
  }

  // ----- Running programs -----

  let spare = null; // a worker that is started and has nothing to run yet
  const runner = () => {
    const mine = { heard: () => {}, failed: () => {} };
    mine.worker = startWorker(at("play-run.js"), { message: (m) => mine.heard(m), error: (e) => mine.failed(e) });
    mine.worker.idle(true);
    return mine;
  };
  /**
   * The same for a program with threads, without a worker between them and the page: its `main` runs in a worker anyway, and the thread that
   * starts the workers does nothing that takes long. In a Firefox that a WebDriver watches, `new Worker` in a worker may never return: until the
   * new worker is registered for the debugger the old one sleeps, on a condition variable on which the new one sleeps too, and only one
   * of the two is woken (`WaitForIsDebuggerRegistered` in its dom/workers/WorkerPrivate.h). The thread of a page does not wait there.
   */
  const inPage = () => {
    const mine = { heard: () => {}, failed: () => {} };
    let end = null, stopped = false;
    mine.worker = {
      post: (m) => {
        // Each message comes on its own, as from a worker: what `onOutput` throws is the page's, and does not end the program.
        const post = (said) => queueMicrotask(() => mine.heard(said));
        import(at("play-run.js")).then(({ runProgram }) => { if (!stopped) end = runProgram(m, post); }).catch((e) => mine.failed(e));
      },
      stop: () => { stopped = true; end?.(); },
      idle: () => {},
    };
    return mine;
  };
  // A page may have threads. Node has them in every worker.
  const isolated = globalThis.crossOriginIsolated === true && !threads;
  const running = new Set();

  async function run(files, { input = "", args = [], env = {}, onOutput = () => {}, seconds = 10, most = 1 << 20, megabytes, vectors, signal } = {}) {
    const start = performance.now();
    const { wasm, ...said } = await build(files, { megabytes, vectors });
    const result = { ...said, code: 125, output: "", errors: "", stopped: null };
    if (!wasm) return { ...result, ms: performance.now() - start };
    const built = performance.now();
    // A module that the engine refuses goes on as it is: what runs it says why.
    const module = isolated ? await WebAssembly.compile(wasm).catch(() => wasm) : wasm;
    let mine;
    if (module !== wasm && WebAssembly.Module.customSections(module, "vow.threads").length > 0) mine = inPage();
    else {
      mine = spare ?? runner();
      spare = null;
    }
    running.add(mine);
    mine.worker.idle(false);
    const end = await new Promise((resolve) => {
      let length = 0, limit = setTimeout(() => stop({ code: 126, errors: "the program could not be started in time\n" }), START * 1000);
      const stop = (why) => { clearTimeout(limit); resolve(why); };
      mine.stop = () => stop({ stopped: "stopped" });
      signal?.addEventListener("abort", mine.stop, { once: true });
      if (signal?.aborted || over) mine.stop();
      mine.failed = (e) => stop({ code: 126, errors: `${e.message}\n` });
      mine.heard = (m) => {
        if (m.end) return stop(m.end);
        if (m.began) {
          // The time that a worker takes to start is not that of the program.
          clearTimeout(limit);
          limit = setTimeout(() => stop({ stopped: "time" }), seconds * 1000);
          return;
        }
        const room = most - length, text = m.text.length > room ? m.text.slice(0, room) : m.text;
        length += text.length;
        result[m.stream === 2 ? "errors" : "output"] += text;
        if (text) onOutput(text, m.stream);
        if (length >= most) stop({ stopped: "output" });
      };
      mine.worker.post({ wasm: module, input, args, env });
    });
    signal?.removeEventListener("abort", mine.stop);
    mine.heard = mine.failed = () => {};
    mine.worker.stop();
    running.delete(mine);
    if (!over) spare ??= runner();
    const now = performance.now();
    return {
      ...result, code: end.stopped ? null : end.code, errors: result.errors + (end.errors ?? ""), stopped: end.stopped ?? null, compiled: built - start, ran: now - built, ms: now - start,
    };
  }

  async function runPage(files, element, { effects, imports, failed } = {}) {
    const { wasm, ...said } = await build(files, { page: true });
    if (!wasm) return { ...said, stop() {} };
    const { mount } = await import(at("vow-ui.js"));
    const page = await mount(element, wasm, { effects, imports, failed });
    return { ...said, stop: () => page.stop() };
  }

  begin();
  ready.then(() => { if (!over) spare ??= runner(); }, () => {});

  return {
    ready,
    check,
    build,
    run,
    runPage,
    format: (text) => ask({ op: "format", text: String(text) }),
    expand: (files) => ask({ op: "expand", ...program(files) }),
    hover: (files, offset) => ask({ op: "hover", ...program(files), at: offset }),
    complete: (files, offset) => ask({ op: "complete", ...program(files), at: offset }),
    paint: (text) => ask({ op: "paint", text: String(text) }),
    stop() {
      end(new Error("play.js: it was stopped"));
      spare?.worker.stop();
      spare = null;
      for (const r of running) r.stop();
    },
  };
}
