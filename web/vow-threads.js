/**
 * vow-threads.js: runs the threads of a WebAssembly module, for vow.js, which loads this file when a module has any.
 * There is nothing in it for programs that load modules.
 *
 * Every thread is an instance of the module in a worker (vow-worker.js); all share one memory. The thread that
 * loaded the module, called the keeper here, has an instance too, for `app.exports`, and must not sleep, because the others
 * need it: it starts workers, calls the functions that the program imports, and is the only one that writes output.
 * Its event loop does all that. While the program runs on this thread and waits for a lock, `cannot` makes room in the
 * ring; but the program has then stopped somewhere inside its own memory management, so `cannot` runs no code of
 * the page, which could call the program: what it took out of the ring is written later.
 *
 * What they share besides the memory of the program is `common`, 32-bit words for atomic instructions:
 *   OVER    1 when a worker has ended the program, and 2 when it has written why: LENGTH bytes of JSON at WHY
 *   THREADS the number of threads that were started
 *   LOCK    held by who writes output, for a whole text: 0 free, 1 held, 2 held and somebody sleeps for it
 *   CLOSED  1 when it is held for ever: the program is over, and no thread is to go on
 *   HEAD    how many bytes were ever put into the ring, which has RING bytes and ends `common`;
 *   TAIL    and how many were taken out of it
 *   TOLD    1 when the keeper was told that there is something in the ring
 * The ring has pieces of output: a word with the length * 4 + the stream, and the bytes up to a multiple of 4.
 *
 * Who ends the program takes LOCK for ever, so that nothing is written after that, and what was being written is whole.
 * A thread that is thrown out of the middle of a text still has LOCK, and it knows that: the program is over then. An
 * engine can also end a worker without a word. So the keeper does not wait for a thread that does nothing for
 * PATIENCE milliseconds.
 * Deno cannot end a worker that sleeps, and a program may start and end many times. So the threads that sleep then are woken
 * and leave the program: `answer`, 32-bit words that only a worker and the keeper use, has at 1 the address in the memory
 * of what it sleeps for there. All else for which it sleeps is in `common`, and the first word of `answer`.
 *
 * Messages to a worker: first `start`, then `{ thread, argument }`, once, or `{ call, args, main, limit }`, any number.
 * `{ leave }` ends it.
 * From it: `{ output }`, `{ thread, argument }` starts one, `{ ask, args }` calls an import, whose result goes to
 * the memory `answer` of the worker, `{ result }` of a call, and `{ over }` when the program has ended.
 *
 * vow-net.js has the sockets of Node, Bun and Deno.
 *
 * This file goes into every page with threads that `vow build --target web` makes. You may use, copy and
 * change it for any purpose, without conditions: web/LICENSE.
 * SPDX-License-Identifier: 0BSD
 */

export function gather({ module, layout, put, processors, state, ended, patience: limit, impatient, VowAbort, named }) {
  const { base, initial, maximum } = layout;
  const [OVER, THREADS, LOCK, HEAD, TAIL, TOLD, CLOSED, LENGTH] = [0, 1, 2, 3, 4, 5, 6, 7], GROW_LOCK = 16, WHY = 64, RING = 1 << 16, FIRST = WHY + (1 << 14);
  const fail = (msg) => { throw new Error(`vow.js: ${msg}`); };
  if (globalThis.crossOriginIsolated === false || typeof SharedArrayBuffer === "undefined") {
    fail("this program uses threads, and they share memory, which the browser does not allow on this page. The server has to send the page "
      + "with the headers `Cross-Origin-Opener-Policy: same-origin` and `Cross-Origin-Embedder-Policy: require-corp`, "
      + "over https or from localhost (docs/WEB.md of Vow, \"Threads\")");
  }
  const common = new Int32Array(new SharedArrayBuffer(FIRST + RING)), ring = new Uint8Array(common.buffer, FIRST);
  // The memory takes addresses for all that it may grow to, and there are not that many on every machine.
  let memory;
  for (let most = maximum; ; most = Math.max(initial, most >> 1)) {
    try { memory = new WebAssembly.Memory({ initial, maximum: most, shared: true }); break; } catch (error) {
      if (most === initial) throw error;
    }
  }
  /** The memory, at least up to `end`, an address of the program, if it is that large. */
  const buffer = (end) => {
    if (base + end > memory.buffer.byteLength) refresh();
    return memory.buffer;
  };
  /**
   * After another thread made the memory larger, this one may still see the old size. The lock is the one with which
   * the program makes it larger, and is held only while one `memory.grow` runs: see crates/backend/src/wasmpar.rs. When
   * the program is over, the thread that has it may be gone.
   */
  function refresh() {
    const words = new Int32Array(memory.buffer), waits = patience(() => 0);
    while (Atomics.compareExchange(words, GROW_LOCK, 0, 1) !== 0) {
      if ((state.over || Atomics.load(common, OVER) !== 0) && !waits()) return;
    }
    try { memory.grow(0); } finally { if (Atomics.exchange(words, GROW_LOCK, 0) === 2) Atomics.notify(words, GROW_LOCK, 1); }
  }

  let given; // what vow.js has only when there is an instance
  const all = new Set(), idle = []; // workers
  const calls = new Set(); // workers with a call that has not returned
  let running = null; // resolve and reject of `main`
  let held = false; // this thread holds LOCK
  const PATIENCE = 2000;
  /** A function that says whether to go on waiting: until `seen` has given the same for too long. */
  const patience = (seen) => {
    let last = seen(), from = performance.now();
    return () => {
      const now = seen();
      if (now !== last) { last = now; from = performance.now(); }
      return performance.now() - from < PATIENCE;
    };
  };
  let closing = Promise.resolve();

  // ----- Output -----

  const pieces = []; // [stream, bytes] that were taken out of the ring and not written yet
  let later = false; // `deliver` will be called

  /** Takes what is in the ring out of it. No code of the page runs. */
  function take() {
    Atomics.store(common, TOLD, 0);
    const head = Atomics.load(common, HEAD);
    let tail = common[TAIL];
    if (tail === head) return;
    const found = [];
    const cut = (n) => {
      const from = tail & (RING - 1), out = new Uint8Array(n), first = Math.min(n, RING - from);
      out.set(ring.subarray(from, from + first));
      out.set(ring.subarray(0, n - first), first);
      tail = (tail + ((n + 3) & ~3)) | 0;
      return out;
    };
    while (tail !== head) {
      const word = new DataView(cut(4).buffer).getUint32(0, true);
      found.push([word & 3, cut(word >>> 2)]);
    }
    // All or nothing: this thread, too, may have run out of stack.
    pieces.push(...found);
    Atomics.store(common, TAIL, tail);
    Atomics.notify(common, TAIL);
  }

  /** Writes the pieces. `output` may call the program, which may write and so come here again: the order stays. */
  function deliver() {
    while (pieces.length > 0) put(...pieces.shift());
  }

  /** Writes what is in the ring. */
  function drain() {
    take();
    deliver();
  }

  /** Calls `f`, which writes, while nobody else does. */
  function write(f) {
    if (held) { // `output` called the program
      deliver();
      return f();
    }
    while (Atomics.compareExchange(common, LOCK, 0, 1) !== 0) go();
    held = true;
    try {
      drain();
      return f();
    } finally {
      if (!state.over) {
        const before = Atomics.exchange(common, LOCK, 0);
        held = false;
        if (before === 2) Atomics.notify(common, LOCK, 1);
      }
    }
  }

  /**
   * What to do while this thread waits for a lock: who has it may be waiting for room in the ring, or may have ended
   * the program. The program is on the stack, so nothing of the page may run before the wait is over.
   */
  function go() {
    if (state.over) throw state.over.error;
    if (Atomics.load(common, OVER) !== 0) throw end(...why());
    take();
    if (pieces.length > 0 && !later) {
      later = true;
      queueMicrotask(() => {
        later = false;
        try { deliver(); } catch (error) { fault(error); }
      });
    }
  }

  // ----- The end -----

  /** Ends the program: `error` is why, and `result` what `main` returned, if it did. */
  function end(error, result) {
    if (state.over) return state.over.error;
    state.over = { error, returned: result !== undefined };
    try {
      // No other text begins, and one that has begun is written to its end.
      const waits = patience(() => Atomics.load(common, HEAD));
      while (!held && Atomics.load(common, CLOSED) === 0 && Atomics.compareExchange(common, LOCK, 0, 1) !== 0 && waits()) drain();
      drain();
    } catch (e) {
      result = undefined;
      error = state.over.error = e;
      state.over.returned = false;
    }
    Atomics.store(common, CLOSED, 1);
    const workers = [...all], waiting = [...calls].map((w) => w.call);
    all.clear();
    given?.system?.over?.();
    calls.clear();
    idle.length = 0;
    // A thread that computes ends itself: the module calls `tick` now and then. Bun and Deno could not end it.
    let late;
    const time = new Promise((resolve) => { late = setTimeout(resolve, 1000); });
    const wake = () => { for (const w of workers) w.wake(); };
    wake();
    // Again after that, for a thread that was about to sleep.
    closing = Promise.race([Promise.all(workers.map((w) => w.terminate())), time]).then(() => { clearTimeout(late); wake(); });
    const main = running;
    running = null;
    if (main) closing.then(() => (result === undefined ? main.reject(error) : main.resolve(result)));
    for (const call of waiting) call.reject(error);
    return error;
  }

  /** Ends the program for something that happened while the event loop ran, not a call from outside. */
  function fault(error, result) {
    if (state.over) return;
    const heard = running || calls.size > 0;
    end(error, result);
    if (heard) return;
    if (ended) ended(error); else console.error(error);
  }
  const noThread = (message) => Object.assign(new Error(message), { name: "VowNoThread" });

  /** Why a worker has ended the program: an error, and the result of `main` if it has returned. */
  function why() {
    const waits = patience(() => 0);
    while (Atomics.load(common, OVER) === 1) { // it is writing that
      if (!waits()) return [new Error("vow.js: a thread has ended the program and was ended itself before it could say why")];
    }
    const text = new TextDecoder().decode(new Uint8Array(common.buffer, WHY, common[LENGTH]).slice());
    const { main, abort, noThread: none, patience: over, name, message, stack } = JSON.parse(text);
    if (main !== undefined) return [new Error("`main` has returned"), BigInt(main)];
    if (abort !== undefined) return [new VowAbort(abort.code, { reason: abort.message })];
    if (over !== undefined) return [impatient(over)];
    if (none) return [noThread("there is no room for another thread")];
    const error = new (name === "RuntimeError" ? WebAssembly.RuntimeError : name === "RangeError" ? RangeError : Error)(message);
    if (name === "InternalError") error.name = name;
    if (stack) error.stack = stack;
    return [named(error)];
  }

  // ----- Workers -----

  /** Calls an import for a worker that sleeps until it has the result. */
  function answer({ answer: to }, { ask, args }) {
    drain(); // so that what was printed before the call is there
    if (state.over) return; // `output` has ended it
    const set = (done, value) => {
      if (typeof value === "number") new Float64Array(to.buffer, 8)[0] = value;
      else if (value !== undefined) new BigInt64Array(to.buffer, 8)[0] = value;
      Atomics.store(to, 0, done);
      Atomics.notify(to, 0);
    };
    if (ask !== "sys") {
      const value = given.functions[ask].f(...args);
      return set(typeof value === "number" ? 4 : 1, value);
    }
    // A read or a write that may wait for something outside: the worker does it itself.
    const file = args[0] <= 1n ? given.system.waits(args[1]) : null;
    if (!file) {
      const result = given.system.asked(...args);
      if (result instanceof Promise) result.then((value) => set(5, value), fault); else set(1, result);
      return;
    }
    set(file.kind === "stdin" ? 2 : 3, BigInt(file.fd ?? 0));
  }

  function worker() {
    // Also in Bun and Deno: Deno's own `Worker` keeps the process when it is ended while it sleeps.
    const node = globalThis.process?.getBuiltinModule?.("node:worker_threads");
    // Node's stack for a worker is smaller than that of a native thread unless it is told otherwise; only what is used
    // of it takes memory. The others do not let us choose.
    const w = node
      ? new node.Worker(new URL("./vow-worker.js", import.meta.url), { resourceLimits: { stackSizeMb: 32 } })
      : new Worker(new URL("./vow-worker.js", import.meta.url), { type: "module", name: "vow" });
    const self = {
      answer: new Int32Array(new SharedArrayBuffer(16)),
      call: null,
      // The process does not go on because of a worker, but because of a call that has not returned.
      hold: (yes) => (yes ? w.ref?.() : w.unref?.()),
      send: (message) => w.postMessage(message),
      // Bun does not end when one of its workers was terminated while it was in a loop, but does not wait for one that was
      // not. So there a worker is asked to leave, and does that when it is not in one.
      terminate: () => {
        if (!globalThis.Bun) return w.terminate();
        self.send({ leave: true });
        return new Promise((resolve) => { w.on("exit", resolve); });
      },
      wake: () => {
        const at = Atomics.load(self.answer, 1) >>> 0, words = new Int32Array(buffer(at + 4 - base));
        if (at >>> 2 < words.length) Atomics.notify(words, at >>> 2);
        Atomics.notify(self.answer, 0);
        for (const word of [LOCK, TAIL, CLOSED]) Atomics.notify(common, word);
      },
    };
    const hear = (m) => {
      if (state.over) return;
      try {
        if (m.output) drain();
        else if (m.ask !== undefined) answer(self, m);
        else if (m.thread !== undefined) thread(m.thread, m.argument);
        else if (m.over) fault(...why());
        else {
          drain();
          const { resolve } = self.call;
          self.call = null;
          calls.delete(self);
          idle.push(self);
          self.hold(false);
          resolve(m.result);
        }
      } catch (error) { fault(error); }
    };
    const broken = (error) => fault(new Error(`vow.js: a worker did not start: ${error?.message || "its script vow-worker.js cannot be loaded"}`, { cause: error }));
    if (node) {
      w.on("message", hear);
      w.on("error", broken);
    } else {
      w.onmessage = (e) => hear(e.data);
      w.onerror = (e) => { e.preventDefault?.(); broken(e); };
    }
    all.add(self);
    self.hold(false);
    self.send({ start: {
      module, memory, base, common, answer: self.answer, secrets: given.secrets, processors,
      functions: given.functions.map(({ module: from, name }) => [from, name]), origin: performance.timeOrigin,
    } });
    return self;
  }

  function thread(number, argument) { worker().send({ thread: number, argument }); }

  /** Calls an export in a worker of its own. */
  function run(name, args, main) {
    return new Promise((resolve, reject) => {
      let w;
      try { w = idle.pop() ?? worker(); } catch (error) { throw end(error); }
      w.hold(true);
      if (main) running = { resolve, reject };
      else { w.call = { resolve, reject }; calls.add(w); }
      w.send({ call: name, args, main, limit });
    });
  }

  processors = Math.max(1, Math.trunc(processors ?? globalThis.navigator?.hardwareConcurrency ?? 1) || 1);
  state.end = (error) => end(named(error));
  state.run = (name, args) => run(name, args, false);
  return {
    base, buffer, write,
    at: (addr, len) => new Uint8Array(buffer(addr + len), base + addr, len),
    ready: (more) => { given = more; },
    main: () => run("main", [], true),
    runs: () => running !== null,
    stop: () => { end(new Error("the program was stopped")); return closing; },
    spawn: (argument) => {
      const number = Atomics.add(common, THREADS, 1) + 1;
      thread(number, argument);
      return number;
    },
    // What the module imports for its threads. `cannot`: see crates/backend/src/wasmpar.rs.
    imports: {
      memory, sleeps: 0, processors, sleeping: () => {},
      cannot: (what) => {
        if (what === 2) throw noThread("there is no room for another thread");
        if (what === 1) {
          throw new Error("vow.js: the program waits for another thread here, which must not happen on the thread that loaded it: "
            + "call the export with `await app.call(name, ..)`, and `main` with `await app.main()`");
        }
        go();
      },
    },
  };
}
