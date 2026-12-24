/**
 * vow-threads.js: runs the threads of a WebAssembly module, for vow.js, which loads this file when a module has any.
 * There is nothing in it for programs that load modules.
 *
 * Every thread is an instance of the module in a worker (vow-worker.js); all share one memory. The thread that
 * loaded the module, called the keeper here, has an instance too, for `app.exports`, and must not sleep, because the others
 * need it: it starts workers, calls the functions that the program imports, and is the only one that writes output.
 * Its event loop does all that; while the program runs on this thread and waits for a lock, `cannot` does.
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
 * Deno cannot end a worker that sleeps, and a program may start and end many times. So the threads that sleep then are woken
 * and leave the program: `answer`, 32-bit words that only a worker and the keeper use, has at 1 the address in the memory
 * of what it sleeps for there. All else for which it sleeps is in `common`, and the first word of `answer`.
 *
 * Messages to a worker: first `start`, then `{ thread, argument }`, once, or `{ call, args, main }`, any number.
 * `{ leave }` ends it.
 * From it: `{ output }`, `{ thread, argument }` starts one, `{ ask, args }` calls an import, whose result goes to
 * the memory `answer` of the worker, `{ result }` of a call, and `{ over }` when the program has ended.
 *
 * This file goes into every page with threads that `vow build --target web` makes. You may use, copy and
 * change it for any purpose, without conditions: web/LICENSE.
 * SPDX-License-Identifier: 0BSD
 */

export function gather({ module, layout, put, processors, state, ended, VowAbort }) {
  const { base, initial, maximum } = layout;
  const [OVER, THREADS, LOCK, HEAD, TAIL, TOLD, CLOSED, LENGTH] = [0, 1, 2, 3, 4, 5, 6, 7], WHY = 64, RING = 1 << 16, FIRST = WHY + (1 << 14);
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
    // After another thread made the memory larger, this one may still see the old size.
    if (base + end > memory.buffer.byteLength) memory.grow(0);
    return memory.buffer;
  };

  let given; // what vow.js has only when there is an instance
  const all = new Set(), idle = []; // workers
  const calls = new Set(); // workers with a call that has not returned
  let running = null; // resolve and reject of `main`
  let writing = false; // this thread holds LOCK
  let closing = Promise.resolve();

  // ----- Output -----

  /** Writes what is in the ring. */
  function drain() {
    Atomics.store(common, TOLD, 0);
    const head = Atomics.load(common, HEAD), pieces = [];
    let tail = common[TAIL];
    if (tail === head) return;
    const take = (n) => {
      const from = tail & (RING - 1), out = new Uint8Array(n), first = Math.min(n, RING - from);
      out.set(ring.subarray(from, from + first));
      out.set(ring.subarray(0, n - first), first);
      tail = (tail + ((n + 3) & ~3)) | 0;
      return out;
    };
    while (tail !== head) {
      const word = new DataView(take(4).buffer).getUint32(0, true);
      pieces.push([word & 3, take(word >>> 2)]);
    }
    Atomics.store(common, TAIL, tail);
    Atomics.notify(common, TAIL);
    for (const [stream, bytes] of pieces) put(stream, bytes);
  }

  /** Calls `f`, which writes, while nobody else does. */
  function write(f) {
    if (writing) return f(); // `output` called the program
    while (Atomics.compareExchange(common, LOCK, 0, 1) !== 0) go();
    writing = true;
    try {
      drain();
      return f();
    } finally {
      writing = false;
      if (!state.over && Atomics.exchange(common, LOCK, 0) === 2) Atomics.notify(common, LOCK, 1);
    }
  }

  /** What to do while this thread waits for a lock: who has it may be waiting for room in the ring, or may have ended the program. */
  function go() {
    if (state.over) throw state.over.error;
    if (Atomics.load(common, OVER) !== 0) throw end(...why());
    drain();
  }

  // ----- The end -----

  /** Ends the program: `error` is why, and `result` what `main` returned, if it did. */
  function end(error, result) {
    if (state.over) return state.over.error;
    state.over = { error };
    try {
      // No other text begins, and one that has begun is written to its end.
      while (!writing && Atomics.load(common, CLOSED) === 0 && Atomics.compareExchange(common, LOCK, 0, 1) !== 0) drain();
      drain();
    } catch (e) {
      result = undefined;
      error = state.over.error = e;
    }
    Atomics.store(common, CLOSED, 1);
    const workers = [...all], waiting = [...calls].map((w) => w.call);
    all.clear();
    calls.clear();
    idle.length = 0;
    // Bun and Deno do not end a worker that is in a loop of WebAssembly before the process ends, so nobody waits for that.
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
    while (Atomics.load(common, OVER) === 1); // it is writing that
    const text = new TextDecoder().decode(new Uint8Array(common.buffer, WHY, common[LENGTH]).slice());
    const { main, abort, noThread: none, name, message, stack } = JSON.parse(text);
    if (main !== undefined) return [new Error("`main` has returned"), BigInt(main)];
    if (abort !== undefined) return [new VowAbort(Number(abort))];
    if (none) return [noThread("there is no room for another thread")];
    const error = new (name === "RuntimeError" ? WebAssembly.RuntimeError : name === "RangeError" ? RangeError : Error)(message);
    if (stack) error.stack = stack;
    return [error];
  }

  // ----- Workers -----

  /** Calls an import for a worker that sleeps until it has the result. */
  function answer({ answer: to }, { ask, args }) {
    drain(); // so that what was printed before the call is there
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
    if (!file) return set(1, given.system(...args));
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
        const at = Atomics.load(self.answer, 1) >>> 0;
        Atomics.notify(new Int32Array(buffer(at + 4 - base)), at >>> 2);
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
      w.send({ call: name, args, main });
    });
  }

  processors = Math.max(1, Math.trunc(processors ?? globalThis.navigator?.hardwareConcurrency ?? 1) || 1);
  state.end = (error) => end(error);
  state.run = (name, args) => run(name, args, false);
  return {
    base, buffer, write,
    at: (addr, len) => new Uint8Array(buffer(addr + len), base + addr, len),
    ready: (more) => { given = more; },
    main: () => run("main", [], true),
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
