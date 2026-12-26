/**
 * vow-worker.js: one thread of a program, in a worker that vow-threads.js started, which describes what the two
 * say to each other. Not to be loaded by anything else.
 *
 * This file goes into every page with threads that `vow build --target web` makes. You may use, copy and
 * change it for any purpose, without conditions: web/LICENSE.
 * SPDX-License-Identifier: 0BSD
 */

import { aborted, systemCalls } from "./vow.js";

{
  const [OVER, THREADS, LOCK, HEAD, TAIL, TOLD, CLOSED, LENGTH] = [0, 1, 2, 3, 4, 5, 6, 7], GROW_LOCK = 16, WHY = 64, RING = 1 << 16, FIRST = WHY + (1 << 14);
  const node = globalThis.process?.getBuiltinModule?.("node:worker_threads").parentPort;
  const post = (message) => (node ?? globalThis).postMessage(message);
  let common, ring, answer, memory, base, instance;
  let held = false; // this thread holds LOCK
  let growing = null; // the words of the memory while this thread holds GROW_LOCK

  /**
   * Calls `f` while no thread makes the memory larger, with the lock that the program takes to do it (`GROW_LOCK` in
   * crates/backend/src/wasmpar.rs, and what its values mean).
   */
  const still = (f) => {
    const words = new Int32Array(memory.buffer);
    if (Atomics.compareExchange(words, GROW_LOCK, 0, 1) !== 0) {
      while (Atomics.exchange(words, GROW_LOCK, 2) !== 0) {
        stay();
        Atomics.wait(words, GROW_LOCK, 2, 10); // nobody wakes this thread when the program ends
      }
    }
    growing = words;
    const result = f(); // `attempt` gives the lock back when this throws
    grown();
    return result;
  };
  const grown = () => {
    const words = growing, before = Atomics.exchange(words, GROW_LOCK, 0);
    growing = null;
    if (before === 2) Atomics.notify(words, GROW_LOCK, 1);
  };
  /** The memory, at least up to `end`, an address of the program, if it is that large. */
  const buffer = (end) => {
    // After another thread made the memory larger, this one may still see the old size.
    if (base + end > memory.buffer.byteLength) still(() => memory.grow(0));
    return memory.buffer;
  };
  const bytesAt = (addr, len) => new Uint8Array(buffer(addr + len), base + addr, len);

  /** Thrown in a thread when the program is over: nothing in a program catches it. */
  const OVER_NOW = Symbol("over");
  /** Thrown in a thread that ends the program, with the reason. */
  class End { constructor(why) { this.why = why; } }
  /** Before this thread sleeps, and now and then while it computes. Whoever ends the program wakes it, and it comes here again. */
  const stay = () => { if (Atomics.load(common, CLOSED) !== 0) throw OVER_NOW; };

  let limit; // how many milliseconds this thread may compute without waiting, if there is a limit
  let since = null; // since when it does; null after it has waited, until this file is asked for anything again
  const tick = () => {
    stay();
    since ??= performance.now();
    if (limit !== undefined && performance.now() - since > limit) throw new End({ patience: limit });
  };

  // ----- Output -----

  const tell = () => { if (Atomics.exchange(common, TOLD, 1) === 0) post({ output: true }); };
  // Nothing is called between the instruction that takes the lock or gives it back and `held`, so nothing is thrown there.
  const lock = () => {
    if (Atomics.compareExchange(common, LOCK, 0, 1) !== 0) {
      while (Atomics.exchange(common, LOCK, 2) !== 0) {
        stay();
        Atomics.wait(common, LOCK, 2);
      }
    }
    held = true;
  };
  const unlock = () => {
    const before = Atomics.exchange(common, LOCK, 0);
    held = false;
    if (before === 2) Atomics.notify(common, LOCK, 1);
  };

  /**
   * Writes `bytes`, with nothing of other threads in between. The recursion of the program may be so deep that a call
   * in here has no room on the stack. That ends the program, and `finish` sees to the lock.
   */
  function print(stream, bytes) {
    lock();
    for (let from = 0; from < bytes.length;) {
      const head = common[HEAD], tail = Atomics.load(common, TAIL), room = RING - ((head - tail) | 0) - 4;
      if (room <= 0) {
        tell();
        stay();
        Atomics.wait(common, TAIL, tail);
        continue;
      }
      const part = bytes.subarray(from, from + Math.min(room, bytes.length - from));
      const word = (part.length << 2) | stream;
      put(head, new Uint8Array([word, word >> 8, word >> 16, word >> 24]));
      put(head + 4, part);
      Atomics.store(common, HEAD, (head + 4 + ((part.length + 3) & ~3)) | 0);
      from += part.length;
    }
    unlock();
    tell();
  }
  function put(at, bytes) {
    const from = at & (RING - 1), first = Math.min(bytes.length, RING - from);
    ring.set(bytes.subarray(0, first), from);
    ring.set(bytes.subarray(first), 0);
  }

  // ----- The end -----

  /**
   * Ends the program; only the first thread to do so says why. It is called where the stack of the program is gone, and
   * writes the reason before anybody waits for it, so there is nothing in it that could stop midway.
   */
  function finish(why) {
    const text = new TextEncoder().encode(JSON.stringify(why));
    if (Atomics.compareExchange(common, OVER, 0, 1) !== 0) {
      if (held) unlock(); // the first one waits for it
      return;
    }
    new Uint8Array(common.buffer, WHY).set(text);
    common[LENGTH] = text.length;
    Atomics.store(common, OVER, 2);
    if (!held) lock(); // for ever, after what is being written
    Atomics.store(common, CLOSED, 1);
    post({ over: true });
  }

  /** Calls `f`, and ends the program if that throws anything. */
  function attempt(f) {
    try {
      try { f(); } catch (error) {
        if (growing) grown();
        if (error === OVER_NOW) throw error;
        const cut = (s, n) => String(s ?? "").slice(0, n); // there are 16 KiB for it
        finish(error instanceof End ? error.why : { name: cut(error?.name, 100), message: cut(error?.message ?? error, 500), stack: cut(error?.stack, 1500) });
      }
    } catch (error) {
      if (error !== OVER_NOW) throw error;
    }
  }

  // ----- What the module imports -----

  /**
   * Has the thread that loaded the program do something. The first word of `answer` is then 1 with a result that is
   * an integer, or none, 5 with an integer for which it had to wait, 4 with an `f64`, and 2 or 3 when this thread has to do it itself, with the
   * standard input or with the file whose number is the result.
   */
  function ask(what, args) {
    const from = performance.now();
    since ??= from;
    Atomics.store(answer, 0, 0);
    post({ ask: what, args });
    while (Atomics.load(answer, 0) === 0) {
      stay();
      Atomics.wait(answer, 0, 0);
    }
    // What the other thread does counts for at most 10 ms, as in vow.js. An operation that waits is a new beginning.
    const done = answer[0];
    if (done === 2 || done === 3 || done === 5) since = null; else since += Math.max(0, performance.now() - from - 10);
    tick();
    return done;
  }
  const word = () => new BigInt64Array(answer.buffer, 8)[0], float = () => new Float64Array(answer.buffer, 8)[0];

  function start(m) {
    ({ common, answer, memory, base } = m);
    ring = new Uint8Array(common.buffer, FIRST);
    const here = systemCalls({
      memory: buffer, base, origin: m.origin,
      nap: (ms) => {
        const slept = Atomics.wait(common, CLOSED, 0, ms) === "timed-out";
        since = null;
        return slept;
      },
    });
    const HERE = new Set([228n, 230n, 318n]); // clocks, waiting and random bytes need nobody else
    const env = Object.assign(Object.create(null), {
      vow: {
        ...m.secrets,
        memory, sleeps: 1, processors: m.processors,
        cannot: () => { throw new End({ noThread: true }); },
        sleeping: (at) => {
          Atomics.store(answer, 1, at);
          since = null;
          stay();
        },
        print_i64: (v) => print(1, new TextEncoder().encode(`${v}\n`)),
        print_bytes: (addr, len) => print(1, bytesAt(addr >>> 0, len >>> 0)),
        tick,
        abort: (given) => { throw new End({ abort: aborted(given, bytesAt) }); },
        sys: (number, ...operands) => {
          const own = HERE.has(number), done = own ? 0 : ask("sys", [number, ...operands]);
          return own ? here(number, ...operands) : done === 1 || done === 5 ? word()
            : here.on(done === 2 ? { kind: "stdin" } : { kind: "file", fd: Number(word()) }, number, operands[1], operands[2]);
        },
      },
      wasi: {
        "thread-spawn": (argument) => {
          const number = Atomics.add(common, THREADS, 1) + 1;
          post({ thread: number, argument });
          return number;
        },
      },
    });
    m.functions.forEach(([from, name], k) => {
      (env[from] ??= Object.create(null))[name] = (...args) => (ask(k, args) === 4 ? float() : word());
    });
    // In Bun an instance that is made while the memory becomes larger may never know the new size.
    instance = still(() => new WebAssembly.Instance(m.module, env));
  }

  function hear(m) {
    attempt(() => {
      if (m.leave) process.exit(0);
      if (common) stay();
      if (m.start) start(m.start);
      else if (m.thread !== undefined) instance.exports.wasi_thread_start(m.thread, m.argument);
      else {
        limit = m.limit;
        since = null;
        const result = instance.exports[m.call](...m.args);
        if (m.main) throw new End({ main: String(result) });
        post({ result });
      }
    });
  }
  if (node) node.on("message", hear); else globalThis.onmessage = (e) => hear(e.data);
}
