/**
 * vow-worker.js: one thread of a program, in a worker that vow-threads.js started, which describes what the two
 * say to each other. Not to be loaded by anything else.
 *
 * This file goes into every page with threads that `vow build --target web` makes. You may use, copy and
 * change it for any purpose, without conditions: web/LICENSE.
 * SPDX-License-Identifier: 0BSD
 */

import { systemCalls } from "./vow.js";

{
  const [OVER, THREADS, LOCK, HEAD, TAIL, TOLD, CLOSED, LENGTH] = [0, 1, 2, 3, 4, 5, 6, 7], WHY = 64, RING = 1 << 16, FIRST = WHY + (1 << 14);
  const node = globalThis.process?.getBuiltinModule?.("node:worker_threads").parentPort;
  const post = (message) => (node ?? globalThis).postMessage(message);
  let common, ring, answer, memory, base, instance;

  const bytesAt = (addr, len) => {
    // After another thread made the memory larger, this one may still see the old size.
    if (base + addr + len > memory.buffer.byteLength) memory.grow(0);
    return new Uint8Array(memory.buffer, base + addr, len);
  };

  /** Thrown in a thread when the program is over: nothing in a program catches it. */
  const OVER_NOW = Symbol("over");
  /** Before this thread sleeps. Whoever ends the program wakes it, and it comes here again. */
  const stay = () => { if (Atomics.load(common, CLOSED) !== 0) throw OVER_NOW; };

  // ----- Output -----

  const tell = () => { if (Atomics.exchange(common, TOLD, 1) === 0) post({ output: true }); };
  const lock = () => {
    if (Atomics.compareExchange(common, LOCK, 0, 1) === 0) return;
    while (Atomics.exchange(common, LOCK, 2) !== 0) {
      stay();
      Atomics.wait(common, LOCK, 2);
    }
  };
  const unlock = () => { if (Atomics.exchange(common, LOCK, 0) === 2) Atomics.notify(common, LOCK, 1); };

  /** Writes `bytes`, with nothing of other threads in between. */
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

  /** Ends the program, and this thread. Only the first one to do so says why. */
  function finish(why) {
    if (Atomics.compareExchange(common, OVER, 0, 1) === 0) {
      const text = new TextEncoder().encode(JSON.stringify(why));
      new Uint8Array(common.buffer, WHY).set(text);
      common[LENGTH] = text.length;
      Atomics.store(common, OVER, 2);
      lock(); // for ever, after what is being written
      Atomics.store(common, CLOSED, 1);
      post({ over: true });
    }
    throw OVER_NOW;
  }

  function attempt(f) {
    try { f(); } catch (error) {
      if (error === OVER_NOW) return;
      const cut = (s, n) => String(s ?? "").slice(0, n); // there are 16 KiB for it
      attempt(() => finish({ name: cut(error?.name, 100), message: cut(error?.message ?? error, 500), stack: cut(error?.stack, 1500) }));
    }
  }

  // ----- What the module imports -----

  /**
   * Has the thread that loaded the program do something. The first word of `answer` is then 1 with a result that is
   * an integer, or none, 4 with one that is an `f64`, and 2 or 3 when this thread has to do it itself, with the
   * standard input or with the file whose number is the result.
   */
  function ask(what, args) {
    Atomics.store(answer, 0, 0);
    post({ ask: what, args });
    while (Atomics.load(answer, 0) === 0) {
      stay();
      Atomics.wait(answer, 0, 0);
    }
    return answer[0];
  }
  const word = () => new BigInt64Array(answer.buffer, 8)[0], float = () => new Float64Array(answer.buffer, 8)[0];

  function start(m) {
    ({ common, answer, memory, base } = m);
    ring = new Uint8Array(common.buffer, FIRST);
    const here = systemCalls({
      memory: (end) => { if (base + end > memory.buffer.byteLength) memory.grow(0); return memory.buffer; }, base, origin: m.origin,
      nap: (ms) => Atomics.wait(common, CLOSED, 0, ms) === "timed-out",
    });
    const HERE = new Set([228n, 230n, 318n]); // clocks, waiting and random bytes need nobody else
    const env = Object.assign(Object.create(null), {
      vow: {
        ...m.secrets,
        memory, sleeps: 1, processors: m.processors,
        cannot: () => finish({ noThread: true }),
        sleeping: (at) => {
          Atomics.store(answer, 1, at);
          stay();
        },
        print_i64: (v) => print(1, new TextEncoder().encode(`${v}\n`)),
        print_bytes: (addr, len) => print(1, bytesAt(addr >>> 0, len >>> 0)),
        abort: (code) => finish({ abort: String(code) }),
        sys: (number, ...operands) => {
          const own = HERE.has(number), done = own ? 0 : ask("sys", [number, ...operands]);
          const result = own ? here(number, ...operands) : done === 1 ? word()
            : here.on(done === 2 ? { kind: "stdin" } : { kind: "file", fd: Number(word()) }, number, operands[1], operands[2]);
          stay(); // it may have been woken
          return result;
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
    instance = new WebAssembly.Instance(m.module, env);
    // V8 does not tell an instance that is being made that the memory became larger. A thread looks by itself, a call does not.
    memory.grow(0);
  }

  function hear(m) {
    attempt(() => {
      if (m.leave) process.exit(0);
      if (common) stay();
      if (m.start) start(m.start);
      else if (m.thread !== undefined) instance.exports.wasi_thread_start(m.thread, m.argument);
      else {
        const result = instance.exports[m.call](...m.args);
        if (m.main) finish({ main: String(result) });
        post({ result });
      }
    });
  }
  if (node) node.on("message", hear); else globalThis.onmessage = (e) => hear(e.data);
}
