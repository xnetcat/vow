// web/vow.js with modules that have threads. `node wasm_threads.mjs MODULE CASE..`, also in Bun and Deno: runs the cases
// with these names, or all, or with `VOW_PART=1/3` a third of them. `VOW_WEB` is a directory with other files instead of those
// of `web/`.
const web = process.env.VOW_WEB;
const { loadVow, VowAbort } = await import(web ? pathToFileURL(`${web}/vow.js`) : "../../../web/vow.js");
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { existsSync, readFileSync, readdirSync } from "node:fs";
import { fileURLToPath, pathToFileURL } from "node:url";
import workerThreads from "node:worker_threads";

// The end of a program whose stack is full: the words of a native one, and the engine's own error behind it.
const isOverflow = (e) =>
  e instanceof VowAbort && e.code === 139 && e.message === "stack overflow: the recursion is too deep" && e.cause instanceof Error && /call stack/i.test(e.cause.message);

const bytes = readFileSync(process.argv[2]);
const sleep = (ms) => new Promise((r) => setTimeout(r, ms));
const engine = globalThis.Bun ? "bun" : globalThis.Deno ? "deno" : "node";

// Counts the workers that are there.
const workers = { started: 0, now: 0, start: null };
const Worker = workerThreads.Worker;
const builtin = process.getBuiltinModule;
const counted = { ...workerThreads, Worker: class extends Worker {
  constructor(...args) { super(...args); workers.started++; workers.now++; this.on("exit", () => { workers.now--; }); }
  postMessage(m, ...more) { if (m.start !== undefined || m.common) workers.start?.(m.start ?? m); super.postMessage(m, ...more); }
} };
process.getBuiltinModule = (name) => (name === "node:worker_threads" ? counted : builtin.call(process, name));

/** The program, with what it printed, and what it told the host, which takes `late` milliseconds for each `half`. */
async function load({ late = 0, ...options } = {}, loadVow_ = loadVow) {
  const seen = { out: "", errors: "", notes: [], names: [], halves: 0, ended: [] };
  const text = [new TextDecoder(), new TextDecoder()];
  const app = await loadVow_(bytes, {
    output: (stream, b) => { seen[stream === 1 ? "out" : "errors"] += text[stream - 1].decode(b, { stream: true }); },
    ended: (error) => { seen.ended.push(error); },
    imports: { host: {
      half: { params: ["i64"], result: "f64", fn: (n) => { seen.halves++; for (const t = performance.now(); performance.now() - t < late;); return n / 2; } },
      name: { params: ["str", "i64", "bool"], result: "i64", fn: (s, n, b) => { assert.equal(s, `thread ${n}`); assert.equal(b, n % 2 === 0); seen.names.push(n); return n * 1000; } },
      note: { params: ["i64"], result: "unit", fn: (n) => { seen.notes.push(n); } },
    } },
    ...options,
  });
  return { app, seen };
}
/** `f` until it is true. */
async function until(f, what) {
  for (let i = 0; i < 12000; i++) { if (f()) return; await sleep(5); }
  assert.fail(`never: ${what}`);
}
/** Every worker is gone. */
const gone = () => until(() => workers.now === 0, `${workers.now} workers are left`);
/** The threads of this process, or 0 where that is not known. */
const threads = () => {
  if (existsSync("/proc/self/task")) return readdirSync("/proc/self/task").length;
  // One line for each, and one above them.
  return process.platform === "darwin" ? execFileSync("ps", ["-M", String(process.pid)]).toString().trim().split("\n").length - 1 : 0;
};

/**
 * `load` with workers that have a clock of their own. In each it goes on by a quarter of a millisecond when somebody looks at it, by as many as `nap` sleeps,
 * by 1000 before a wait for another thread, and by as many as `pass` says here for all of them. The words 9 to 11 of what the threads of a program
 * share are free: what passed here, how often a thread looked whether the program is over, which it does all the time while it computes, and the latest time.
 */
function withClock() {
  const { cpSync, mkdtempSync, rmSync, writeFileSync } = process.getBuiltinModule("node:fs");
  const from = web ?? fileURLToPath(new URL("../../../web/", import.meta.url));
  const dir = mkdtempSync(`${process.getBuiltinModule("node:os").tmpdir()}/vow-clock-`);
  process.on("exit", () => rmSync(dir, { recursive: true, force: true }));
  for (const name of ["vow.js", "vow-threads.js", "vow-net.js"]) cpSync(`${from}/${name}`, `${dir}/${name}`);
  const own = `
    let mine = 0, all = null;
    const { load, wait, store } = Atomics;
    const now = () => { mine += 0.25; const time = mine + (all ? load(all, 9) : 0); if (all && time > load(all, 11)) store(all, 11, Math.floor(time)); return time; };
    Object.defineProperty(globalThis, "performance", { configurable: true, value: { now, timeOrigin: 0 } });
    process.hrtime.bigint = () => BigInt(now() * 1000000);
    Atomics.load = (words, i) => { if (words === all && i === 6) Atomics.add(words, 10, 1); return load(words, i); };
    Atomics.wait = (words, i, value, ms) => { const r = wait(words, i, value, ms); if (ms !== undefined) mine += ms; return r; };
    Atomics.store = (words, i, value) => { if (words !== all && i === 1) mine += 1000; return store(words, i, value); };
  `;
  const text = readFileSync(`${from}/vow-worker.js`, "utf8"), begun = "({ common, answer, memory, base } = m);";
  assert.equal(text.split(begun).length, 2);
  writeFileSync(`${dir}/vow-worker.js`, own + text.replace(begun, `${begun} all = common;`));
  return async (options) => {
    let shared;
    workers.start = (m) => { shared ??= m.common; };
    const { loadVow } = await import(pathToFileURL(`${dir}/vow.js`));
    const r = await load(options, loadVow);
    const clock = {
      now: () => Atomics.load(shared, 11),
      pass: (ms) => { Atomics.add(shared, 9, ms); },
      /** Until a thread has computed for a while. */
      goesOn: () => { const from = Atomics.load(shared, 10); return until(() => Atomics.load(shared, 10) - from > 20, "a thread that computes"); },
    };
    return Object.assign(r, { clock });
  };
}
const total = (n) => Array.from({ length: n }, (_, i) => (i + 1) * 1002).reduce((a, b) => a + b, 0);

const cases = {
  async main_runs_as_the_native_program() {
    const { app, seen } = await load();
    assert.equal(app.threads, true);
    assert.equal(await app.main(), (300 + 7) & 255);
    assert.equal(seen.out, `${total(10)}\n`);
    assert.deepEqual(seen.notes, [1, 2]);
    assert.deepEqual(seen.names.sort((a, b) => a - b), [1, 2, 3, 4, 5, 6, 7, 8, 9, 10]);
    assert.equal(seen.halves, 10);
    assert.deepEqual([seen.errors, seen.ended], ["", []]);
    await assert.rejects(app.main(), /has stopped/);
    await assert.rejects(app.call("plain", 1, 2), /has stopped/);
    assert.throws(() => app.exports.plain(1, 2), (e) => /has stopped/.test(e.message) && /`main` has returned/.test(e.cause.message));
    await gone();
  },

  // A thread keeps a state that JavaScript has a handle of.
  async exports_start_threads_and_wait_for_them() {
    const { app, seen } = await load();
    let c = app.exports.open(4);
    assert.equal(c.type, "Counter");
    for (let i = 1; i <= 100; i++) c = i % 2 ? await app.call("add", c, i) : c;
    assert.equal(await app.call("sum", c), 2500);
    // Several calls wait at the same time, each in a worker of its own, and a handle that one borrows stays.
    const sums = Promise.all([app.call("sum", c), app.call("sum", c), app.call("ask_all", 5)]);
    assert.throws(() => app.exports.close(c), /borrowed by a call that is still running/);
    assert.deepEqual(await sums, [2500, 2500, total(5)]);
    assert.equal(await app.call("shout", "h\u00e9llo \u{1f600}"), "h\u00e9llo \u{1f600}!");
    await app.call("close", c);
    assert.throws(() => app.exports.close(c), /was used before/);
    assert.equal(app.exports.plain(2, 3), 5);
    assert.equal(await app.call("plain", 2, 3), 5);
    await assert.rejects(app.call("nothing"), /no export "nothing"/);
    await assert.rejects(app.call("plain", 2), /takes 2 arguments/);
    await assert.rejects(app.call("plain", 2, 0.5), /safe integer/);
    assert.equal(app.exports.plain(2, 3), 5, "a call that was refused changes nothing");
    assert.deepEqual(seen.ended, []);
    await app.stop();
    await gone();
  },

  // The thread that asked sleeps when the answer comes.
  async a_late_answer_wakes_the_thread() {
    const { app, seen } = await load({ late: 200 });
    assert.equal(await app.call("ask_all", 2), total(2));
    assert.equal(seen.halves, 2);
    await app.stop();
    await gone();
  },

  // A call on the thread that loaded the program does what it can without waiting.
  async the_loading_thread_does_not_wait() {
    const { app, seen } = await load();
    const c = app.exports.open(100);
    let d = c;
    for (let i = 0; i < 50; i++) d = app.exports.add(d, 2);
    assert.equal(await app.call("sum", d), 100);
    assert.throws(() => app.exports.never(), /waits for another thread here.*app\.call\(name/s);
    assert.throws(() => app.exports.plain(1, 1), /has stopped/);
    assert.deepEqual(seen.ended, [], "the call says it");
    await gone();
  },

  // Every line is whole, and the lines of one thread are in order.
  async output_of_threads() {
    const { app, seen } = await load();
    await app.call("talk", 10000);
    const lines = seen.out.split("\n");
    assert.equal(lines.pop(), "");
    assert.equal(lines.length, 30000);
    for (const n of [1, 2, 3]) assert.deepEqual(lines.filter((l) => l.startsWith(`${n} `)), Array.from({ length: 10000 }, (_, i) => `${n} ${i}`));
    // What a call has printed is there when it returns, and what other threads print soon after.
    seen.out = "";
    const there = (n) => `\n${seen.out}`.includes(`\n${n}\n`);
    for (let i = 1000; i < 3000; i += 40) {
      await Promise.all([0, 10, 20, 30].map(async (k) => { await app.call("numbers", i + k); assert(there(i + k), `${i + k} is not there after the call`); }));
    }
    app.exports.numbers(5000);
    assert(there(5000));
    await until(() => there(5001), "the output of a thread");
    await app.stop();
    await gone();
    // What a thread has printed is there when it calls the host.
    let out = "", told = 0;
    const { app: other } = await load({
      output: (stream, b) => { out += new TextDecoder().decode(b); },
      imports: { host: {
        half: { params: ["i64"], result: "f64", fn: () => 0 }, name: { params: ["str", "i64", "bool"], result: "i64", fn: () => 0 },
        note: { params: ["i64"], result: "unit", fn: (n) => { told++; assert(out.lastIndexOf(`\n${n}\n`) >= 0 || out.startsWith(`${n}\n`), `${n} was told before it was printed`); } },
      } },
    });
    for (let i = 0; i < 5; i++) await Promise.all([1, 3, 5, 7].map((n) => other.call("tell", 10 * i + n, 200)));
    assert.equal(told, 8000);
    assert.equal(out.split("\n").length, 8001);
    await other.stop();
    await gone();
  },

  // A text that is longer than what waits for the loading thread at a time.
  async long_texts() {
    const { app, seen } = await load();
    const [a, b] = ["a".repeat(150000) + "\n", "b".repeat(70001) + "\n"];
    await Promise.all([app.call("repeat", a, 20), app.call("repeat", b, 20)]);
    const lines = seen.out.split("\n");
    assert.equal(lines.pop(), "");
    assert.deepEqual(lines.map((l) => l.length + 1).sort((x, y) => x - y), [...Array(40).fill(b.length), ...Array(40).fill(a.length)]);
    for (const l of lines) assert(l + "\n" === a || l + "\n" === b, "mixed");
    await app.stop();
    await gone();
  },

  // Whoever ends the program, the texts that are written are whole, and nothing comes later.
  async the_end_cuts_no_text() {
    const text = "x".repeat(150000) + "\n";
    for (const [end, loops] of [[(app) => app.stop(), 0], [(app) => app.exports.trip(1), 0], [(app) => app.main(), 1], [(app) => app.stop(), 0]]) {
      // How long each line is, the last one so far. Not the text: until a machine with much to do comes to the end there may be
      // more than fits a string.
      const lines = [0];
      const output = (_, b) => {
        for (let from = 0; ;) {
          const to = b.indexOf(10, from);
          lines[lines.length - 1] += (to < 0 ? b.length : to) - from;
          if (to < 0) return;
          lines.push(0);
          from = to + 1;
        }
      };
      const { app } = await load({ output });
      const call = app.call("repeat", text, 100000).then(() => assert.fail("it cannot be done"), () => [...lines]);
      await until(() => lines.length > 3, "output");
      end(app);
      const then = await call;
      // `main` prints a number, too.
      const whole = then.filter((n) => n !== `${total(10)}`.length);
      assert.equal(whole.pop(), 0);
      assert(whole.length >= 3 && whole.every((n) => n === text.length - 1), `${whole}`);
      await gone();
      assert.deepEqual(lines, then);
    }
  },

  // The standard input here is a pipe with 200,000 bytes, which come after a while.
  async system_calls_of_threads() {
    const { app, seen } = await load();
    assert.equal(await app.call("read", 1000), 200000);
    assert.equal(seen.out.split("\n").length, 3001);
    assert.equal(await app.call("differ"), true);
    await app.stop();
    await gone();
  },

  // `par let` in a call here goes on in order, and in a worker it is divided.
  async par_let() {
    const { app } = await load({ processors: 3 });
    const before = workers.started;
    assert.equal(app.exports.fib(18), 2584);
    assert.equal(workers.started, before);
    assert.equal(await app.call("fib", 25), 75025);
    assert.equal(workers.started, before + 3, "one that calls, and two for the other processors");
    await app.stop();
    await gone();
    const alone = (await load({ processors: 1 })).app;
    assert.equal(await alone.call("fib", 20), 6765);
    assert.equal(workers.started, before + 4);
    await alone.stop();
    await gone();
  },

  async no_room_for_a_thread() {
    const Memory = WebAssembly.Memory;
    const { base } = JSON.parse(new TextDecoder().decode(WebAssembly.Module.customSections(new WebAssembly.Module(bytes), "vow.threads")[0]));
    let made;
    WebAssembly.Memory = function (limits) { return (made = new Memory(limits)); };
    try {
      const full = async (options) => {
        const l = await load(options);
        // As if as many threads as there may be were running (`BLOCKS` and `BUSY` in crates/backend/src/wasmpar.rs).
        new Int32Array(made.buffer, 320, base / 4 - 80).fill(1);
        Atomics.store(new Int32Array(made.buffer), 1, 512);
        return l;
      };
      const says = (e) => e.name === "VowNoThread" && /no room for another thread/.test(e.message);
      let { app, seen } = await full();
      assert.throws(() => app.exports.trip(1), says);
      ({ app, seen } = await full());
      await assert.rejects(app.call("ask_all", 2), says);
      ({ app, seen } = await full());
      assert.equal(await app.main(), 134);
      assert.equal(seen.errors, "cannot start a thread\n");
      await gone();
    } finally { WebAssembly.Memory = Memory; }
  },

  // A page that may not share memory.
  async a_page_without_the_headers() {
    globalThis.crossOriginIsolated = false;
    try {
      await assert.rejects(load(), /The server has to send the page with the headers `Cross-Origin-Opener-Policy: same-origin` and `Cross-Origin-Embedder-Policy: require-corp`/);
    } finally { delete globalThis.crossOriginIsolated; }
  },

  async threads_sleep() {
    const { app } = await load();
    const from = performance.now();
    assert.equal(await app.call("naps", 60), 2);
    const took = performance.now() - from;
    assert(took >= 59, `${took}`); // how much longer is up to the machine, and a sleep without an end is noticed below
    await app.stop();
    await gone();
  },

  // An overflow, or no more memory, in a thread that nobody waits for.
  async a_thread_ends_the_program() {
    const Memory = WebAssembly.Memory;
    WebAssembly.Memory = function (limits) { return new Memory({ ...limits, maximum: limits.initial + 1000 }); };
    try {
      for (const [how, right, status, says] of [
        [1, isOverflow, 139, "stack overflow: the recursion is too deep\n"],
        [2, (e) => e instanceof VowAbort && e.code === 134 && /out of memory/.test(e.message), 134, "out of memory\n"],
      ]) {
        // Nobody waits: `ended` is told, once.
        let { app, seen } = await load();
        assert.equal(app.exports.trip(how), how);
        await until(() => seen.ended.length > 0, "the end");
        assert(right(seen.ended[0]), `${seen.ended[0]}`);
        assert.throws(() => app.exports.plain(1, 2), (e) => right(e.cause));
        await gone();
        assert.equal(seen.ended.length, 1);
        // A call waits: it fails with the error, and so does every other.
        ({ app, seen } = await load());
        const waiting = [app.call("never"), app.call("never")].map((p) => p.then(() => null, (e) => e));
        await sleep(100);
        app.exports.trip(how);
        for (const e of await Promise.all(waiting)) assert(right(e), `${e}`);
        assert.deepEqual(seen.ended, []);
        await gone();
        // As the native program.
        ({ app, seen } = await load({ imports: { host: {
          half: { params: ["i64"], result: "f64", fn: () => 0 }, name: { params: ["str", "i64", "bool"], result: "i64", fn: () => 0 },
          note: { params: ["i64"], result: "unit", fn: () => { app.exports.trip(how); } },
        } } }));
        // The call from the import starts the thread; `main` may be done before it falls.
        const s = await app.main();
        assert(s === status ? seen.errors === says : s === 51 && seen.errors === "", `${s} ${seen.errors}`);
        await gone();
      }
    } finally { WebAssembly.Memory = Memory; }
  },

  // What the host throws ends the program, and comes back as it is.
  async an_import_throws() {
    const mine = new TypeError("mine");
    const { app, seen } = await load({ imports: { host: {
      half: { params: ["i64"], result: "f64", fn: () => { throw mine; } }, name: { params: ["str", "i64", "bool"], result: "i64", fn: () => 0 },
      note: { params: ["i64"], result: "unit", fn: () => {} },
    } } });
    await assert.rejects(app.call("ask_all", 3), (e) => e === mine);
    assert.deepEqual(seen.ended, []);
    await gone();
    const other = (await load({ output: () => { throw mine; } })).app;
    await assert.rejects(other.call("talk", 1), (e) => e === mine);
    await gone();
  },

  // Threads that wait for each other are only that: everything else goes on.
  async a_deadlock_is_a_wait() {
    const { app, seen } = await load();
    assert.equal(app.exports.stuck(), 1);
    const never = app.call("never").then(() => "returned", (e) => e.message);
    await sleep(100);
    assert.equal(await app.call("ask_all", 3), total(3));
    assert.equal(await Promise.race([never, sleep(100).then(() => "waits")]), "waits");
    await app.stop();
    assert.equal(await never, "the program was stopped");
    assert.deepEqual(seen.ended, []);
    await gone();
  },

  async a_busy_thread_is_ended() {
    const { app, seen } = await load();
    app.exports.busy();
    // On a loaded machine that takes a while, and a thread that has not begun ends without being asked.
    await until(() => seen.out === "busy\n", "a busy thread");
    await app.stop();
    await gone();
    // Deno says that a worker has ended while it still computes.
    const used = () => { const { user, system } = process.cpuUsage(); return (user + system) / 1000; };
    const from = performance.now(), before = used();
    await sleep(500);
    const part = (used() - before) / (performance.now() - from);
    assert(part < 0.4, `${part} processors are in use after the end`);
  },

  // `patience` is for `main` and the calls, which may wait as long as they like. The workers have the clock of `withClock`, so nothing depends on how
  // busy the machine is.
  async patience_in_workers() {
    const late = { name: "VowPatience", message: /did not end within 200 milliseconds/ };
    const start = withClock();
    for (const [name, ...args] of [["search", 1], ["nags"], ["fib", 80]]) {
      const { app, seen, clock } = await start({ patience: 200, processors: 1 });
      const other = app.call("never").catch((e) => e);
      await assert.rejects(app.call(name, ...args), late, name);
      const time = clock.now();
      assert(time >= 200 && time < 300, `${name} ended at ${time}`);
      assert.equal((await other).name, "VowPatience");
      await assert.rejects(app.call("plain", 1, 2), /has stopped/);
      assert.deepEqual(seen.ended, []);
      await gone();
    }
    // A loop that spends its time in the host ends too, and one long call of the host is no such loop: each counts for 10 at most.
    const slow = async (ms) => {
      const r = await start({ patience: 200, imports: { host: {
        half: { params: ["i64"], result: "f64", fn: () => 0 }, name: { params: ["str", "i64", "bool"], result: "i64", fn: () => 0 },
        note: { params: ["i64"], result: "unit", fn: (n) => { r.seen.notes.push(n); r.clock.pass(ms); } },
      } } });
      return r;
    };
    const { app: nagged, seen: { notes } } = await slow(30);
    await assert.rejects(nagged.call("nags"), late);
    assert(notes.length > 5 && notes.length <= 21, `${notes.length} calls of the host`);
    const { app: asked } = await slow(500);
    await asked.call("tells", 1);
    await asked.stop();
    await gone();
    const { app, seen, clock } = await start({ patience: 200 });
    // What threads of the program do has no limit.
    await app.call("busy");
    clock.pass(1000);
    await clock.goesOn();
    // Neither does time in which a call waits count: 25 times 20 milliseconds, with a wait after each, and one long wait.
    assert.equal(await app.call("works", 25), 25);
    assert.equal(await app.call("naps", 400), 2);
    const waits = app.call("never").catch((e) => e);
    assert.equal(await app.call("plain", 1, 2), 3);
    clock.pass(500);
    assert.equal(await app.call("plain", 1, 2), 3);
    // A worker that is used again begins anew.
    await app.call("tells", 1);
    clock.pass(300);
    for (let i = 0; i < 20; i++) await app.call("works", 1);
    assert.deepEqual(seen.ended, []);
    await app.stop();
    assert.match((await waits).message, /was stopped/);
    await gone();
    // Without a limit it goes on.
    const { app: free, clock: its } = await start();
    let ended = false;
    free.call("search", 1).catch(() => { ended = true; });
    await its.goesOn();
    its.pass(100000);
    await its.goesOn();
    assert(!ended);
    await free.stop();
    await gone();
  },

  // A thread that is done is used for the next `spawn`, and a worker for the next call.
  async workers_are_used_again() {
    const { app } = await load();
    const before = workers.started;
    for (let i = 0; i < 100; i++) assert.equal(await app.call("ask_all", 3), total(3));
    const started = workers.started - before;
    assert(started <= 12, `${started} workers for 300 threads, of which 3 run at the same time`);
    await app.stop();
    await gone();
  },

  // In the others fewer than a hundred: they take longer to start a worker. A browser does it a hundred times, too (browser/queens.mjs).
  async a_hundred_programs_leave_no_worker() {
    const memory = () => process.memoryUsage().rss / 2 ** 20;
    // The threads of a program sleep when it ends: in the module, for a message, and for a time.
    const before = threads(), all = Number(process.env.VOW_PROGRAMS ?? (engine === "node" ? 100 : 40));
    let after10 = 0, count = 0;
    const some = async () => {
      while (count < all) {
        const i = ++count;
        const { app, seen } = await load();
        if (i % 2) assert.equal(await app.call("ask_all", 2), total(2));
        else {
          const c = app.exports.open(1);
          assert.equal(await app.call("sum", c), 0);
          app.call("naps", 3600000).catch(() => {});
          app.exports.ticks();
          app.exports.ticks();
        }
        await app.stop();
        assert.deepEqual(seen.ended, []);
        if (i === 10) after10 = memory();
      }
    };
    // Bun 1.4 stands still now and then, for ever, in `new WebAssembly.Memory` when several programs start and end at the same
    // time: its own threads wait for each other, with no JavaScript running.
    await Promise.all(Array.from({ length: engine === "bun" ? 1 : 4 }, some));
    assert.equal(count, all);
    await gone();
    // The engines have some that come and go; Bun has more of them than the others.
    await until(() => threads() < before + (engine === "bun" ? 30 : 10), `${before} threads before, ${threads()} after`);
    if (engine === "node") assert(memory() - after10 < 300, `${after10} MB after 10 programs, ${memory()} MB after 100`);
  },

  // `main` runs once: a second one, during the first or after it, is refused, and the first does not notice.
  async one_main() {
    const { app, seen } = await load();
    const first = app.main();
    await assert.rejects(app.main(), /main: it runs already/);
    assert.equal(await first, 51);
    assert.equal(seen.out, `${total(10)}\n`);
    await assert.rejects(app.main(), /has stopped/);
    assert.deepEqual(seen.ended, []);
    await gone();
  },

  // The thread that loaded the program waits for the lock of its memory, and makes room for output then. It must not call
  // `output`, which may call the program: that has stopped in the middle of its lists of free memory.
  async no_code_of_the_page_inside_the_runtime() {
    let inside = false, during = 0, outputs = 0, app = null;
    ({ app } = await load({ output: () => {
      outputs++;
      if (inside) during++;
    } }));
    app.exports.take_blocks(5);
    for (const from = performance.now(); performance.now() - from < 2500;) {
      inside = true;
      const done = app.exports.blocks(500);
      inside = false;
      assert.equal(done, 500);
      await sleep(0);
    }
    assert(outputs > 0);
    assert.equal(during, 0, `of ${outputs} times, \`output\` was called inside an export that prints nothing`);
    await app.stop();
    await gone();
  },

  // `output` may call the program, which may print: every text stays whole, and those of one thread stay in order.
  async output_calls_the_program() {
    let out = "", inside = false, n = 0, app = null;
    ({ app } = await load({ output: (stream, b) => {
      out += new TextDecoder().decode(b);
      if (inside || n === 300) return;
      inside = true;
      try { app.exports.show(1000 + n++); assert.equal(app.exports.build(20), 0); } finally { inside = false; }
    } }));
    const text = "a".repeat(150000) + "\n", calls = [app.call("repeat", text, 20), app.call("talk", 300)];
    for (let i = 0; i < 100; i++) { app.exports.show(i); await sleep(1); }
    await Promise.all(calls);
    await until(() => n === 300 || out.length > 40 * text.length, "output");
    const lines = out.split("\n"), numbers = lines.filter((l) => /^\d+$/.test(l)).map(Number);
    assert.equal(lines.pop(), "");
    assert.deepEqual(numbers.filter((k) => k < 1000), Array.from({ length: 100 }, (_, i) => i));
    assert.deepEqual(numbers.filter((k) => k >= 1000), Array.from({ length: n }, (_, i) => 1000 + i));
    for (const k of [1, 2, 3]) assert.deepEqual(lines.filter((l) => l.startsWith(`${k} `)), Array.from({ length: 300 }, (_, i) => `${k} ${i}`));
    assert.equal(lines.filter((l) => l === "a".repeat(150000)).length, 40);
    assert.equal(lines.length, 100 + n + 900 + 40);
    await app.stop();
    await gone();
  },

  // The same where two texts wait to be written while the thread that loaded the program prints: they come first.
  async output_calls_the_program_before_the_next_text() {
    const Buffer = SharedArrayBuffer, made = [];
    globalThis.SharedArrayBuffer = class extends Buffer { constructor(...args) { super(...args); made.push(this); } };
    let out = "", app = null;
    ({ app } = await load({ output: (stream, b) => {
      const first = out === "";
      out += new TextDecoder().decode(b);
      if (first) app.exports.show(30);
    } }));
    globalThis.SharedArrayBuffer = Buffer;
    const common = new Int32Array(made.find((b) => b.byteLength > 1 << 16)), HEAD = 3; // as in web/vow-threads.js
    await Promise.all([app.call("plain", 1, 2), app.call("plain", 3, 4)]); // two workers are there now
    const calls = [app.call("show", 10), app.call("show", 20)];
    for (const from = performance.now(); Atomics.load(common, HEAD) < 16;) assert(performance.now() - from < 60000, "two texts of 8 bytes");
    app.exports.show(40);
    assert.match(out, /^(10\n20|20\n10)\n30\n40\n$/);
    await Promise.all(calls);
    await app.stop();
    await gone();
  },

  // Many threads are there at the same time, and the process ends when the program was stopped.
  async a_crowd() {
    // Deno and Bun take 35 seconds and more to make 160 workers and to end with them, also when they are not Vow's, and
    // on a busy machine several times that.
    const { app } = await load(), n = engine === "node" ? 160 : 40;
    assert.equal(await app.call("crowd", n), n);
    assert(workers.now > n);
    await app.stop();
    await gone();
  },

  // A thread is made while the memory stands still, and one that waits for that does not keep a program from ending.
  async a_thread_begins_while_the_memory_stands_still() {
    const Memory = WebAssembly.Memory;
    let memory;
    WebAssembly.Memory = class extends Memory { constructor(...args) { super(...args); memory = this; } };
    const { app } = await load();
    WebAssembly.Memory = Memory;
    assert(memory.buffer instanceof SharedArrayBuffer);
    const words = new Int32Array(memory.buffer), GROW_LOCK = 16; // as in crates/backend/src/wasmpar.rs
    const take = () => assert.equal(Atomics.compareExchange(words, GROW_LOCK, 0, 1), 0);
    take();
    let there = false;
    const call = app.call("plain", 1, 2).then((n) => { there = true; return n; });
    await until(() => Atomics.load(words, GROW_LOCK) === 2, "a thread that waits for the lock");
    await sleep(100);
    assert(!there);
    if (Atomics.exchange(words, GROW_LOCK, 0) === 2) Atomics.notify(words, GROW_LOCK, 1);
    assert.equal(await call, 3);
    take();
    const never = assert.rejects(Promise.all([app.call("plain", 1, 2), app.call("plain", 3, 4)]), /was stopped/);
    await until(() => Atomics.load(words, GROW_LOCK) === 2, "a thread that waits for the lock");
    await app.stop();
    await never;
    await gone();
  },

  // Several threads print, call the host and grow the memory while others start and end.
  async everything_at_once() {
    const { app, seen } = await load();
    const all = [], times = engine === "deno" ? 2 : 4;
    for (let i = 0; i < times; i++) all.push(app.call("talk", 200), app.call("ask_all", 20), app.call("shout", "x".repeat(200000 + i)), app.call("naps", 5));
    const c = app.exports.open(8);
    for (let i = 0; i < 200; i++) { app.exports.plain(i, i); if (i % 20 === 0) await sleep(1); }
    const r = await Promise.all(all);
    for (let i = 0; i < times; i++) assert.deepEqual([r[4 * i + 1], r[4 * i + 2].length, r[4 * i + 3]], [total(20), 200001 + i, 2]);
    assert.equal(seen.out.split("\n").length, 600 * times + 1);
    await app.call("close", c);
    await app.stop();
    await gone();
  },
};

// Cases for other files than those of `web/`, only when they are named.
const others = {
  // `vow-worker.js` as if the stack ended inside `print` for a text of 13 bytes. It has the lock then.
  async the_stack_ends_inside_print() {
    for (let i = 0; i < 15; i++) {
      const { app, seen } = await load();
      const never = app.call("never").then(() => null, (e) => e);
      // One thread, or two of which the other waits for the lock.
      const call = i % 3 === 0 ? app.call("show", 123456789012) : app.call("repeat", "123456789012\n", 1);
      for (const e of [await call.then(() => null, (e) => e), await never]) assert(isOverflow(e), `${e}`);
      assert.throws(() => app.exports.show(1), /has stopped/);
      await app.stop();
      assert.deepEqual([seen.out, seen.ended], ["", []]);
      await gone();
    }
  },

  // `vow-worker.js` as if the stack of a thread ended while another one has the lock, whose stack ends after that. The first
  // one says why, and waits for the lock, which the other one must not keep.
  async the_stack_ends_in_two_threads() {
    for (let i = 0; i < 5; i++) {
      const { app, seen } = await load();
      const e = await app.call("repeat", "123456789012\n", 1).then(() => null, (e) => e);
      assert(isOverflow(e), `${e}`);
      assert.throws(() => app.exports.show(1), /has stopped/);
      await app.stop();
      assert.deepEqual([seen.out, seen.ended], ["", []]);
      await gone();
    }
  },

  // `vow-worker.js` as if a thread stopped for ever inside `print`, after 13 bytes.
  async a_thread_that_does_nothing_more() {
    const { app, seen } = await load();
    const call = app.call("repeat", "123456789012\n", 1).then(() => null, (e) => e);
    await until(() => seen.out.length === 13, "output");
    await app.stop();
    assert.match(`${await call}`, /was stopped/);
    await gone();
  },

  // Where the stack ends is found by trying: inside what `print` calls, and with every call more a little earlier.
  async the_stack_ends_anywhere() {
    const ends = async (n) => {
      const { app, seen } = await load();
      const e = await app.call("depth", n).then(() => null, (e) => e);
      assert(e === null ? seen.out === "here\n" : isOverflow(e), `${n}: ${e}`);
      await app.stop();
      return e !== null;
    };
    let [low, high] = [1000, 4000000];
    assert(await ends(high));
    while (high - low > 1) { const n = (low + high) >> 1; if (await ends(n)) high = n; else low = n; }
    for (let n = high - 4; n < high + 76; n += 4) await Promise.all([ends(n), ends(n + 1), ends(n + 2), ends(n + 3)]);
    await gone();
  },
};

const names = process.argv.slice(3), limit = Number(process.env.VOW_LIMIT ?? 240000);
const [part, parts] = (process.env.VOW_PART ?? "0/1").split("/").map(Number);
let k = 0;
for (const [name, run] of Object.entries({ ...cases, ...others })) {
  if (names.length > 0 ? !names.includes(name) : name in others || k++ % parts !== part) continue;
  const from = performance.now();
  let late;
  try {
    await Promise.race([run(), new Promise((_, no) => { late = setTimeout(no, limit, new Error("it takes too long")); })]);
  } catch (error) {
    console.error(`${name} in ${engine}: ${error?.stack ?? error}`);
    process.exit(1);
  }
  clearTimeout(late);
  if (process.env.VOW_TIMES) console.log(`${name}: ${Math.round(performance.now() - from)} ms`);
}
