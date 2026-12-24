// What play.js has to do, the same in Node and in a page. `run.mjs` runs it in both.

const HELLO = `proc main() -> i64 { std.print_line("hello"); 0 }\n`;
const PLAIN = `fn half(n: i64, ghost low: Eq(Bool, 0 <= n, true), ghost high: Eq(Bool, n < 1000, true)) -> i64 { n + 2 }

fn f(x: i64) -> i64 { half(x + 1) }

proc main() -> i64 { f(3) }
`;
const GOOD = PLAIN.replace("{ half(x + 1) }", "{ if 0 <= x { if x < 100 { half(x + 1) } else { 0 } } else { 0 } }");
const FOREVER = `proc main() -> i64 { std.print_line("on"); loop () -> i64 { continue() } }\n`;

export function assert(is, what) {
  if (!is) throw new Error(typeof what === "string" ? what : `not so: ${JSON.stringify(what)}`);
}
export function equal(a, b, what = "") {
  const [x, y] = [JSON.stringify(a), JSON.stringify(b)];
  if (x !== y) throw new Error(`${what}\n  is     ${x}\n  not    ${y}`);
}
const rejects = (p, re) => p.then(() => { throw new Error(`it did not fail with ${re}`); }, (e) => assert(re.test(e.message), `${e.message} is not ${re}`));
const codes = (said) => said.diagnostics.map((d) => d.code);
const pause = (ms) => new Promise((go) => setTimeout(go, ms));

/** `context`: { startPlay, base, startWorker(url) for the worker alone, example(name): its text }. */
export const cases = {
  async "a program that is right"({ play }) {
    const said = await play.check(GOOD);
    equal(said.diagnostics, []);
    assert(said.ok && said.own === 3 && said.declarations > 100 && /^[0-9a-f]{64}$/.test(said.hash) && said.ms > 0, said);
    equal((await play.check(`// moved\n\n${GOOD.replaceAll("  ", " ")}`)).hash, said.hash, "comments and white space");
    assert((await play.check(GOOD.replace("n + 2", "n + 3"))).hash !== said.hash, "another program has another hash");
  },

  async "a program that is wrong"({ play }) {
    const said = await play.check(`// ${"\u{1f600}"}\n${PLAIN}`);
    const text = `// ${"\u{1f600}"}\n${PLAIN}`;
    assert(!said.ok, said);
    // The first argument that is missing, and the second one once the first can be proved.
    const known = await play.check(text.replace("half(x + 1)", "if 0 <= x { if x < 5000 { half(x + 1) } else { 0 } } else { 0 }"));
    equal([codes(said), codes(known)], [["E2035"], ["E2035"]]);
    const [low] = said.diagnostics, [high] = known.diagnostics;
    equal([low.goal, high.goal], ["0 <= x + 1", "x + 1 < 1000"]);
    equal(high.facts, [{ name: null, text: "0 <= x" }, { name: null, text: "x < 5000" }]);
    for (const d of said.diagnostics) {
      // The arguments are missing in front of the parenthesis.
      equal([d.from, d.to], Array(2).fill(text.indexOf(") }\n\nproc main")));
      equal([d.file, d.line, d.counterexample.map((c) => c.name)], ["main.vow", 4, ["x"]]);
      assert(d.text.startsWith("main.vow:4:33: error[E2035]"), d.text);
    }
    const x = Number(high.counterexample[0].value);
    assert(Number(low.counterexample[0].value) + 1 < 0 && x + 1 >= 1000 && x < 5000, [low, high]);
  },

  async "what does not parse"({ play }) {
    const said = await play.check("fn f( -> i64 { 1 }\n");
    assert(!said.ok && said.diagnostics.length > 0 && said.hash === null && said.declarations === 0, said);
    equal((await play.check("")).ok, true, "nothing at all");
  },

  async "several files"({ play }) {
    const files = { "main.vow": 'import "lib/a.vow";\nfn two() -> i64 { a.one() + true }\n', "lib/a.vow": "fn a.one() -> i64 { 1 }\n" };
    const said = await play.check(files);
    equal([codes(said).length, said.diagnostics[0].file], [1, "main.vow"]);
    const fixed = await play.check({ ...files, "main.vow": files["main.vow"].replace("true", "1") });
    equal([fixed.diagnostics, fixed.own], [[], 2]);
    // The other file changes, and the first one does not.
    const broken = await play.check({ "main.vow": files["main.vow"].replace("true", "1"), "lib/a.vow": "fn a.one() -> i64 { true }\n" });
    equal([...new Set(broken.diagnostics.map((d) => d.file))], ["lib/a.vow"]);
    const without = await play.check({ "main.vow": files["main.vow"] });
    assert(!without.ok && without.hash === null, without);
    await rejects(play.check({}), /expected a text/);
    await rejects(play.check({ "main.vow": 1 }), /not a string/);
  },

  async "only the newest check counts"({ play, example }) {
    const long = await example("word_index");
    const all = await Promise.all([play.check(`${long}// a`), play.check(`${long}// b`), play.check(PLAIN), play.check(GOOD)]);
    equal(all.map((s) => s?.ok ?? null), [null, null, null, true]);
    // One that is under way gives way, too.
    const first = play.check(long.replaceAll("proc main", "fn extra() -> i64 { 1 }\nproc main"));
    await pause(5);
    const second = await play.check(PLAIN);
    equal([await first === null || (await first).ok, second.ok], [true, false]);
  },

  async "running a program"({ play }) {
    let streamed = "";
    const ran = await play.run(HELLO, { onOutput: (text, stream) => { streamed += `${stream}${text}`; } });
    equal([ran.code, ran.output, ran.errors, ran.stopped, streamed], [0, "hello\n", "", null, "1hello\n"]);
    const echo = `import "std/io.vow";
proc main() -> i64 {
  match io.read_stdin() { ok(s) => { io.print_str(s); Str.drop(s); 7 }, error(code) => code }
}\n`;
    const back = await play.run(echo, { input: "äöü\nsecond" });
    equal([back.diagnostics.map((d) => d.text), back.code, back.output], [[], 7, "äöü\nsecond"]);
    const wrong = await play.run(PLAIN);
    equal([wrong.ok, wrong.code, wrong.output, codes(wrong).length], [false, 125, "", 1]);
  },

  async "a program with arguments"({ play, example }) {
    const ran = await play.run(await example("times"), { args: ["7", "3"] });
    equal(ran.diagnostics, []);
    assert(ran.output.length + ran.errors.length > 0 && ran.code !== null, ran);
  },

  async "programs that do not end"({ play }) {
    let first = 0;
    const start = performance.now();
    const ran = await play.run(FOREVER, { seconds: 1, onOutput: () => { first ||= performance.now() - start; } });
    equal([ran.code, ran.stopped, ran.output], [null, "time", "on\n"]);
    assert(first > 0 && first < ran.ms - 500, `the output came at ${first} of ${ran.ms}`);
    const flood = await play.run(FOREVER.replace("continue()", 'std.print_line("again and again"); continue()'), { most: 100_000, seconds: 20 });
    equal([flood.code, flood.stopped, flood.output.length], [null, "output", 100_000]);
    const stop = new AbortController();
    setTimeout(() => stop.abort(), 200);
    const aborted = await play.run(FOREVER, { signal: stop.signal, seconds: 20 });
    equal([aborted.code, aborted.stopped], [null, "stopped"]);
    // And the compiler was never in the way.
    const [forever, said] = await Promise.all([play.run(FOREVER, { seconds: 2 }), play.check(GOOD)]);
    assert(said.ok && forever.stopped === "time" && said.ms < 1500, said.ms);
  },

  async "a program that takes too much memory"({ play }) {
    const eat = `proc main() -> i64 { let a = Array.new(i64, 1000000, 1); let n = Array.len(i64, 1000000, a); Array.drop(i64, 1000000, a); std.print_line("fits"); n - 1000000 }\n`;
    const [fits, not] = [await play.run(eat, { megabytes: 16 }), await play.run(eat, { megabytes: 4 })];
    equal([fits.diagnostics.map((d) => d.text), fits.code, fits.output], [[], 0, "fits\n"]);
    equal([not.ok, not.code, not.output], [true, 134, ""]);
    assert(not.errors.includes("memory"), not.errors);
  },

  async "threads and waiting"({ play, example }) {
    for (const name of ["workers"]) {
      const ran = await play.run(await example(name), { seconds: 30 });
      equal([ran.diagnostics, ran.code, ran.errors], [[], 0, ""], name);
      assert(ran.output.length > 0, name);
    }
    const sleeps = `import "std/time.vow";\nproc main() -> i64 { std.print_line("a"); time.sleep(300); std.print_line("b"); 0 }\n`;
    const ran = await play.run(sleeps);
    equal([ran.diagnostics.map((d) => d.text), ran.output], [[], "a\nb\n"]);
    assert(ran.ran >= 300, ran.ran);
  },

  async "too deep for this stack"({ play }) {
    // Every depth has an answer: the program is right, or a diagnostic says why not. After it the compiler goes on.
    for (const n of [100, 1000, 3000, 20_000, 200_000]) {
      const said = await play.check(`${GOOD}fn deep(x: i64) -> i64 { ${"(1 + ".repeat(n)}x${")".repeat(n)} }\n`);
      assert(said.ok || said.diagnostics.every((d) => /deep/.test(d.message)), { n, codes: said.diagnostics.map((d) => d.message) });
      assert(n < 200_000 || !said.ok, "so deep a program cannot be right here");
    }
    for (const n of [1000, 10_000, 100_000]) {
      const said = await play.check(`${GOOD}fn deep(x: Bool) -> i64 { ${"if x { ".repeat(n)}1${" } else { 0 }".repeat(n)} }\n`);
      assert(said.ok || said.diagnostics.every((d) => /deep/.test(d.message)), { n, codes: said.diagnostics.map((d) => d.message) });
    }
    const text = `fn f() -> i64 { ${"(".repeat(100_000)}1${")".repeat(100_000)} }`;
    equal((await play.format(text)).ok, false);
    assert(Array.isArray(await play.paint(text)), "words");
    assert((await play.check(GOOD)).ok, "the next program");
  },

  async "the other requests"({ play }) {
    const made = await play.format("fn  f( ) -> i64 {1}");
    equal([made.ok, made.text], [true, "fn f() -> i64 { 1 }\n"]);
    equal((await play.format("fn f( -> i64")).ok, false);
    const expanded = await play.expand('type Color { red, green } derive(eq)\n');
    assert(expanded.ok && expanded.text.includes("fn ") && !expanded.text.includes("derive"), expanded);
    const at = GOOD.indexOf("half(x");
    const hover = await play.hover(GOOD, at + 1);
    equal([hover.from, hover.to], [at, at + 4]);
    assert(hover.code.includes("fn half("), hover);
    equal(await play.hover(GOOD, GOOD.length), null);
    const complete = await play.complete(GOOD, at + 2);
    equal([complete.from, complete.items.some((i) => i.label === "half" && i.kind === "function")], [at, true]);
    const text = "fn f(x: i64) -> i64 { x } // ä";
    const words = (await play.paint(text)).map((w) => [text.slice(w.from, w.to), w.kind]);
    equal([words[0], words.at(-1)], [["fn", "keyword"], ["// ä", "comment"]]);
  },

  async "it is stopped"({ startPlay, base }) {
    const play = startPlay({ base });
    await play.ready;
    const [one, two] = [play.check(GOOD), play.run(FOREVER)];
    const both = Promise.all([rejects(one, /stopped/), rejects(two, /stopped/)]);
    play.stop();
    await both;
    await rejects(play.check(GOOD), /stopped/);
  },

  async "a panic of the compiler"({ startWorker, base }) {
    // The worker alone, as only a test asks it to fail: at the declaration `f`, always.
    const waiting = new Map();
    let ready;
    const isReady = new Promise((go) => { ready = go; });
    const worker = startWorker(new URL("play-worker.js", base).href, (m) => (m.ready !== undefined ? ready(m) : waiting.get(m.id)?.(m)));
    worker.post({ op: "start", wasm: new URL("vow.wasm", base).href, pack: new URL("vow.proofs", base).href, refused: [], panics: "f" });
    equal((await isReady).ready, true);
    const ask = (id, text) => new Promise((go) => { waiting.set(id, go); worker.post({ id, op: "check", files: { "main.vow": text }, root: "main.vow" }); });
    const { value: said } = await ask(1, GOOD);
    equal(codes(said), ["E2099"], "the declaration has the diagnostic");
    equal(GOOD.slice(said.diagnostics[0].from).startsWith("fn f("), true);
    equal(said.diagnostics[0].message, "internal error: checking `f` failed");
    const { value: other } = await ask(2, "fn g() -> i64 { true }\n");
    equal(codes(other).length, 1);
    assert(codes(other)[0] !== "E2099", "the next program is checked");
    worker.stop();
  },

  async "without the proofs, or with wrong ones"({ startPlay, bases }) {
    for (const base of bases) {
      const play = startPlay({ base });
      const said = await play.check(`import "std/list.vow";\n${PLAIN}`);
      equal(codes(said), ["E2035"], base);
      play.stop();
    }
  },

  async "what takes too long is given up"({ startPlay, base, slow }) {
    const play = startPlay({ base, patience: 1.5 });
    await play.ready;
    await play.check(GOOD);
    const start = performance.now();
    const said = await play.check(`${GOOD}${slow}`);
    if (said.ok) throw new Error(`it was not slow at all: ${performance.now() - start} ms`);
    equal(codes(said), ["E2038"], said.diagnostics[0].message);
    assert(said.diagnostics[0].message.startsWith("checking `slow` took too long in this browser"), said.diagnostics[0].message);
    assert((await play.check(GOOD)).ok, "the next program");
    play.stop();
  },
};

export async function runCases(context, report, wanted = []) {
  const play = context.startPlay({ base: context.base });
  await play.ready;
  let failed = 0;
  for (const [name, test] of Object.entries({ ...cases, ...context.more })) {
    if (wanted.length > 0 && !wanted.some((w) => name.includes(w))) continue;
    const start = performance.now();
    try {
      await test({ ...context, play });
      report(`ok      ${name} (${(performance.now() - start).toFixed(0)} ms)`);
    } catch (error) {
      failed++;
      report(`FAILED  ${name}: ${error.stack ?? error}`);
    }
  }
  play.stop();
  return failed;
}
