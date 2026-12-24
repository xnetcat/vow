// How fast play.js is, the same in Node and in a page. `run.mjs --speed` runs it in both. Milliseconds, the median of several.

const LINES = Array.from({ length: 11 }, (_, i) => `fn step${i}(n: i64, ghost low: Eq(Bool, 0 <= n, true)) -> i64 {\n  if n < ${i + 10} { n + ${i} } else { n }\n}\n`);
const PLAIN = `${LINES.join("")}fn use(n: i64) -> i64 { if 0 <= n { step3(n) } else { 0 } }\n\nproc main() -> i64 {\n  use(3) - 6\n}\n`; // 40 lines
const MAP = `import "std/map.vow";\n${PLAIN}`;
const HELLO = 'proc main() -> i64 { std.print_line("hello"); 0 }\n';

const median = (all) => all.sort((a, b) => a - b)[all.length >> 1];
const time = async (f) => {
  const start = performance.now();
  await f();
  return performance.now() - start;
};

export async function speed({ startPlay, base }, report) {
  const tell = (what, all, goal) => report(`${what}: ${median(all).toFixed(1)} ms, best ${Math.min(...all).toFixed(1)}${goal ? ` (goal ${goal})` : ""}`);
  const starts = [], firsts = [], maps = [], runs = [];
  let play;
  for (let i = 0; i < 5; i++) {
    play?.stop();
    starts.push(await time(() => { play = startPlay({ base }); return play.ready; }));
    firsts.push(await time(() => play.check(PLAIN)));
    maps.push(await time(() => play.check(MAP)));
    runs.push(await time(() => play.run(HELLO)));
  }
  tell("start, until it is ready", starts, 300);
  tell("the first check, right after it", firsts);
  tell("the first check with std/map.vow", maps);
  tell("the first run of hello", runs);
  for (const [name, text, goal] of [["a program of 40 lines", PLAIN, 20], ["the same with std/map.vow", MAP, 60]]) {
    await play.check(text);
    const [inside, before, quiet] = [[], [], []];
    for (let i = 0; i < 30; i++) {
      inside.push(await time(() => play.check(text.replace("step3(n)", `step3(n) + ${i}`))));
      before.push(await time(() => play.check(text.replace("n + 0", `n + ${i + 100}`))));
      quiet.push(await time(() => play.check(text.replace("step3(n)", `step3(n) + ${i + 50}`), { proved: false })));
    }
    tell(`a keystroke in ${name}, near its end`, inside, goal);
    tell(`a keystroke in ${name}, in its first function`, before, goal);
    tell(`a keystroke in ${name}, near its end, without \`proved\``, quiet);
  }
  const again = [];
  for (let i = 0; i < 12; i++) {
    again.push(await time(() => play.run(HELLO.replace("hello", `hello ${i}`))));
    await new Promise((go) => setTimeout(go, 150)); // the next worker is started when nobody waits for it
  }
  tell("compiling and running hello", again, 100);
  play.stop();
}
