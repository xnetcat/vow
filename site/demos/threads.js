// The same work with one, two, four and eight threads: a rope of as many strands, as long as it took here. SPDX-License-Identifier: 0BSD
import { again, load, shareMemory } from "../js/checker.js";
import { colour, isDark, straight, tape } from "../js/rope.js";
import { $, css, mono, run, sans, source, stage } from "../js/demo.js";
import { NO_THREADS } from "./race.js";

const THREADS = [1, 2, 4, 8], UP_TO = 2000000;

export default function (root) {
  const button = $(".do", root), hint = $(".hint", root), took = new Map();
  const say = (s) => { hint.textContent = s; };
  const redraw = stage($("canvas", root), ({ g, w, h }) => {
    const small = w < 420, W = small ? 15 : 19, left = 100, right = w - 80, row = h / 4, most = Math.max(...took.values(), 1);
    const strands = ["#ff5a2b", "#fff8e8", isDark() ? "#4a68ff" : "#2338b8", "#ffd338", "#8f1f00", "#7fe0d0", "#8fa6ee", "#a67c00"];
    g.textBaseline = "middle";
    THREADS.forEach((n, i) => {
      const y = row * (i + 0.5), ms = took.get(n), end = ms ? left + Math.max(24, (ms / most) * (right - left)) : left + 74;
      g.textAlign = "left"; g.font = sans(15, 500); g.fillStyle = css("--ink"); g.fillText(`${n} ${n === 1 ? "thread" : "threads"}`, 0, y);
      straight(g, left, end, y, { width: W, ink: { ...colour("blue"), dark: "#14183d" }, strands: strands.slice(0, n) });
      tape(g, [[end - W, y], [end - W / 2, y]], W, css("--ink"));
      if (ms) { g.font = mono(14, 600); g.fillText(`${ms} ms`, end + W * 0.6, y); }
    });
  });
  async function go() {
    button.disabled = true;
    try {
      if (!(await load(say))) return;
      const text = await source("strands");
      let primes;
      took.clear();
      for (const n of THREADS) {
        say(`Counting with ${n} ${n === 1 ? "thread" : "threads"}`);
        let shared = false;
        const r = await run(text, { args: [String(n), String(UP_TO)], seconds: 10 }, (s) => { if (/share memory/.test(s)) shared = true; else say(s); });
        if (shared) { if (await shareMemory("threads")) return say("The page is loaded again, so that it can share memory."); return say(NO_THREADS.replaceAll("`", "")); }
        if (!r) return;
        const [, count, ms] = /^(\d+) primes in (\d+) ms/.exec(r.output);
        took.set(n, Math.max(1, +ms));
        primes = count;
        redraw();
      }
      say(`${(+primes).toLocaleString("en")} primes below ${UP_TO.toLocaleString("en")}, each time. This machine has ${navigator.hardwareConcurrency ?? "some"} processors.`);
    } finally { button.disabled = false; }
  }
  button.onclick = go;
  if (sessionStorage.again === "threads") { again(); root.scrollIntoView({ block: "center" }); go(); }
}
