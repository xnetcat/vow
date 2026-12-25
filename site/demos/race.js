// Four tasks that wait as long as the reader's browser says, and ropes as long as each of them really ran. SPDX-License-Identifier: 0BSD
import { again, load, shareMemory } from "../js/checker.js";
import { calm, colour, play, straight, tape } from "../js/rope.js";
import { $, css, mono, run, sans, source, stage } from "../js/demo.js";

export const NO_THREADS = "Your browser does not let this page share memory between threads. The program runs with `vow run`.";

export default function (root) {
  const button = $(".do", root), hint = $(".hint", root), slot = {};
  let waits = [900, 420, 1300, 700], ran = null, time = 0;
  const say = (s) => { hint.textContent = s; };

  const redraw = stage($("canvas", root), ({ g, w, h }) => {
    const small = w < 420, W = small ? 12 : 16, left = 92, right = w - (small ? 66 : 86), row = h / 4, most = 1500, x = (ms) => left + (ms / most) * (right - left);
    g.textBaseline = "middle";
    waits.forEach((wait, i) => {
      const y = row * (i + 0.5), won = ran?.first === i, end = ran ? Math.min(ran.took[i], time) : 0;
      g.font = sans(15, won && time >= ran.took[i] ? 700 : 500); g.textAlign = "left"; g.fillStyle = css("--ink"); g.fillText(`Server ${i}`, 0, y);
      // Where it would have the file
      g.strokeStyle = css("--soft"); g.lineWidth = 2; g.setLineDash([3, 6]); g.beginPath(); g.moveTo(left, y); g.lineTo(x(wait), y); g.stroke(); g.setLineDash([]);
      g.beginPath(); g.moveTo(x(wait), y - row * 0.3); g.lineTo(x(wait), y + row * 0.3); g.strokeStyle = css("--ink"); g.lineWidth = 3; g.stroke();
      const far = Math.max(left + W * 1.6, x(end));
      straight(g, left, far, y, { width: W, ink: colour(won ? "orange" : "blue") }); tape(g, [[far - W, y], [far - W / 2, y]], W, css("--ink"));
      g.textAlign = "left"; g.font = mono(14, 600); g.fillStyle = css(won && time >= ran.took[i] ? "--red" : "--ink");
      g.fillText(ran && time >= ran.took[i] ? (won ? `${ran.took[i]} ms` : "stopped") : `${wait} ms`, Math.max(x(wait), ran ? x(end) : 0) + 10, y);
    });
  });

  async function go() {
    button.disabled = true;
    try {
      if (!(await load(say))) return;
      say("");
      const text = await source("race"), next = Array.from({ length: 4 }, () => 300 + Math.floor(Math.random() * 101) * 10);
      if (new Set(next).size < 4) next[0] = 1310;
      let shared = false;
      const r = await run(text, { args: next.map(String), seconds: 9 }, (s) => { if (/share memory/.test(s)) shared = true; else say(s); });
      if (shared) { if (await shareMemory("race")) return say("The page is loaded again, so that it can share memory."); return say(NO_THREADS.replaceAll("`", "")); }
      if (!r) return;
      const took = [];
      for (const m of r.output.matchAll(/^(\d) (?:has it|stopped) after (\d+) ms$/gm)) took[+m[1]] = +m[2];
      waits = next;
      ran = { took, first: +/^first: (\d)/m.exec(r.output)[1] };
      const end = Math.max(...took), done = () => say(`Server ${ran.first} had it after ${took[ran.first]} ms. The others stopped.`);
      if (calm()) { time = end; redraw(); return done(); }
      // As fast as it was
      play(slot, (t) => { time = t * 1000; redraw(); if (time < end) return true; done(); return false; });
    } finally { button.disabled = false; }
  }
  button.onclick = go;
  if (sessionStorage.again === "race") { again(); root.scrollIntoView({ block: "center" }); go(); }
}
