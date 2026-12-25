// No process of the browser is left when `Browser.close` returns: one that is could write into the directory that was removed.
//   node close.mjs DIR
import assert from "node:assert/strict";
import { existsSync, readdirSync, readFileSync } from "node:fs";
import { join } from "node:path";
import { Browser, findBrowser } from "./cdp.mjs";

const DIR = process.argv[2];
/** The processes that run, with their parents, from /proc. A dead one that nobody has waited for does not count. */
function processes() {
  const out = new Map();
  for (const id of readdirSync("/proc").filter((d) => /^\d+$/.test(d))) {
    try {
      const text = readFileSync(`/proc/${id}/stat`, "utf8"), rest = text.slice(text.lastIndexOf(")") + 2).split(" ");
      if (rest[0] !== "Z") out.set(Number(id), { parent: Number(rest[1]), started: rest[19] });
    } catch { /* it has just ended */ }
  }
  return out;
}

if (!findBrowser() || !existsSync("/proc/self/stat")) {
  console.error("skipping: no browser, or no /proc");
} else {
  for (let i = 0; i < 6; i++) {
    const dir = join(DIR, `${i}`), browser = await Browser.start(dir);
    for (let k = 0; k < 3; k++) await browser.page();
    const all = processes(), own = new Set([browser.child.pid]);
    for (let size = 0; size !== own.size;) {
      size = own.size;
      for (const [id, p] of all) if (own.has(p.parent)) own.add(id);
    }
    assert(own.size > 3, `the browser has ${own.size} processes`);
    await browser.close();
    const now = processes(), left = [...own].filter((id) => now.get(id)?.started === all.get(id)?.started && now.has(id));
    assert.deepEqual(left, [], "processes that are left");
    assert(!existsSync(dir), "the directory is there again");
  }
}
