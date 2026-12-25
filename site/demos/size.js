// What the programs of the start page weigh as WebAssembly, built in the page. SPDX-License-Identifier: 0BSD
import { load } from "../js/checker.js";
import { plain } from "../js/text.js";
import { $, source } from "../js/demo.js";

const ALL = [["sum", "Index proofs", (s) => s.replace("i <= n", "i < n")], ["month", "Refinement types"], ["race", "Tasks that race"], ["greeting", "Effects with fakes"], ["strands", "Threads"], ["ferry", "Model checking"], ["search", "Tests that shrink"], ["seats", "Web pages"]];

export default async function (root) {
  const body = $("tbody", root), most = 72 * 1024;
  body.innerHTML = ALL.map(([, name]) => `<tr><th scope="row">${plain(name)}</th><td><span><i style="--part:0"></i><b></b></span></td></tr>`).join("");
  const vow = await load((s) => ($("b", body).textContent = s));
  if (!vow) return;
  for (const [i, [name, , change = (s) => s]] of ALL.entries()) {
    const text = change(await source(name)), files = name === "search" ? { "main.vow": text, "unique.vow": await source("unique") } : text;
    const r = await vow.build(files, { page: name === "seats" }), row = body.children[i];
    $("b", row).textContent = r.ok ? `${(r.size / 1000).toFixed(1)} kB` : "Not built";
    $("i", row).style.setProperty("--part", Math.min(1, (r.size ?? 0) / most));
  }
}
