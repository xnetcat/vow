// The table of js-framework-benchmark written by hand: one row is a template that is copied, and every change goes
// straight to the elements it is about.
const A = "pretty large big small tall short long handsome plain quaint clean elegant easy angry crazy helpful mushy odd unsightly adorable important inexpensive cheap expensive fancy".split(" ");
const C = "red yellow blue green pink brown purple brown white black orange".split(" ");
const N = "table chair house bbq desk car pony cookie sandwich burger pizza mouse keyboard".split(" ");
const pick = (l) => l[Math.floor(Math.random() * l.length)];
let next = 1;
export const build = (n) => Array.from({ length: n }, () => ({ id: next++, label: `${pick(A)} ${pick(C)} ${pick(N)}` }));

export const BUTTONS = [["run", "Create 1,000 rows"], ["runlots", "Create 10,000 rows"], ["add", "Append 1,000 rows"], ["update", "Update every 10th row"], ["clear", "Clear"], ["swaprows", "Swap Rows"]];

export function start(root) {
  root.innerHTML = `<div class="container"><div class="jumbotron">${BUTTONS.map(([id, t]) => `<button type="button" id="${id}">${t}</button>`).join("")}</div><table class="table"><tbody></tbody></table></div>`;
  const body = root.querySelector("tbody");
  const template = document.createElement("template");
  template.innerHTML = '<tr><td class="col-md-1"> </td><td class="col-md-4"><a> </a></td><td class="col-md-1"><a><span class="glyphicon glyphicon-remove" aria-hidden="true"></span></a></td><td class="col-md-6"></td></tr>';
  const row = template.content.firstChild;
  let data = [], selected = null;
  const append = (rows) => {
    for (const r of rows) {
      const tr = row.cloneNode(true);
      tr.firstChild.firstChild.data = r.id;
      const label = tr.childNodes[1].firstChild;
      label.firstChild.data = r.label;
      tr.row = r;
      r.tr = tr;
      r.text = label.firstChild;
      body.appendChild(tr);
    }
    data = data.concat(rows);
  };
  const clear = () => { body.textContent = ""; data = []; selected = null; };
  const actions = {
    run: () => { clear(); append(build(1000)); },
    runlots: () => { clear(); append(build(10000)); },
    add: () => append(build(1000)),
    update: () => { for (let i = 0; i < data.length; i += 10) data[i].text.data = data[i].label += " !!!"; },
    clear,
    swaprows: () => {
      if (data.length <= 998) return;
      const a = data[1], b = data[998], after = b.tr.nextSibling;
      body.insertBefore(b.tr, a.tr.nextSibling);
      body.insertBefore(a.tr, after);
      data[1] = b;
      data[998] = a;
    },
  };
  root.addEventListener("click", (e) => {
    const button = e.target.closest("button");
    if (button) { actions[button.id](); return; }
    const a = e.target.closest("a"), tr = e.target.closest("tr");
    if (!a) return;
    if (a.parentNode === tr.childNodes[1]) { if (selected) selected.className = ""; selected = tr; tr.className = "danger"; }
    else { data.splice(data.indexOf(tr.row), 1); if (selected === tr) selected = null; tr.remove(); }
  });
}
