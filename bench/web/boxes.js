// The table of `rows_kit.vow` written by hand: the same elements with the same rules, which are here a style sheet of its own.
import { build, BUTTONS } from "/vanilla.js";

const CSS = `
body { margin: 0 }
:where(#app *) { box-sizing: border-box; display: block; margin: 0; padding: 0; border: 0 solid; font: inherit; color: inherit; background: none; appearance: none; text-align: inherit }
#app { font: 0.9375rem/1.375rem system-ui, sans-serif; background: #eaf0ee; color: #221338; min-height: 100dvh }
.all { display: flex; flex-direction: column; gap: 1rem; padding: 1rem }
.bar { display: flex; align-items: center; flex-wrap: wrap; gap: .5rem }
.button { display: flex; align-items: center; padding: .375rem .625rem; border: 1px solid #c8d3d0 }
.table { display: flex; flex-direction: column }
.row { display: flex; align-items: center; gap: .5rem; padding: .375rem .5rem; border-width: 1px 0 0; border-color: #c8d3d0 }
.chosen { background: #d2e6e2 }
.a { flex-shrink: 0; width: 5rem } .b { flex-shrink: 0; width: 20rem } .d { flex: 1 1 0%; min-width: 0 }
.pick { cursor: pointer; color: #0b6e69 } .remove { width: .75rem; height: .75rem; background: #84798f }`;

export function start(root) {
  const sheet = new CSSStyleSheet();
  sheet.replaceSync(CSS);
  document.adoptedStyleSheets.push(sheet);
  root.innerHTML = `<div class="all"><div class="bar">${BUTTONS.map(([id, t]) => `<button type="button" class="button" id="${id}">${t}</button>`).join("")}</div><div role="table" class="table"></div></div>`;
  const body = root.querySelector("[role=table]");
  const template = document.createElement("template");
  template.innerHTML = '<div role="row" class="row"><div role="cell" class="a"> </div><div role="cell" class="b"><button type="button" class="pick"> </button></div><div role="cell" class="a"><button type="button" class="remove" aria-label="Remove"></button></div><div role="cell" class="d"></div></div>';
  const row = template.content.firstChild;
  let data = [], selected = null;
  const append = (rows) => {
    for (const r of rows) {
      const e = row.cloneNode(true);
      e.firstChild.firstChild.data = r.id;
      const label = e.childNodes[1].firstChild;
      label.firstChild.data = r.label;
      e.row = r;
      r.e = e;
      r.text = label.firstChild;
      body.appendChild(e);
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
      const a = data[1], b = data[998], after = b.e.nextSibling;
      body.insertBefore(b.e, a.e.nextSibling);
      body.insertBefore(a.e, after);
      data[1] = b;
      data[998] = a;
    },
  };
  root.addEventListener("click", (e) => {
    const b = e.target.closest("button");
    if (!b) return;
    if (b.id) { actions[b.id](); return; }
    const row = b.closest(".row");
    if (b.className === "pick") { if (selected) selected.className = "row"; selected = row; row.className = "row chosen"; }
    else { data.splice(data.indexOf(row.row), 1); if (selected === row) selected = null; row.remove(); }
  });
}
