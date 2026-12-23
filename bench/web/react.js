// The table of js-framework-benchmark for React or Preact, as its own entry there does it: rows are memoised.
import { build, BUTTONS } from "./vanilla.js";

export function component({ createElement: h, memo, useReducer }) {
  const change = (state, action) => {
    const { data, selected } = state;
    switch (action.type) {
      case "run": return { data: build(1000), selected: 0 };
      case "runlots": return { data: build(10000), selected: 0 };
      case "add": return { data: data.concat(build(1000)), selected };
      case "update": { const next = data.slice(0); for (let i = 0; i < next.length; i += 10) next[i] = { id: next[i].id, label: next[i].label + " !!!" }; return { data: next, selected }; }
      case "clear": return { data: [], selected: 0 };
      case "swaprows": { if (data.length <= 998) return state; const next = data.slice(0); [next[1], next[998]] = [data[998], data[1]]; return { data: next, selected }; }
      case "remove": return { data: data.filter((r) => r.id !== action.id), selected };
      case "select": return { data, selected: action.id };
    }
    return state;
  };
  const Row = memo(({ item, selected, dispatch }) => h("tr", { className: selected ? "danger" : "" },
    h("td", { className: "col-md-1" }, item.id),
    h("td", { className: "col-md-4" }, h("a", { onClick: () => dispatch({ type: "select", id: item.id }) }, item.label)),
    h("td", { className: "col-md-1" }, h("a", { onClick: () => dispatch({ type: "remove", id: item.id }) }, h("span", { className: "glyphicon glyphicon-remove", "aria-hidden": "true" }))),
    h("td", { className: "col-md-6" })), (a, b) => a.selected === b.selected && a.item === b.item);
  return function Main() {
    const [{ data, selected }, dispatch] = useReducer(change, { data: [], selected: 0 });
    return h("div", { className: "container" },
      h("div", { className: "jumbotron" }, BUTTONS.map(([id, text]) => h("button", { type: "button", id, key: id, onClick: () => dispatch({ type: id }) }, text))),
      h("table", { className: "table" }, h("tbody", null, data.map((item) => h(Row, { key: item.id, item, selected: selected === item.id, dispatch })))));
  };
}
