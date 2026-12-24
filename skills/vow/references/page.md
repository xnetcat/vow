# A page in the browser

A page is `init`, `update` and `view` over a linear state; the three exports are always the same.
Build with `vow build page.vow --target web -o site` and serve the directory.

```vow
import "std/ui.vow";

type Model : Own { model(count: i64) }
type Msg { add(n: i64), reset }          // messages are copyable: no strings

fn view(ref s: Model) -> html.Node(Msg) {
  let plus = html.on(Msg, html.label("button", "One more"), "click", Msg.add(1));
  let e = html.add(Msg, html.el("main"), html.number(Msg, html.el("p"), s.count));
  html.add(e, plus)
}

proc free(s: Model) { match s { model(count) => Unit.unit } }

proc init(ref data: Str, ref url: Str) -> ui.Step(Model, Msg) { ui.done(Model.model(0)) }

proc update(s: Model, m: Msg, ref input: ui.Input) -> ui.Step(Model, Msg) {
  match s {
    model(count) => match m {
      add(n) => ui.done(Model.model(count + n)),   // input.text: what was typed
      reset => ui.done(Model.model(0)),
    }
  }
}

export proc page.start(data: Str, url: Str) -> ui.Page(Model, Msg) { ui.start(data, url, init) }
export proc page.step(p: ui.Page(Model, Msg), event: Str) -> ui.Page(Model, Msg) {
  ui.step(p, event, update, view)
}
export proc page.stop(p: ui.Page(Model, Msg)) { ui.stop(p, free) }

proc main() {                     // `vow run` shows the first view
  let s = Model.model(2);
  let e = view(s);
  print_line(html.render(e));
  html.free(e);
  free(s);
}
// prints: <main><p>2</p><button>One more</button></main>
```

Effects (requests, timers, storage, addresses) are added to the step: `ui.fetch`, `ui.after`, `ui.go`, `ui.store`;
JSON is `std/json.vow`; a server for the page is `std/site.vow`. All of it: [A page](https://xnetcat.github.io/vow/docs/web.md).
