# A page in the browser

A page is `init`, `update` and `view` over a state of your own. The three exports are always the same. Build it with `vow build page.vow --target web -o site` and serve the directory.

```vow
import "std/ui.vow";

type Model : Own { model(count: i64) }
type Msg { add(n: i64), reset }          // messages are copied: no strings

fn view(ref s: Model) -> html.Node(Msg) {
  let e = html.add(html.el(Msg, "main"), html.number(html.el(Msg, "p"), s.count));
  html.add(e, html.on(html.label(Msg, "button", "One more"), "click", Msg.add(1)))
}

proc init(ref data: Str, ref url: Str) -> ui.Step(Model, Msg) { ui.done(Model.model(0)) }

proc update(s: Model, m: Msg, ref input: ui.Input) -> ui.Step(Model, Msg) {
  let model(count) = s;
  match m {
    add(n) => ui.done(Model.model(count + n)),   // `input.text`: what was typed
    reset => ui.done(Model.model(0)),
  }
}

proc free(s: Model) { match s { model(count) => Unit.unit } }

export proc page.start(data: Str, url: Str) -> ui.Page(Model, Msg) { ui.start(data, url, init) }
export proc page.step(p: ui.Page(Model, Msg), event: Str) -> ui.Page(Model, Msg) { ui.step(p, event, update, view) }
export proc page.stop(p: ui.Page(Model, Msg)) { ui.stop(p, free) }

proc main() {                     // `vow run` shows a view
  let s = Model.model(2);
  let e = view(s);
  print_line(html.render(e));
  html.free(e);
  free(s);
}
// prints: <main><p>2</p><button>One more</button></main>
```

To test `update`, call it with `let input = ui.Input.input("", 0, 0, 0);`, free that with `match input { input(text, n, x, y) => Str.drop(text) }`, take the result apart with `match step { step(s, effects) => .. }` and free the effects with
`vec.free_all(effects, fn(e) => ui.free_effect(e))`. Requests, timers, storage and addresses are effects that are added to a step: `ui.fetch`, `ui.after`, `ui.store`, `ui.go`. The server's side
is `std/site.vow`. All of it is in [Web pages](https://xnetcat.github.io/vow/docs/web.md).
