# Web pages

A page in Vow is a state, messages and a view, built with one command. You write no JavaScript, and the server can be in the same program.

| Import | Has |
|---|---|
| `std/html.vow` | elements, attributes, text and events; writing them as HTML; reading the fields of forms |
| `std/ui.vow` | the page in a browser, and effects such as requests and timers |
| `std/ui/parts.vow` | parts of a page that are drawn again only when their value changes |
| `std/json.vow` | reading and writing JSON |
| `std/site.vow` | the server's part: the files of a page, and the page with its first view in it |
| `std/work.vow` | work in the background |

## A page

```vow
import "std/ui.vow";

type Model : Own { model(count: i64) }

type Msg { add(n: i64), reset }

fn button(label: Str, m: Msg) -> html.Node(Msg) {
  html.on(html.attr(Msg, html.label("button", label), "type", "button"), "click", m)
}

// What a state looks like: always the whole page.
fn view(ref s: Model) -> html.Node(Msg) {
  let e = html.el(Msg, "main");
  let e = html.add(e, html.label("h1", "Cups of tea"));
  let count = html.number(html.attr(Msg, html.el("p"), "aria-live", "polite"), s.count);
  let e = html.add(e, count);
  let e = html.add(e, button("One more", Msg.add(1)));
  if s.count == 0 { e } else { html.add(e, button("Start again", Msg.reset)) }
}

proc free(s: Model) { match s { model(count) => Unit.unit } }

// The first state.
proc init(ref data: Str, ref url: Str) -> ui.Step(Model, Msg) {
  ui.done(Model.model(0))
}

// The state after a message.
proc update(s: Model, m: Msg, ref input: ui.Input) -> ui.Step(Model, Msg) {
  match s {
    model(count) => match m {
      add(n) => ui.done(Model.model(count + n)),
      reset => ui.done(Model.model(0)),
    },
  }
}

export proc page.start(data: Str, url: Str) -> ui.Page(Model, Msg) {
  ui.start(data, url, init)
}

export proc page.step(p: ui.Page(Model, Msg), event: Str) -> ui.Page(Model, Msg) {
  ui.step(p, event, update, view)
}

export proc page.stop(p: ui.Page(Model, Msg)) { ui.stop(p, free) }

// Not used by the page: `vow run` shows what it looks like.
proc main() {
  let s = Model.model(2);
  let e = view(s);
  print_line(html.render(e));
  html.free(e);
  free(s);
}
// prints: <main><h1>Cups of tea</h1><p aria-live="polite">2</p><button type="button">One more</button><button type="button">Start again</button></main>
```

To see it in a browser:

```sh
vow build tea.vow --target web -o tea --title "Tea"
python3 -m http.server --directory tea        # or any other server for files
```

- The **state** is a type of your own. It can hold vectors, strings and maps.
- A **message** says what happened. Its type holds numbers and no strings, since messages are copied. What the user typed comes beside it, in
  `input`.
- `update` takes the state and a message and gives the next state.
- `view` gives the whole page for a state. The library finds what is different from what is shown and changes only that, at most once for each
  frame of the browser.
- The three exports are always the same.
- `main` has no part in the page. Here it lets `vow run` print the first view; in an application with a server it is the server. `view` and
  `update` can also be called in a `proc test.NAME() -> Bool`.

## Elements

`html.el("p")` is an empty element. The functions that add to it take it and give it back.

| Function | Adds |
|---|---|
| `html.attr(e, name, value)` | an attribute; a second one with the same name replaces the first |
| `html.flag(e, name, on)` | an attribute without a value, such as `disabled`, when `on` |
| `html.class(e, names)` | classes, to those that are there |
| `html.text(e, s)`, `html.show(e, s)` | text: the first takes the string, the second borrows it |
| `html.number(e, n)` | a number as text |
| `html.add(e, child)` | a child |
| `html.each(e, v, f)` | one child for each value of a vector |
| `html.key(e, n)`, `html.key_text(e, s)` | what makes it the same element in another order |
| `html.value(e, s)`, `html.checked(e, on)`, `html.selected(e, on)` | what a field shows now |
| `html.on(e, event, m)`, `html.on_key(e, key, m)`, `html.instead(e, event, m)` | messages |

`html.label(tag, s)` is an element with a text in it. Where nothing says the type of the messages it is the first argument, `html.el(Msg, "p")`; without
events it can be `Unit`. What is there only sometimes is an `if`, and a list is `html.each`:

```vow
import "std/html.vow";

type Fruit : Own { fruit(id: i64, name: Str, left: i64) }

type Msg { buy(id: i64) }

fn row(ref f: Fruit) -> html.Node(Msg) {
  let e = html.show(html.key(Msg, html.el("li"), f.id), f.name);
  if f.left == 0 {
    html.add(html.class(e, "gone"), html.label("small", "sold out"))
  } else {
    html.add(e, html.on(Msg, html.label("button", "Buy"), "click", Msg.buy(f.id)))
  }
}

fn list(ref fruits: vec.Vec(Fruit)) -> html.Node(Msg) {
  html.each(Msg, Fruit, html.el("ul"), fruits, fn(i, ref f) => row(f))
}

proc main() {
  let v = vec.push(vec.new(Fruit), Fruit.fruit(1, "Figs & dates", 3));
  let v = vec.push(v, Fruit.fruit(2, "<b>Pears</b>", 0));
  let e = list(v);
  print_line(html.render(e));
  html.free(e);
  vec.free_all(v, fn(f) => match f { fruit(id, name, left) => Str.drop(name) });
}
// prints: <ul><li>Figs &amp; dates<button>Buy</button></li><li class="gone">&lt;b&gt;Pears&lt;/b&gt;<small>sold out</small></li></ul>
```

**Keys.** Give the elements of a list a key when they can move, or when one in the middle can go. With its key an element keeps its focus, its
selection, what is typed into it and its place in the document. Without keys the first is changed into the new first, and so on. Of two children with
the same key only the first can keep its element. Keys may come from strangers: their hash has a secret of the instance
([internals/speed.md](internals/speed.md#keys-that-an-attacker-chooses)).

**Fields.** The attribute `value` is what a field has at first. `html.value` is what it shows now, after each change of the page. Use it when the state
has the text. The cursor stays where it is while the user types.

## No string can add markup

A string that is given to a function of `std/html.vow` cannot add an element, an attribute or a script, or end the place it stands in, neither in
the text of a server nor in the browser.

```vow
import "std/html.vow";

proc main() {
  let e = html.label(Unit, "a", "</a><script>alert(1)</script>");
  let e = html.attr(e, "href", " java\nscript:alert(1)");
  let e = html.attr(e, "title", "\" onclick=\"alert(1)");
  let e = html.attr(e, "onclick", "alert(1)");
  let e = html.add(Unit, html.el("p"), e);
  print_line(html.render(e));
  html.free(e);
}
// prints: <p><a href="about:invalid#refused" title="&quot; onclick=&quot;alert(1)" data-refused="onclick">&lt;/a&gt;&lt;script&gt;alert(1)&lt;/script&gt;</a></p>
```

- An unsafe address becomes `about:invalid#refused`, a forbidden element `<refused-tag>`, and an attribute that was left out is named in
  `data-refused`. None of it is an error at run time.
- Refused are `script` elements, attributes that begin with `on`, `srcdoc`, names that are no names, and addresses other than relative ones,
  `http:`, `https:`, `mailto:` and `tel:`; for the picture of an `img` also `data:image/` and `blob:` are allowed.
- To get around it there are `html.unchecked_html`, `html.unchecked_attr` and `html.unchecked_script`. Search for `unchecked` to review a program.
- `html.data(id, json)` puts JSON into the page for a script, in an element that is not run.
- Not covered: how a `style` attribute or `html.add_css` changes the look of the page, and where a relative or `https:` address leads.

This is tested, not proved: `crates/cli/tests/browser/html.mjs` puts hostile strings into every place of many trees, and a browser must read back the
tree that was built.

## Events

| Event | `input.text` | `input.number` |
|---|---|---|
| `input`, `change` | the text of the field | 1 when a checkbox is on |
| `submit` | the fields of the form, as `name=ada&age=36` | 0 |
| `keydown` and others of keys | the key, as in `html.on_key` | 1 when it repeats |
| `click` in a link | its address | 0 |
| `paste`, `drop`, `dragstart` | the text that is carried | how many files |
| others of the pointer | "" | 0 |

`input.x` and `input.y` are the place of the pointer in the window. An event goes to the nearest element around it that has a handler, and only to
that one; it is dropped when that element is no longer in the page. A key is written `Enter`, `ArrowUp`, `a`, `?`, `Ctrl+s`, `Ctrl+Shift+k`.

What the browser itself would do is prevented for `submit`, `html.on_key` and `html.instead`, except for a click on a link that is meant for a new
tab.

## A form

The fields come with the message when the form is sent, so a field needs no message of its own. Without scripts the browser sends the same form to
the server in the same format, and `html.field` reads both.

```vow
import "std/ui.vow";

type Model : Own { model(email: Str, problem: Str, done: Bool) }

type Msg { send }

fn free(s: Model) -> Unit {
  match s {
    model(email, problem, done) => {
      Str.drop(email);
      Str.drop(problem)
    },
  }
}

// What is wrong with an address, or "". The same function is for the server that gets the form.
fn problem(ref email: Str) -> Str {
  match text.find_byte(email, 64, 1) {
    none => "This address has no @ in it.",
    some(at) => if at + 1 < Str.len(email) { "" } else { "Something is missing after the @." },
  }
}

fn view(ref s: Model) -> html.Node(Msg) {
  if s.done {
    html.attr(Msg, html.label("p", "Thank you."), "role", "status")
  } else {
    let wrong = if Str.len(s.problem) == 0 { false } else { true };
    let field = html.attr(Msg, html.el("input"), "id", "email");
    let field = html.attr(html.attr(field, "name", "email"), "type", "email");
    let field = html.attr(field, "value", Str.clone(s.email));
    let field = if wrong {
      html.attr(html.attr(field, "aria-invalid", "true"), "aria-describedby", "wrong")
    } else {
      field
    };
    let form = html.attr(
      html.flag(Msg, html.el("form"), "novalidate", true), "method", "post"
    );
    let form = html.add(
      form, html.attr(Msg, html.label("label", "E-mail address"), "for", "email")
    );
    let form = html.add(form, field);
    let form = if wrong {
      html.add(
        form, html.show(html.attr(Msg, html.el("p"), "id", "wrong"), s.problem)
      )
    } else {
      form
    };
    html.on(html.add(form, html.label("button", "Subscribe")), "submit", Msg.send)
  }
}

proc update(s: Model, m: Msg, ref input: ui.Input) -> ui.Step(Model, Msg) {
  free(s);
  let email = match html.field(input.text, "email") {
    some(typed) => {
      let t = text.trim(typed);
      Str.drop(typed);
      t
    },
    none => "",
  };
  let why = problem(email);
  if Str.len(why) == 0 {
    ui.done(Model.model(email, why, true))
  } else {
    ui.focus(Model, Msg, ui.done(Model.model(email, why, false)), "email")
  }
}

// What the page shows after the form was sent with `fields`.
proc after(fields: Str) -> Str {
  let input = ui.Input.input(fields, 0, 0, 0);
  let step = update(Model.model("", "", false), Msg.send, input);
  match input { input(fields, number, x, y) => Str.drop(fields) };
  match step {
    step(s, effects) => {
      vec.free_all(effects, fn(e) => ui.free_effect(e));
      let e = view(s);
      free(s);
      let shown = html.render(e);
      html.free(e);
      shown
    },
  }
}

proc main() {
  print_line(after("email=ada%40example.org"));
  print_line(after("email=ada"));
}
// prints: <p role="status">Thank you.</p>
// prints: <form novalidate="" method="post"><label for="email">E-mail address</label><input id="email" name="email" type="email" value="ada" aria-invalid="true" aria-describedby="wrong"><p id="wrong">This address has no @ in it.</p><button>Subscribe</button></form>
```

- `html.field(form, name)` gives the first field with that name, decoded, or `none`. An unchecked checkbox sends nothing.
- Every field needs a `label` whose `for` is its `id`, or an `aria-label`. `aria-describedby` ties the message to the field, and `ui.focus` leads
  there.
- `problem` is called on both sides: in the page so that the user knows at once, on the server because a request can come from anywhere.
- To send a form from JavaScript of your own, call `form.requestSubmit()`. A `submit` event that a script makes reaches the program, too, and in
  Firefox it also sends the form if nothing prevents that, for example before the program runs.

## Effects: requests, timers, addresses, storage

`update` starts nothing itself. It returns the next state with a list of effects: `ui.done(s)` has none, and each of these functions adds one to a
step. What comes of it is a message.

| Function | Message |
|---|---|
| `ui.fetch(step, name, method, url, body, ok, failed)` | `ok` with the body for a status from 200 to 299; else `failed` with the status in `input.number`, or 0 when no answer came within 30 seconds |
| `ui.after(step, name, ms, m)`, `ui.every(..)` | `m` once, or again and again |
| `ui.listen(step, name, event, m)` | `m` for an event of the window: `popstate`, `online`, `keydown`, `resize`, .. |
| `ui.shortcut(step, name, key, m)` | `m` for a key pressed anywhere |
| `ui.socket(step, name, url, heard, closed)` | `heard` with each text that the server sends over a WebSocket; `closed` once with the code in `input.number`, 1006 when there is no connection |
| `ui.events(step, name, url, event, heard, closed)` | `heard` with the data of each event of that name (`"message"` without one) from the server; the browser connects again by itself, and `closed` comes when it gives up |
| `ui.stored(step, key, ok, failed)` | `ok` with what is stored in this browser, `failed` when nothing is |
| `ui.custom(step, name, kind, text, ok, failed)` | what a JavaScript function gives or throws |
| `ui.cancel(step, name)` | none, and none any more from the effect with this name |
| `ui.send(step, name, text)` | none: sends `text` over the WebSocket with this name, once it is connected |
| `ui.store`, `ui.forget`, `ui.go`, `ui.replace`, `ui.back`, `ui.load`, `ui.title`, `ui.focus`, `ui.select`, `ui.reveal` | none |

**Late results.** An effect takes the place of the one before it with the same name, whose result is then dropped, also when it is already on its way.
So of two searches the later one counts, and a timer that is started again starts from the beginning. The name "" is for effects that do not replace
each other. After `page.stop` no message comes.

A field that searches while the user types, 200 milliseconds after the last key:

```vow
import "std/ui.vow";
import "std/json.vow";

type Found : Own { nothing, looking, failed(why: Str), found(names: vec.Vec(Str)) }

type Model : Own { model(find: Str, found: Found) }

// `typed`: in the field; `ask`: some time after the last of them; the others: from the server.
type Msg {
  typed,
  ask,
  answer,
  no_answer,
}

fn free_found(f: Found) -> Unit {
  match f {
    nothing => Unit.unit,
    looking => Unit.unit,
    failed(why) => Str.drop(why),
    found(names) => vec.free_all(names, fn(s) => Str.drop(s)),
  }
}

// `{"names": ["Ada", ..]}`: whatever else comes is a failure, or left out.
proc read(ref body: Str) -> Found {
  match json.parse(body) {
    error(e) => Found.failed(json.message(body, e)),
    ok(v) => {
      let names = json.items(v, "names", fn(ref x) => json.as_str(x, "?"));
      json.free(v);
      Found.found(names)
    },
  }
}

fn show_found(ref f: Found) -> html.Node(Msg) {
  match f {
    nothing => html.el("p"),
    looking => html.label("p", "Looking .."),
    failed(why) => html.attr(html.show(Msg, html.el("p"), why), "role", "alert"),
    found(names) => html.each(
      Msg, Str, html.el("ul"), names,
      fn(i, ref name) => html.show(Msg, html.el("li"), name)
    ),
  }
}

fn view(ref s: Model) -> html.Node(Msg) {
  let field = html.attr(Msg, html.el("input"), "type", "search");
  let field = html.attr(field, "aria-label", "Name");
  let field = html.on(html.value(field, Str.clone(s.find)), "input", Msg.typed);
  html.add(html.add(Msg, html.el("main"), field), show_found(s.found))
}

proc update(s: Model, m: Msg, ref input: ui.Input) -> ui.Step(Model, Msg) {
  match s {
    model(find, found) => match m {
      typed => {
        Str.drop(find);
        let s = Model.model(Str.clone(input.text), found);
        ui.after(Model, Msg, ui.done(s), "ask", 200, Msg.ask)
      },
      ask => {
        let url = html.put_field("/people?limit=20", "name", Str.clone(find));
        free_found(found);
        let s = Model.model(find, Found.looking);
        ui.fetch(
          Model, Msg, ui.done(s), "people", "GET", url, "", Msg.answer, Msg.no_answer
        )
      },
      answer => {
        free_found(found);
        ui.done(Model.model(find, read(input.text)))
      },
      no_answer => {
        free_found(found);
        let why = $"There is no answer: {input.text}";
        ui.done(Model.model(find, Found.failed(why)))
      },
    },
  }
}
```

**A WebSocket.** `ui.cancel` with its name closes it. When `closed` comes, start it again after a while with `ui.after`;
`examples/chat.vow` does, and has the server too (`std/websocket.vow`, [`IO.md`](IO.md)). Messages that are no text close
the connection, with the code 1003.

**Addresses.** `ui.go` shows another address of the same site without loading it, and `ui.replace` does so without a new entry in the history. `init` gets
the first address as `url`, and `ui.listen(step, "address", "popstate", m)` the others, from `ui.go` and from the back button. Build such a page
with `--base /`, and let the server send the same page for each address.

## Work in the background

While `update` or `view` runs, the page stands still. What takes longer than a few milliseconds belongs into a thread ([`THREADS.md`](THREADS.md)): `spawn` it
in `update`, and let it send what it finds into a channel of `Str`. The effect `work.receive(step, name, r, m, ended)` gives the page the message `m`
for each text, in `input.text`, and `ended` when all senders are closed.

```vow
import "std/work.vow";

type Model : Own { model(primes: i64, busy: Bool) }
type Msg { start, cancel, more, done }

proc is_prime(n: i64) -> Bool {
  loop (d: i64 = 2) -> Bool {
    if n < d * d { break(true) } else { if 0 < d { if i64.rem(n, d) == 0 { break(false) } else { continue(d + 1) } } else { break(false) } }
  }
}

// The thread. It says how many primes it has found after every 10000 numbers, and ends when nobody wants to know.
proc count(to: i64, out: chan.Sender(Str)) {
  loop (n: i64 = 2, k: i64 = 0) -> Unit {
    if to <= n { break(Unit.unit) } else {
      let k = if is_prime(n) { k + 1 } else { k };
      let wanted = if i64.rem(n, 10000) == 0 {
        match chan.send(out, $"{k}") { sent => true, refused(s) => { Str.drop(s); false } }
      } else { true };
      if wanted { continue(n + 1, k) } else { break(Unit.unit) }
    }
  }
  chan.close(out)
}

proc update(m: Model, msg: Msg, ref input: ui.Input) -> ui.Step(Model, Msg) {
  match m {
    model(primes, busy) => match msg {
      start => match chan.new(Str, 4) {
        ends(out, results) => {
          spawn count(10000000, out);
          let s = ui.done(Model, Msg, Model.model(0, true));
          work.receive(s, "count", results, Msg.more, Msg.done)
        },
      },
      more => ui.done(Model.model(option.or(text.parse_i64(input.text), primes), busy)),
      done => ui.done(Model.model(primes, false)),
      cancel => ui.cancel(Model, Msg, ui.done(Model.model(primes, false)), "count"),
    },
  }
}
```

- **Progress** is what the thread sends. It waits when the channel is full.
- **Cancelling** is `ui.cancel`, or another effect with the same name. The next `chan.send` of the thread is then refused, so a thread that may be
  cancelled sends something now and then.
- **The page's own thread never waits for another one.** `chan.send` or `chan.recv` in an export of the page, outside of a `spawn`, is `E3060`. `par let` in
  `update` or `view` runs in order.
- **Pauses.** The threads share the memory and the lock of its allocator, which is held for less than a millisecond, with one exception: when a thread asks
  for more than 1008 bytes and no free block is large enough, all small blocks that were freed are put together first. That takes about 30
  milliseconds for a million of them, and the page may have to wait for it.
- **An `extern proc` that a thread calls runs on the page**, and holds it up.
- **Two headers.** Browsers let threads share memory only when the page and its files come with these, over https or from localhost:

```text
Cross-Origin-Opener-Policy: same-origin
Cross-Origin-Embedder-Policy: require-corp
```

  `std/site.vow` sends them for a page that has threads. Without them the program does not start, and the console of the browser says why. With them
  the page may load something from another site only if that sends `Cross-Origin-Resource-Policy: cross-origin` (or CORS headers, with the attribute
  `crossorigin`), and it cannot reach a window of another site that it opens, which some sign-in windows need.

`examples/web/queens.vow` is a whole application with several threads, progress and a button that cancels.

## Parts that are drawn again only when they change

`view` runs from the beginning for every change. For a long list, give what each row shows as a value, and add the row with `keep`. While the page has a part with
the same value, `show` does not run for it and its elements are not compared.

```vow
// parts.vow. vow build parts.vow --target web -o list
// prints: <ul><li class="chosen">Bread</li></ul>
import "std/hash.vow";
import "std/ui/parts.vow";

type Row : Own { row(id: i64, label: Str) } derive (free, hash)
type Model : Own { model(rows: vec.Vec(Row), chosen: i64) } derive (free)
type Msg { choose(id: i64) }

type Part : Own { line(r: Row, chosen: Bool) } derive (hash)

fn show(ref p: Part) -> html.Node(Msg) {
  match p {
    line(r, chosen) => {
      let e = html.on(html.show(html.key(html.el(Msg, "li"), r.id), r.label), "click", Msg.choose(r.id));
      if chosen { html.class(e, "chosen") } else { e }
    },
  }
}

fn view(ref m: Model, keep: (e: html.Node(Msg), ref p: Part) -> html.Node(Msg)) -> html.Node(Msg) {
  vec.fold(m.rows, html.el(Msg, "ul"), fn(e, ref r) => keep(e, Part.line(r, r.id == m.chosen)))
}

proc init(ref data: Str, ref url: Str) -> ui.Step(Model, Msg) {
  ui.done(Model.model(vec.push(vec.push(vec.new(Row), Row.row(1, "Bread")), Row.row(2, "Milk")), 1))
}

proc update(m: Model, msg: Msg, ref input: ui.Input) -> ui.Step(Model, Msg) {
  let model(rows, chosen) = m;
  match msg { choose(id) => ui.done(Model.model(rows, id)) }
}

fn Page() -> Own { parts.Page(Model, Msg, Part, Part.hash, show) }
export proc page.start(data: Str, url: Str) -> Page() { parts.start(data, url, init) }
export proc page.step(p: Page(), event: Str) -> Page() { parts.step(event, Part.hash, show, p, update, view) }
export proc page.stop(p: Page()) { parts.stop(p, Model.free) }

proc main() {
  let m = Model.model(vec.push(vec.new(Row), Row.row(1, "Bread")), 1);
  let e = parts.whole(m, show, view);
  let page = html.render(e);
  html.free(e);
  print_line(page);
  Str.drop(page);
  Model.free(m);
}
```

`Part.line(r, ..)` lends the row and copies nothing. `parts.whole` draws every part: a server gives its result to `site.page`, and tests can read it.

A part cannot show what its value does not have. `show` gets nothing else, it is a `fn` and so cannot ask the clock, and it belongs to the type of the page. A function that
takes something from around it is another one:

```vow-error
// expect: E2002
import "std/hash.vow";
import "std/ui/parts.vow";
type Model : Own { model(names: vec.Vec(Str), chosen: i64) }
type Part : Own { line(name: Str) } derive (hash)
type Msg { none }
fn show_as(ref p: Part, chosen: i64) -> html.Node(Msg) {
  match p { line(name) => html.number(html.show(Msg, html.el("li"), name), chosen) }
}
fn show(ref p: Part) -> html.Node(Msg) { show_as(p, 0) }
fn Page() -> Own { parts.Page(Model, Msg, Part, Part.hash, show) }
fn view(ref m: Model, keep: (e: html.Node(Msg), ref p: Part) -> html.Node(Msg)) -> html.Node(Msg) {
  vec.fold(m.names, html.el(Msg, "ul"), fn(e, ref name) => keep(e, Part.line(name)))
}
proc update(m: Model, msg: Msg, ref input: ui.Input) -> ui.Step(Model, Msg) { ui.done(m) }
export proc page.step(p: Page(), event: Str) -> Page() {
  let chosen = p.page.state.chosen;
  parts.step(event, Part.hash, fn(ref p) => show_as(p, chosen), p, update, view)
}
```

- `derive (hash)` looks at every field. A hash of 64 bits that you write yourself and that leaves a field out shows the old part when only that field changes. It is not made for
  a type with a `map.Map` or a decimal number in it (`E1041`).
- Two values with the same hash are the same part. The hash has 64 bits and depends on a secret that is drawn when the page starts, so which values share one is chance and
  another one each time. It is no cryptographic hash. `-0.0` and `0.0` have the same one.
- `keep` gives the parent. Nothing can be added to a part from outside, and a part has no parts in it.
- Parts keep their messages: a handler in a row that was not drawn again works, wherever the row has moved.

## JSON

```vow
import "std/json.vow";

type Job : Own { job(id: i64, title: Str, tags: vec.Vec(Str)) } derive (free, json)

proc show(ref s: Str) {
  match json.read(s, Job.from_json) {
    ok(j) => { std.print_line(json.write(j, Job.to_json)); Job.free(j) },
    error(why) => std.print_line(why),
  }
}

// By hand, where members may be missing.
proc title(ref s: Str) -> Str {
  let ok(v) = json.parse(s) else { error(e) => json.message(s, e) };
  let t = json.str(v, "title", "(no title)");
  json.free(v);
  t
}

proc main() {
  show("{\"tags\": [\"a\", \"\\u00e9\"], \"title\": \"x\", \"id\": 7}");
  show("{\"tags\": [\"a\", 2], \"title\": \"x\", \"id\": 7}");
  std.print_line(title("{\"id\": 7}"));
  std.print_line(title("{\"id\": 7,}"));
}
// prints: {"id":7,"title":"x","tags":["a","é"]}
// prints: .tags[1]: a string is expected
// prints: (no title)
// prints: line 1, column 10: a name in quotes is expected here
```

- `derive (schema)` writes `T.schema()`, the JSON Schema of `T`, and `json.schema_object`, `json.schema_field` and their neighbours build one by hand.
- `json.take`, `json.add` and `json.clone` take a tree of values apart and put it together.
- `json.int`, `json.num`, `json.bool`, `json.str` and `json.items` look for a member and take what to give when it is missing or of another kind.
  `json.maybe_int` and the others tell the difference, and `json.member` reads a member with a function of the program.
- `json.object`, `json.put_int`, `json.put_str`, `json.put` and `json.list_of` build a value by hand, and `json.to_str` writes it, without spaces.
- An integer that fits an `i64` is exact. Every other number is the nearest `f64`, and reads back as the same one. Infinities and NaN become `null`.
- Of a name that comes twice the last one counts, as in JavaScript.
- Refused are everything that RFC 8259 does not allow, half a surrogate pair, numbers beyond every `f64`, and more than 256 levels
  (`json.parse_deep` takes another limit).

## A complete application

The page and its server in one file. What an entry is, when it is in order, its form in JSON and what the page looks like are written once. The first page
comes from the server as HTML, and the program in the browser takes over the elements that are there. Without scripts the form still works.

```vow
// A guest book: the server and the page in one file.
//   vow build book.vow --target web -o book-site --base / --title "Guest book"
//   vow run book.vow -- book-site 8080
// native only: `main`, for the sockets of the server
import "std/ui.vow";
import "std/json.vow";
import "std/site.vow";
import "std/env.vow";
import "std/shared.vow";

// ----- Both sides: what there is, its rules, its form in JSON -----

// `derive` writes `Entry.free`, `Entry.to_json` and `Entry.from_json`.
type Entry : Own { entry(name: Str, words: Str) } derive (free, json)

// Why nobody can write this, or "".
fn problem(ref name: Str, ref words: Str) -> Str {
  if Str.len(name) == 0 { "Who are you?" } else {
    if Str.len(words) == 0 { "Write a few words." } else {
      if 500 < Str.len(name) + Str.len(words) { "This is too long." } else { "" }
    }
  }
}

proc write_book(ref b: vec.Vec(Entry)) -> Str { json.to_str(json.of_vec(b, Entry.to_json)) }

proc read_book(ref s: Str) -> json.As(vec.Vec(Entry)) {
  json.read(s, proc(ref v) => json.read_vec(v, Entry.from_json, Entry.free))
}

// ----- Both sides: what it looks like -----

type Model : Own { model(book: vec.Vec(Entry), name: Str, words: Str, note: Str) } derive (free)

type Msg { name, words, send, saved, refused }

fn labelled(id: Str, label: Str, field: html.Node(Msg)) -> html.Node(Msg) {
  let field = html.attr(html.attr(field, "id", Str.clone(id)), "name", Str.clone(id));
  let label = html.attr(Msg, html.label("label", label), "for", id);
  html.add(html.add(Msg, html.el("p"), label), field)
}

fn show_entry(ref e: Entry) -> html.Node(Msg) {
  html.add(html.show(Msg, html.el("li"), e.words), html.show(Msg, html.el("cite"), e.name))
}

fn view(ref s: Model) -> html.Node(Msg) {
  let name = html.on(html.value(Msg, html.el("input"), Str.clone(s.name)), "input", Msg.name);
  let words = html.on(html.value(Msg, html.el("textarea"), Str.clone(s.words)), "input", Msg.words);
  let form = html.attr(Msg, html.el("form"), "method", "post");
  let form = html.add(form, labelled("name", "Your name", name));
  let form = html.add(form, labelled("words", "Your words", words));
  let form = html.add(form, html.label("button", "Write it down"));
  let note = html.attr(html.show(Msg, html.el("p"), s.note), "role", "status");
  let form = html.on(html.add(form, note), "submit", Msg.send);
  let list = html.each(Msg, Entry, html.el("ol"), s.book, fn(i, ref e) => show_entry(e));
  let e = html.add(Msg, html.el("main"), html.label("h1", "Guest book"));
  html.add(html.add(e, form), list)
}

// ----- The browser -----

// `data`: what the server put into the page, and made the elements from that are there.
proc init(ref data: Str, ref url: Str) -> ui.Step(Model, Msg) {
  let book = match read_book(data) { ok(b) => b, error(why) => { Str.drop(why); vec.new() } };
  ui.done(Model.model(book, "", "", ""))
}

proc send(book: vec.Vec(Entry), name: Str, words: Str) -> ui.Step(Model, Msg) {
  let who = text.trim(name);
  let what = text.trim(words);
  let why = problem(who, what);
  let ok = Str.len(why) == 0;
  let e = Entry.entry(who, what);
  let body = json.write(e, Entry.to_json);
  Entry.free(e);
  let s = ui.done(Model, Msg, Model.model(book, name, words, why));
  if ok { ui.fetch(s, "send", "POST", "/entries", body, Msg.saved, Msg.refused) } else { Str.drop(body); s }
}

proc update(s: Model, m: Msg, ref input: ui.Input) -> ui.Step(Model, Msg) {
  match s {
    model(book, name, words, note) => {
      Str.drop(note);
      match m {
        name => { Str.drop(name); ui.done(Model.model(book, Str.clone(input.text), words, "")) },
        words => { Str.drop(words); ui.done(Model.model(book, name, Str.clone(input.text), "")) },
        send => send(book, name, words),
        saved => match read_book(input.text) {
          ok(new) => {
            vec.free_all(book, Entry.free);
            Str.drop(words);
            ui.focus(Model, Msg, ui.done(Model.model(new, name, "", "Thank you.")), "words")
          },
          error(why) => ui.done(Model.model(book, name, words, why)),
        },
        refused => ui.done(Model.model(book, name, words, $"Not saved: {input.text}")),
      }
    },
  }
}

export proc page.start(data: Str, url: Str) -> ui.Page(Model, Msg) { ui.start(data, url, init) }

export proc page.step(p: ui.Page(Model, Msg), event: Str) -> ui.Page(Model, Msg) {
  ui.step(p, event, update, view)
}

export proc page.stop(p: ui.Page(Model, Msg)) { ui.stop(p, Model.free) }

// ----- The server -----

// What the threads of the server share.
type Shelf : Own { shelf(site: site.Site, book: vec.Vec(Entry)) }

proc drop_shelf(s: Shelf) { match s { shelf(site, book) => { site.free(site); vec.free_all(book, Entry.free) } } }

// The shelf after a request, and what it answers.
fn Answer() -> Own { shared.Did(Shelf, http.Response) }

fn answer(s: Shelf, r: http.Response) -> Answer() { shared.Did.did(s, r) }

// The page with the book as it is.
proc show_page(s: Shelf, status: i64, note: Str) -> Answer() {
  let shelf(site, book) = s;
  let data = write_book(book);
  let m = Model.model(book, "", "", note);
  let mk(ok, headers, body) = site.page(site, "", view(m), data);
  let model(book, name, words, note) = m;
  Str.drop(name);
  Str.drop(words);
  Str.drop(note);
  answer(Shelf.shelf(site, book), http.Response.mk(status, headers, body))
}

// One field of a form, without the space around it.
proc field(ref form: Str, name: Str) -> Str {
  match html.field(form, name) { none => "", some(s) => { let t = text.trim(s); Str.drop(s); t } }
}

type Added : Own { ok(s: Shelf), refused(s: Shelf, why: Str) }

fn add(s: Shelf, e: Entry) -> Added {
  let why = problem(e.name, e.words);
  if Str.len(why) == 0 {
    let shelf(site, book) = s;
    Str.drop(why);
    Added.ok(Shelf.shelf(site, vec.push(book, e)))
  } else { Entry.free(e); Added.refused(s, why) }
}

// The form as a browser sends it itself: without scripts, or before they run.
proc take_form(s: Shelf, ref body: Str) -> Answer() {
  match add(s, Entry.entry(field(body, "name"), field(body, "words"))) {
    ok(s) => answer(s, http.Response.mk(303, http.add(http.Headers.nil, "location", "/"), "")),
    refused(s, why) => show_page(s, 422, why),
  }
}

// An entry as JSON, from the program in the browser. The answer is the whole book.
proc take_json(s: Shelf, ref body: Str) -> Answer() {
  let ok(e) = json.read(body, Entry.from_json) else { error(why) => answer(s, http.text(400, why)) };
  match add(s, e) {
    ok(s) => { let r = http.text(200, write_book(s.book)); answer(s, r) },
    refused(s, why) => answer(s, http.text(422, why)),
  }
}

proc route(s: Shelf, own: Bool, ref q: http.Request, ref path: Str) -> Answer() {
  // Any other site could make a browser send a form here, or read the book under a name of its own.
  if !own { answer(s, http.text(403, "This is only for the page of this server.")) }
  else if Str.eq(q.method, "GET") {
    if Str.eq(path, "/") { show_page(s, 200, "") } else {
      let r = match site.file(s.site, path) { some(file) => content.fit(q, file), none => http.text(404, "There is nothing here.") };
      answer(s, r)
    }
  }
  else if !Str.eq(q.method, "POST") { answer(s, http.text(405, "")) }
  else if Str.eq(path, "/") { take_form(s, q.body) }
  else if Str.eq(path, "/entries") { take_json(s, q.body) }
  else { answer(s, http.text(404, "")) }
}

// Each thread has a handle to the shelf.
fn Handle() -> Own { shared.Cell(Shelf) }

// The answer is the last one of its connection, so that no page keeps a thread.
proc turn(h: Handle(), w: http.Waiting, q: http.Request) -> http.Turn(Handle()) {
  let own = site.is_own(w, q);
  let r = shared.use(h, q, proc(s, q) => {
    let path = http.path(q.target);
    let r = route(s, own, q, path);
    Str.drop(path);
    http.drop_request(q);
    r
  });
  let mk(status, hs, body) = r;
  http.Turn.go(Handle(), h, http.respond(w, http.Response.mk(status, http.Headers.cons("connection", "close", hs), body)))
}

proc leave(h: Handle()) { shared.drop(h, drop_shelf) }

// Sixteen threads read requests and write answers, and use the shelf in turn.
proc run(s: site.Site, l: net.Listener) -> i64 {
  let h = shared.new(Shelf.shelf(s, vec.new()));
  let r = http.serve_with(Handle(), Handle(), l, 16, http.limits(), h, proc(ref h: Handle()) => shared.clone(h), turn, leave);
  leave(h);
  match r { ok => 0, error(code) => { io.eprint_line(io.message(code)); 1 } }
}

proc main() -> i64 {
  let ok(args) = env.args() else { error(code) => code };
  let dir = text.nth(args, 0, "book-site");
  let port = text.nth(args, 1, "8080");
  text.drop_list(args);
  let n = option.or(text.parse_i64(port), -1);
  Str.drop(port);
  let opened = site.open(dir);
  Str.drop(dir);
  let ok(s) = opened else { failed(why) => { std.print_line(why); 1 } };
  match net.listen(net.local(n)) {
    error(code) => { site.free(s); print_line(io.message(code)); 1 },
    ok(l) => { print_line(std.push_i64("Open http://127.0.0.1:", n)); run(s, l) },
  }
}
// prints: There is no index.html made by `vow build --target web`.
```

- `site.open(dir)` reads the directory of the page once. `site.file(s, path)` is the answer for one of its files, with its type, a tag and how long to
  keep it, or `none`. No path of a request reaches the file system. A link in the directory to a file in it is that file; one that leads out of it is an error. `content.fit(q, r)` then sends it compressed, or not again when the browser has it
  ([`HTTP.md`](HTTP.md)).
- `site.page(s, title, view, data)` is the answer with the page: `view` in its place, and `data` for `init`. Where the view is not what the page shows for
  this data, the page is corrected, and what the user has typed, ticked or chosen is kept in its field. That is the one
  with the same `id`; without an `id` the one in the same place with the same `name` and `type`.
- `site.page_styled(s, title, css, view, data)` has a style sheet in the page as well, until the program runs: for controls of `std/ui/kit.vow`
  ([`UI.md`](UI.md#the-first-picture-from-the-server)).
- `site.is_own(w, q)` is true for a request that asks for this server as `localhost`, `127.0.0.1` or `[::1]` and that no page of another site made; on a server with TLS a page
  without is another site. Following a link from another site to a page of yours is allowed, and nothing else: no picture, script or frame of yours in a page of theirs, also not of another
  name under your domain. The table in [`HTTP.md`](HTTP.md#pages-of-other-sites) has each case, with old browsers. Ask it before every answer that is not for everybody, also to a `GET`: a page of another site can have its own name lead to this machine. **A server that
  others reach under a name has to give it**: `site.is_own_as(w, q, "shop.example")`, with commas between several and without ports; behind a proxy that is the name which the proxy sends.
- `page.start` is given the text of the script that `site.page` wrote, or `""`, whatever ids the view has. A script of your own finds what `html.data(id, json)` holds with
  `document.querySelector("script#ID")`: an element of the view, or a heading in Markdown, can have the same id.
- The page has a `content-security-policy` that allows scripts only from files of this server.
- The book is in a cell (`std/shared.vow`), and one request after the other uses it. The threads wait for their clients outside of that, and a connection
  on which nothing comes holds none.

A type can say what the server and the page tell each other: `derive (api)` makes the router of the server from it, and `page.fetch` sends a call from the page
([`LIBRARY.md`](LIBRARY.md#stdapivow-stdapiwirevow-and-stdapipagevow)). `examples/books/` is an application of this kind.

`examples/webapp/` is a larger application, with the shared part, the page and the server in files of their own.

## `vow build --target web`

```sh
vow build FILE --target web [-o DIR] [--title TEXT] [--lang TAG] [--base PATH] [--style FILE] [--script FILE] [--threads]
```

| File | Is |
|---|---|
| `app.HASH.wasm` | the program |
| `app.HASH.js` | `web/vow.js` and `web/vow-ui.js` without comments, and the start of the page |
| `worker.HASH.js` | what each thread runs, only for a program with threads |
| `app.HASH.css` | the style sheet given with `--style` |
| `own.HASH.js` | the module given with `--script` |
| `index.html` | the page, which names the others |

- `HASH` is from the content, so a browser may keep such a file for ever. `index.html` must be asked for again (`cache-control: no-cache`). A new build
  removes the files of the one before, and no others.
- `--base` is what the addresses in `index.html` start with. Without it they are relative, which is right for a page with one address. A page with several
  needs `--base /`.
- The server must give `.wasm` the type `application/wasm`, and may compress all files. For a small page they are about 30 KB together with gzip.
- A program without the three exports is `E3058`. An `extern proc` that nothing implements is `E3900`; `--script` names a JavaScript module that exports
  `imports` for them, `effects` for `ui.custom` and `patience` ("Programs that never end"):

```text
export const effects = { copy: (text) => navigator.clipboard.writeText(text) };
export const imports = { "chart.draw": { params: ["str"], result: "unit", fn: (data) => {} } };
```

To put a page into one that exists, build with `--target wasm` and call `mount(element, fetch("app.wasm"), options)` of `web/vow-ui.js`.

## A module for JavaScript

```sh
vow build prog.vow --target wasm --loader    # prog.wasm, and vow.js beside it
```

`vow.js` loads the module, in a page, in Node 22.3 or later, in Bun and in Deno; its first lines describe all of it. A program with threads gets
`vow-threads.js`, `vow-worker.js` and `vow-net.js` as well. This runs a program with Node:

```text
import { readFile } from "node:fs/promises";
import { loadVow } from "./vow.js";

const app = await loadVow(readFile("prog.wasm"), { args: process.argv.slice(2) });
process.exitCode = await app.main();
```

What it prints goes to the standard output byte for byte, in a page to the console, or as text to the function given as `stdout`; the option `output: (stream, bytes) => {}` takes the bytes.
A file with `export` functions needs no `main`: call them as `app.exports.add(2, 3)`.

`--loader` writes types for TypeScript, too: `vow.d.ts`, and `prog.d.ts` with the exports. A handle has the type of its value:

```text
import type { Exports } from "./prog.d.ts";
import type { VowHandle } from "./vow.js";
const app = await loadVow<Exports>(readFile("prog.wasm"));
const t: VowHandle<"Tally"> = app.exports["tally.new"]("tea");
```

[`examples/hosts`](../examples/hosts) has one program that answers requests in a server of Node and in a Cloudflare Worker. A worker may not compile a module
while it runs, so `loadVow` also takes one that is compiled already, which is what `import module from "./shop.wasm"` gives there. The worker is tested in Node
with the same limits, not at Cloudflare.

## A module for WASI

```sh
vow build prog.vow --target wasi          # prog.wasm
wasmtime run --dir . prog.wasm a b
```

The module imports functions of WASI preview 1, so it needs no `vow.js`: wasmtime, `node:wasi` and Bun run it. An `extern proc` is an import, too, which the
host has to give it. `--small` works as above.

- The program sees the directories that the host gives it. A path belongs to the longest name that it begins with. An absolute path is looked for only
  under names that begin with `/`: with `--dir .`, `/etc/hosts` is not `./etc/hosts` as it is for programs in C and Rust. Outside of the directories, the
  error is 13, "permission denied".
- `node:wasi` is no protection against a program that you do not trust, as the documents of Node say. It follows a link in the middle of a path, so
  `up/secret` is outside of the directory when `up` is a link to `..`: for reading, for writing and for new directories. Bun and wasmtime refuse that.
- `node:wasi` of Node 22 (seen with 22.24) sometimes ends the process with a segmentation fault, with modules of other compilers, too. Node 24 does not, nor does
  Node 22 with `--no-turbo-fast-api-calls`.
- `/dev/stdin`, `/dev/stdout` and `/dev/stderr` are the streams of the program, whatever the directories are.
- WASI cannot say in which directory the program runs: `fs.current_dir` is the error 38, and so is `fs.real_path` of a path that does not begin with `/`.
- WASI has times of files from 1970 on. A time that seems to be before December 1901 is taken for one after the year 2262, and is the last that an `i64` can say.
- WASI has no permissions of files: `mode` in `fs.Metadata` is 0, a file that is created has those that the host chooses, and
  `fs.set_mode`, `fs.set_owner`, `fs.copy_access` and extended attributes are the error 38, "function not implemented".
- WASI preview 1 has neither threads nor a way to open a socket. A program that reaches one of them does not build (`E3900`). Sockets are in
  [WASI 0.2](#a-program-as-a-component).
- wasmtime takes a status from 126 on for an error of its own and ends with another one.

## A program as a component

```sh
vow build prog.vow --target wasi2         # prog.wasm and prog.wit
wasmtime run --dir . prog.wasm a b
jco run prog.wasm a b
```

`--target wasi2` makes a component for hosts of WASI 0.2, such as wasmtime and jco: `main` is `wasi:cli/run`. It needs no adapter. The interfaces are those of
version 0.2.0, which every later 0.2 has, too. `prog.wit` names the ones that this program imports: a program that prints needs `wasi:cli/stdout`,
`wasi:cli/exit`, `wasi:io/streams` and `wasi:io/error`, and one without files does not ask for them. A call that only has a path, such as `fs.exists`, needs the files, too.

It has what a module for WASI has, and sockets:

```sh
vow build examples/fetch.vow --target wasi2 -o fetch.wasm
wasmtime run -S inherit-network -S allow-ip-name-lookup --dir . --dir /etc/ssl fetch.wasm https://example.com/ page.html
```

`/etc/ssl` has the certificates that this machine trusts, on most Linux systems.

- `net`, `http` and `tls` work with deadlines and tokens. The host decides about the network: wasmtime gives a program none without `-S inherit-network`, and no names
  without `-S allow-ip-name-lookup`. Without the first, `net.connect` is the error 13, "permission denied", and without the second a name is the error 5,
  "input or output error".
- The errors are those of Linux, but for these:
  - An IPv4 address that is written as one of IPv6 (`::ffff:127.0.0.1`) is the error 22. Use the IPv4 address.
  - Writing to the standard output is the error 5 when its disk is full, because hosts do not say why a stream failed. A file is the error 28.
  - After the other side has reset a connection, each further call may be 104 again, where Linux says it once. `net.finish_writing` is no error then.
  - A file has less than 2⁵³ bytes: to seek behind that is the error 22, and to write there or to give a file such a size 27.
- WASI 0.2 cannot start a thread. A program that reaches `spawn` or `task.threads` does not build (`E3900`), and with it `http.serve` and
  what else answers several connections at once. Channels, tokens and `par let` work in the one thread. A server that takes one connection after the
  other uses `net.accept` and `http.next`.
- A program ends as right or wrong: WASI 0.2 has no other statuses. Each status but 0 is 1 in wasmtime.
- `export`s of the program have no effect. For them, see the next section. An `extern proc` is an import of the component.
- Paths, the names of the streams, permissions and the current directory are as in a module for WASI, and a time before 1970 is what the host makes of it: 0 in
  wasmtime.
- Names of files, arguments and the environment are UTF-8. Another name is the error 84.
- When a connection is closed, or its writing is finished, before the other side has taken everything, the rest is sent while the program waits for something
  else or ends, for at most 10 seconds then.
- jco 1.44.0 ends the program when a write to a file fails, for instance because the disk is full, and says of a closed or full standard output that everything was written.

## A component

```text
type Tally : Own { mk(name: Str, n: i64) } derive (free)

export fn new(name: Str) -> Tally { Tally.mk(name, 0) }
export fn add(t: Tally, n: i64) -> Tally { match t { mk(name, m) => Tally.mk(name, m + n) } }
export fn count(ref t: Tally) -> i64 { match t { mk(name, n) => n } }
export fn end(t: Tally) -> Str { match t { mk(name, n) => name } }
```

`vow build tally.vow --target component` writes `tally.wasm`, a component as the
[component model](https://component-model.bytecodealliance.org) describes it, and `tally.wit`, from which tools for Rust, C, Go, Python and JavaScript make what
calls it:

```text
package vow:tally;

interface api {
  resource tally;
  add: func(t: tally, n: s64) -> tally;
  count: func(t: borrow<tally>) -> s64;
  end: func(t: tally) -> string;
  new: func(name: string) -> tally;
}

world tally {
  export api;
}
```

| Vow | WIT |
|---|---|
| `i64`, `f64`, `Bool` | `s64`, `f64`, `bool` |
| `Str`, `ref Str` | `string` |
| a linear type `T`, `ref T` | a resource `t`, `borrow<t>` |
| `Unit` as a result | no result |
| `extern proc f(..) = "host" "name"` | an import `name` of the interface `host` |

- Without a linear type among the exports there is no interface, and the world exports the functions: `wasmtime run --invoke 'add(1, 2)' prog.wasm`.
- WIT has small letters and `-`: `half.of` and `halfOf` are `half-of`. Two names that become one are `E3900`, also those of an `extern proc` and its host.
- A resource has a destructor. When a host drops a value that it owns, the value is freed as `?` would do it ([`LANGUAGE.md`](LANGUAGE.md#69-passing-a-failure-on)):
  with `T.free`, `Bytes.drop`, `vec.free_all` and the like. A value that an export takes (`t: Tally`) belongs to the program, and the destructor does not free it.
  Dropping a `borrow<t>` frees nothing. A host must not drop a value while a call that borrows it is running, for instance in an import that the call
  uses: the canonical ABI forbids it, but jco 1.44.0 lets it happen, and the call then reads freed memory.
- A type of an export that nothing frees is `E3900`, because its host may drop a value at any time. Write `derive (free)` at the type, or a `T.free` of your
  own, which may be a `proc` and call the host.
- A `Str` that is not UTF-8 ends the component when it is a result.
- An export tests its conditions (`where`), which stand above it in the `.wit` file, and traps if one is false. One that cannot be tested is `E4048`.
- The exports may use hash maps, whose secret is from `wasi:random`, and files, streams, clocks, random numbers, the environment and sockets as
  [a program](#a-program-as-a-component) may. The component imports the interfaces that they need, and its `.wit` file says which:

  ```text
  export proc now() -> i64 { time.now() }      // import wasi:clocks/wall-clock@0.2.0;
  ```

  An export that closed a connection returns when the host has sent everything or says that the connection is over, or after 10 seconds: nobody may call the component again.
  A component whose exports only compute imports nothing. Files bring in `wasi:clocks/wall-clock`, too, whose type their times have.
- Threads are `E3900`, and so are more than 16 parameters (a string counts as two) and an `extern proc` with a string.
- What would end a program is a trap, without a message.
- `main` is not in a component. [`--target wasi2`](#a-program-as-a-component) is for a whole program.

## Servers

A program that opens a socket has threads as WebAssembly, also without a `spawn` of its own. In Node, Bun and Deno the thread that loaded it does what is asked of
its sockets, and each other thread sleeps until it has its answer. `net`, `http` and `tls` work as natively, with deadlines, tokens and signals:

```sh
vow build examples/http_server.vow --target wasm --loader -o server.wasm
```

```text
import { readFile } from "node:fs/promises";
import { loadVow } from "./vow.js";

const app = await loadVow(readFile("server.wasm"), { args: ["8080"] });
process.exitCode = await app.main();
```

- The example answered 79,000 requests a second in Node, 87,000 in Bun, 63,000 in Deno and 180,000 as a native program: 8 connections that stay open, from
  one client in Node on the same Mac (ARM64).
  That was measured before connections that wait for a request held no thread. The server waits once more for each request now, which in these engines
  costs about as much as a read.
- `main` and `app.call(..)` may use sockets. `app.exports.f(..)` runs on the thread that loaded the program, which must not wait: there they are the error
  `io.unsupported()`, as in a browser.
- A token that waits for the standard input as well (`task.ready`) is that error, too: Node cannot tell whether something is there without taking it.
- These engines take every connection at once. Beyond as many as `listen` was told to keep (1024 with `net.listen`), those that nobody has accepted are reset.
- A signal is for all programs that one process has loaded, and each hears it. It ends the process when none of them listens for it any more.
- A signal that was ignored when Node started has its usual effect after the program has stopped listening for it.
- What was sent before the program ends still goes out, for at most two seconds if the other side does not take it.
- In Deno 2.9 a connection breaks (error 32) if one side has finished writing without having sent anything and the other sends more than the
  buffers hold. In Node, in Bun and natively the write waits, and a deadline ends it with error 11.

## What JavaScript may pass to a program

An `export` function may take and give `i64`, `Bool`, `f64`, `Unit` ([`LANGUAGE.md`](LANGUAGE.md) 9.4), and

- **strings**: `s: Str` or `ref s: Str`, and as the result. In JavaScript they are strings;
- **one linear value**, such as the state of an application: `s: T` or `ref s: T`, and as the result. JavaScript gets a handle that shows only the name of
  the type.

```vow
import "std/text.vow";

type Tally : Own { tally(words: Str, count: i64) }

export fn tally.start() -> Tally { Tally.tally("", 0) }

export fn tally.count(t: Tally, word: Str) -> Tally {
  match t {
    tally(words, count) => {
      Str.drop(words);
      Tally.tally(word, count + 1)
    },
  }
}

export fn tally.show(ref t: Tally) -> Str {
  std.push_i64(text.push_byte(Str.clone(t.words), 32), t.count)
}

export fn tally.free(t: Tally) -> Unit { match t { tally(words, count) => Str.drop(words) } }

proc main() {}
```

```text
const { exports } = await loadVow(fetch("tally.wasm"));
let t = exports["tally.start"]();
t = exports["tally.count"](t, "tea");      // the handle from before is used up
exports["tally.show"](t);                   // "tea 1": `ref` only borrows it
exports["tally.free"](t);
exports["tally.free"](t);                   // an Error: nothing was called
```

The checker proves that the program uses such a value exactly once. On the other side `web/vow.js` keeps the count: a handle that was used, has another type,
comes from another program, or is borrowed by a running call is an error that is thrown before the program runs. A value that is dropped in JavaScript is
not freed. JavaScript that calls the functions of the module directly with numbers of its own, or writes to its memory, is outside of the guarantee.

The type of the linear value must not depend on a parameter (`E3055`), there is at most one besides strings (`E3056`), and names that begin with `vow.` are
the runtime's (`E3057`). A library for C may have more than one such value, so `vow check` accepts that, and a build for WebAssembly says `E3056`. After an export that stops with `abort`, or in which an import throws, every later call is an error.

```vow-error
// expect: E3055
type Row(n: i64) : Own { row(words: Str) }

export fn row(n: i64, words: Str) -> Row(n) { Row.row(n, words) }
```

## Programs that never end

A page whose program computes for more than ten seconds without coming back is ended: it stays as it is, the tab goes on, and the error, whose name is
`VowPatience`, is given to `failed` or written to the console. `patience` in the options of `mount` is another limit, in milliseconds. For a page of
`--target web` it stands in the file that `--script` names:

```text
export const patience = 60000;    // or Infinity
```

What counts is one call into the program, such as one event, and how long it computes. A function of the page that it calls counts for at most ten
milliseconds each time, so `confirm()` may wait for the user.

A module that is loaded with `loadVow` is asked to go on for ever, unless it is given a limit. It has to be built for that:

```sh
vow build prog.vow --target wasm --stoppable --loader
```

```text
const app = await loadVow(fetch("prog.wasm"), { patience: 200 });
app.exports.search("text");       // throws after 200 ms, and then every call does
```

`patience` for a module that was built without `--stoppable` is an error when it is loaded. Modules with threads and pages of `--target web` do not need the option.

With threads the limit is also for `app.main()` and each `app.call(..)`: for how long one computes without waiting for another thread, the clock or the
outside world. The threads that the program starts itself, with `spawn` or `par let`, have none; `app.stop()` ends them.

## Threads

A module with threads ([`THREADS.md`](THREADS.md), section 5) is loaded like any other. `vow-threads.js`, `vow-worker.js` and `vow-net.js` have to be beside `web/vow.js`; `--target web`
writes what it needs itself. In a page the two headers from "Work in the background" are needed.

```text
const app = await loadVow(fetch("prog.wasm"), { ended: (error) => {} });
await app.main();                       // the exit status: what `main` returns, or 134 or 139 as natively
await app.call("search", "text");       // an export that may wait: it runs in a worker
app.exports.show();                     // one that does not wait: here and at once
app.stop();                             // ends all threads; also when nothing goes on, to free what they have
```

- **The thread that calls `loadVow`** starts the workers, runs the `extern proc`s and writes the output, so it must come back to its event loop.
  `app.exports.f(..)` runs on it. If the program has to wait for another thread there, that is an error, which ends the program.
  In a page, call `loadVow` from the page and not from a worker: `main` has a worker anyway, and in a worker Firefox may never finish
  `new Worker` while a WebDriver is attached.
- **`main` runs once.** A second `app.main()` is an error, and changes nothing for the first.
- **The end.** When `main` returns, the program is over, whatever its threads do. When a thread aborts, overflows its stack or finds no memory, or an
  `extern proc` throws, each `app.call` and `app.main` that has not returned fails with the error; if there is none, the function `ended` is told. After the
  end every call is an error.
- **`app.stop()`** also ends threads that compute, in browsers, Node, Bun and Deno.
- **Workers** are used again for later threads and calls, and do not keep a process of Node, Bun or Deno from ending.
- `app.threads` says whether the program can have threads, the option `processors` how many a `par let` may use, and `app.live()` is exact only when no
  thread runs.

## What it costs, and limits

- `view` runs from the beginning for every frame in which something changed: about 3 milliseconds for a table of 1,000 rows. `bench/WEB.md` compares it with
  other ways. With `std/ui/parts.vow` `view` still goes through the list, but a row that did not change costs a hash of its value.
- `--small` makes the module of a page smaller, and its program slower ([`internals/wasm.md`](internals/wasm.md)).
- An element that moves to another parent is made anew.
- A page may have 4 GiB of HTML and 16777215 handlers.
- An SVG or MathML element is one inside of `svg` or `math`.
- Files that the user chooses are read and sent with the effects of `std/ui/files.vow` ([`UI.md`](UI.md#files-and-formatted-text)). Copying, drawing on a canvas and web sockets need `ui.custom` or an `extern proc`, and some JavaScript.
- A state is lost when the page is loaded again, except for what `ui.store` and `ui.stored` keep.
