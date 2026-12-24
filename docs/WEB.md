# User interfaces and the web

How to write a web application in Vow: its page, its server, and what both share. The author
writes no JavaScript. The samples here are checked by `crates/cli/tests/guide.rs`, and the
complete application near the end runs in a real browser in `crates/cli/tests/ui.rs`.

| Import | Has |
|---|---|
| `std/html.vow` | elements, attributes, text and events as a value; writing it as HTML; reading and writing the fields of forms |
| `std/ui.vow` | the page in a browser: a state, messages, a view, and effects such as requests and timers |
| `std/json.vow` | reading and writing JSON |
| `std/site.vow` | a server's part: the files of a page, and the page itself with the first view in it |
| `std/work.vow` | work in the background: what threads send comes to the page as messages |

`vow build --target web` writes the directory that a browser needs. `examples/webapp/` is a
larger application that uses everything below.

## A page

A page has a **state**, a type of the application's own. A **message** is a value that says what
happened. `update` takes the state and a message and gives the next state. `view` says what a
state looks like: always the whole page, from the beginning. The library finds out what is
different from what is shown, and changes only that, at most once for each frame that the
browser draws.

```vow
import "std/ui.vow";

type Model : Own { model(count: i64) }

type Msg { add(n: i64), reset }

fn button(label: Str, m: Msg) -> html.Node(Msg) {
  html.on(Msg, html.attr(Msg, html.label(Msg, "button", label), "type", "button"), "click", m)
}

// What a state looks like: always the whole page.
fn view(ref s: Model) -> html.Node(Msg) {
  let e = html.el(Msg, "main");
  let e = html.add(Msg, e, html.label(Msg, "h1", "Cups of tea"));
  let count = html.number(Msg, html.attr(Msg, html.el(Msg, "p"), "aria-live", "polite"), s.count);
  let e = html.add(Msg, e, count);
  let e = html.add(Msg, e, button("One more", Msg.add(1)));
  if s.count == 0 { e } else { html.add(Msg, e, button("Start again", Msg.reset)) }
}

proc free(s: Model) -> Unit { match s { model(count) => Unit.unit } }

// The first state.
proc init(ref data: Str, ref url: Str) -> ui.Step(Model, Msg) {
  ui.done(Model, Msg, Model.model(0))
}

// The state after a message.
proc update(s: Model, m: Msg, ref input: ui.Input) -> ui.Step(Model, Msg) {
  match s {
    model(count) => match m {
      add(n) => ui.done(Model, Msg, Model.model(count + n)),
      reset => ui.done(Model, Msg, Model.model(0)),
    },
  }
}

export proc page.start(data: Str, url: Str) -> ui.Page(Model, Msg) {
  ui.start(Model, Msg, data, url, init)
}

export proc page.step(p: ui.Page(Model, Msg), event: Str) -> ui.Page(Model, Msg) {
  ui.step(Model, Msg, p, event, update, view)
}

export proc page.stop(p: ui.Page(Model, Msg)) -> Unit { ui.stop(Model, Msg, p, free) }

// Not used by the page: `vow run` shows what it looks like.
proc main() -> i64 {
  let s = Model.model(2);
  let e = view(s);
  std.print_line(html.render(Msg, e));
  html.free(Msg, e);
  free(s);
  0
}
// prints: <main><h1>Cups of tea</h1><p aria-live="polite">2</p><button type="button">One more</button><button type="button">Start again</button></main>
```

`vow run` prints
`<main><h1>Cups of tea</h1><p aria-live="polite">2</p>..`. To see it in a browser:

```sh
vow build tea.vow --target web -o tea --title "Tea"
python3 -m http.server --directory tea        # or any other server for files
```

- The state is an ordinary linear value: it can hold vectors, strings and maps, and `update` changes
  them in place. The three exports are always the same three lines.
- The type of messages must be one that may be copied, so it holds numbers and no strings. What the
  user typed comes beside the message, in `input`.
- An event carries a value of the application's own type. There is no text that would have to be read
  back, so there is no malformed message; an event for something that is no longer in the page is
  dropped.
- `view` and `update` are ordinary functions, so a test can call them without a browser, as `main`
  does here and `vow test` does with a `proc test.NAME() -> Bool`.
- `main` has no part in the page. In an application with a server it is the server.

## Elements

`html.el(M, "p")` is an empty element; the functions that add to it take it and give it back. `M` is the type
of messages; on a server without events it can be `Unit`.

| Function | Adds |
|---|---|
| `html.attr(M, e, name, value)` | an attribute; a second one with the same name replaces the first |
| `html.flag(M, e, name, on)` | an attribute without a value, such as `disabled`, when `on` |
| `html.class(M, e, names)` | classes, to those that are there |
| `html.text(M, e, s)`, `html.show(M, e, s)` | text: the first takes the string, the second borrows it |
| `html.number(M, e, n)` | a number as text |
| `html.add(M, e, child)` | a child |
| `html.each(M, T, e, v, f)` | one child for each value of a vector |
| `html.key(M, e, n)`, `html.key_text(M, e, s)` | what makes it the same element in another order |
| `html.value(M, e, s)`, `html.checked(M, e, on)`, `html.selected(M, e, on)` | what a field shows now |
| `html.on(M, e, event, m)`, `html.on_key(M, e, key, m)`, `html.instead(M, e, event, m)` | messages |

`html.label(M, tag, s)` is an element with a text in it. What is there only sometimes is an `if`; a
list is `html.each`:

```vow
import "std/html.vow";

type Fruit : Own { fruit(id: i64, name: Str, left: i64) }

type Msg { buy(id: i64) }

fn row(ref f: Fruit) -> html.Node(Msg) {
  let e = html.show(Msg, html.key(Msg, html.el(Msg, "li"), f.id), f.name);
  if f.left == 0 {
    html.add(Msg, html.class(Msg, e, "gone"), html.label(Msg, "small", "sold out"))
  } else {
    html.add(Msg, e, html.on(Msg, html.label(Msg, "button", "Buy"), "click", Msg.buy(f.id)))
  }
}

fn list(ref fruits: vec.Vec(Fruit)) -> html.Node(Msg) {
  html.each(Msg, Fruit, html.el(Msg, "ul"), fruits, fn(i: i64, ref f: Fruit) => row(f))
}

proc main() -> i64 {
  let v = vec.push(Fruit, vec.new(Fruit), Fruit.fruit(1, "Figs & dates", 3));
  let v = vec.push(Fruit, v, Fruit.fruit(2, "<b>Pears</b>", 0));
  let e = list(v);
  std.print_line(html.render(Msg, e));
  html.free(Msg, e);
  vec.free_all(Fruit, v, fn(f: Fruit) => match f { fruit(id, name, left) => Str.drop(name) });
  0
}
// prints: <ul><li>Figs &amp; dates<button>Buy</button></li><li class="gone">&lt;b&gt;Pears&lt;/b&gt;<small>sold out</small></li></ul>
```

**Keys.** Give the elements of a list a key when they can move, or when one in the middle can go. An element
keeps its focus, its selection, what is typed into it and its place in the document as long as its key
stays; without keys the first is changed into the new first, and so on. Two children with the same key are both
shown, but only the first of them can keep the element of the first old child with that key; the others are made
anew. The search for keys uses the hash of the maps with the secret of the instance ([internals/speed.md](internals/speed.md#keys-that-an-attacker-chooses)), and
`html.key_text` SipHash with it, so keys that strangers choose cannot make a change of the page cost more than
its size: a page therefore imports the words of the secret that it reads, and `web/vow.js` draws them.

**Fields.** The attribute `value` is what a field has at first. `html.value` is what it shows now, after each
change of the page; use it when the state has the text. When the user types on while the page is changed to
the same text, the cursor stays where it is.

## No string can add markup

A string that is given to a function of `std/html.vow` cannot add an element, an attribute or a script to
the page, or end the place it stands in. That holds for the text that a server writes and for the
page in a browser.

```vow
import "std/html.vow";

proc main() -> i64 {
  let e = html.label(Unit, "a", "</a><script>alert(1)</script>");
  let e = html.attr(Unit, e, "href", " java\nscript:alert(1)");
  let e = html.attr(Unit, e, "title", "\" onclick=\"alert(1)");
  let e = html.attr(Unit, e, "onclick", "alert(1)");
  let e = html.add(Unit, html.el(Unit, "p"), e);
  std.print_line(html.render(Unit, e));
  html.free(Unit, e);
  0
}
// prints: <p><a href="about:invalid#refused" title="&quot; onclick=&quot;alert(1)" data-refused="onclick">&lt;/a&gt;&lt;script&gt;alert(1)&lt;/script&gt;</a></p>
```

- What is refused is shown, and never an error at run time: an unsafe address becomes
  `about:invalid#refused`, a forbidden element `<refused-tag>`, and an attribute that was left out is named in
  `data-refused`.
- Refused are `script` elements, attributes that begin with `on`, `srcdoc`, names that are no names, and addresses
  other than relative ones and `http:`, `https:`, `mailto:`, `tel:`; for the picture of an `img` also
  `data:image/` and `blob:`.
- The exceptions have names that say so: `html.unchecked_html`, `html.unchecked_attr`,
  `html.unchecked_script`. Search for `unchecked` to review a program. The constructor of `html.Node` is
  called `unchecked` for the same reason.
- `html.data(M, id, json)` puts JSON into the page for a script, in an element that is not run.
- Not covered: what words in a `style` attribute or in `html.add_css` do to the look of the page, and where a relative or
  `https:` address leads.

This is tested, not proved: `crates/cli/tests/browser/html.mjs` puts hostile strings into every place of many trees,
and a browser must read back exactly the tree that was built. The grammar of HTML is not known to the checker.

## Events

| Event | `input.text` | `input.number` |
|---|---|---|
| `input`, `change` | the text of the field | 1 when a checkbox is on |
| `submit` | the fields of the form, as `name=ada&age=36` | 0 |
| `keydown` and others of keys | the key, as in `html.on_key` | 1 when it repeats |
| `click` in a link | its address | 0 |
| `paste`, `drop`, `dragstart` | the text that is carried | how many files |
| others of the pointer | "" | 0 |

`input.x` and `input.y` are the place of the pointer in the window. An event goes to the nearest element that
has a handler for it, from the inside to the outside, and only to that one. A key is written as in `Enter`,
`ArrowUp`, `a`, `?`, `Ctrl+s`, `Alt+ArrowUp`, `Ctrl+Shift+k`.

What the browser itself would do is prevented for `submit`, `html.on_key` and `html.instead`. A click on a link
with `html.instead` is left to the browser when it is meant for a new tab.

## A form

The fields come with the message when the form is sent, so a field needs no message of its own. Without scripts the
browser sends the same form to the server in the same format, and `html.field` reads both.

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
    html.attr(Msg, html.label(Msg, "p", "Thank you."), "role", "status")
  } else {
    let wrong = if Str.len(s.problem) == 0 { false } else { true };
    let field = html.attr(Msg, html.el(Msg, "input"), "id", "email");
    let field = html.attr(Msg, html.attr(Msg, field, "name", "email"), "type", "email");
    let field = html.attr(Msg, field, "value", Str.clone(s.email));
    let field = if wrong {
      html.attr(Msg, html.attr(Msg, field, "aria-invalid", "true"), "aria-describedby", "wrong")
    } else {
      field
    };
    let form = html.attr(
      Msg, html.flag(Msg, html.el(Msg, "form"), "novalidate", true), "method", "post"
    );
    let form = html.add(
      Msg, form, html.attr(Msg, html.label(Msg, "label", "E-mail address"), "for", "email")
    );
    let form = html.add(Msg, form, field);
    let form = if wrong {
      html.add(
        Msg, form, html.show(Msg, html.attr(Msg, html.el(Msg, "p"), "id", "wrong"), s.problem)
      )
    } else {
      form
    };
    html.on(Msg, html.add(Msg, form, html.label(Msg, "button", "Subscribe")), "submit", Msg.send)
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
    ui.done(Model, Msg, Model.model(email, why, true))
  } else {
    ui.focus(Model, Msg, ui.done(Model, Msg, Model.model(email, why, false)), "email")
  }
}

// What the page shows after the form was sent with `fields`.
proc after(fields: Str) -> Str {
  let input = ui.Input.input(fields, 0, 0, 0);
  let step = update(Model.model("", "", false), Msg.send, input);
  match input { input(fields, number, x, y) => Str.drop(fields) };
  match step {
    step(s, effects) => {
      vec.free_all(ui.Effect(Msg), effects, fn(e: ui.Effect(Msg)) => ui.free_effect(Msg, e));
      let e = view(s);
      free(s);
      let shown = html.render(Msg, e);
      html.free(Msg, e);
      shown
    },
  }
}

proc main() -> i64 {
  std.print_line(after("email=ada%40example.org"));
  std.print_line(after("email=ada"));
  0
}
// prints: <p role="status">Thank you.</p>
// prints: <form novalidate="" method="post"><label for="email">E-mail address</label><input id="email" name="email" type="email" value="ada" aria-invalid="true" aria-describedby="wrong"><p id="wrong">This address has no @ in it.</p><button>Subscribe</button></form>
```

- `html.field(form, name)` gives the first field with that name, decoded; `none` when there is none. An unchecked
  checkbox sends nothing.
- Every field needs a `label` whose `for` is its `id`, or an `aria-label`. `aria-describedby` ties the message
  to the field, and `ui.focus` leads there.
- The check is a `fn` that both sides call. The page checks so that the user knows at once; the server
  checks because a request can come from anywhere.

## Effects: requests, timers, addresses, storage

`update` starts nothing itself: it returns the next state with a list of effects. `ui.done(S, M, s)` has none, and
each of these functions adds one. What comes of it is a message.

| Function | Message |
|---|---|
| `ui.fetch(S, M, step, name, method, url, body, ok, failed)` | `ok` with the body for a status from 200 to 299; else `failed` with the status in `input.number`, or 0 when no answer came within 30 seconds |
| `ui.after(S, M, step, name, ms, m)`, `ui.every(..)` | `m` once, or again and again |
| `ui.listen(S, M, step, name, event, m)` | `m` for an event of the window: `popstate`, `online`, `keydown`, `resize`, .. |
| `ui.shortcut(S, M, step, name, key, m)` | `m` for a key pressed anywhere |
| `ui.stored(S, M, step, key, ok, failed)` | `ok` with what is stored in this browser, `failed` when nothing is |
| `ui.custom(S, M, step, name, kind, text, ok, failed)` | what a JavaScript function gives or throws |
| `ui.cancel(S, M, step, name)` | none, and none any more from the effect with this name |
| `ui.store`, `ui.forget`, `ui.go`, `ui.replace`, `ui.back`, `ui.load`, `ui.title`, `ui.focus`, `ui.select`, `ui.reveal` | none |

**Late results.** An effect with a name takes the place of the one before it with the same name, whose
result is then dropped, also when it is already on its way. So of two searches the later one counts, and a
timer that is started again starts from the beginning. Give the name "" to effects that do not replace each
other. After `page.stop` no message comes at all.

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
    found(names) => vec.free_all(Str, names, fn(s: Str) => Str.drop(s)),
  }
}

// `{"names": ["Ada", ..]}`: whatever else comes is a failure, or left out.
proc read(ref body: Str) -> Found {
  match json.parse(body) {
    error(e) => Found.failed(json.message(body, e)),
    ok(v) => {
      let names = json.items(Str, v, "names", fn(ref x: json.Value) => json.as_str(x, "?"));
      json.free(v);
      Found.found(names)
    },
  }
}

fn show_found(ref f: Found) -> html.Node(Msg) {
  match f {
    nothing => html.el(Msg, "p"),
    looking => html.label(Msg, "p", "Looking .."),
    failed(why) => html.attr(Msg, html.show(Msg, html.el(Msg, "p"), why), "role", "alert"),
    found(names) => html.each(
      Msg, Str, html.el(Msg, "ul"), names,
      fn(i: i64, ref name: Str) => html.show(Msg, html.el(Msg, "li"), name)
    ),
  }
}

fn view(ref s: Model) -> html.Node(Msg) {
  let field = html.attr(Msg, html.el(Msg, "input"), "type", "search");
  let field = html.attr(Msg, field, "aria-label", "Name");
  let field = html.on(Msg, html.value(Msg, field, Str.clone(s.find)), "input", Msg.typed);
  html.add(Msg, html.add(Msg, html.el(Msg, "main"), field), show_found(s.found))
}

proc update(s: Model, m: Msg, ref input: ui.Input) -> ui.Step(Model, Msg) {
  match s {
    model(find, found) => match m {
      typed => {
        Str.drop(find);
        let s = Model.model(Str.clone(input.text), found);
        ui.after(Model, Msg, ui.done(Model, Msg, s), "ask", 200, Msg.ask)
      },
      ask => {
        let url = html.put_field("/people?limit=20", "name", Str.clone(find));
        free_found(found);
        let s = Model.model(find, Found.looking);
        ui.fetch(
          Model, Msg, ui.done(Model, Msg, s), "people", "GET", url, "", Msg.answer, Msg.no_answer
        )
      },
      answer => {
        free_found(found);
        ui.done(Model, Msg, Model.model(find, read(input.text)))
      },
      no_answer => {
        free_found(found);
        let why = Str.concat("There is no answer: ", input.text);
        ui.done(Model, Msg, Model.model(find, Found.failed(why)))
      },
    },
  }
}
```

**Addresses.** `ui.go` shows another address of the same site without loading it, and `ui.replace` does so without a new
entry in the history. A page with several addresses gets the first in `init` as `url`, and the others by
`ui.listen(S, M, step, "address", "popstate", m)`, which comes for `ui.go` and for the back button alike. Build it with
`--base /`, and let the server send the same page for each of them.

## Work in the background

While `update` or `view` runs, the page stands still. What takes longer than a few milliseconds belongs into a thread
([`THREADS.md`](THREADS.md)): `spawn` it in `update`, and let it send what it finds into a channel of `Str`.
`work.receive(S, M, step, name, r, m, ended)` of `std/work.vow` is the effect that passes that on: `m` comes with each text, in
`input.text`, and `ended` when all senders are closed.

```vow
import "std/work.vow";

type Model : Own { model(primes: i64, busy: Bool) }
type Msg { start, cancel, more, done }

proc is_prime(n: i64) -> Bool {
  loop (d: i64 = 2) -> Bool {
    if n < d * d { break(true) } else { if 0 < d { if i64.rem(n, d, auto) == 0 { break(false) } else { continue(d + 1) } } else { break(false) } }
  }
}

// The thread. It says how many primes it has found after every 10000 numbers, and ends when nobody wants to know.
proc count(to: i64, out: chan.Sender(Str)) -> Unit {
  loop (n: i64 = 2, k: i64 = 0) -> Unit {
    if to <= n { break(Unit.unit) } else {
      let k = if is_prime(n) { k + 1 } else { k };
      let wanted = if i64.rem(n, 10000, auto) == 0 {
        match chan.send(Str, out, Str.from_i64(k)) { sent => true, refused(s) => { Str.drop(s); false } }
      } else { true };
      if wanted { continue(n + 1, k) } else { break(Unit.unit) }
    }
  }
  chan.close(Str, out)
}

proc update(m: Model, msg: Msg, ref input: ui.Input) -> ui.Step(Model, Msg) {
  match m {
    model(primes, busy) => match msg {
      start => match chan.new(Str, 4) {
        ends(out, results) => {
          spawn count(10000000, out);
          let s = ui.done(Model, Msg, Model.model(0, true));
          work.receive(Model, Msg, s, "count", results, Msg.more, Msg.done)
        },
      },
      more => ui.done(Model, Msg, Model.model(option.or(i64, text.parse_i64(input.text), primes), busy)),
      done => ui.done(Model, Msg, Model.model(primes, false)),
      cancel => ui.cancel(Model, Msg, ui.done(Model, Msg, Model.model(primes, false)), "count"),
    },
  }
}
```

- **Progress** is what the thread sends. The channel has room for as many texts as `chan.new` says, and a thread that is faster than the
  page waits. The page draws at most once for each frame, however many come.
- **Cancelling** is `ui.cancel`, or another effect with the same name. No message comes any more, and the next `chan.send` of the thread is
  refused, which is how it learns that it can stop. So a thread that may be cancelled sends something now and then.
- **The page's own thread never waits for what another one does.** An export of the page that reaches `chan.send` or `chan.recv` outside of a
  `spawn` is `E3060`. `par let` in `update` or `view` runs in order; in a thread it uses the processors.
- **It shares the memory with them**, and so the lock of the allocator, which a thread holds for less than a millisecond, with one exception:
  when a thread asks for a block above 1008 bytes for which no free one is large enough, all small blocks that threads have freed and nobody uses
  are first put together again. That takes about 30 milliseconds for a million of them, more when all processors are busy, and `update` or
  `view` waits so long if it needs the lock then. A thread that builds and frees millions of small values beside large ones may cost the page
  some frames that way.
- **An `extern proc` that a thread calls runs on the page**, so it may use the document, and holds up the page as long as it takes.
- **Two headers.** Threads share memory, which browsers allow only on a page that cannot share a process with another site. The server has to
  send these with the page and its files, over https or from localhost:

```text
Cross-Origin-Opener-Policy: same-origin
Cross-Origin-Embedder-Policy: require-corp
```

  `std/site.vow` does it for a page that has threads, and for no other. Without them the program does not start, and the console of
  the browser says why. With them, the page may load a picture, a script or a frame from another site only when that one sends
  `Cross-Origin-Resource-Policy: cross-origin` (or CORS headers, with the attribute `crossorigin`), and a window
  of another site that it opens is out of its reach, which some sign-in windows need.

`examples/web/queens.vow` is a whole application with several threads, progress and a button that cancels, and its server.

## JSON

```vow
import "std/json.vow";

type Job : Own { job(id: i64, title: Str, tags: vec.Vec(Str)) }

fn read(ref v: json.Value) -> Job {
  let tags = json.items(Str, v, "tags", fn(ref x: json.Value) => json.as_str(x, ""));
  Job.job(json.int(v, "id", 0), json.str(v, "title", "(no title)"), tags)
}

proc write(j: Job) -> json.Value {
  match j {
    job(id, title, tags) => {
      let list = json.list_of(Str, tags, proc(ref t: Str) => json.Value.text(Str.clone(t)));
      vec.free_all(Str, tags, fn(t: Str) => Str.drop(t));
      json.put(json.put_str(json.put_int(json.object(), "id", id), "title", title), "tags", list)
    },
  }
}

proc show(s: Str) -> Unit {
  match json.parse(s) {
    ok(v) => {
      let j = read(v);
      json.free(v);
      std.print_line(json.to_str(write(j)))
    },
    error(e) => std.print_line(json.message(s, e)),
  };
  Str.drop(s)
}

proc main() -> i64 {
  show("{\"tags\": [\"a\", \"\\u00e9\"], \"id\": 7}");
  show("{\"id\": 7,}");
  0
}
// prints: {"id":7,"title":"(no title)","tags":["a","é"]}
// prints: line 1, column 10: a name in quotes is expected here
```

- `json.int`, `json.num`, `json.bool`, `json.str` and `json.items` look for a member of an object and take what to give
  when it is missing or of another kind. `json.maybe_int` and the others tell the difference; `json.member` reads a
  member with a function of the program.
- An integer without a point or an exponent that fits an `i64` is exact. Every other number is the nearest `f64`.
- Refused, with the place in words from `json.message`: everything that RFC 8259 does not allow, half a
  surrogate pair, numbers beyond every `f64`, and more than 256 levels (`json.parse_deep` takes another
  limit).
- A name that comes twice in an object is found as its last one, as in JavaScript.
- `json.to_str` writes no spaces, and `f64`s so that they read back as the same number. There is no JSON for an
  infinity or a value that is no number: they become `null`.

## A complete application

One file for both sides: what an entry is, when it is in order, its form in JSON and what the page looks like are
written once. The first page comes from the server as HTML; the program in the browser then takes over the elements
that are there. Without scripts the form still works.

```vow
// A guest book: the server and the page in one file.
//   vow build book.vow --target web -o book-site --base / --title "Guest book"
//   vow run book.vow -- book-site 8080
// native only: `main`, for the sockets of the server
import "std/ui.vow";
import "std/json.vow";
import "std/site.vow";
import "std/env.vow";
import "std/chan.vow";

// ----- Both sides: what there is, its rules, its form in JSON -----

type Entry : Own { entry(name: Str, words: Str) }

fn free_entry(e: Entry) -> Unit { match e { entry(name, words) => { Str.drop(name); Str.drop(words) } } }

fn free_book(b: vec.Vec(Entry)) -> Unit { vec.free_all(Entry, b, fn(e: Entry) => free_entry(e)) }

// Why nobody can write this, or "".
fn problem(ref name: Str, ref words: Str) -> Str {
  if Str.len(name) == 0 { "Who are you?" } else {
    if Str.len(words) == 0 { "Write a few words." } else {
      if 500 < Str.len(name) + Str.len(words) { "This is too long." } else { "" }
    }
  }
}

proc write_entry(ref e: Entry) -> json.Value {
  json.put_str(json.put_str(json.object(), "name", Str.clone(e.name)), "words", Str.clone(e.words))
}

fn read_entry(ref v: json.Value) -> Entry { Entry.entry(json.str(v, "name", ""), json.str(v, "words", "")) }

proc write_book(ref b: vec.Vec(Entry)) -> Str {
  json.to_str(json.list_of(Entry, b, proc(ref e: Entry) => write_entry(e)))
}

proc read_book(ref s: Str) -> option.Owned(vec.Vec(Entry)) {
  match json.parse(s) {
    error(e) => option.Owned.none(vec.Vec(Entry)),
    ok(v) => {
      let b = json.as_items(Entry, v, fn(ref x: json.Value) => read_entry(x));
      json.free(v);
      option.Owned.some(vec.Vec(Entry), b)
    },
  }
}

// ----- Both sides: what it looks like -----

type Model : Own { model(book: vec.Vec(Entry), name: Str, words: Str, note: Str) }

type Msg { name, words, send, saved, refused }

fn free_model(s: Model) -> Unit {
  match s { model(book, name, words, note) => { free_book(book); Str.drop(name); Str.drop(words); Str.drop(note) } }
}

fn labelled(id: Str, label: Str, field: html.Node(Msg)) -> html.Node(Msg) {
  let field = html.attr(Msg, html.attr(Msg, field, "id", Str.clone(id)), "name", Str.clone(id));
  let label = html.attr(Msg, html.label(Msg, "label", label), "for", id);
  html.add(Msg, html.add(Msg, html.el(Msg, "p"), label), field)
}

fn show_entry(ref e: Entry) -> html.Node(Msg) {
  html.add(Msg, html.show(Msg, html.el(Msg, "li"), e.words), html.show(Msg, html.el(Msg, "cite"), e.name))
}

fn view(ref s: Model) -> html.Node(Msg) {
  let name = html.on(Msg, html.value(Msg, html.el(Msg, "input"), Str.clone(s.name)), "input", Msg.name);
  let words = html.on(Msg, html.value(Msg, html.el(Msg, "textarea"), Str.clone(s.words)), "input", Msg.words);
  let form = html.attr(Msg, html.el(Msg, "form"), "method", "post");
  let form = html.add(Msg, form, labelled("name", "Your name", name));
  let form = html.add(Msg, form, labelled("words", "Your words", words));
  let form = html.add(Msg, form, html.label(Msg, "button", "Write it down"));
  let note = html.attr(Msg, html.show(Msg, html.el(Msg, "p"), s.note), "role", "status");
  let form = html.on(Msg, html.add(Msg, form, note), "submit", Msg.send);
  let list = html.each(Msg, Entry, html.el(Msg, "ol"), s.book, fn(i: i64, ref e: Entry) => show_entry(e));
  let e = html.add(Msg, html.el(Msg, "main"), html.label(Msg, "h1", "Guest book"));
  html.add(Msg, html.add(Msg, e, form), list)
}

// ----- The browser -----

// `data`: what the server put into the page, and made the elements from that are there.
proc init(ref data: Str, ref url: Str) -> ui.Step(Model, Msg) {
  let book = match read_book(data) { some(b) => b, none => vec.new(Entry) };
  ui.done(Model, Msg, Model.model(book, "", "", ""))
}

proc send(book: vec.Vec(Entry), name: Str, words: Str) -> ui.Step(Model, Msg) {
  let who = text.trim(name);
  let what = text.trim(words);
  let why = problem(who, what);
  let ok = Str.len(why) == 0;
  let e = Entry.entry(who, what);
  let body = json.to_str(write_entry(e));
  free_entry(e);
  let s = ui.done(Model, Msg, Model.model(book, name, words, why));
  if ok { ui.fetch(Model, Msg, s, "send", "POST", "/entries", body, Msg.saved, Msg.refused) } else { Str.drop(body); s }
}

proc update(s: Model, m: Msg, ref input: ui.Input) -> ui.Step(Model, Msg) {
  match s {
    model(book, name, words, note) => {
      Str.drop(note);
      match m {
        name => { Str.drop(name); ui.done(Model, Msg, Model.model(book, Str.clone(input.text), words, "")) },
        words => { Str.drop(words); ui.done(Model, Msg, Model.model(book, name, Str.clone(input.text), "")) },
        send => send(book, name, words),
        saved => match read_book(input.text) {
          some(new) => {
            free_book(book);
            Str.drop(words);
            ui.focus(Model, Msg, ui.done(Model, Msg, Model.model(new, name, "", "Thank you.")), "words")
          },
          none => ui.done(Model, Msg, Model.model(book, name, words, "The answer makes no sense.")),
        },
        refused => ui.done(Model, Msg, Model.model(book, name, words, Str.concat("Not saved: ", input.text))),
      }
    },
  }
}

export proc page.start(data: Str, url: Str) -> ui.Page(Model, Msg) { ui.start(Model, Msg, data, url, init) }

export proc page.step(p: ui.Page(Model, Msg), event: Str) -> ui.Page(Model, Msg) {
  ui.step(Model, Msg, p, event, update, view)
}

export proc page.stop(p: ui.Page(Model, Msg)) -> Unit { ui.stop(Model, Msg, p, free_model) }

// ----- The server -----

type Answer : Own { answer(book: vec.Vec(Entry), r: http.Response) }

// The page with the book as it is.
proc show_page(ref s: site.Site, book: vec.Vec(Entry), status: i64, note: Str) -> Answer {
  let data = write_book(book);
  let m = Model.model(book, "", "", note);
  let page = site.page(Msg, s, "", view(m), data);
  match m {
    model(book, name, words, note) => {
      Str.drop(name);
      Str.drop(words);
      Str.drop(note);
      match page { mk(ok, headers, body) => Answer.answer(book, http.Response.mk(status, headers, body)) }
    },
  }
}

// One field of a form, without the space around it.
proc field(ref form: Str, name: Str) -> Str {
  match html.field(form, name) { none => "", some(s) => { let t = text.trim(s); Str.drop(s); t } }
}

type Added : Own { ok(book: vec.Vec(Entry)), refused(book: vec.Vec(Entry), why: Str) }

fn add(book: vec.Vec(Entry), e: Entry) -> Added {
  let why = problem(e.name, e.words);
  if Str.len(why) == 0 { Str.drop(why); Added.ok(vec.push(Entry, book, e)) } else {
    free_entry(e);
    Added.refused(book, why)
  }
}

// The form as a browser sends it itself: without scripts, or before they run.
proc take_form(ref s: site.Site, book: vec.Vec(Entry), ref body: Str) -> Answer {
  match add(book, Entry.entry(field(body, "name"), field(body, "words"))) {
    ok(book) => Answer.answer(book, http.Response.mk(303, http.add(http.Headers.nil, "location", "/"), "")),
    refused(book, why) => show_page(s, book, 422, why),
  }
}

// An entry as JSON, from the program in the browser. The answer is the whole book.
proc take_json(book: vec.Vec(Entry), ref body: Str) -> Answer {
  match json.parse(body) {
    error(e) => Answer.answer(book, http.text(400, json.message(body, e))),
    ok(v) => {
      let e = read_entry(v);
      json.free(v);
      match add(book, e) {
        ok(book) => { let r = http.text(200, write_book(book)); Answer.answer(book, r) },
        refused(book, why) => Answer.answer(book, http.text(422, why)),
      }
    },
  }
}

fn is(ref s: Str, what: Str) -> Bool { let r = Str.eq(s, what); Str.drop(what); r }

proc answer(ref s: site.Site, book: vec.Vec(Entry), ref q: http.Request) -> Answer {
  let path = http.path(q.target);
  let home = is(path, "/");
  let r = if is(q.method, "GET") {
    if home { show_page(s, book, 200, "") } else {
      match site.file(s, path) {
        some(file) => Answer.answer(book, file),
        none => Answer.answer(book, http.text(404, "There is nothing here.")),
      }
    }
  } else {
    // Only from a page of this server: any other site could make a browser send a form here.
    if if is(q.method, "POST") { site.is_own(q) } else { false } {
      if home { take_form(s, book, q.body) } else {
        if is(path, "/entries") { take_json(book, q.body) } else { Answer.answer(book, http.text(404, "")) }
      }
    } else { Answer.answer(book, http.text(403, "This is only for the page of this server.")) }
  };
  Str.drop(path);
  r
}

// A request, and where its answer goes.
type Ask : Own { ask(q: http.Request, to: chan.Sender(http.Response)) }

proc drop_ask(a: Ask) -> Unit { match a { ask(q, to) => { http.drop_request(q); chan.close(http.Response, to) } } }

// The answer of the thread that has the book.
proc ask(ref asks: chan.Sender(Ask), q: http.Request) -> http.Response {
  match chan.new(http.Response, 1) {
    ends(to, from) => {
      match chan.send(Ask, asks, Ask.ask(q, to)) { sent => Unit.unit, refused(a) => drop_ask(a) }
      let r = match chan.recv(http.Response, from) { got(r) => r, closed => http.text(503, "") };
      chan.finish(http.Response, from, http.drop_response);
      r
    },
  }
}

// The answer is the last one of its connection, so that no page keeps a thread.
fn last(r: http.Response) -> http.Response {
  match r { mk(status, hs, body) => http.Response.mk(status, http.Headers.cons("connection", "close", hs), body) }
}

// One connection after the other. A browser opens some before it needs them: that keeps only this thread waiting.
proc serve(l: net.Listener, asks: chan.Sender(Ask)) -> Unit {
  let code = loop () -> i64 {
    match net.accept(l) {
      error(code) => break(code),
      ok(h) => {
        loop (c: http.Conn = http.open(h, http.limits())) -> Unit {
          match http.next(c) {
            closed(why) => break(Unit.unit),
            request(w, q) => continue(http.respond(w, last(ask(asks, q)))),
          }
        }
        continue()
      },
    }
  };
  io.eprint_line(io.message(code));
  net.close_listener(l);
  chan.close(Ask, asks)
}

// Sixteen threads read requests and write answers; this one has the book, and answers one request after the other.
proc run(s: site.Site, l: net.Listener) -> i64 {
  match chan.new(Ask, 16) {
    ends(asks, taken) => {
      loop (n: i64 = 1) -> Unit {
        if 16 <= n { break(Unit.unit) } else {
          match net.share_listener(l) {
            error(code) => break(Unit.unit),
            ok(other) => { spawn serve(other, chan.clone_sender(Ask, asks)); continue(n + 1) },
          }
        }
      }
      spawn serve(l, asks);
      loop (book: vec.Vec(Entry) = vec.new(Entry), s: site.Site = s) -> Unit {
        match chan.recv(Ask, taken) {
          closed => { free_book(book); site.free(s); break(Unit.unit) },
          got(a) => match a {
            ask(q, to) => match answer(s, book, q) {
              answer(book, r) => {
                http.drop_request(q);
                match chan.send(http.Response, to, r) { sent => Unit.unit, refused(r) => http.drop_response(r) }
                chan.close(http.Response, to);
                continue(book, s)
              },
            },
          },
        }
      }
      chan.finish(Ask, taken, drop_ask);
      1
    },
  }
}

proc main() -> i64 {
  match env.args() {
    error(code) => code,
    ok(args) => {
      let dir = text.nth(args, 0, "book-site");
      let port = text.nth(args, 1, "8080");
      text.drop_list(args);
      let n = option.or(i64, text.parse_i64(port), -1);
      let r = match site.open(dir) {
        failed(why) => { std.print_line(why); 1 },
        ok(s) => match net.listen(net.local(n)) {
          error(code) => { site.free(s); std.print_line(io.message(code)); 1 },
          ok(l) => { std.print_line(std.push_i64("Open http://127.0.0.1:", n)); run(s, l) },
        },
      };
      Str.drop(dir);
      Str.drop(port);
      r
    },
  }
}
// prints: There is no index.html made by `vow build --target web`.
```

- `site.open(dir)` reads the directory of the page once. `site.file(s, path)` is the answer for one of its files,
  with its type and how long to keep it, or `none`. No path of a request reaches the file system.
- For a page with threads it adds the two headers of "Work in the background" to its answers.
- `site.page(M, s, title, view, data)` is the answer with the page: `view` in its place, and `data` for `init`. The
  view must be what the page shows for this data, then nothing is made anew; where they differ, the page is
  corrected, and what the user has already typed is kept.
- `site.is_own(q)` is false for a request that the page of another site made. Ask it before each request
  that changes something.
- The page has a `content-security-policy` that allows scripts only from files of this server. If
  something got into the page all the same, it would not run.
- One thread has the book and answers one request after the other. The others wait for the clients, as many at a time as
  there are threads: with a single thread for both, a connection on which nothing comes would hold up everyone, and a
  short limit for it would cut off a client that is only slow.

In a larger application put the shared part, the page and the server into files of their own, as `examples/webapp/` does: a
module of types and rules, one with the state and `view`, which the other two import.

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

- `HASH` is from the content of the file, so a browser may keep such a file for ever; `index.html` must be asked
  for again (`cache-control: no-cache`). A new build removes the files of the one before, and no others.
- `--base` is what the addresses in `index.html` start with. Without it they are relative, which is right for a
  page with one address, in any directory. A page with several needs `--base /`.
- The server must give `.wasm` the type `application/wasm`, send two headers when the program has threads
  ("Work in the background"), and may compress all files. For a small page they are
  about 30 KB together with gzip.
- A program without the three exports is `E3058`. An `extern proc` that nothing implements is `E3900`; `--script`
  names a JavaScript module that exports `imports` for them (as in `web/vow.js`) and `effects` for `ui.custom`:

```text
export const effects = { copy: (text) => navigator.clipboard.writeText(text) };
export const imports = { "chart.draw": { params: ["str"], result: "unit", fn: (data) => {} } };
```

To put a page into one that exists, build with `--target wasm` and call `mount(element, fetch("app.wasm"), options)`
of `web/vow-ui.js`.

## What JavaScript may pass to a program

This extends the host interface of [`LANGUAGE.md`](LANGUAGE.md) 9.4 and is what `std/ui.vow` is built on. It is of use without it, for a
program that JavaScript calls. An `export` function may take and give, besides `i64`, `Bool`, `f64` and `Unit`:

- **Strings.** As a parameter `s: Str` or `ref s: Str`, and as the result. The host makes the string in the program's memory
  through an exported function, and copies and frees a result. `web/vow.js` does both: in
  JavaScript they are strings.
- **One linear value**, such as the state of an application, as `s: T` or `ref s: T`, and as the result.
  JavaScript gets a handle, an object that shows only the name of the type.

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

proc main() -> i64 { 0 }
```

```text
const { exports } = await loadVow(fetch("tally.wasm"));
let t = exports["tally.start"]();
t = exports["tally.count"](t, "tea");      // the handle from before is used up
exports["tally.show"](t);                   // "tea 1": `ref` only borrows it
exports["tally.free"](t);
exports["tally.free"](t);                   // an Error: nothing was called
```

The checker proves that the program uses such a value exactly once. On the other side `web/vow.js` keeps the count: a
handle that was used, that is of another type or from another program, or that a running call has borrowed, is an
error that is thrown before the program runs. **Outside of the guarantee** is JavaScript that calls the functions of the module
directly with numbers of its own, or writes to its memory: that is like a wrong implementation of an
`extern proc`. A value that is dropped in JavaScript is not freed.

The type of the linear value must not depend on a parameter (`E3055`), there is at most one besides strings (`E3056`),
and names that begin with `vow.` are the runtime's (`E3057`). An export that stops with `abort`, or in which an
import throws, leaves the module in the middle of its work: every later call is an error.

```vow-error
// expect: E3056
type Tally : Own { tally(words: Str) }

export fn both(a: Tally, ref b: Tally) -> Tally { a }
```

## Threads

A module with threads (`spawn`, a channel, or `--threads`; [`THREADS.md`](THREADS.md), section 5) is loaded like any other. Next to
`web/vow.js` there have to be `vow-threads.js` and `vow-worker.js`; `--target web` writes what it needs itself
(`worker.HASH.js`). In a page the two headers from "Work in the background" are needed, in Node, Bun and Deno nothing.

```text
const app = await loadVow(fetch("prog.wasm"), { ended: (error) => {} });
await app.main();                       // the exit status: what `main` returns, or 134 or 139 as natively
await app.call("search", "text");       // an export that may wait: it runs in a worker
app.exports.show();                     // one that does not wait: here and at once
app.stop();                             // ends all threads; also when nothing goes on, to free what they have
```

- **The thread that calls `loadVow`** starts the workers, runs the `extern proc`s and writes the output, so it must come back to its event
  loop. `app.exports.f(..)` runs on it, and if the program has to wait for another thread there, that is an error, which ends the program. For the
  lock of the memory it does wait ("Work in the background" says how long that may be). Nothing of yours runs meanwhile: `output` gets
  what the others print when the export has returned, or prints itself. `output` may call exports.
- **`main` runs once.** A second `app.main()`, during the first or after it, is an error, and changes nothing for the first.
- **The end.** When `main` returns, the program is over, whatever its threads do. When a thread aborts, overflows its stack or finds no
  memory, or an `extern proc` throws, everything ends: each `app.call` and `app.main` that has not returned fails with the error, and if there
  is none, the function `ended` is told. After the end every call is an error.
- **Workers** are used again for later threads and calls. They do not keep a process of Node, Bun or Deno from ending; a call that has not returned does.
- `app.threads` says whether the program can have threads, and the option `processors` how many a `par let` may use.
- `app.live()` is exact only when no thread runs.

## What it costs, and limits

- `view` runs from the beginning for every frame in which something changed. For a page with 1,000 rows of a table that
  is about 3 milliseconds, which is more than a hand-written change of one row, and little compared with what
  the browser needs to draw. `bench/WEB.md` has the measurements against other ways.
- A page may have 4 GiB of HTML and 16777215 handlers.
- An element is kept only among the children of the same parent: one that moves to another parent is made anew.
- An SVG or MathML element is one inside of `svg` or `math`; `html.el` does it by the place.
- Text that is copied, uploaded files, drawing on a canvas, web sockets and the like need `ui.custom` or an
  `extern proc` and some JavaScript.
- A state is not kept when the page is loaded again. `ui.store` and `ui.stored` keep what should be.
