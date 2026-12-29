# Interfaces from controls

`std/ui/kit.vow` has buttons, fields, dialogs, tables and other controls. They look the same everywhere, work with the keyboard, and
say to a screen reader what they are. `std/ui/dom.vow` shows them in a browser, and `std/ui/stage.vow` in a test without one. Times on this page were measured on 25 and 26 December 2026 unless it says otherwise.

`std/ui.vow` with `std/html.vow` ([`WEB.md`](WEB.md)) is for pages whose HTML and CSS you write yourself. Both use the same
state, messages and effects. The samples here are checked by `crates/cli/tests/guide.rs`.

| Import | Has |
|---|---|
| `std/ui/kit.vow` | the controls |
| `std/ui/chart.vow` | bars and lines |
| `std/ui/files.vow` | files that the user chooses |
| `std/ui/prose.vow` | a field for text with headings, lists and emphasis, and the text as it looks |
| `std/ui/valid.vow` | numbers and texts that were checked, with types that say so |
| `std/ui/look.vow` | sizes, colours and type of a box; themes |
| `std/ui/motion.vow` | springs |
| `std/ui/draw.vow` | the tree of boxes that all of this is made of, for controls of your own |
| `std/ui/dom.vow` | the tree as a page in a browser |
| `std/ui/stage.vow` | the tree on a screen for tests |

`std/ui/kit.vow` imports `draw`, `look`, `motion` and `valid`.

## The first page

```vow
import "std/ui/dom.vow";
import "std/ui/kit.vow";

type Model : Own { model(cups: i64) }
type Msg { more, none }

proc start(ref data: Str, ref url: Str) -> ui.Step(Model, Msg) { ui.done(Model.model(0)) }

proc update(s: Model, m: Msg, ref input: draw.Input) -> ui.Step(Model, Msg) {
  match s {
    model(cups) => match m {
      more => ui.done(Model.model(cups + 1)),
      none => ui.done(Model.model(0)),
    },
  }
}

fn show(d: draw.Draw(Msg), ref s: Model) -> draw.Draw(Msg) {
  draw.within(draw.open(d, draw.Role.main, look.pad(look.col(12), 24)), fn(d) => {
    let d = kit.title(d, 1, "Tea");
    let d = draw.words(d, look.figures(look.plain()), $"{s.cups} cups");
    draw.box(d, look.row(8), fn(d) => {
      let d = kit.button(d, kit.Kind.main, "One more cup", Msg.more);
      kit.button(d, kit.Kind.plain, "Pour them out", Msg.none)
    })
  })
}

export proc page.start(data: Str, url: Str) -> dom.Page(Model, Msg) { dom.start(data, url, start) }
export proc page.step(p: dom.Page(Model, Msg), event: Str) -> dom.Page(Model, Msg) {
  dom.step(p, event, update, show)
}
export proc page.stop(p: dom.Page(Model, Msg)) {
  dom.stop(p, fn(s) => match s { model(cups) => Unit.unit })
}
```

```sh
vow build tea.vow --target web -o out/tea --title "Tea"
python3 -m http.server --directory out/tea
```

- `Model` is the state. `start` makes the first one.
- `Msg` lists what can happen. `update` gets the state and one message, and gives back the next state. `ui.done` says that nothing
  else is to be done. Requests, timers and storage are the effects of `std/ui.vow` ([`WEB.md`](WEB.md#effects-requests-timers-addresses-storage)).
- `show` draws the state. `d` is the picture so far. Each function gets it, adds something and gives it back.
- `draw.open` begins a box with a role and a look, and `draw.within` draws what is in it. `draw.box` is a box without a role, and
  `draw.words` a text in a box of its own.
- `page.start`, `page.step` and `page.stop` are what the browser calls. They are the same in every program.

## A list, a form and a question

This program invites guests. It has a form that takes no empty name, a list that is drawn in parts, a question before a guest
is crossed off, and a test.

```vow
import "std/hash.vow";
import "std/ui/dom.vow";
import "std/ui/kit.vow";
import "std/ui/stage.vow";

type Guest : Own { guest(id: i64, name: Str, cups: i64) } derive (free, hash)
type Model : Own {
  model(
    guests: vec.Vec(Guest), next: i64, name: Str, cups: valid.Within(1, 6), tried: Bool, leaves: i64
  ),
}
// `leaves`: the number of the guest about whom the dialog asks, or -1.
type Msg { name, cups, add, ask(id: i64), stay, leave }

fn free_model(s: Model) -> Unit {
  match s {
    model(guests, next, name, cups, tried, leaves) => {
      vec.free_all(guests, fn(g) => Guest.free(g));
      Str.drop(name)
    },
  }
}

fn begin() -> Model { Model.model(vec.new(), 1, "", valid.Within.within(2), false, -1) }
proc start(ref data: Str, ref url: Str) -> ui.Step(Model, Msg) { ui.done(begin()) }

fn without(v: vec.Vec(Guest), id: i64, i: i64) -> vec.Vec(Guest)
  where 0 <= i decreases vec.len(v) - i {
  if i < vec.len(v) {
    if v[i].id == id {
      let removed(rest, g) = vec.remove(v, i);
      Guest.free(g);
      rest
    } else {
      without(v, id, i + 1)
    }
  } else {
    v
  }
}

// Only a name that is not empty makes a guest.
fn invite(id: i64, name: valid.Text(valid.is_filled), cups: valid.Within(1, 6)) -> Guest {
  Guest.guest(id, valid.out(name), valid.number(cups))
}

proc update(s: Model, m: Msg, ref input: draw.Input) -> ui.Step(Model, Msg) {
  match s {
    model(guests, next, name, cups, tried, leaves) => match m {
      name => {
        Str.drop(name);
        ui.done(Model.model(guests, next, Str.clone(input.text), cups, tried, leaves))
      },
      cups => {
        let cups = kit.slid(1, 6, input, cups, 1);
        ui.done(Model.model(guests, next, name, cups, tried, leaves))
      },
      add => match valid.check(valid.is_filled, name) {
        good(name) => {
          let guests = vec.push(guests, invite(next, name, cups));
          let s = Model.model(guests, next + 1, "", valid.Within.within(2), false, leaves);
          ui.focus(ui.done(Model, Msg, s), "name")
        },
        bad(name) => {
          let s = Model.model(guests, next, name, cups, true, leaves);
          ui.focus(ui.done(Model, Msg, s), "name")
        },
      },
      ask(id) => ui.done(Model.model(guests, next, name, cups, tried, id)),
      stay => ui.done(Model.model(guests, next, name, cups, tried, -1)),
      leave => {
        let guests = without(guests, leaves, 0);
        ui.done(Model.model(guests, next, name, cups, tried, -1))
      },
    },
  }
}

fn guest(d: draw.Draw(Msg), ref g: Guest) -> draw.Draw(Msg) {
  let line = look.edges(look.pad_xy(look.row(12), 0, 8), look.line(), 0, 0, 1, 0);
  draw.within(draw.open(d, draw.Role.item, line), fn(d) => {
    let d = draw.words(d, look.grow(look.plain()), Str.clone(g.name));
    let d = draw.words(d, look.figures(look.plain()), $"{g.cups} cups");
    kit.button(d, kit.Kind.quiet, "Cannot come", Msg.ask(g.id))
  })
}

fn show(d: draw.Draw(Msg), ref s: Model) -> draw.Draw(Msg) {
  let page = look.max_width(look.pad(look.col(20), 24), 560);
  let d = draw.within(draw.open(d, draw.Role.main, page), fn(d) => {
    let d = kit.title(d, 1, "Tea at four");
    let d = draw.within(
      draw.on(draw.open(d, draw.Role.form, look.col(16)), draw.On.submit, Msg.add), fn(d) => {
        let wrong = if s.tried && !valid.is_filled(s.name) { "Who is it?" } else { "" };
        let d = kit.field(d, kit.wrong(kit.asks("name", "Name"), wrong), s.name, Msg.name);
        let shown = Str.from_i64(valid.number(s.cups));
        let d = kit.slider(d, kit.asks("cups", "Cups"), 1, 6, s.cups, shown, Msg.cups);
        kit.button(d, kit.Kind.main, "Invite", Msg.add)
      },
    );
    draw.within(
      draw.name(draw.open(d, draw.Role.list, look.col(0)), "Guests"),
      fn(d) => draw.each(
        d, "guests", s.guests, fn(ref g) => g.id, fn(i, ref g) => Guest.hash(g),
        fn(d, i, ref g) => guest(d, g)
      ),
    )
  });
  if 0 <= s.leaves {
    let ask = "The cups that were kept for this guest are free again.";
    kit.confirm(d, "leave", "Cross the guest off?", ask, Msg.stay, "Cross off", Msg.leave)
  } else {
    d
  }
}

export proc page.start(data: Str, url: Str) -> dom.Page(Model, Msg) { dom.start(data, url, start) }
export proc page.step(p: dom.Page(Model, Msg), event: Str) -> dom.Page(Model, Msg) {
  dom.step(p, event, update, show)
}
export proc page.stop(p: dom.Page(Model, Msg)) { dom.stop(p, fn(s) => free_model(s)) }

proc act(s: stage.Stage(Model, Msg), a: stage.Act) -> stage.Stage(Model, Msg) {
  stage.act(s, a, update, show)
}

proc test.a_guest_comes_and_goes() -> Bool {
  let s = stage.begin(ui.done(Model, Msg, begin()), show);
  // Without a name nobody is invited.
  let s = act(s, stage.press(draw.Role.button, "Invite"));
  let s = act(s, stage.reads("Who is it?"));
  let s = act(s, stage.write("Name", "Ane"));
  let s = act(s, stage.key("Tab"));
  let s = act(s, stage.key("ArrowRight"));
  let s = act(s, stage.press(draw.Role.button, "Invite"));
  let s = act(s, stage.reads("Ane 3 cups"));
  // Escape leads out of the dialog.
  let s = act(s, stage.press(draw.Role.button, "Cannot come"));
  let s = act(s, stage.key("Escape"));
  let s = act(s, stage.reads("Ane 3 cups"));
  let s = act(s, stage.press(draw.Role.button, "Cannot come"));
  let s = act(s, stage.press(draw.Role.button, "Cross off"));
  let s = act(s, stage.misses(draw.Role.button, "Cannot come"));
  stage.end(s, fn(s) => free_model(s))
}
```

**The form.** `kit.asks(id, label)` describes a field, and `kit.wrong`, `kit.help`, `kit.hint` and `kit.needed` add to it. The id is
the element's id on the page, and `ui.focus` puts the focus there. The field shows what the state says; each change sends `Msg.name`
with the whole text in `input.text`. Enter in a field of the box with `draw.Role.form` sends `Msg.add`.

**The list.** `draw.each` draws a box for each element of a vector. A guest whose key and stamp are those of the last picture is not drawn
again and not compared, whatever is in it. So the stamp has to be the hash of everything that the inner function reads. `derive (hash)`
makes one of the whole value. If the function also reads something else, such as which guest is chosen, that belongs into the stamp, too. A
stamp that leaves something out shows an old picture. The compiler does not find this mistake.
The name tells the list from others in the same part of the picture. `draw.part` does the same for a single box.

**The question.** A dialog is there as long as `show` draws it. The focus goes into it and stays there, and goes back to the button
when it is gone.

## What the types prove

**What is not valid cannot be used.** `valid.Text(rule)` is a text for which `rule` is true, and only `valid.check` makes one from any
text. `invite` above asks for one, so no path through `update` adds a guest without a name.

```vow-error
// expect: E2002
import "std/ui/valid.vow";

type Order : Own { order(mail: valid.Text(valid.is_mail), cups: valid.Within(1, 6)) }

fn order(mail: Str) -> Order { Order.order(mail, valid.Within.within(2)) }
```

**A number stays in its limits.** `valid.Within(1, 6)` cannot hold 0. A slider takes one and gives one back.

```vow-error
// expect: E2035
import "std/ui/valid.vow";

fn cups(n: i64) -> valid.Within(1, 6) { valid.Within.within(n) }
```

**A choice is one of those that are there.** `kit.select`, `kit.radios`, `kit.tabs`, `kit.list` and the others for `n` things call
`pick` with a `kit.One(n)`, a number from 0 to `n - 1` with the proof that it is. So it can be used as an index of a vector of that
length without a check.

**A dialog has a way out.** The message for Escape and for a press beside the dialog is an argument of `kit.dialog`. Without
it the program does not check:

```vow-error
// expect: E2002
import "std/ui/kit.vow";

type Msg { close }

fn show(d: draw.Draw(Msg)) -> draw.Draw(Msg) {
  kit.dialog(d, "leave", "Cross the guest off?", fn(d) => kit.prose(d, "The cups are free again."))
}
```

**Every message is handled.** `match` needs an arm for each.

```vow-error
// expect: E2017
import "std/ui/kit.vow";

type Msg { add, close }

fn after(n: i64, m: Msg) -> i64 { match m { add => n + 1 } }
```

The types do not prove that the message for the way out really closes the dialog, or that a stamp is complete. Tests on the stage do that.

## Tests without a browser

`stage.begin` shows the first state on a screen in memory. `stage.act` does what a user would do and shows the next picture. After the first act that fails nothing more is
done; `stage.end` prints why, with an outline of the picture, and gives `false`. `vow test FILE` runs all of it natively.

| Act | Does |
|---|---|
| `stage.press(role, name)` | presses the button, link, tab or other thing with this name; fails if nothing comes of it |
| `stage.write(name, text)` | writes into a field |
| `stage.key(key)` | presses a key where the focus is: `"Tab"`, `"Enter"`, `"Ctrl+k"` |
| `stage.focus(role, name)` | puts the focus there |
| `stage.drag(role, name, target)` | drags something to a `draw.target` |
| `stage.wait(ms)` | lets time go by, for timers and motion |
| `stage.answer(name, ok, text)` | answers the request `name` |
| `stage.sees(role, name)`, `stage.misses(role, name)` | is it there, or not |
| `stage.reads(text)` | is this text there; there is one space between the texts of two boxes |
| `stage.looks(outline)` | is this the whole picture |

Things are found by the name that a screen reader says. A button without a name cannot be tested, nor used by someone who cannot see it.
The stage does not know where things are. What depends on the layout is seen in a picture.

## Pictures without a browser

`picture.of` draws what a function like `show` makes of a state, here 420 by 140 pixels of a window at two pixels for each, by day. `picture.png` makes a file of
it, and the checksum of its pixels is enough for a test.

```vow
import "std/gzip.vow";
import "std/ui/kit.vow";
import "std/ui/face.vow";
import "std/ui/picture.vow";

type Msg { more }

fn show(d: draw.Draw(Msg), ref name: Str) -> draw.Draw(Msg) {
  draw.within(draw.open(d, draw.Role.main, look.pad(look.col(12), 24)), fn(d) => {
    let d = kit.title(d, 1, $"Tea for {name}");
    kit.button(d, kit.Kind.main, "One more cup", Msg.more)
  })
}

proc main() {
  let c = picture.of("Ane", show, 420, 140, 2.0, false, face.built());
  let png = picture.png(c); // fs.write("tea.png", png)
  let rows = picture.rows(c);
  print_line($"{c.w} by {c.h}, {gzip.crc32(rows)}");
  Str.drop(rows);
  Str.drop(png);
  paint.drop(c)
}
// prints: 840 by 280, 3077038642
```

`face.built()` is a typeface that is part of the library. With it a picture has the same bytes on ARM64, x86-64 and WebAssembly.
`crates/cli/tests/view.rs` compares the programs of `examples/ui/` in this way. The typefaces that are installed are what
`fonts.system(text.words("/usr/share/fonts"), "Inter, sans-serif", "monospace")` of `std/ui/fonts.vow` gives.

What it can do with letters: outlines of TrueType (`.ttf`, and the first typeface of a `.ttc`), pairs that are set closer, ligatures, and scripts that are written from left to right with a sign for
each letter. Files with outlines of PostScript (`.otf`), the axes of variable typefaces, marks that have to be placed on a letter, Arabic and the scripts of India are not covered.

A picture shows boxes, text, borders, corners, shadows and paths. It has no pictures from an address (`draw.source`) yet: their box stays empty.

## Windows

A page can have a window of its own instead of a browser, without a change to the program:

```sh
vow run --window examples/ui/gallery.vow
vow build --window examples/ui/gallery.vow -o gallery
```

A window does things for the program that it calls no proc for: it connects to any address that `ui.fetch` names, reads and writes files (typefaces, settings,
`ui.store`), uses the clipboard, and starts other programs (the browser for a link, and a copy of itself for a request on Linux). In a package with an `allow`, `--window` needs the
kind `window` for all of that together ([LANGUAGE.md 4.4](LANGUAGE.md)); `vow effects --window FILE` shows it.

The program is one file, which needs nothing that has to be installed. `vow` draws the window itself, as `picture.of` does, and only what has changed.
Windows exist on macOS and Linux, for ARM64 and x86-64. The system Windows has none yet: there `--window` is refused, and the page runs in a browser.

| | On macOS | On Linux |
|---|---|---|
| Letters | those of the system, through CoreText, so all scripts. Emoji have no colours. | the TrueType typefaces (`.ttf`, `.ttc`) in `/usr/share/fonts`, `/usr/local/share/fonts`, `~/.local/share/fonts` and `~/.fonts`; without any, that of the library. Arabic letters are not joined, and those of India not put together. |
| Keys | the shortcuts of the program, and in fields those of macOS. Input methods write into the field and show there what they work on. | the shortcuts of the program, and in fields the usual ones with Ctrl. The layout is that of the system, with dead keys and AltGr. Input methods (IBus, Fcitx) write into the field by Wayland, and not at all by X11. |
| Menus | About, Hide and Quit, New Window, Undo, Cut, Copy, Paste, Select All, and those of the windows. Each new window begins with the first state of the program. | none, and one window for each process |
| Screen readers | VoiceOver and others get the roles, names, values and states, can press, fill and move the focus, and hear what `alert` and `status` say. The tests ask AppKit for it as they do; nobody has tried it with VoiceOver itself. | nothing (AT-SPI) |
| `ui.store`, `ui.stored` | files in `~/Library/Application Support/NAME`, one for each key. NAME is that of the program's file without `.vow`. | files in `$XDG_DATA_HOME/NAME` or `~/.local/share/NAME` |
| `ui.fetch` | addresses that begin with `https://` or `http://`. Cookies are forgotten when the window closes. An answer over 16 MiB fails. | the same. The certificates are those of the system. |
| Texts from other programs | as macOS gives them | up to 16 MiB. The window goes on while a text comes. A longer one, one that pauses for 10 seconds and one that takes longer than 30 are not pasted, and a line on standard error says so. |
| Titles | of any length | the first 4,096 bytes by X11, 4,000 by Wayland |
| `ui.go`, `ui.back` | change the address that the program hears of; nothing shows it | the same |
| `ui.load`, links to other sites | open the address with the program that the user has for `https://`, `http://` or `mailto:`; other addresses do nothing | the same, through `xdg-open` |
| `ui.custom` | fails: there is no JavaScript | the same |

On Linux the program speaks to the compositor or the X server over its socket and needs no library but that of C (glibc). Both have to be on the same computer.
Like every program for Linux that calls C, it cannot use `par let`, threads, channels or locks: `vow build --window` refuses it.

- By Wayland, when `WAYLAND_DISPLAY` is there and the compositor draws title bars (`xdg-decoration`: KDE, Sway and others built on wlroots). The size of the
  letters follows the compositor, also by parts such as 1.25, where it has `fractional-scale` and `viewporter`; without them it enlarges the picture itself.
- Otherwise by X11, when `DISPLAY` is there. GNOME draws no title bars for windows by Wayland, so there the program goes through XWayland and gets one. The size of
  the letters follows `Xft.dpi`.
- By Wayland without a title bar, when there is no `DISPLAY`.

The tests run it by X11 in Xvfb, and by Wayland in Weston and in a compositor of their own that checks each request. Nobody has tried it on a desktop of KDE, GNOME or Sway yet.
Dark or light is what the settings of GTK or KDE say when the window opens.

A picture takes 0.4 ms while the 100,000 messages of `examples/ui/mail.vow` scroll, and 6 ms for 10,000 rows of two texts without
`kit.list`, all of them in the tree (the median of 300 on an Apple M4, 2000 by 1440 pixels, by `std/ui/shell.vow` alone). A new picture of all 10,000 rows, after a
message, takes 15 ms.

Text can be selected in fields only, and pictures from an address (`draw.source`) stay empty.

For a test, the variable `VOW_WINDOW` names a file with one thing to do in each line. On macOS nobody sees the window then, it does not get
the keyboard, and its clipboard is its own. On Linux it opens where `WAYLAND_DISPLAY` or `DISPLAY` say, so tests start an `Xvfb` for it. `ui.store` writes into
`$TMPDIR/vow-window`.

```text
size 420 400
press 200 65
text Åse
key Meta+a
picture shown.png
quit
```

| Line | Does |
|---|---|
| `press X Y`, `down X Y`, `up X Y`, `move X Y` | the pointer, in pixels from the top left corner |
| `wheel X Y N` | scrolls N pixels down there |
| `key NAME` | a key, named as for `draw.on_key`. On Linux `#65105` is the dead key with that number (a keysym). |
| `text T`, `work T` | what an input method writes, and what it still works on |
| `size W H` | another size |
| `wait N` | N milliseconds |
| `stored KEY` | waits until the program has stored something under KEY |
| `tree FILE` | writes what a screen reader is told, a part in each line (macOS) |
| `use NAME`, `fill NAME=TEXT` | press the part with this name and put a text into it, as a screen reader does (macOS) |
| `built` | draws the letters of `face.built()` |
| `picture FILE` | writes what the window shows as a PNG |
| `quit` | ends the program, as the end of the file does |

## The first picture from the server

`dom.first(state, show, width, height)` draws a state on a server. `site.page_styled` puts the picture into the page as HTML, with its style sheet and with the state for the
program in the browser. The page can be read before the program has arrived, and by programs that run no WebAssembly.

```vow
// native only: `answer`, for a server
import "std/json.vow";
import "std/site.vow";
import "std/ui/dom.vow";
import "std/ui/kit.vow";

type Model : Own { model(name: Str, cups: i64) } derive (free, json)
type Msg { name, more }

fn show(d: draw.Draw(Msg), ref s: Model) -> draw.Draw(Msg) {
  draw.within(draw.open(d, draw.Role.main, look.pad(look.col(12), 24)), fn(d) => {
    let d = kit.field(d, kit.asks("name", "Who drinks it?"), s.name, Msg.name);
    kit.button(d, kit.Kind.main, $"One more than {s.cups}", Msg.more)
  })
}

// The page for this state.
proc answer(ref s: site.Site, m: Model) -> http.Response {
  let first(css, body) = dom.first(m, show, 1280, 800);
  let data = json.to_str(Model.to_json(m));
  Model.free(m);
  site.page_styled(s, "Tea", css, body, data)
}

// In the browser: `data` is what `answer` wrote.
proc start(ref data: Str, ref url: Str) -> ui.Step(Model, Msg) {
  match json.read(data, Model.from_json) {
    ok(m) => ui.done(m),
    error(why) => {
      Str.drop(why);
      ui.done(Model.model("", 0))
    },
  }
}

proc update(m: Model, msg: Msg, ref input: draw.Input) -> ui.Step(Model, Msg) {
  let model(name, cups) = m;
  match msg {
    name => {
      Str.drop(name);
      ui.done(Model.model(Str.clone(input.text), cups))
    },
    more => ui.done(Model.model(name, cups + 1)),
  }
}

export proc page.start(data: Str, url: Str) -> dom.Page(Model, Msg) { dom.start(data, url, start) }
export proc page.step(p: dom.Page(Model, Msg), event: Str) -> dom.Page(Model, Msg) {
  dom.step(p, event, update, show)
}
export proc page.stop(p: dom.Page(Model, Msg)) { dom.stop(p, Model.free) }
```

- **The elements stay.** The program draws the same state and finds its elements there. It makes none of them again. [`WEB.md`](WEB.md#a-complete-application) shows a whole server; `site.open` and
  `site.file` are the same for both kinds of page.
- **What the server drew differently is corrected.** The program goes through the page once. A text, an attribute or an element that is not what `show` gives is changed, added or removed; the rest
  stays. This happens when the window is not as wide as the server was told, or when `data` is another state than the picture.
- **What the user has typed stays in its field**, with the focus, and `update` gets it as if it was typed after the start. The field is found by its `id`, also when it stands somewhere else now. When
  the program has no field with that `id`, what was typed is gone, and the focus is in no other field. A button that is pressed before the program runs does nothing.
- **Colours** for daylight and for the dark are both in the style sheet. What `show` asks of `draw.dark` is answered as in daylight.
- **Dialogs and menus** that are open in the first picture are in the HTML, but nobody sees them until the program runs.
- **`data` comes back from a page that the user controls**, like everything that a browser sends. It says what the page shows first, and nothing that a server may trust.
- Text from the state stands as text everywhere in the page, and an address with `javascript:` becomes `about:invalid#refused`. The policy of the page has the hash of the style sheet, so
  no other `style` element works in it.

## The controls

All of them take the picture first. Those with `f` take a `kit.Field`, those with `id` a name that nothing else on the page has.

| Control | |
|---|---|
| `kit.title(d, level, s)`, `kit.prose(d, s)`, `kit.small(d, s)` | headings from 1 to 3, a paragraph, text of second rank |
| `kit.button(d, kind, label, m)`, `kit.button_off`, `kit.icon_button(d, id, icon, name, m)` | `kind`: `main`, `plain`, `quiet`, `danger`. One that is off needs no message |
| `kit.link(d, label, address)` | |
| `kit.field(d, f, value, edit)`, `kit.area(d, f, lines, value, edit)` | text of one or of several lines; `kit.typed` for passwords, addresses and searches |
| `kit.check(d, label, on, m)`, `kit.check_all(d, label, on, n, m)`, `kit.switch(d, label, on, m)` | yes or no; one for several others; one that takes effect at once |
| `kit.radios(d, f, n, name, chosen, pick)`, `kit.segments(..)`, `kit.select(..)` | one of `n`: all to be seen, side by side, or in a list that opens |
| `kit.combobox(d, f, value, edit, n, name, pick)` | a text with suggestions |
| `kit.slider(d, f, least, most, now, shown, m)` | a number between two others; `kit.slid` in `update` says which |
| `kit.date(d, f, chosen, today, pick)` | a day of the calendar |
| `kit.tabs(d, id, label, n, name, chosen, pick, inside)` | `inside` draws the chosen page |
| `kit.dialog(d, id, title, out, inside)`, `kit.confirm(..)`, `kit.answers(d, inside)` | a dialog; a question with two answers; the row for buttons in a dialog |
| `kit.menu(d, id, begin, face, lines)`, `kit.entry(d, open, label, keys, m)` | a button with a menu, and a line of it |
| `kit.tipped(d, id, s, inside)` | a note above something under the pointer or with the focus |
| `kit.toasts(d, inside)`, `kit.toast(d, key, mood, s, out)` | notes in a corner. Draw `kit.toasts` even when it is empty: a screen reader only reads what is added to it |
| `kit.palette(d, id, label, query, edit, n, name, pick, out)` | a window that finds commands by their name |
| `kit.list(d, id, label, n, high, tall, chosen, pick, lines)`, `kit.line` | lines of the same height, of which only those that can be seen are drawn |
| `kit.table(d, id, label, columns, sorted, sort, n, high, tall, chosen, pick, lines)`, `kit.row` | the same with columns that sort |
| `kit.tree(d, label, n, node, name, chosen, pick, flip)` | branches that open |
| `kit.split(d, id, label, start, least, most, first, second)` | two parts with a line between them that can be moved |
| `kit.progress(d, label, done, all)`, `kit.badge(d, mood, s)`, `kit.card(d, inside)`, `kit.icon(d, icon)` | |
| `chart.bars(d, label, n, name, value)`, `chart.lines(d, label, n, points, name, value, at)` | `n` bars; up to four lines |

The keys are those of the [ARIA practices](https://www.w3.org/WAI/ARIA/apg/patterns/): arrows inside of a group, Tab from one to the next, Escape to
close, Home and End, a letter for the next entry that begins with it. In a month PageUp and PageDown turn the page and keep the day.

## Files and formatted text

This page takes a letter and the papers that go with it. It runs in a browser only.

```vow
import "std/md.vow";
import "std/ui/dom.vow";
import "std/ui/files.vow";
import "std/ui/kit.vow";
import "std/ui/prose.vow";

type Model : Own { model(letter: Str, shown: md.Doc, papers: vec.Vec(files.File), said: Str) }
type Msg { letter, mark(x: prose.Mark), choose, chosen, send, sent, failed }

proc free_model(m: Model) {
  let model(letter, shown, papers, said) = m;
  Str.drop(letter);
  md.free(shown);
  files.free(papers);
  Str.drop(said);
}

fn show(d: draw.Draw(Msg), ref m: Model) -> draw.Draw(Msg) {
  draw.within(draw.open(d, draw.Role.main, look.pad(look.col(16), 24)), fn(d) => {
    let d = prose.field(
      d, kit.asks("letter", "Letter"), 8, m.letter, Msg.letter, fn(x) => Msg.mark(x)
    );
    let d = prose.show(d, m.shown);
    let d = files.field(
      d, kit.help(kit.asks("papers", "Papers"), "PDF, up to 5 MB each."), m.papers, Msg.choose
    );
    let d = kit.button(d, kit.Kind.main, "Send papers", Msg.send);
    draw.within(draw.open(d, draw.Role.status, look.plain()), fn(d) => draw.show(d, m.said))
  })
}

proc start(ref data: Str, ref url: Str) -> ui.Step(Model, Msg) {
  ui.done(Model.model("", md.parse(""), vec.new(), ""))
}

proc say(m: Model, s: Str) -> ui.Step(Model, Msg) {
  let model(letter, shown, papers, said) = m;
  Str.drop(said);
  ui.done(Model.model(letter, shown, papers, s))
}

proc update(m: Model, msg: Msg, ref input: draw.Input) -> ui.Step(Model, Msg) {
  match msg {
    letter => {
      let model(letter, shown, papers, said) = m;
      Str.drop(letter);
      md.free(shown);
      ui.done(Model.model(Str.clone(input.text), md.parse(input.text), papers, said))
    },
    mark(x) => prose.mark(ui.done(Model, Msg, m), "letter", x, Msg.letter, Msg.failed),
    choose => files.choose(ui.done(Model, Msg, m), "papers", ".pdf", true, Msg.chosen, Msg.failed),
    chosen => {
      let model(letter, shown, papers, said) = m;
      files.free(papers);
      ui.done(Model.model(letter, shown, files.of(input.text), said))
    },
    send => {
      let ids = files.ids(m.papers);
      files.send(ui.done(Model, Msg, m), "papers", ids, "/papers", Msg.sent, Msg.failed)
    },
    // What was sent is not sent again.
    sent => {
      let model(letter, shown, papers, said) = m;
      files.free(papers);
      say(Model.model(letter, shown, vec.new(), said), "The papers are there.")
    },
    failed => say(m, Str.clone(input.text)),
  }
}

export proc page.start(data: Str, url: Str) -> dom.Page(Model, Msg) { dom.start(data, url, start) }
export proc page.step(p: dom.Page(Model, Msg), event: Str) -> dom.Page(Model, Msg) {
  dom.step(p, event, update, show)
}
export proc page.stop(p: dom.Page(Model, Msg)) { dom.stop(p, free_model) }

proc main() {}
```

| Call | |
|---|---|
| `files.field(d, f, chosen, press)` | a button and the names and sizes of the files, which a screen reader tells when they change |
| `files.choose(s, key, kinds, many, chosen, failed)` | opens the dialog of the browser. It does so only right after a press or a key |
| `files.of(input.text)` | the files that `chosen` brings, each with `id`, `name`, `size` and `kind` |
| `files.read(s, id, most, read, failed)` | the text in the file `id`, which must be UTF-8 and at most `most` bytes |
| `files.send(s, key, files.ids(chosen), url, sent, failed)` | sends the files that are in the list, as a form does it: each as a field `file` for `std/multipart.vow` |
| `prose.field(d, f, lines, value, edit, mark)` | a field for Markdown with a bar for bold, italic, heading, list and link. Ctrl+B and Ctrl+I work, too, and the browser can undo each |
| `prose.mark(s, id, x, edit, failed)` | does what the bar says to the words or lines that are chosen, or takes it away when it is there |
| `prose.show(d, doc)` | the text as it looks: headings, lists, quotes, tables and code |

- The program gets a file's name, size, kind and content, and no path. Name and kind come from the user's system, so a server has to check what it receives.
- The list of the program says what is sent. A file that is taken out of it, or a list that is emptied, is not sent again. When the user leaves the dialog without choosing, no message comes.
- A file that is longer or shorter than when it was chosen is neither read nor sent, and `failed` says that it may have changed. In Firefox a change that keeps the length goes unnoticed, and the program gets what is in the file now.
- The field holds plain text and shows the signs of Markdown. What is pasted into it brings no markup.
- `prose.show` shows HTML as text and a picture as its description, and loads nothing. A link with `javascript:`, `data:` or another address that `html.is_safe_url` refuses is only its words.
- In the bar the arrow keys move from one button to the next, and Tab stops once.
- In a window and in a terminal `failed` comes for all of these effects, with a text that says so.

## A control of your own

```vow
import "std/ui/kit.vow";
import "std/ui/stage.vow";

// A line that opens and shuts what is below it.
fn fold(
  ghost M: Type, d: draw.Draw(M), id: Str, title: Str, inside: (d: draw.Draw(M)) -> draw.Draw(M)
) -> draw.Draw(M) {
  let d = draw.local(
    d, id, 0, fn(d, open) => draw.box(d, look.col(8), fn(d) => {
      let is = open.value == 1;
      let l = look.pointer(look.hovered(look.pad(look.row(8), 8), look.sunk(), 0), 1);
      let t = draw.is(draw.open(d, draw.Role.button, l), draw.Is.open, is);
      let t = draw.on_do(t, draw.On.press, draw.Do.keep(open, 1 - open.value));
      let d = draw.within(t, fn(d) => {
        let l = look.eased(look.rigid(look.plain()), 4, motion.packed(motion.quick()));
        let sign = draw.at(
          draw.open(d, draw.Role.none, l), draw.Put.turn, if is { 0.25 } else { 0.0 }
        );
        draw.show(draw.within(sign, fn(d) => kit.icon(d, kit.Icon.right)), title)
      });
      if is { inside(d) } else { d }
    }),
  );
  Str.drop(id);
  Str.drop(title);
  d
}

type Model : Own { model }
type Msg { none }

proc update(s: Model, m: Msg, ref input: draw.Input) -> ui.Step(Model, Msg) { ui.done(s) }

fn show(d: draw.Draw(Msg), ref s: Model) -> draw.Draw(Msg) {
  let d = draw.theme(d, 1, fn(n) => look.spaced(look.paper(), 110));
  fold(d, "more", "About the tea", fn(d) => kit.prose(d, "It is from the east side."))
}

proc test.it_opens() -> Bool {
  let s = stage.begin(ui.done(Model, Msg, Model.model), show);
  let s = stage.act(s, stage.press(draw.Role.button, "About the tea"), update, show);
  let s = stage.act(s, stage.reads("It is from the east side."), update, show);
  stage.end(s, fn(s) => match s { model => Unit.unit })
}
```

- `draw.local` keeps a number in the picture, under a name, for as long as the part around it is drawn: whether something is open, which line is
  marked. The state of the program need not know about it. `draw.Do.keep` sets it without a message.
- `draw.is`, `draw.has`, `draw.name` and `draw.about` say to a screen reader what cannot be read in the text.
- `draw.on` and `draw.on_do` say what happens when something is done to the box, and `draw.key_do` what a key does in it.
- `look.eased` lets a value go to its new one with a spring. `draw.moving` draws what no look can say, once for each refresh of the screen until it is at rest.
  Where the user has asked for no motion everything is at its goal at once.
- `draw.window` draws with the size of the window: use it to put side by side what is below each other on a telephone.

## Colours and sizes

A look names what a colour is for (`look.ink`, `look.soft`, `look.accent`, `look.bad`) and steps for sizes and corners. The theme says what they are, by day and by night.
`draw.theme(d, stamp, make)` sets it; `make` runs again when the stamp is another one. Without it the theme is `look.paper`, and the user's
setting chooses between light and dark. `look.accented` changes the accent and `look.spaced` the room between things. `examples/ui/settings.vow` changes both while it runs.

## The examples

| Program | Shows | WebAssembly, bytes (gzip) |
|---|---|--:|
| `examples/ui/gallery.vow` | every control | 399,661 (109,950) |
| `examples/ui/settings.vow` | a form that is saved in the browser only when all of it is right | 241,068 (68,434) |
| `examples/ui/mail.vow` | a list of 100,000 messages with a search in all of them | 210,421 (61,247) |
| `examples/ui/board.vow` | cards moved by pointer, finger and keyboard | 192,401 (55,844) |

Each has 63 KB of JavaScript besides, which is the same for all. A page with a field of `std/ui/files.vow` has 2 KB more, one with `std/ui/prose.vow` too.

## Speed

Only what changed is told to the browser, and a part whose stamp did not change costs nothing but its stamp. With 1,000 rows of a table a change
takes between 0.96 and 1.11 times the processor time of the same page written by hand in JavaScript, with layout and painting. Two are
outside of that: choosing a row takes 3.3 ms and not 2.5, swapping two 8.7 and not 6.9. In script alone the small changes take 1.3 to 1.8 ms
and not 0.5 to 0.8. [`bench/WEB.md`](../bench/WEB.md) has the table and how it was measured.

A list of 100,000 messages has about 230 elements on the page.

## Limits

- Without WebAssembly the first picture from a server can be read and its links work, but no button and no form does. With `std/html.vow` a form can work without a program.
- One page of `std/ui/dom.vow` at a time can be in a document. A second one fails with an error that says so.
- The lines of `kit.list` and `kit.table` all have the same height.
- `draw.each` keeps a line only in its own list. One that moves to another list is made anew.
- Files are chosen, and the bar of `prose.field` works, in a browser only. A file cannot be dropped onto the page.
- `prose.field` shows the signs of Markdown while the text is written.
- The controls speak English where they have words of their own: the names of months and "The month before", "Keep it".
- Windows outside of a browser exist on macOS and Linux only ([Windows](#windows)). Terminals are another screen ([`TERMINAL.md`](TERMINAL.md#programs-that-fill-the-terminal)). [`internals/ui.md`](internals/ui.md) says what a screen has to do.
