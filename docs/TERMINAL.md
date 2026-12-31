# Programs and terminals

Starting other programs, asking the person at the keyboard, and programs that fill the terminal. All of it works on Linux (x86-64, ARM64), on macOS
(ARM64, Intel), on FreeBSD, and on Windows, where [some things differ](internals/windows.md). In WebAssembly everything here is the error `io.unsupported()`, except `std/vt.vow` and
`std/cells.vow`, which need no system.

| Import | Has |
|---|---|
| `std/process.vow` | starts programs, with pipes, a directory and an environment; signals; ends this one |
| `std/prompt.vow` | questions of a script: a text, a secret, yes or no, a choice; a sign that turns |
| `std/term.vow` | the terminal itself: its size and colours, keys, mouse, pasted text |
| `std/tui.vow` | the interfaces of [`UI.md`](UI.md) in the terminal |
| `std/pty.vow` | a program behind a terminal that this one makes |
| `std/vt.vow` | what is on the screen of a terminal after some bytes, for tests |

## Starting programs

```vow
import "std/process.vow";

proc main() {
  // The argument arrives as it is: no shell reads it.
  match process.output(process.arg(process.command("echo"), "a;b $(id)")) {
    ok(end, out, errors) => {
      print_line($"{end}: {text.trim(out)}");
      Str.drop(out);
      Str.drop(errors)
    },
    error(code) => print_line(io.message(code)),
  };
  // Its output goes where that of this program goes.
  let end = process.run(process.shell("exit 3"));
  print_line(end)
}
// prints: exited(0): a;b $(id)
// prints: exited(3)
// native only
```

A `process.Command` is built from the program and its arguments with `process.arg`, `process.dir`, `process.env`, `process.input` and others, and used up by what starts it:

| Function | What it does |
|---|---|
| `process.run(c)` | starts it and waits for the end: a `process.End`, which is `exited(status)`, `killed(signal)` or `error(code)` |
| `process.output(c)`, `process.feed(c, input)` | also collects what it writes, on both streams at once, so that no pipe can fill up |
| `process.pipeline(all)` | each reads what the one before it writes. When one cannot be started, the others are killed |
| `process.start(c)` | a `process.Child` that runs beside this program, with pipes after `process.pipes(c)` |
| `process.wait(child)`, `process.wait_until(child, stop)`, `process.stop(child, ns)` | its end; until a `task.Stop`; asks it to end and kills it after a while. What the child still writes into its pipes is thrown away meanwhile |
| `process.signal(child, n)`, `process.send(pid, n)` | sends a signal |
| `process.exit(T, status)` | ends this program, after what it printed is written |

A child is owned: a program that forgets to wait for it does not check. A program that cannot be started is the error of `process.start`, also when the system finds
out late. It gets its three streams and no other file of this program. `process.group` and `process.session` start it apart from this terminal's signals.

`process.output`, `process.feed`, and `process.run` and `process.wait` of a program with pipes read until the pipes are closed. A program that the child
leaves behind can keep them open, as in `process.shell("sleep 60 & echo done")`: give that one other streams (`>/dev/null 2>&1`).
`process.wait_until` returns when the child itself has ended, or when the token is stopped, such as one of `task.new_for(ns)`.

On Windows an argument for a batch file (`.bat`, `.cmd`) that `cmd.exe` could take for an order is `io.invalid()`, and the file does not start. `process.shell` needs a
`/bin/sh`, which is not there. `process.signal` ends a child and cannot ask it; the group of `process.group` gets a Ctrl-Break.

`vow effects` calls this `programs`, also when a program ends itself with `process.exit`, and a package can leave it out of its `allow` ([`LANGUAGE.md`](LANGUAGE.md#44-what-a-program-reaches)).

## Questions of a script

```vow
import "std/prompt.vow";

proc main() {
  match prompt.ask("Name", "nobody") {
    said(name) => {
      print_line($"Hello, {name}");
      Str.drop(name)
    },
    nothing => print_line("The input has ended."),
  };
  if prompt.confirm("Go on?", true) { print_line("On it goes.") }
}
// not run
```

`prompt.secret` does not show what is typed. `prompt.choose` shows a list in which the arrow keys move, and gives the number of the option or -1.
`prompt.spinner` turns until `prompt.done` or `prompt.failed`. The questions go to the standard error, so the output of the script can still go into a file; the list of
`prompt.choose` is drawn on the terminal itself. When the input is a pipe the answers are its lines. When it has ended, `prompt.ask` and `prompt.secret` give
`nothing`, `prompt.choose` gives -1, and `prompt.confirm` the answer that it was given for an empty line. What somebody types before `prompt.secret` asks
is shown, as the terminal does with everything.

## Programs that fill the terminal

`init`, `update` and `show` are those of a page ([`UI.md`](UI.md#the-first-page)), drawn in cells:

```vow
import "std/tui.vow";
import "std/ui/kit.vow";

type Cups : Own { cups(n: i64) }
type Msg { more, quit }

proc init(ref data: Str, ref url: Str) -> ui.Step(Cups, Msg) { ui.done(Cups.cups(0)) }

proc update(s: Cups, m: Msg, ref input: draw.Input) -> ui.Step(Cups, Msg) {
  match m {
    more => ui.done(s with { n = s.n + 1 }),
    quit => tui.quit(ui.done(Cups, Msg, s)),
  }
}

fn show(d: draw.Draw(Msg), ref s: Cups) -> draw.Draw(Msg) {
  draw.within(draw.on_key(draw.open(d, draw.Role.main, look.col(18)), "q", Msg.quit), fn(d) => {
    let d = kit.button(d, kit.Kind.main, "One more cup", Msg.more);
    kit.progress(d, "Today", s.n, 8)
  })
}

proc main() {
  match tui.run("", "", init, update, show) {
    ended(s) => {
      print_line($"{s.n} cups");
      match s { cups(n) => Unit.unit }
    },
    error(code) => print_line("This needs a terminal."),
  }
}
// not run
```

`tui.run` gives the state back when the program ends, or an error when there is no terminal. `tui.quit(step)` ends it, and so does `Ctrl+c` when nothing takes that key.

- **Keys.** `Tab` goes from one control to the next, the arrow keys move inside of one, `Enter` and the space bar press. `draw.on_key` gets keys by the names that they have in a browser, such as
  `Ctrl+k` and `Alt+Shift+x`. Terminals with the kitty protocol tell all of them apart; in others `Ctrl+i` is `Tab`.
- **The mouse** presses, drags, scrolls and stands over things as in a page.
- **Sizes.** A column counts as 9 pixels and a row as 18, so a terminal of 80 columns is a window 720 pixels wide. Heights are rounded so that a line of text always has a row. A list
  only draws the lines that can be seen.
- **Colours** are those of the theme in what the terminal has: all, 256, 16, or none with `NO_COLOR`. It is asked whether its background is dark.
- **Effects.** `tui.run_as` takes a proc that does the program's own effects (`ui.custom`), each on a thread of its own, and `ui.fetch` as the kind `fetch`. `ui.store` keeps a file for each key in
  `$XDG_STATE_HOME` or `~/.local/state`, on Windows `%LOCALAPPDATA%` if there is no `HOME`. `ui.go`, `ui.load` and others about addresses do nothing.

Only cells that changed are written. When the size changes, all are.

What is shown cannot give orders to the terminal. A control character, a byte that is no UTF-8 and a character that turns the direction of the text become signs, in a name of a file as in a
text from the network. `term.clean(s)` does the same for a text that a program prints by itself.

`tui.begin`, `tui.event` and `tui.picture` run a program without a terminal, for tests. `std/ui/stage.vow` tests it by the names of its controls, as for a page.

## The terminal itself

```vow
import "std/term.vow";

proc main() {
  match term.open(term.SCREEN + term.MOUSE) {
    error(code) => print_line("no terminal"),
    ok(t) => {
      let t = loop (t: term.Term = t) -> term.Term {
        match term.next(t, -1) {
          event(t, e) => {
            let end = term.is(e, "q");
            let s = $"{e}\r\n";
            term.Event.free(e);
            term.write(t, s);
            Str.drop(s);
            if end { break(t) } else { continue(t) }
          },
          quiet(t) => continue(t),
          over(t) => break(t),
        }
      };
      term.close(t)
    },
  }
}
// not run
```

After `term.open` every key arrives at once, and `Ctrl+c` is a key like others. The terminal is what it was before when the program ends, in whatever way: `term.close`, `process.exit`, an
error of the system, a full stack, a signal. `kill -9` too, because a small process waits for the end of the program and does it. If that one is killed as well, `reset` helps: `killall -9 NAME`
does that, because both have the same name.

There is one exception to `kill -9`: on macOS and FreeBSD, a program that leads its session, as under `std/pty.vow`, `ssh -t HOST PROGRAM` or in a window that a terminal opens for it alone. The system takes the
terminal away from everybody when that one ends. Started from a shell, a program does not lead the session.

On Windows no small process waits. The program restores the console itself at every end but one: when another program ends it with `TerminateProcess`, as the task manager does.

`term.suspend` does what `Ctrl+z` does elsewhere, and `tui.run` calls it for that key: every program of the job stops, such as `yes | ./app`. Windows has no jobs of a
shell: there `term.suspend` gives the terminal back at once, as it is, and `term.can_suspend()` is `false`, so that a program can leave the key out of its help.

An event is a key, pasted text (which can hold anything and is never taken for keys), the mouse, a new size, or the attention of the user that comes and goes.

## Tests with a terminal

```vow
import "std/pty.vow";

proc main() {
  match pty.start(process.shell("read x; echo \"got $x\""), 40, 5) {
    error(code) => print_line(io.message(code)),
    ok(p) => {
      pty.write(p, "tea");
      pty.press(p, "Enter");
      let p = pty.wait_text(p, "got tea", 5000000000);
      print_line(vt.has(p.screen, "got tea"));
      print_line(pty.finish(p, 5000000000))
    },
  }
}
// prints: true
// prints: exited(0)
// native only
```

`vt.feed(vt.new(80, 24), bytes)` is a terminal without a program: `vt.show` and `vt.row` say what is on it, `vt.mode` which modes are on, and `vt.answers` what it says when it is asked. Any bytes may be fed to it.

Who starts a program behind a terminal reads all the time, as `pty.step`, `pty.wait_text` and `pty.finish` do. On FreeBSD the system throws away what the program wrote last when nobody has
read it one second after the end. On macOS it does so after half a second with a terminal of `pty.open`. A program of `pty.start` ends there only when all that it wrote was read, so
`process.wait` for it, without anybody who reads, waits for half a second and loses the rest, and `process.wait_until` waits as long as it may.

## The examples

- [`processes.vow`](../examples/tui/processes.vow): which programs take the processor and the memory, and a way to stop one.
- [`files.vow`](../examples/tui/files.vow): a folder, and what is in the chosen file; new folders, other names, removing.
- [`chat.vow`](../examples/tui/chat.vow): a chat through a file that everybody can open.

## Limits

- A field has no selection of text, and nothing goes to the clipboard except by the terminal's own means.
- Nothing moves: a part that would slide in a page is where it belongs at once.
- Drawings (`chart.lines`, icons) are made of dots, eight in a cell. There are no pictures.
- Letters of scripts that are written from right to left stand in the order in which they come.
- What `std/vt.vow` does not know: lines that break anew when the width changes, and what was scrolled away.
- One terminal can be open at a time.
- A program that calls C ([`FFI.md`](FFI.md)) has no threads and locks on Linux. There `process.start`, `process.try_wait`, `term.hold`,
  `prompt.ask`, `prompt.secret` and `prompt.confirm` work, and `prompt.choose`, `prompt.spinner`, `term.open`, `tui.run`, `std/pty.vow`, `process.wait`, `process.wait_until`,
  `process.stop`, `process.run`, `process.output` and `process.feed` are `E3900`.
- In a library for C, `process.output`, `process.feed` and `process.wait` serve one pipe after the other. A program that writes more to its errors than a pipe holds
  (64 KiB on Linux), or does so before it has read its input, waits for ever: give its errors a file with `process.errors_to` there.
- An answer of the terminal that comes after a program has ended at once is typed into the shell. `term.open` asks two questions.
