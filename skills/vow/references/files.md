# Input and output: a command line tool

`io.print_i64`, `io.print_str` and `std.print_line` are built in; every other `io.*` needs
`import "std/io.vow";` (`std/fs.vow` brings it). Everything outside is a `proc`; every failure is a value: `io.Text` (`ok(s)`/`error(code)`),
`io.Done` (`ok`/`error(code)`), `io.Open` (`ok(h)`/`error(code)`). A handle is linear: close it
with `io.close` (E2503 if forgotten). `io.message(code)` gives the text of an error.

```vow
// `vow run count.vow -- FILE WORD`: how many lines of FILE contain WORD.
import "std/fs.vow";
import "std/env.vow";

proc count(h: io.Handle, ref word: Str) -> io.Value {
  loop (r: io.Reader = io.reader(h), n: i64 = 0) -> io.Value {     // the reader owns the handle
    match io.read_line(r) {                                       // and every step gives it back
      line(r, s) => {
        let found = text.contains(s, word);
        Str.drop(s);
        continue(r, if found { n + 1 } else { n })
      }
      end(r) => { io.close_reader(r); break(io.Value.ok(n)) }
      error(r, code) => { io.close_reader(r); break(io.Value.error(code)) }
    }
  }
}

proc run(ref path: Str, ref word: Str) -> i64 {
  let ok(h) = fs.open(path) else {
    error(code) => { io.eprint_line(io.message(code)); 1 }
  };
  match count(h, word) {
    ok(n) => { io.print_i64(n); 0 }
    error(code) => { io.eprint_line(io.message(code)); 1 }
  }
}

proc main() -> i64 {
  let ok(args) = env.args() else { error(code) => code };    // without the program name
  if text.length(args) != 2 {
    text.drop_list(args);
    io.eprint_line("usage: count FILE WORD");
    2
  } else {
    let path = text.nth(args, 0, "");
    let word = text.nth(args, 1, "");
    text.drop_list(args);
    let r = run(path, word);
    Str.drop(path);
    Str.drop(word);
    r
  }
}
```

Standard input: `io.stdin()` gives a handle; `io.read_stdin()` gives it all as `io.Text`. Whole
files: `fs.read(path)`, `fs.write(path, s)`. Output to a pipe is buffered and written at exit,
before anything that waits, and by `io.flush()`.
