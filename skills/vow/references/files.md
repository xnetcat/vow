# Input and output: a command line tool

Every failure is a value: `io.Text` (`ok(s)`), `io.Value` (`ok(n)`), `io.Done` (`ok`), `io.Open` (`ok(h)`), each with `error(code)`. `io.message(code)` is the text of an error.

```vow
// `vow run count.vow -- FILE WORD`: how many lines of FILE contain WORD.
import "std/fs.vow";
import "std/env.vow";

proc count(ref path: Str, ref word: Str) -> io.Value {
  let h = fs.open(path)?;                                         // an error is the result of `count`
  loop (r: io.Reader = io.reader(h), n: i64 = 0) -> io.Value {     // the reader owns the file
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

proc main() -> i64 {
  let ok(args) = env.args() else { error(code) => code };    // a text.List, without the program's name
  if text.length(args) != 2 {
    text.drop_list(args);
    io.eprint_line("usage: count FILE WORD");
    2
  } else {
    let path = text.nth(args, 0, "");
    let word = text.nth(args, 1, "");
    text.drop_list(args);
    let r = count(path, word);
    Str.drop(path);
    Str.drop(word);
    match r {
      ok(n) => { print_line(n); 0 }
      error(code) => { io.eprint_line(io.message(code)); 1 }
    }
  }
}
```

A whole file is `fs.read(path)` and `fs.write(path, s)`, the whole standard input `io.read_stdin()`, and line by line `match io.stdin() { ok(h) => .. io.reader(h) .. }`. To write
much, use `io.writer(h)`, `io.put_line(w, s)` and `io.finish(w)`. For flags and `--help` there is `std/args.vow`.
