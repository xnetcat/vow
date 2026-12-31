### What has to be changed in a program from 0.3

- The names `jpeg.has_nothing`, `sort.by_key_len`, `sort.by_key_moves`, `sort.by_key_ordered`, `sort.len_kept`, `sort.stable_len`, `sort.vec_len`,
  `sorted.u64_len`, `sorted.vec_len`, `sorted.vec_ordered`, `ui.millis`, `watch.look_once`,
  `websocket.most_later` and `websocket.put_between` belong to the library now.

### The compiler and the tools

- `vow check` lists what each `compile fn` replaces: the function, the one that runs, and the lemma, for the program and for each package. `--json` has them in
  `replaced`, and `vow build` says how many there are.
- The hint "it would follow from .." of a proof that is not found names a fact that is not known yet. For `t[i..j]` it said `0 <= Str.len(t)`, which is always so,
  where `j <= Str.len(t)` was missing. For a measure it is about the first of the two goals that is not proved.
- A program for the web that ends itself with a number above 255 or below zero ends with its lowest eight bits, as on Linux. The upper bits were taken for the
  address of a message.
- A program for the web can read and write with a length of 2 GiB and more in Node: it gets a part, as on Linux, and not an error.
- `vsed -i` with a symbolic link needs no more open files than with the file itself when both are in one directory, and one more otherwise. When too many are open it
  says so. It said that the file had changed since it was read.
- In an editor "go to definition", hover and renaming of a constructor that has several patterns in one `match`, as in `ok(0) => .., ok(_) => ..`, mean that of the type in
  each of them. From the second on they went to the constructors with this name of all types.

### The standard library

- A signal no longer makes a limit of time start again. `net.accept`, reads, writes and `net.connect` with a limit, on Linux, waited for ever in a program that
  got a signal more often than its limit is long. Such an operation now ends within twice its limit, a write within three times, or later if another
  thread takes the connection that it waited for, and without signals as before. `net.connect` gives `io.timed_out()` also where the system calls it "already in progress", and `watch.readable` no longer says "no" early because of a signal.
- `ui.after` and `ui.every` with a time that is longer than 2^31 ms wait that long. In a page they were over at once.
- `jpeg.read` passes over restart markers in front of the picture, as other programs do, and reads progressive files in about 12 % less time.
- `std/laws/sort.vow` says that `sort.vec`, `sort.stable` and `sort.by_key` keep the length (`sort.vec_len` and so on), and of `sort.by_key` that it keeps the
  elements and puts them in order. The new `std/laws/sorted.vow` has the length and the order for `sorted.vec`, and the length for `sorted.u64`.
- What a `websocket.Sender` sends while the connection sends a message in pieces waits for its last piece. It went out between them, which the protocol
  forbids, and the other side closed the connection. `websocket.post_as` takes only messages now, of text or of bytes.
