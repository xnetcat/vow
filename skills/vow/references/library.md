# The library

`std/builtins.vow` and `std/std.vow` are always there; import the rest as `std/NAME.vow`.
`..` are proofs; `T`, `V`, `A`, `n` are types and sizes, which a call leaves out when its other arguments say them.

```text
always     Str.len(ref s) -> i64  Str.byte(ref s, i, ..) -> i64  Str.eq(ref a, ref b) -> Bool  Str.concat(a, ref b) -> Str
           Str.clone(ref s) -> Str  Str.from_i64(n) -> Str  Str.push(s, byte, ..) -> Str  Array.new(T, n, fill, ..)
           Array.get(T, n, ref a, i, ..) -> T  Array.set(T, n, a, i, v, ..)  std.print_line(s)  std.push_i64(s, n) -> Str
           std.push_newline(s) -> Str  std.min(a, b)  std.max(a, b)  std.abs(a)
text       split(ref s, ref sep) -> text.List  words(ref s) / lines(ref s) -> text.List  nth(ref l, i, other) -> Str
 (strings) length(ref l) -> i64  drop_list(l)  to_vec(l) -> vec.Vec(Str)  join(ref l, ref sep) -> Str
           find(ref s, ref what, from) -> option.Option(i64)  contains(ref s, ref what) -> Bool
           find_byte(ref s, b, from) -> option.Option(i64)  slice(ref s, from, to) -> Str  trim(ref s) -> Str
           parse_i64(ref s) -> option.Option(i64)  starts_with, ends_with, compare
vec        new(T)  len(T, v)  at(T, v, i, ..)  push(T, v, x)  pop(T, v, ..)  set(T, v, i, x, ..)  swap(T, v, i, x, ..)
           exchange(T, v, i, j, ..)  remove(T, v, i, ..)  fold(T, A, v, start, fn(acc: A, ref x: T) => ..)  drop(T, v)
           truncate(T, v, n, drop)  each(T, v, proc(i: i64, ref x: T) => ..)  free_all(T, v, fn(x: T) => ..)
           pop gives taken(v, x); remove gives removed(v, x); update gives sized(v, len)
map        new(V) len(V, m) has(V, m, k) get(V, m, k, other) set(V, m, k, v) update(V, m, k, start, f)
           insert(V, m, k, v) remove(V, m, k) free(V, m, fn(v: V) => ..)
           each(V, m, proc(ref k: Str, ref v: V) => ..) fold(V, A, m, start, fn(a: A, ref k: Str, ref v: V) => ..)
intmap     the same with `i64` keys
sort       vec(T, v, le) stable(T, v, le) array(T, n, a, le) sorted(T, v, le) str_le(a, b) both(T, first, second, ref a, ref b)
list       push(T, l, x) pop(T, l) len(T, l) reverse(T, l) map(T, U, l, f) fold(T, A, l, start, f)
           each(T, l, run) free_all(T, l, drop) to_vec(T, l) of_vec(T, v)
option     Option(T): none, some(value); or(T, o, other)  is_some(T, o); Owned(T: Own) for linear T
io         stdin() stdout() reader(h) read_line(r) read_stdin() read_all(h) write_all(h, ref s)
           writer(h) put_line(w, s) finish(w) eprint_line(s) close(h) message(code) flush()
fs         read(path) write(path, ref s) append_text(path, ref s) open(path) create(path) exists(path)
           list(path) create_dir_all(path) remove(path) rename(from, to) join(dir, name) metadata(path)
env, time  env.args() env.var(name)  time.now() time.monotonic() time.sleep(ns) time.after(at, ns) rfc3339(ns)
random     from(seed) next(rng) below(n, rng, ..)  seed()  fill(n, b)
net        local(port) any(port) listen(a) accept(l) dial(host, port, wait_ns) set_timeouts(h, r, w)
           close_listener(l) udp(a) lookup(name, port) share_listener(l) finish_writing(h)
http       limits() open(h, limits) next(c) respond(w, r) text(status, body) add(headers, name, value)
           path(target) query(target, name) drop_headers(hs) drop_request(q) fetch(url, limits) serve(..)
json       parse(s) to_str(v) int/num/bool/str(v, name, other) items(T, v, name, read) object() put_str
hash       add(h, x)  of_bool  of_float  of_vec(T, v, f)  .. (for `derive (hash)`)
html, ui   el label attr text show number add each on render (WEB.md)
chan       new(T, room) send(T, ref s, x) recv(T, ref r) put clone_sender(T, ref s) close(T, s) drop(T, r)
par        fold(C, T, ref c, lo, hi, grain, start, fn(ref c: C, i: i64) => .., fn(a: T, b: T) => ..)
           fold_vec(A, T, ref v, grain, start, fn(i: i64, ref x: A) => .., join)  each, map, tabulate, sort
float,math float.print to_str to_fixed parse;  math.exp log pow sin cos atan2 pi
```

These have a table of their functions and an example each in [The library](https://xnetcat.github.io/vow/docs/library.md): `deque`, `heap`, `set`, `intset`,
`ordmap` (containers); `encoding` (hex, base64), `url`, `regex`, `search` (words), `csv`, `toml`, `md` (Markdown), `diff`, `gzip`; `bigint`,
`decimal`, `calendar` (numbers and dates); `args` (command lines with `--help`), `log`, `path`, `uuid`, `semver` (programs);
`gen` (values for tests, when `derive (gen)` does not make the right ones), `model` (goes through every state of a protocol:
`model.check` says whether something holds in all, `model.reaches` whether one is reached, with a shortest way there).

**Axioms and laws.** The check report names `axioms used` (your own assumptions: aim for none, a false one proves
anything) and `library laws used` (trusted facts about builtins such as `Array.get_set_same`, `Bytes.get_hi`,
`vec.len_push`; fine to use, `auto` often takes them itself). Every declaration is re-checked by a second checker; an
`E26xx` other than `E2690` and `E2691` is a compiler bug.
