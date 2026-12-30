# The library

The library is in the compiler; there are no files of it to look for. `vow guide std/vec.vow` prints the functions of a module as here, `vow guide vec.push` one of them. A call leaves out
the `ghost` types and the proofs.

```text
// Always there
fn Str.len(ref s: Str) -> i64
fn Str.eq(ref a: Str, ref b: Str) -> Bool
fn Str.concat(a: Str, ref b: Str) -> Str  // joins; `a` is used up
fn Str.clone(ref s: Str) -> Str
fn Str.drop(s: Str) -> Unit
fn std.append(out: Str, s: Str) -> Str  // joins and frees both
fn std.push_i64(s: Str, n: i64) -> Str  // appends a number
proc std.print_line(s: Str) -> Unit  // prints and frees; `print_line(x)` only looks
// `import "std/text.vow";`
fn text.trim(ref s: Str) -> Str
fn text.slice(ref s: Str, from: i64, to: i64) -> Str  // cut to the length
proc text.split(ref s: Str, ref separator: Str) -> text.List
proc text.lines(ref s: Str) -> text.List
proc text.words(ref s: Str) -> text.List
proc text.to_vec(l: text.List) -> vec.Vec(Str)
proc text.join(ref l: text.List, ref separator: Str) -> Str
proc text.length(ref l: text.List) -> i64
proc text.nth(ref l: text.List, i: i64, other: Str) -> Str
proc text.drop_list(l: text.List)
fn text.find(ref s: Str, ref what: Str, from: i64) -> option.Option(i64)
fn text.find_byte(ref s: Str, b: i64, from: i64) -> option.Option(i64)
fn text.contains(ref s: Str, ref what: Str) -> Bool
fn text.starts_with(ref s: Str, ref what: Str) -> Bool
fn text.ends_with(ref s: Str, ref what: Str) -> Bool
fn text.parse_i64(ref s: Str) -> option.Option(i64)
fn text.push_byte(s: Str, b: i64) -> Str
fn text.lower_byte(b: i64) -> i64
// `import "std/vec.vow";`
fn vec.new(ghost T: Own) -> vec.Vec(T)
fn vec.len(ghost T: Own, ref v: vec.Vec(T)) -> i64
fn vec.push(ghost T: Own, v: vec.Vec(T), x: T) -> vec.Vec(T)
fn vec.at(ghost T: Own, ref v: vec.Vec(T), i: i64) -> ref T where 0 <= i, i < vec.len(v)  // write `v[i]`
fn vec.set(ghost T: Type, v: vec.Vec(T), i: i64, x: T) -> vec.Vec(T) where 0 <= i, i < vec.len(v)
fn vec.pop(ghost T: Own, v: vec.Vec(T)) -> vec.Taken(T) where 0 < vec.len(v)
type vec.Taken(T: Own) : Own { taken(rest: vec.Vec(T), value: T) }
fn vec.remove(ghost T: Own, v: vec.Vec(T), i: i64) -> vec.Removed(T, vec.len(v) - 1) where lo: 0 <= i, i < vec.len(v)  // `removed(rest, value)`
fn vec.exchange(ghost T: Own, v: vec.Vec(T), i: i64, j: i64) -> vec.Vec(T) where 0 <= i, i < vec.len(v), 0 <= j, j < vec.len(v)
fn vec.fold(ghost T: Own, ghost A: Own, ref v: vec.Vec(T), start: A, f: (acc: A, ref x: T) -> A) -> A
proc vec.each(ghost T: Own, ref v: vec.Vec(T), run: proc(i: i64, ref x: T))
fn vec.free_all(ghost T: Own, v: vec.Vec(T), drop: (x: T) -> Unit) -> Unit decreases vec.len(v)
proc vec.drain(ghost T: Own, v: vec.Vec(T), run: proc(x: T))
fn vec.drop(ghost T: Type, v: vec.Vec(T)) -> Unit
// `import "std/map.vow";`, and `std/intmap.vow` with `key: i64`
fn map.new(ghost V: Own) -> map.Map(V)
fn map.len(ghost V: Own, ref m: map.Map(V)) -> i64
fn map.has(ghost V: Own, ref m: map.Map(V), ref key: Str) -> Bool
fn map.get(ghost V: Type, ref m: map.Map(V), ref key: Str, other: V) -> V
fn map.look(ghost V: Own, ghost A: Type, ref m: map.Map(V), ref key: Str, other: A, f: (ref value: V) -> A) -> A
fn map.set(ghost V: Type, m: map.Map(V), ref key: Str, value: V) -> map.Map(V)
fn map.update(ghost V: Type, m: map.Map(V), ref key: Str, start: V, f: (value: V) -> V) -> map.Map(V)
fn map.insert(ghost V: Own, m: map.Map(V), key: Str, value: V) -> table.Inserted(Str, V)  // `fresh(m)`, `replaced(m, old)`
fn map.remove(ghost V: Own, m: map.Map(V), ref key: Str) -> table.Removed(Str, V)  // `missing(m)`, `removed(m, key, value)`
fn map.fold(ghost V: Own, ghost A: Own, ref m: map.Map(V), start: A, f: (acc: A, ref key: Str, ref value: V) -> A) -> A
proc map.each(ghost V: Own, ref m: map.Map(V), run: proc(ref key: Str, ref value: V))
fn map.free(ghost V: Own, m: map.Map(V), drop: (value: V) -> Unit) -> Unit
// `import "std/sort.vow";`, `std/option.vow`
fn sort.vec(ghost T: Own, v: vec.Vec(T), le: sort.Compare(T) by std.Ord.le) -> vec.Vec(T)  // `sort.vec(v)`, or `sort.vec(v, le)`
fn sort.stable(ghost T: Own, v: vec.Vec(T), le: sort.Compare(T) by std.Ord.le) -> vec.Vec(T)
fn sort.str_le(ref a: Str, ref b: Str) -> Bool
type option.Option(T: Type) { none, some(value: T) }
fn option.or(ghost T: Type, o: option.Option(T), other: T) -> T
type option.Owned(T: Own) : Own { none, some(value: T) }
// `import "std/fs.vow";`, `std/io.vow`, `std/env.vow`
proc fs.read(ref path: Str) -> io.Text
proc fs.write(ref path: Str, ref s: Str) -> io.Done
proc fs.open(ref path: Str) -> io.Open
proc fs.exists(ref path: Str) -> Bool
proc fs.list(ref path: Str) -> fs.Names
type fs.Names : Own { ok(names: text.List), error(code: i64) }
proc env.args() -> fs.Names
proc env.var(ref name: Str) -> env.Var
type env.Var : Own { value(s: Str), missing, error(code: i64) }
proc io.read_stdin() -> io.Text
proc io.stdin() -> io.Open
proc io.reader(h: io.Handle) -> io.Reader
proc io.read_line(r: io.Reader) -> io.Line
type io.Line : Own { line(r: io.Reader, s: Str), end(r: io.Reader), error(r: io.Reader, code: i64) }
proc io.close_reader(r: io.Reader) -> io.Done
proc io.eprint_line(s: Str)  // to standard error, and frees `s`
fn io.message(code: i64) -> Str
type io.Text : Own { ok(s: Str), error(code: i64) }
type io.Done { ok, error(code: i64) }
type io.Value { ok(value: i64), error(code: i64) }
// `import "std/json.vow";`; by hand with `json.parse`, `json.int(v, "age", 0)` and the others of `vow guide json`
proc json.write(ghost T: Own, ref x: T, to: proc(ref x: T) -> json.Value) -> Str  // `json.write(x, T.to_json)`
proc json.read(ghost T: Own, ref s: Str, from: proc(ref v: json.Value) -> json.As(T)) -> json.As(T)  // `json.read(s, T.from_json)`
type json.As(T: Own) : Own { ok(value: T), error(why: Str) }
```

| Module | For |
|---|---|
| `list`, `set`, `intset`, `deque`, `heap`, `ordmap`, `fun` | containers and stored functions |
| `float`, `math`, `bigint`, `decimal`, `calendar`, `time`, `random` | numbers, dates, clocks |
| `encoding` (hex, base64), `url`, `regex`, `search`, `csv`, `toml`, `md`, `diff`, `gzip`, `semver`, `uuid`, `path` | text and formats |
| `net`, `http`, `tls`, `html`, `ui`, `site`, `work` | the network and pages |
| `chan`, `shared`, `par`, `task` | threads |
| `args` (command lines with `--help`), `log` | programs |
| `sqlite`, `postgres`, `redis`, `kv`, `query` | databases; a query of `query` that does not fit the schema does not compile |
| `gen`, `fake`, `fake_http`, `model` | tests; `model` goes through every state of a protocol |

[The library](https://xnetcat.github.io/vow/docs/library.md) has an example of each, [Cookbook](https://xnetcat.github.io/vow/docs/cookbook.md) thirty whole programs.
