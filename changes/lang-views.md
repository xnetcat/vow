### The language and its checkers

- A function may return a part of what it borrows, without a copy: `fn longer(ref a: Str, ref b: Str) -> ref Str`, or `-> ref(a) Str` when it is a
  part of `a` only. The caller reads from the arrow what has to stay. `let x = v[i]` and `let x = p.name` name a part in the same way.
  Six rules say what is allowed (`docs/LANGUAGE.md` 7.5), and both ownership checkers have them.
- A constructor of parts is a view as well: `vec.Part(T)` and `text.Part` in the library are slices, with bounds that are proved once.
- A loop variable may be a view: `loop (ref rest: List = l, n: i64 = 0) -> i64 { .. continue(tail, n + 1) .. }` walks along a list, and with
  `text.part_before` and `text.part_after` through the lines of a text, without a copy. `p[i]` and `for x in p` work for `vec.Part` and `text.Part`.
- `map.at`, `intmap.at` and `ordmap.at` give the value at a key, or `none`, without a copy and without a function to lend it to.
- A tail call between procs of a `rec` group is a jump: a state machine can be one proc for each state and run for ever, on every target and
  also with `--no-opt`. Ten million steps used to overflow the stack.
  `vow check --stack` counts such jumps as one frame, that of the proc that needs the most.

### The library

- `std/arena.vow` owns values that name each other: lists in two directions, graphs, trees with a way up. The name of a value that was taken out
  finds nothing, also when another value has its place.
- `std/semver.vow`, `std/url.vow`, `std/http.vow` and `std/net.vow` look at parts of texts where they made copies. Comparing two versions
  takes 49 % fewer instructions, reading the fields of a form 32 %, a list in a header 65 %, an IPv4 address 37 %.
- `http.digits` and `semver.compare_words` take a `text.Part` where they took a `Str`. For a whole text write `http.digits(text.whole(s))`, which
  copies nothing; the message about the wrong type says so.

### Repaired

- Both ownership checkers know which arguments are ghost when the function that is called is a block with a name at its end. The first one took them
  for code that runs, and refused correct programs.
- `vow check` accepted a generic call that gives back a function which borrows (`same(fn(x: i64) => x + Str.len(s))`), and only
  `vow build` refused it. It is `E2509` now, also when only one of the arguments of a type (`A(0)`, not `A(1)`) makes a place for a function in it.
