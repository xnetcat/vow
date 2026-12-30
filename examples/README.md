# Examples

Each program checks with `vow check` and runs on both targets; `NAME.expected` holds the
output it prints and, last, `main: N` with `main`'s result. The end-to-end tests in
`crates/cli/tests/e2e.rs` compare the WebAssembly output (under Node), the native
executable (both optimised and with `--no-opt`) and the reference interpreter against
these files, and fail if a heap block is still allocated when `main` returns. A
directory `DIR/` is a multi-file program whose root is `DIR/main.vow`. The programs that
call C (`cocoa/`, `sqlite/`) run only on the systems that their `vow.pkg` names, and
`library/` has no `main`: programs in other languages call it.

| File | Shows |
|---|---|
| `seats.vow` | the short forms: `where`, arguments that follow from others, `a[i]`, texts with values, `proc main() { .. }` |
| `div.vow` | checked division: the proof that the divisor is not zero comes from `if b == 0` |
| `bounded.vow` | a bounded type whose bounds are ghost fields, with proofs that the compiler finds; `std.subst` at run time |
| `loop.vow` | a tail-recursive loop over 200 million iterations, and Collatz steps |
| `views.vow` | the longest word of a text, found through views: functions that return a part of what they borrow (`-> ref`), and no copy |
| `light.vow` | a state machine over an enum, with a proof that three steps return to the start |
| `nat.vow` | natural numbers with proofs by induction, next to runtime code on i64 |
| `generic.vow` | polymorphic data and functions instantiated at closed types; `Unit` results |
| `fib.vow` | procs, loops and proc call hoisting |
| `faster.vow` | `compile fn`: a function that is easy to reason about, and a fast one that is proved equal and runs instead |
| `search.vow` | insertion sort and binary search on an array, every index proved in bounds; loop invariants after `where`; a search result that carries `a[i] == key`, used to append `a[i]` to a string with no range check |
| `gcd.vow` | a `decreases` function with its specification (`0 < g <= a, b`, and `g` divides both) in its result type, used by its caller to divide without a zero check |
| `strings.vow` | FizzBuzz and a right-aligned table built with `Str`, every string freed |
| `sha256.vow` | SHA-256 with the bit operations on `i64` and a `Bytes` buffer for the padded message; 32-bit words kept in range with `i64.and`; every index proved in bounds |
| `floats.vow` | numbers read from text, their mean and deviation, a zero by Newton's method, and a table of `std/math.vow` functions |
| `tree.vow` | a binary search tree as a recursive linear type: built, borrowed, consumed |
| `inventory.vow` | hash maps from strings to records (`std/map.vow`): counts proved not to be negative, a map whose values own strings changed and read in place, removal |
| `records.vow` | records sorted by two keys (`std/sort.vow`), and the proof that the result is ordered used to index it |
| `script.vow` | a parser by recursive descent and an interpreter for a small language: statements in expressions in statements, and procs that call each other (`rec`) |
| `tokens.vow` | a tokenizer that produces a vector of tokens (`std/vec.vow`), every byte read proved in bounds |
| `prices.vow` | records with floats and strings in vectors, sorted, folded and mapped with functions passed as arguments |
| `page.vow` | a page as a value (`std/html.vow`) written as HTML text; what is in a string cannot become markup |
| `samples.vow` | sound as 16-bit numbers (`I16s`): mixed with clipping, and measured, by loops that the compiler turns into vector loops |
| `csv.vow` | the sums and averages of a CSV text by category, with bad lines counted |
| `matrix.vow` | the product of two matrices in flat arrays: `r * w + c < h * w` for every index |
| `wrap.vow` | wraps text to a width |
| `queue.vow` | a priority queue as a binary heap in a vector |
| `playlist.vow` | a list in two directions, whose songs name each other and are owned by an arena (`std/arena.vow`) |
| `friends.vow` | a graph with cycles: whom one can reach, also after somebody left |
| `turnstile.vow` | a small state machine, and that nothing leaves one of its states |
| `gate.vow` | a turnstile with every way to use it (`std/model.vow`): what holds in all states, a shortest way to one where it does not, and what is never reached |
| `lock.vow` | a lock whose threads sleep, in every order in which three threads can use it: the first version loses a wake-up, the second is repaired |
| `handlers.vow` | functions that are stored (`std/fun.vow`): a table of handlers, middleware that holds the next handler, an event emitter |
| `machine.vow` | a state machine whose states are functions that give the next one, with comments nested to any depth |
| `word_index.vow` | every word of a text with the lines it stands on: a map from strings to vectors |
| `dates.vow` | days between two dates and days of the week; bounds of a `match` on numbers |
| `run_length.vow` | a run-length codec; what an inner loop finds out is a fact of its result type |
| `config.vow` | reads `key = value` lines: a `match` on strings, `let .. else` for errors, everything freed on every path |
| `bank.vow` | accounts in an array whose balances stay in range (a refinement type), and transfers that keep the sum of two balances |
| `parallel.vow` | primes counted with `par let`; a vector made, folded and sorted by several threads (`std/par.vow`) |
| `ledger/` | three files with imports; an account type whose balance is proved to stay in `0..=limit` |
| `workers.vow` | workers that take jobs, and a server that keeps what they share and answers questions about it, with no level and no lock (`order.pool`, `order.serve`) |
| `philosophers.vow` | five threads and five locks, of which each thread needs two: the levels of `std/order.vow` prove that they never wait for each other in a circle |
| `wc.vow` | counts lines, words and bytes of files or the standard input, as the system's `wc` does |
| `grep.vow` | prints the lines with a word in them; the statuses 0, 1 and 2 of `grep` |
| `copy.vow` | copies a file, reads both back and compares them byte by byte |
| `echo_server.vow` | a TCP server that gives each line back, on 127.0.0.1 |
| `http_server.vow` | an HTTP/1.1 server with a few routes, on 127.0.0.1, that serves several clients at a time, with a count that a server of its own keeps for all threads (`order.serve`) |
| `https_server.vow` | the same over TLS, with the files of a certificate and its key as arguments |
| `two_names.vow` | an HTTPS server with two names and a certificate for each, which reads its files again while it runs |
| `fetch.vow` | fetches an `http://` or `https://` address to a file, and checks the server's certificate |
| `crawl.vow` | finds the broken links of a site, several pages at a time, with a time limit and an end at Ctrl-C (`std/task.vow`); without an address it serves a small site itself |
| `chat.vow` | a room to talk in, server and page in one file: what one writes goes to all over a WebSocket (`std/websocket.vow`) |
| `notebook.vow` | a server of the Model Context Protocol (`std/mcp.vow`) that keeps notes for a language model: tools, a resource, a prompt, and a question to the user |
| `webapp/` | a task list for a crew: one program for the server and one for the browser, which share the jobs, their rules and the view; the first page is HTML, the browser goes on with it and draws only the jobs that change; adding, changing, ordering, filtering, dragging, work without a connection |
| `tui/processes.vow` | in the terminal: the programs that run, sorted and searched, with a chart, and a way to stop one |
| `tui/files.vow` | in the terminal: a folder and what is in the chosen file, new folders, other names, removing |
| `tui/chat.vow` | in the terminal: a chat through a file that several people have open |
| `books/` | the books of a shop as an HTTP API: one type makes the router of `server.vow`, the client `client.vow` for a terminal, the requests of `page.vow` in the browser, and the OpenAPI description |
| `sqlite/` | notes in the SQLite of the system, whose functions of C are called directly ([`docs/FFI.md`](../docs/FFI.md)): databases and queries that are freed once, failures as values |
| `library/` | a library with callers in C, Rust, Python and Swift (`vow build --emit`, [`docs/FFI.md`](../docs/FFI.md#calling-vow-from-c)) |
| `cocoa/` | a window of macOS with a button that calls a proc, through the messages of Objective-C |
| `times.vow` | arguments declared and read with `std/args.vow`: a flag, options with text and with a number, `--help`, and what is said when they are wrong |
| `todo.vow` | a list in a file, with a type as its command line (`std/cli.vow`): commands with options and arguments, choices, a condition, a variable of the environment, help and completions |
| `hosts/` | the price of an order as an export that takes and gives JSON, called by a server in Node and by a Cloudflare Worker |
| `links.vow` | regular expressions with `std/regex.vow`: the links and the headings of a Markdown text, and the text as HTML |
| `pages.vow` | a small site from Markdown files with `std/md.vow`: links between the files, a table of contents, headings that link to themselves |
| `toml2json.vow` | a TOML file as JSON with `std/toml.vow` and `std/json.vow`: walking through a tree of values, errors with their place |
| `udiff.vow` | two files as a patch that `patch` takes, and a patch applied, with `std/diff.vow` |
| `pi.vow` | whole numbers of any size with `std/bigint.vow`: 100 digits of pi, 50!, and the Mersenne primes up to 2^607 - 1 |
| `services.vow` | reminders in a file: files and a clock as services in the signatures, tests with a disk in memory and a clock that moves at once, and errors passed on with `?` |
| `workspace/` | an application and two packages (`vow.pkg`, `vow.lock`, `pkg:` imports), with tests for `vow test` |
| `rejected/hole.vow` | deliberately fails: a hole's goal and context, and a missing proof |
| `rejected/*.vow` | one ownership mistake each (use after move, double free, forgotten drop, consumed in one branch, returned borrow, `ref` of a non-variable, borrowed and consumed in one call, loop consuming an outer value), with the exact diagnostic in its `// error:` line |

The programs that read files or the network have no `.expected` file: `crates/cli/tests/io.rs`,
`net.rs`, `http.rs`, `tls.rs`, `websocket.rs` and `ui.rs` compare them with the tools of the system and talk to them. Nor has
`times.vow` and `todo.vow`, which `stdlib.rs` runs with arguments, or
`workers.vow`, which needs workers in WebAssembly: `crates/cli/tests/parallel.rs` runs it, there and natively.

```sh
vow check examples/bounded.vow          # prints the axioms the program uses (none)
vow run examples/loop.vow; echo $?      # 118, the low 8 bits of main's result
vow check examples/rejected/hole.vow    # exit status 1, with the hole's goal
vow run examples/wc.vow -- std/*.vow    # arguments for the program come after `--`
vow run examples/http_server.vow -- 8080 # then open http://127.0.0.1:8080/
vow build examples/webapp/browser.vow --target web -o out/crew --base / --title "Before we launch" --style examples/webapp/style.css
vow run examples/webapp/main.vow -- out/crew out/jobs.json 8081    # then open http://127.0.0.1:8081/
vow build examples/books/page.vow --target web -o out/books --base / --title "Books"
vow run examples/books/server.vow -- --port 8080 --site out/books  # then open http://127.0.0.1:8080/
(cd examples/workspace && vow test)     # the tests of the application's package
```

Larger programs are in [`apps/`](../apps/README.md): `vgrep`, a `grep` like ripgrep, `vjq`, a `jq`, and others, each compared with the program that it is like.
[`tools/varc`](tools/README.md) packs and unpacks directories as tar and zip files.

[`ui/`](ui/) has interfaces made of the controls in `std/ui/` ([`docs/UI.md`](../docs/UI.md)): `gallery.vow` with all of them, `board.vow` with cards that are dragged or
moved by keys, `mail.vow` with 100,000 messages, and `settings.vow`, a form that is saved only when it is right. Their tests need no browser:

```sh
vow test examples/ui/gallery.vow
vow build examples/ui/gallery.vow --target web -o out/gallery --title "Harbour desk"
python3 -m http.server -d out/gallery 8000    # then open http://localhost:8000/
```

`web/queens.vow` is a page that computes in the background with several threads, and its server; `web/README.md` says how to
build it. `web/index.html` runs a WebAssembly build in a browser:

```sh
vow build examples/div.vow --target wasm -o examples/web/prog.wasm
python3 -m http.server -d examples/web 8000   # then open http://localhost:8000/
```
