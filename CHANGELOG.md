# Changelog

## Not released yet

### What has to be changed in a program from 0.2.0, 0.2.1 or 0.2.2

- **A sum, difference or product that does not fit into an `i64`** ends the program; before, it wrapped around. Where it is meant to wrap, write
  `+%`, `-%` or `*%`, or put `overflow wrap` into `vow.pkg`.
- `sql.conn(..)`, for a driver of your own, takes the dialect in front of the state, such as `sql.Dialect.other()` (`E1008`). The constructor
  `sql.Conn.conn(..)` has the dialect in front, too, where it builds a connection (`E2002`) and in an arm of a `match` (`E2019`).
- `text.hex_digits` takes a `text.Part` and not a `Str` (`E2002`): give it `text.whole(s)`.
- A package may not be named like one of the new modules (`E4011`): `i8`, `i16`, `i32`, `i128`, `u8`, `u16`, `u32`, `u64`, `usize`, `operators`, `query`, `said`.
- A program can no longer declare `i64.add_fits`, `i64.add_exact` or `i64.add_or_stop`, nor those of `sub` and `mul` (`E1003`).
- The same holds for a new name of a module that the program imports: `net.part_v4`, `option.try_add`, `option.try_sub`, `option.try_mul`,
  `row.within`, `row.reading`, `row.reader`, `row.is_narrow`, `row.is_own`, `sql.Dialect`, `sqlite.no_index`, `text.part_hex` and the new names of
  `std/order.vow` (`E1003`).

### The language and its checkers

- `a + b`, `a - b`, `a * b` and `-a` no longer wrap around. Where the compiler proves that the result is an `i64`, nothing changes. Where it does not,
  the program tests the result and ends with status 134 and the place: ``main.vow:3:11: the sum does not fit into an `i64` ``. One that never fits is the error
  `E1150`.
- `overflow prove` in `vow.pkg` accepts only results that are proved to fit, `overflow trap` is what holds without the line, and `overflow wrap` is what was
  before. The line holds for the files of its own package. **A program that wants its sums to wrap around needs `+%`, `-%`, `*%` or this line.**
- `a +% b`, `a -% b` and `a *% b` wrap around in every package.
- `i64.add_fits(a, b)`, `i64.sub_fits` and `i64.mul_fits` tell whether the exact result is an `i64`, and `auto` knows what they mean.
  `i64.add_or_stop(a, b)` and so on end the program under every setting.
- In a condition `+`, `-` and `*` still wrap around, and so they do where `T.check`, `from_json`, `gen` or a test with parameters computes it.
  `start + nights <= 365` alone holds for the largest `start`: bound each number first.
- Interfaces with laws. `interface Rank(T: Own) { fn le(ref a: T, ref b: T) -> Bool; law le_total(a: T, b: T) -> le(a, b) || le(b, a); }`
  says what a type has to have, `instance Rank(Seat) { fn le(a, b) { .. } }` gives it for one, and
  `fn least(ghost T: Type, a: T, b: T) -> T where T: Rank` asks for it. An instance with a law that is not proved does not compile. There is one instance for each type and
  interface, in the file of one of them, and calls cost nothing: they are specialised like all functions that are given as arguments.
- `+`, `-`, `*`, `<`, `<=`, `>`, `>=`, `==` and `$"{x}"` work for every type with an instance of `std.Add`, `std.Sub`, `std.Mul`, `std.Ord`,
  `std.Equal` or `std.Show`, and in a function with `where T: std.Ord`. An order has to be total and transitive, or the program does not compile.
- A refinement type uses the instances of the type of its values, so `p <= q` means the same in every function. An instance of these interfaces for the
  refinement itself is an error.
- `instance std.Ord(D) by derive` and `instance std.Equal(D) by derive` write the comparison of all fields with the proofs of its laws; `std.Equal` takes
  the `D.eq` of `derive (eq)`.
- `for x in v` and `v[i]` work for a type `D` with functions `D.len` and `D.at`. An `at` with the result `-> ref T` lends the element.
- A type parameter without `ghost` in a function that runs is `E3006` at that parameter, also in a function with `where T: ..`, and the message says what to write.
- A name that comes twice among the parameters of a member or of the type in `instance I(Pair(A: Own, A: Own))` is an error at the second one, and so is an instance of
  an interface for `T: Type` for an owned type.
- `fn`s may call each other: `rec { fn even(n: i64) -> Bool decreases n { .. odd(n - 1) .. } fn odd(n: i64) -> Bool decreases n { .. } }`. Each has a
  measure of its own, and at a call that can come back the measure of the one that is called has to be smaller than that of the caller. Proofs use
  them as other functions with `decreases` (`docs/LANGUAGE.md` 5.9).
- Procs of a group that call each other in a circle and say what they end by (`ends by n`) have a stack bound in `vow check --stack` if their
  measures have one (`docs/LANGUAGE.md` 9.1). Before, only calls that come last had one.
- When a level is too low, `E2035` says which end of a channel waits for what, what other threads may wait for meanwhile, and what to change. When ends are given
  back in the wrong order or not at all, `E2002` says which.
- `E2709` is for everything in `std/order.vow` that docs/THREADS.md does not name.
- `E2708`, `E2709` and `E2710` are about these ends and procs, too, and `vow check --waits` lists nothing for a program that waits only in them.
- `f.says` beside a condition `f` is its message when it is not proved (`std/said.vow`).
- The value of a function without parameters is computed once for a declaration in both checkers, and not once for each use. The checkers keep it for the next declaration, which pays the same steps for it.
- The message of `f.says` has at most 65,536 bytes; without that limit it could take 8 GB. It points at the literal behind a name only when that name is in scope, and marks an escape at the end of a part completely.
- A `match` finds the arm for a constructor at once when its arms are in the order of the type; before, it went through all of them and nobody paid for that. A partial call with more than eight arguments pays for each one that it copies: a file of 44 KB took 2.9 GB.
- A true goal is no longer said to be false, and its proof given up, when the search for a counterexample runs out of steps in its last comparison.

### The compiler and the tools

- `vow.js`: a `VowAbort` says which sum of which line did not fit, in its message and as `reason`, and `app.main()` writes it to the standard error.
- `vow lint` has the rule `condition-may-wrap`: a sum in the condition of a type that wraps around for some values, so that the condition holds for them.
- `vow test` says which sum did not fit instead of `out of memory (status 134)`.
- The released compiler stops with an internal error where a computation of its own does not fit, instead of going on with a wrong number.
- `vow test` waits for the last answers of a test that ended its process. On a busy machine it named the wrong case, with "out of memory".
- In an instance the language server knows the members of an interface of another file by their short names, and `where x: Eq(..)` names a condition also when a
  parameter is called `x`.
- In an editor a measure with braces, as in `decreases if n < 0 { 0 } else { n }`, belongs to the signature of its function. It was cut at the first `{`,
  and in a `rec` group no fields were offered for the result of such a function that comes later.
- The editor shows no errors in the files of the library when the cache of the user is behind a symbolic link.
- `vow bench` takes up to eight runs, not five, when a comparison is still open at the end of its time. Before, one run that the system had held up was
  enough for "no verdict", also when one program took twelve times as long as the other.

### The standard library

- `option.try_add`, `option.try_sub` and `option.try_mul` give an `Option`, `std.sat_add`, `std.sat_sub` and `std.sat_mul` the nearest number that fits.
- `std/sqlite.vow`: `order by .. limit 9223372036854775807 offset 1` gives the rows and not none, and a very large negative `pragma cache_size` is a
  large cache and not the smallest.
- Threads that cannot wait for each other in a circle, without a level: `order.pool` (one thread gives jobs, workers do them, one thread reads the
  results), `order.pipe` (a pipeline) and `order.serve` with `order.call` (a server that answers questions and is told to stop), in `std/order.vow`.
- Channels with levels for other shapes: `order.open`, `order.send`, `order.recv`, `order.ask`, `order.next` and more. A thread may wait only above what it owes for
  the ends that it holds, and anything else does not compile. They cost what `std/chan.vow` does.
- `std/query.vow`: a query is checked against the text of a schema while the program is compiled, for SQLite or for PostgreSQL. A wrong name, type or number of parameters, or a `null` where none can be, does not compile, and the message points at the place in the query.
- `floor` of a real number is a real number in `std/sqlite.vow`: read it with `sql.read_real`, or write `cast(floor(x) as integer)`. `group by 2`
  counts the columns that `*` stands for.
- `std/u8.vow`, `u16`, `u32`, `i8`, `i16`, `i32` and `usize`: numbers of a fixed width, as refinements of `i64`. A number goes in where its bounds are proved;
  `u8.check(x)` tests, `u8.wrap(x)` keeps the lowest bits, and `u8.sat(x)` takes the nearest one. `u16.swap` and `u32.swap` change the order of the bytes.
- `std/u64.vow`: whole numbers from 0 to 2^64 - 1 with their own comparison, division and decimal text.
- `derive (row)`: a field with a type of `u8` to `usize` is a column `integer`, and a cell outside of its bounds is an error when it is read. `u64` and `i128` are refused.
- `std/i128.vow`: the exact product of two `i64`, its quotients and its text. `i128.mul_div(a, b, d)` is `a * b / d` also where `a * b` is no `i64`.
- `net.parse_v4` reads an address in one pass, with 62 % fewer instructions. `net.parse_v6` and the size of an HTTP chunk look at parts of the text where
  they made copies, with 40 % and 45 % fewer. `net.part_v4` and `text.part_hex` read an address and a hexadecimal number from a `text.Part`.

## 0.2.2 (27 December 2026)

Repairs of mistakes that we found by attacking the compiler, its tools and the library ourselves. Some are serious. Please update, and build programs again that use
SQLite or the network, that unpack deflate (gzip, zip, PNG), or whose loops ask `task.flag`.

### What has to be changed in a program from 0.2.0 or 0.2.1

- Run `vow fetch` once more in a project with dependencies: what is built from a package is now proved to be what its commit has, and older versions kept less than that needs.
- **A server that others reach under a name has to say it**, and nothing tells you before the first request gets a 403. `websocket.accept`, `site.is_own` and
  `http.is_own` are true now only for requests to `localhost`, `127.0.0.1` and `[::1]`, as `wire.answer` and `mcp.respond` already were. Write
  `websocket.accept_to("shop.example", w, q, "")`, `site.is_own_as(w, q, "shop.example")` and `http.is_own_as(w, q, "shop.example")`, with commas between
  several names and without ports. Behind a proxy it is the name that the proxy sends.
- `http.is_own` and all that ask it, and `wire.answer`: a `GET` for a picture, a script or a frame in a page of another site is none of the server's own, and neither is a `GET` of a script there.
  Following a link is allowed as before. Answer what other sites may show, such as a logo, before you ask. With `wire.answer_to` give the origins whose scripts may read.
- Ask `site.is_own` before every answer that is not for everybody, also to a `GET`. If your server began as `vow new --server` or `vow new --page`, take the check over from a new one.
- `wire.answer_to` on a server without TLS that others reach under a name: a browser that does not send `sec-fetch-site` is refused there unless the server gives its own address as one
  of `sites`, `"http://shop.lan"`.
- `cookie.text` and the answers of `std/http.vow`: a cookie that browsers throw away is an error (the answer is a 500) and not sent in vain. That is one with `__Secure-` or `cookie.Site.none`
  that is not `secure`, one with `__Host-` that has a `domain` or another path than `/`, and one of more than 4096 bytes.
- `tls.begin` has a fourth parameter, `strict`. Write `false` for what it did before. `tls.Session.mk` has one field more, `checked`: 0 if nothing is known.
- `zip.Entry` has a new field `raw`: the name that programs see which do not know the field for names in UTF-8, or `""` if it is the same.
- SQLite: drop and create again an index on a date, or on a name in quotes such as `on t('email')`, that an older version made, and make tables with `unique('email')` or `primary key('email')` anew (see below).

### Security

- `vow check`, `vow doc`, `vow lint`, `vow test` and `vow mcp` printed lines of a file outside of the project when its `vow.pkg`, its `vow.lock`, the
  `vow.pkg` of a dependency or an imported file was a symbolic link to it. A manifest and a lock are now read only from the directory of
  their package, an import only from a file whose name ends in `.vow`, and `vow mcp` reads nothing outside of its directory, a `vow.pkg` above it
  included. What is read is the file that was judged, also when a link takes its place meanwhile.
- `vow check`, `lint`, `fmt` and every other command that takes a file printed lines of any file to which that file was a symbolic link, and `vow fmt` and
  `vow lint --fix` rewrote it. A link is now followed only to a file whose name ends in `.vow`, and nothing is written through one that leads out of the project.
- `vow doc`, `vow build` and `vow profile` without `-o` wrote to where a link of the project led. They ask for `-o` now.
- `vow doc` and `vow doc --check` ran every example in the comments as a program with all rights of the user. One that reaches files, the network, the
  environment, other programs or C, or that rests on an `axiom` of the project, is now checked and not run; the output says how many and why, and `--run-examples` runs them.
  `docs/TRUST.md` lists which commands run what is in a project.
- Control characters in the names, sources and test output of a project reached the terminal as they were. They are now shown as signs, such as `␛`.
- A `vow.lock` that recorded the hash of another package made a build take that package from the cache of fetched packages, though address and commit were those of
  `vow.pkg`. A build now proves from the commit that the files are its own.
- A small git repository could make `vow fetch` take all memory, and a server could send without end, or nothing at all. All are given up early.
- `vow fetch` took a package with two paths that differ only in their capitals, which no build on Windows or macOS could use. It is refused everywhere.

### The compiler and the tools

- A loop that asks `task.flag` or `task.stopped` and writes nothing hears that it is to stop. In optimised native programs it read the word once, in
  front of its first round, and ran on for ever or to its own end. WebAssembly and `--no-opt` were right.
- `vsed -i`, `vreplace`, `vtoml set`, `del` and `fmt`, `vdiff --apply` and `vproto -o` leave the access rights of a file as they were. The new file has the access list of the old
  one (POSIX ACL, the ACL of macOS, the DACL of Windows) and none that only its directory gave it, its owner, its group, setuid and setgid, and on Linux and macOS its extended
  attributes, all before anything is written to it. Before, the list was lost, and with it the owning group or somebody in the list of the directory could read a file that was closed to them.
- Where a new file cannot have all of that, for example because the old one belongs to somebody else, the old one is written over, and if it would lose something by that or may not be
  written, it stays as it is and the tool says so. Before, it became a file of whoever ran the tool.
- What these tools read, whose rights they take and what they write over is one and the same file. If something else has its name when the new one is complete, or somebody changed it, that stays as it is and the tool says so. Before, what they wrote over
  or whose rights they took could be another file than the one they read. `vsort -o` opens its file before it reads, and writes into that one. If one of its inputs cannot be opened, it makes no file.
- `install.ps1` stopped with "used by another process" when Windows or a virus scanner still had the new `vow.exe` open. It now tries again for five seconds;
  the old version stays when that is not enough.
- On Windows, `vow` said of a file that an editor replaced at that very moment that it is a link to a file whose name does not end in `.vow`. It reads the new file now.

### The standard library

- **`gzip`, `zip`, `png` and all else that unpacks deflate**: a block whose first literal, length and distance together take 50 to 55 bits could be unpacked
  wrongly. With a checksum, as in gzip, zlib, zip and PNG files, that was an error; `gzip.inflate` for data without a header gave wrong bytes. No packer that we
  tried writes such blocks, but they are valid.
- SQLite: `create`, `alter` and `drop table` damaged a database when the text of a table was longer than a page: the list of unused pages or the number of pages was wrong afterwards. A file with one long table
  whose table was dropped could not be opened by the C library. Neither happens now, and `pragma integrity_check` sees the second kind.
- SQLite: a file with `auto_vacuum` is never written, as the documentation says. The first statement on a new connection did write to it, and damaged it.
- SQLite: `update` works out the new values of a row when its turn comes, as SQLite does, and not all of them first. After `update or replace t set id = id + 1, n = n + 1` a row had the name of one row and
  the number of another. A row that a foreign key changes or takes away during the statement is looked at again.
- SQLite: an index that names a column twice, `on t(b, b)`, hid rows from `where b = ..`, from joins and from `delete`.
- SQLite: the first number for a new row after negative ones is the greatest plus one, as in SQLite. It was 1.
- SQLite: a text in quotes that stands alone in an index, a `primary key` or a `unique` is the name of a column, as in the C library. `create index i on t('abc')` made a file that the C library could not open.
  An index like `on t('email')`, where the column is there, had the text in it and not the column: drop it and create it again. A table with `unique('email')` or `primary key('email')` that an older version made misses
  rows in the same way: create a new table and copy the rows with `insert into .. select`.
- SQLite: `create table`, `create index`, `create view` and `alter table` refuse what the C library does not take. Each of these made a file that it could not open: a type like `varchar(10)` in a column added to a `strict`
  table, `strict strict`, names like `if`, `left`, `cast` and `nothing` where they are none, `default abs(1)` without brackets, expressions in `primary key` and `unique`, `rowid` and `t.a` in an index, `decimal(x)` for a column or in a `cast`, a
  foreign key of one column to two, more than 2,000 columns in a table, a key or an index, and more than 500 selects joined by `union`. `alter table` reads what it wrote as a new `create table` before it is done. Files
  that have one of these are still read, and `drop index` now drops an index that cannot be read. `default abc` is the text `abc`, `t window` and `t 'x'` name a table, and `constraint c` may stand alone, as in the C library.
- SQLite: `default -9223372036854775808` is that whole number. It was the real number -9.2e18. `pragma table_info` tells a default in brackets without them, as the C library does.
- SQLite: a table that is looked up by `in (..)` is gone through in the order of the values, as in the C library, and not in that of the list. An `update` with a subquery about the same table can see the difference.
- SQLite: `alter table .. rename` finds a name in single quotes, as in `references t('a')` or `on 't'(a)`. It stayed the old one, so that a foreign key was about a column that is not there.
- SQLite: the functions of dates give what the C library gives. `date('2023-02-30')` was null and is `2023-03-02`; the modifier `utc` did nothing; `localtime`, `%k`, `%l` and years before 0 were null;
  `subsec` was ignored; `unixepoch` took any text. `localtime` and `utc` use the zone of `TZ` or `/etc/localtime`, and an error says so when it cannot be read. An index or a check with them is refused, as one with `now` is.
  `now` is one moment for a whole statement. An index on a date that an older version wrote can have other values: `reindex` is not there, so drop it and create it again.
- SQLite: a chain like `a = 1 or a = 2 or ..` with thousands of parts and a join of 64 tables ended the program. The limits are those of the C library now, each with an error: 1000 operators in each other, and 64 tables (it was 60).
- SQLite: a value has at most 1,000,000,000 bytes, and what would be longer is the error `string or blob too big` before memory is taken for it. `replace` in a statement of 70 bytes took 40 GB, and `zeroblob(2000000000)`
  gave half of what was asked for, without an error.
- `sql.quoted` keeps a zero byte in a name, and the databases refuse the query. It left the byte out, so `"a\0b"` named the table `ab`. SQLite also took a text with a zero byte: in `create table` it made a file that no other
  program could open.
- WebSockets and `is_own` believed that a request came from a page of this server when it named the same host twice. The host has to be one of the server's own names now. The servers
  of `vow new` ask it for every request.
- `http.is_own` takes `origin: https://shop.example` with `host: shop.example:443`, as some proxies write it, and port 80 without TLS.
- The cookies of the HTTP client follow RFC 6265bis: a cookie with a new value keeps its place among the others, an answer without TLS neither replaces nor deletes nor hides a cookie that is `Secure`, `__Secure-` and `__Host-` hold what they
  promise, `SameSite=None` needs `Secure`, a cookie for a domain without a dot is not kept, dates are read as browsers read them, a cookie lives for 400 days at most and has 4096 bytes at
  most, and a client keeps 3000 of them, 100 for one domain.
- Reading takes time in proportion to the bytes, whatever they say and in however many pieces they come. It did not for long events in `std/sse.vow`, for cookies, for `content.wanted`,
  `http.query` and the head of a message in `std/jsonrpc.vow`, for the cookies and cut frames of HTTP/2, and for long answers in `redis.wait`.
- With `strict`, `std/tls.vow` goes on with an old session only as long as the server's proof is good that its certificate was not revoked. Before, it did not ask for one then.
- HTTP/2: a setting that makes the window of a stream larger than 2^31 - 1 ends the connection with `FLOW_CONTROL_ERROR`, as RFC 9113 says.
- `page.start` gets what `site.page` wrote for it, or `""`, also when an element or a heading of the page has the id `vow-data`.
- `html.attr` refuses a name such as `xlink:a:b`, for which a browser throws an error. `std/xml.vow` writes an instruction without the white space at the beginning of its text, which no
  reader gives back.
- `text.find_byte_until(s, b, from, to)` looks for a byte in a part of a text.
- **`zip`**: `zip.open` reads the whole directory of an archive. It believed the number of entries in the end record, so a file with another number
  there had fewer entries than for other programs. An archive that contradicts itself, so that programs could see different files in it, is refused
  and the message says where: two ends, two directories, another number of entries, or an entry that is not what the directory says.
- **`yaml`**: names, tags and empty values that come through an alias count for the limit, too, and all documents of a text share it.
- `fs.copy_access`, `fs.attributes`, `fs.attribute`, `fs.set_attribute` and `fs.remove_attribute`: access lists and extended attributes of open files.

## 0.2.1 (26 December 2026)

Two repairs. Nothing has to be changed in a program from 0.2.0.

- SQLite with a write-ahead log (Linux and macOS): what Vow commits is no longer lost, and the database no longer gives an I/O error, when
  another program that uses the C library was killed right before and the system has not yet taken away all of its locks. Vow waits for
  them now, as `pragma busy_timeout` says. The time between the two locks is very short, so this was rare. Programs that use
  `std/sqlite.vow` have to be built again.
- On Windows, about one `vow` command in a thousand never ended on a busy machine, after it had done and printed everything: Windows
  killed its second thread while that held a lock, and the first one waited for the lock. The second thread now ends first.

## 0.2.0 (26 December 2026)

### What has to be changed in a program from 0.1.0

- **`regex`**, and nothing tells you: in a class, `&&`, `--` and `~~` put classes together now, as in Rust: `[a-z&&[^aeiou]]`. Before, these
  were plain characters. `[a&&b]` still compiles and no longer matches `&`: write each character once. Look through your expressions for them.
- **`regex`**: a `[` in a class for itself is `\[` now.
- **`sort.vec` and `sort.array`**, and nothing tells you: elements that compare equal come out in another order than before. Neither ever
  promised one. Where the order matters, use `sort.stable`, which has not changed.
- A `match` on `http.Step` or `http.Turn` has a new constructor, `left`: the connection has left HTTP, as with a WebSocket, and is closed by
  then. Add the arm `left => ..` (`E2017`).
- `site.is_own(q)` is `site.is_own(w, q)`, with the `http.Waiting` that the server gives.
- `fs.Files` has a new operation, `sync`. A `provide fs.Files { .. }` that lists the operations needs `sync(path) => ..` as well (`E1053`).
- A package may not be named like a module of the library (`E4011`), and there are many new modules: `api`, `archive`, `arena`, `bench`, `blake3`,
  `bloom`, `brotli`, `brotli_words`, `cbor`, `cells`, `checksum`, `cli`, `client`, `content`, `cookie`, `cron`, `dates`, `deflate`, `derive`,
  `disk`, `fft`, `fuzzy`, `gif`, `grammar`, `graph`, `hpack`, `http2`, `image`, `inflate`, `jpeg`, `jsonrpc`, `jwt`, `kv`, `lru`, `lz`, `lz4`,
  `matrix`, `mcp`, `msgpack`, `multipart`, `order`, `pack`, `peer`, `png`, `postgres`, `process`, `prompt`, `protobuf`, `pty`, `rational`, `redis`,
  `row`, `rrule`, `snappy`, `soa`, `sql`, `sqlite`, `sse`, `stats`, `stream`, `sums`, `tar`, `term`, `trie`, `tui`, `unicode`, `unitables`, `vt`,
  `watch`, `websocket`, `xml`, `xz`, `yaml`, `zip`, `zone`, `zones`, `zstd`, `zstd_pack`, `zstd_unpack`. Give the package another name.
- A program can no longer declare these names itself (`E1003`): `Str.at`, `Str.at_in`, `Str.at_push`, `Str.at_concat`, `Str.at_to_str`,
  `Str.Answer`, `Str.counted`, `Str.ext`, `Str.clone_is`, `Str.eq_is`, `Str.eq_same`, `Str.eq_true`, `Bytes.at`, `Bytes.at_in`,
  `Bytes.at_to_bytes`, `i64.ctz_is` and all that begin with `std.mem.`. Give your own function another name, such as `text.at`.
- A function of your own with the name of one in a module that the program imports is `E1003`. Modules of the library import more modules
  than in 0.1.0, so this also happens with a module that the program does not name. `fs`, `args`, `env`, `net`, `site`, `tls` and `fake`
  bring `path`; `http`, `tls`, `site` and `fake_http` bring parts of `crypto/`; `http`, `site` and `fake_http` bring `hpack`, `http2` and
  `watch`; `gzip` and `site` bring `checksum`, `deflate`, `inflate`, `lz`, `stream` and `simd`; `csv` brings `search` and `simd`; `url`, `encoding`,
  `float`, `gen` and `math` bring `simd`. With `import "std/fs.vow";` your own `path.join` needs another name.
- `http.digits` and `semver.compare_words` take a `text.Part` where they took a `Str`. For a whole text write `http.digits(text.whole(s))`
  (`E2002`).
- `http.Limits.mk(..)` has one field more, `known`. Write `http.limits() with { body = 5000000 }`, naming the fields that differ from the
  defaults; that stays right when fields are added.
- Types that have another shape: `keys.Key` has a new constructor, `ed`, and `gcm.Key` one called `hard`; `site.File.file` has a `tag`,
  `fake.Disk.disk` has `past`, `fake.Out.out` has `number`, `x509.Extensions.mk` has `staple`, and `tls.Identity.mk` has eight fields.
  `text.digits` takes the end of the text too: `text.digits(s, i, Str.len(s), m, negative, first)`. Internal parts of `gzip`, `regex` and
  `http` are gone.
- `i64.ctz_range` says more than before. A function whose result type is the old statement no longer takes its result as it is: write
  `{ let h = i64.ctz_range(a); auto }`, which works in both versions.
- `path.is_local` is false for a name with a `\` or with a disk in front (`C:/a`, `c:a`), on every system.
- `vow fetch` and `vow add` refuse a package with a file that is called `vow.pkg` in other capitals.
- Gone from `std/`, because `auto` finds what they proved: `par.empty`, `par.middle_is`, `par.within`, `heap.last_is_first`,
  `heap.swapped_first`, `sort.str_in`, `sort.when_false`, `sort.when_true`, `text.no_keys`, `diff.edit_is`, `diff.given`, `diff.otherwise`
  and `diff.then`. Write `auto` where a program named one.
- Proofs that use the laws of vectors, `heap`, `ordmap` or `sort`:
  - `vec.swap_is` and `vec.pop_is` say what each element is afterwards, and not that the whole vector is `vec.put(..)` or `vec.prefix(..)`.
    Use `vec.len_put`, `vec.at_put_same`, `vec.at_put_other` and `vec.swap_value` for a swap, and `vec.len_rest`, `vec.at_rest` and
    `vec.pop_value` for a pop.
  - `vec.put` and `vec.prefix` are functions that run now, for elements that may be copied (`T: Type`). For others write
    `vec.swap(T, v, i, x, lo, hi).rest` for `vec.put(T, v, i, x, lo, hi)`. Instead of `vec.prefix` compare the elements with `vec.ext`.
  - `vec.set_is` and `vec.exchange_is` have `vec.swap(..).rest` where they had `vec.put(..)`.
  - `heap.Popped` has the heap that the value came from as a parameter, `heap.Popped(T, le, h, n)`; `heap.replace` gives a `heap.Replaced`.
  - `ordmap.Index(n)` is `ordmap.Index(K, left, keys, key)`.
  - `sort.first`, `sort.longer` and `sort.check_from`, parts of `sort.vec`, are gone.
- A function made by a call that could keep or lose a value or a borrow passed to it is `E2509`. The checkers of 0.1.0 accepted some such
  programs, which `vow build` then refused (`E3003`).
- A `.vow-cache` of 0.1.0 is written anew; there is nothing to do. `vow` takes the right of others to write to it away and uses it. A
  directory that `VOW_CACHE_DIR` names keeps its rights if it has another name: `chmod go-w DIR DIR/*` once, or delete it. A CI job or
  container that keeps the cache and begins with an empty home needs the key in `VOW_CACHE_KEY`.
- `vgrep` and `vjq` are in `apps/`, no longer in `examples/tools`.

### The language and its checkers

- Refinement types: `type Month = i64 where 1 <= self && self <= 12`, also over records, owned types and other refinements, and with
  parameters. A value whose condition `auto` proves goes in as it is, `Month.check(x)` tests one when the program runs, and a `Month` takes
  the same memory as an `i64`.
- `for i in 0..n { .. }` and `for x in v { .. }`, with `with sum: i64 = 0` for a value from round to round. `auto` knows the bounds.
- `x with { field = e }`, `match ref x { .. }` that leaves `x` whole, and `other => ..` as the last arm, a name for the whole value.
- `==` for `Bool`, `Str` and every type with an `eq`, such as the one of `derive (eq)`. `x in 0..n`, `b in "+-*/"`.
- Strings over several lines (`"""`) and without escapes (`r"\d+"`).
- `const` declares a constant: a number, a text, a record, or a table such as `const PRIMES: vec.Table(i64, _) = [2, 3, 5];`. The length of a
  table is in its type, so `auto` proves the bounds of an index.
- An argument can have the name of its parameter: `transfer(bank, from = 0, to = 1, amount = 60)`. So can the values of a `continue`.
- `auto` proves equations of any type and facts about recursive functions, by induction with a lemma in its own body:
  `fn sum_is(n: i64) -> Eq(i64, 2 * sum(n), n * (n + 1)) where 0 <= n { auto }`. It multiplies equations. What it finds is a proof that both
  checkers check. When it fails, the message has the case that is left, values for which the goal is false, or a lemma to paste.
- `match f(x) { .. }` and `match v[i] { .. }` tell `auto` in each arm what the value is, as `match x` does.
- A `proc` can say that it `ends`, and both checkers prove it. A loop ends when one of its numbers gets smaller or larger in every round, or
  goes on with a part of a data value; else `ends by MEASURE` says what gets smaller. A server says `forever`: only its loops with that word
  may go on (`E2702`, `E2703`). A proc that calls C or the host of a page can say neither.
- A function may return a part of what it borrows, without a copy: `fn longer(ref a: Str, ref b: Str) -> ref Str`, or `-> ref(a) Str`.
  `let x = v[i]` and `let x = p.name` name a part in the same way, and a loop variable may be one: `loop (ref rest: List = l) -> ..`
  ([`docs/LANGUAGE.md`](docs/LANGUAGE.md) 7.5).
- A tail call between the procs of a `rec` group is a jump, so a state machine with one proc for each state can run for ever.
- The second checker checks ownership too (`E4100` to `E4108`), and reads the statement of each declaration again from its file with a
  parser of its own (`E4109`, `E4110`).
- `extern "C" proc` calls a function of a shared library on macOS and Linux, with structs, buffers, handles that are freed once, variadic
  functions and calls back. Only a package that says `ffi` may do it ([`docs/FFI.md`](docs/FFI.md)). On macOS the system's frameworks can be
  used with messages of Objective-C.
- `derive` takes words that a program declares: `derive (cli)` with `import "std/cli.vow";` calls a Vow function that gets the type as data
  and returns the text of new functions, which is checked like other code ([`docs/DERIVE.md`](docs/DERIVE.md)). Options behind fields,
  constructors and types: `port: i64 @default(8080)`. `derive (json)` reads `@rename("userId")`, `@omit_empty` and `@default(5)`.
- A recursion with a bound, by its `decreases` measures, does not overflow the stack of a native program: each thread gets as much as its
  calls can need. A program that calls C keeps the usual stack for `main`.
- Calls may leave out the element type of a map: `map.len(m)`, `let m: map.Map(i64) = map.new();`.
- `break(x)` may consume an owned `x` from outside the loop, and `a && { .. }` an owned value in its second part. `put(v, i, f(v[i]))` is
  accepted.
- Fixed: after the names of two fields were swapped, the cache kept a proof about the old field, and `vow run` read it.
- Fixed: in the signature of a function `ring.len`, a path `ring.len` that reads the field `len` of its parameter `ring` was `E2004`.
- Fixed: a field with the name of a constructor of its type, as in `type Box { box(n: i64, left: Way) }` with `type Way { left, right }`, was
  `E2083` in code that only read the field.

### The compiler and the tools

- `vow check`, `build` and `run` after no change say and write again what the last run did, without checking or building. After a change,
  only what depends on it is checked. The cache counts
  only if it was written with your own key, and stays below 512 MiB ([`docs/TRUST.md`](docs/TRUST.md)).
- `vow check --watch` and `vow test --watch`. `vow test` says why a test ran again, and takes `--exact`. The tests of a file share one
  executable.
- `vow bench` and `bench "name" { .. }` blocks, with `--save` and `--against` to compare with an earlier version.
- `vow lint`, with `--fix`. `vow doc` writes the documentation of a package or of the library, and runs the examples in comments.
- `vow profile` says where a program spends its time, or with `--heap` what allocates (Linux on x86-64).
- `vow check` prints the statement of each `export`ed function; with `--json` they are in `exports`.
- `vow check --stack` says how much stack each thread needs, and with `--most` makes more an error (`E2700`, `E2701`). `vow check --ends`
  lists which procs end and what is in the way in the others.
- `vow run` and `vow check` take the address of a program of one file at `https://`, with `#sha256=`.
- `vow update` puts the newest release in the place of the `vow` that runs. `vow completions bash`, `zsh` and `fish`.
- `vow mcp` gives an agent `check`, `query`, `expand`, `guide` and `test` as tools.
- `vow guide vec` prints the functions of a module with their types, `vow guide vec.push` one of them, and `vow guide instead` what to write
  in Vow for what people write by habit. Messages name the repair in more cases.
- `vow new NAME --cli`, `--lib`, `--server` and `--page`. Each checks, passes its tests and runs at once.
- `windows-x86_64` is a native target, and `vow` runs on Windows. `vow build --target windows-x86_64` makes a program for Windows 10
  (version 1809) and later on every machine. A program for Windows cannot call C (`E4070`), lock files, and so not use `std/sqlite.vow` or
  `std/kv.vow` (`E3900`), start other programs or run a terminal interface yet ([the list](docs/internals/windows.md#what-is-missing)).
  `vow` keeps no `.vow-cache` there without `VOW_CACHE_KEY`.
- `vow check --waits` lists where threads wait without an order of locks, and where one waits while it may have a lock.
- `macos-x86_64` is a native target: `build`, `run` and `test` work on Macs with an Intel processor
  ([limits](docs/internals/macos-x86.md)).
- `vow build --emit obj|lib|shared` makes an object file or a library of the `export`s, with a header for C, for Linux and macOS on ARM64.
  An `export` can have a `where`, which is tested when the host calls it.
- `vow build --window` and `vow run --window` give a page of `std/ui/` a window of its own on macOS and Linux, without a browser. A package
  with `allow` needs the kind `window` for it ([what works where](docs/UI.md#windows)).
- WebAssembly: `--small` for small modules, `--target wasi` for hosts of WASI preview 1, `--target component` for a component with its
  `.wit` file, `--stoppable` and a time limit for pages that never come back, sockets in Node, Bun and Deno, and types for TypeScript.
- `vow build --cpu native|avx2` leaves out the code for x86-64 processors without AVX2. `--symbols` names functions for `perf` and `gdb`.
- `vow effects` and `allow` know the kinds `programs` and `window`.
- The language server knows what a `derive` made, shows what `vow lint` finds, and has inlay hints and buttons that run a test, a benchmark
  or `main`.
- `vow test --schedules` draws the order of threads that fails, a column for each thread.
- Programs with threads: numbers go through a channel faster, and threads do not wait for each other to allocate and free blocks of up to
  256 KiB. Programs for Linux and macOS give memory back to the system while they run. A heap on Linux no longer waits for pages of 2 MB
  when the system has none.
- Faster code: sums and counts in loops on ARM64, four numbers at a time in straight-line code on x86-64 with AVX2, loops that write and then
  test as vector loops, and large numbers, which take about half the cycles for products and divisions
  ([`docs/internals/speed.md`](docs/internals/speed.md)).
- Fixed: `vow test` said that a program is stuck when its running thread only slept while calls of a `par let` waited to begin.

### The standard library

- Values that name each other: `std/arena.vow` owns lists in two directions, graphs and trees with a way up. The name of a value that was
  taken out finds nothing.
- Locks without deadlock: `std/order.vow` has locks with levels. A thread that has one may only take one of a higher level, or the program
  does not compile.
- Without copies: `vec.Part` and `text.Part` are slices with bounds that are proved once, and `map.at`, `intmap.at` and `ordmap.at` give the
  value at a key.
- `std/row.vow`: `derive (row)` makes the columns of a table from a type, and reads and writes its rows for `std/sql.vow`.
- Command lines: `std/cli.vow` makes a type the command line of a program, with `--help` and completions. `std/api.vow` makes a type an HTTP
  API: `derive (api)` writes the router, a client, the requests of a page and an OpenAPI 3.1 description.
- The network: WebSocket, HTTP/2 and the Model Context Protocol (`std/websocket.vow`, `std/mcp.vow`, `derive (schema)`). HTTP/1.1 with
  bodies in pieces, ranges, compression, forms with files, cookies and events (`std/sse.vow`), and `std/client.vow`, which keeps connections
  and follows redirections. `http.serve` waits for slow and silent connections with one thread. TLS 1.3 resumes sessions and has client
  certificates, ML-KEM and Ed25519; `std/crypto` has Ed25519, SHA-3 and ML-KEM.
- Databases: SQLite files written and read in Vow (`std/sqlite.vow`, without triggers and window functions), PostgreSQL (`std/postgres.vow`),
  Redis (`std/redis.vow`), one interface for SQL (`std/sql.vow`) and a store of keys that survives a crash (`std/kv.vow`).
- Programs and terminals: `std/process.vow` starts programs, `std/term.vow`, `std/prompt.vow` and `std/pty.vow`, and `std/tui.vow`, which
  shows the interfaces of `std/ui/` in a terminal ([`docs/TERMINAL.md`](docs/TERMINAL.md)).
- Interfaces: `std/ui/` has controls for pages, with keys, names for screen readers and tests without a browser (`std/ui/stage.vow`), and
  `std/ui/picture.vow` draws one as a picture ([`docs/UI.md`](docs/UI.md)).
- Compression and archives: streams for `gzip`, `std/zstd.vow`, `std/lz4.vow`, `std/snappy.vow`, `std/brotli.vow` (unpacks only),
  `std/xz.vow` (unpacks only), `std/tar.vow`, `std/zip.vow`, `std/checksum.vow`, `std/blake3.vow`. The words of brotli are under the MIT
  licence (`std/LICENSE-brotli`), which goes with programs that import the module.
- Pictures: `std/image.vow`, `std/png.vow`, `std/jpeg.vow`, `std/gif.vow` (reads only).
- Time and text: time zones (`std/zone.vow`), formats of dates (`std/dates.vow`), `std/cron.vow`, `std/rrule.vow`, `std/unicode.vow`,
  `std/yaml.vow`, `std/msgpack.vow`, `std/cbor.vow`, `std/protobuf.vow`, `std/xml.vow`, `std/jwt.vow`, `std/jsonrpc.vow`, `std/grammar.vow`.
  `std/semver.vow` reads ranges, `std/decimal.vow` exponents.
- Numbers and data: `std/rational.vow`, `std/matrix.vow`, `std/stats.vow`, `std/fft.vow`, `std/graph.vow`, `std/lru.vow`, `std/trie.vow`,
  `std/bloom.vow`, `std/fuzzy.vow`, `std/sums.vow` (floats added in one order on every target), and `std/soa.vow`, where `derive (soa)` makes
  a container with one array for each field.
- `std/laws/` proves more about maps, sorting, big integers and vector instructions. The library rests on 38 axioms where 0.1.0 had 69, and
  13 of the 38 are about vector instructions ([`docs/TRUST.md`](docs/TRUST.md)).
- Fixed: `net.parse_v4` took `-0` for a number, so `1.2.3.-0` was an address, and so did what reads an address with it, such as
  `net.parse_v6`.
- `regex` has classes in classes, `\b{start}` and `\b{end}`, `[[:alpha:]]`, `regex.each_after` and `regex.each_groups`. `sort.by_key` sorts
  by a number. `fs.current_dir`, `fs.read_link`, `fs.real_path`, `fs.set_mode`, `fs.set_owner`, `fs.resize`, `fs.lock` and `fs.find_lock`.
- `io.read`, `io.write`, `io.write_all`, `net.connect`, `net.send_to`, `fs.open_with`, `fs.sync`, `time.sleep_until` and `random.fill` try an
  operation that a signal interrupted a million times in a row, and then give the error `io.interrupted()`. They tried without an end.
- `fake.survives` (`std/fake.vow`) tests that a save survives a disk that fails at each of its operations in turn.
- Faster: base64, hexadecimal digits, UTF-8, CSV, regular expressions, numbers in texts and in JSON, and sorting.

### Around it

- **Seventeen command line tools written in Vow** in `apps/`: `vawk`, `vbat`, `vdiff`, `vdu`,
  `vfd`, `vgrep`, `vhash`, `vjq`, `vloc`, `vmd`, `vproto`, `vps`, `vreplace`, `vsed`, `vsort`, `vtoml`, `vwc`. A release has an archive with all of them, and
  `install.sh --tools` installs them, on Windows
  `install.ps1` with `$env:VOW_TOOLS = 1` ([`apps/README.md`](apps/README.md)). Most print what the program that they are like prints. `vps`
  shows the processes of a Linux machine, and `vproto` writes Vow for the messages of `.proto` files.
- On 30 MB of records jq takes 4.3 to 33 times as long as `vjq` ([measured](apps/vjq/README.md)).
- Documents: [`docs/COOKBOOK.md`](docs/COOKBOOK.md) with tasks as complete programs that the tests run, [`docs/TRUST.md`](docs/TRUST.md) on what has to be
  right for a proof to mean something, and shorter documents than in 0.1.0.
- The site has a new start page, a search, programs that can be changed and run in their place, and a playground with more examples.
- `agents.txt` on the site leads an agent from nothing to a program that runs. `bench/agents` measures the texts for agents.
- Release archives for Macs with an Intel processor and for Windows on x86-64 (`vow-x86_64-pc-windows-msvc.tar.gz`), which
  `irm https://raw.githubusercontent.com/xnetcat/vow/main/install.ps1 | iex` installs.

## 0.1.0 (25 December 2026)

The first published version.

### The language and its checkers

- A small dependent type theory: preconditions are ghost arguments, invariants are ghost fields
  and ghost loop variables, specifications are result types. `fn` is total, `proc` may loop.
- Linear ownership checked at compile time, so there is no garbage collector.
- A kernel and a second checker, written separately, that both check every declaration.
- `auto`, an arithmetic solver that proves bounds and shows values when it cannot.
- Data types, pattern matching, generics over copied and linear values, functions passed as
  arguments, functions that are stored and returned (`std/fun.vow`), `f64`.
- `derive (free, clone, eq, cmp, hash, show, json)` after a type writes these functions for it as ordinary declarations,
  which both checkers check, and `vow expand` prints them. `gen` makes random values of a type for tests.
- `rec { proc .. proc .. }`: procs that call each other. Data types may contain themselves through lists, options and other types
  that only contain their parameter, so `Expr` can contain a `List(Stmt(Expr))`.
- A syntax with infix operators, `&&`, `||`, patterns, `let .. else`, and facts that calls may
  leave out. A `ref` argument of a type that may be copied is any expression: `ordmap.get(i64, V, le, m, 5, other)`.
  Characters by number in literals: `"\u{fffd}"`. Patterns may leave out any proofs at the end.
- Short forms, each the same core term as the long one: conditions as types (`ghost ok: 0 <= i`) and after `where`, types and sizes
  that a call leaves out because its other arguments say them (`vec.push(v, x)`), `a[i]`, texts with values (`$"seat {i}: {name}"`),
  `print` and `print_line`, lambdas without parameter types, procs without a result, `proc main() { .. }`, `0xff`. `vow expand` prints a file in
  full, `vow fmt --light` writes it short, and messages show `i < n` instead of `Eq(Bool, i < n, true)`.
- In the arms of `match x`, `auto` knows what `x` is, so facts about `x` are facts about its fields. It knows the length of a
  string literal, and finds laws about a function of a call by their names, such as `Str.len_push` and `vec.len_push`.
- What a proc asks of the world in its signature: `proc save(..) -> io.Done needs fs.Files`, given by `main` for real or by a test with
  `provide`. The library has services for files, clocks, random numbers, the environment, the log and HTTP, and a fake of each
  (`std/fake.vow`). They are parameters after parsing: no checker has a rule about them, and they cost nothing at run time.
  An operation may have a condition, `read(at: i64) -> i64 where 0 <= at`.
- `let s = fs.read(path)?;` passes a failure on, after freeing everything owned that is alive. The compiler writes that `match` out before
  the checkers see it, and `vow expand` shows it.
- A lambda may borrow linear variables when it is an argument of a call or the value of a `let`.

### The compiler and the tools

- Executables for Linux (x86-64 and ARM64, static) and macOS (ARM64), WebAssembly modules and
  browser pages, from every system, with no external toolchain and no runtime library. `--loader` writes `vow.js` beside a
  WebAssembly module, which runs it in Node, Bun, Deno or a page; a module of `export`s alone needs no `main`.
- Recursion under a constructor, `cons(x, f(rest))`, is a loop on every target, with or without the optimiser.
- An optimiser for all targets, tested against a reference interpreter, with loops turned into
  vector instructions (SSE2 and AVX2, NEON, `simd128`) and straight-line code computed two numbers at a time.
- Vectors that a program names: `std/simd.vow` (16 bytes) and `std/simd32.vow` (32), whose loads and stores are proved to be inside their
  arrays. On x86-64 one program has the code for processors with and without AVX2. The results are the same on every target.
- `vow check`, `build`, `run`, `test`, `fmt`, `expand`, and packages from paths or git commits, locked by
  SHA-256. Checked declarations are cached.
- Tests with parameters: `vow test` makes values for them, and shows the smallest for which the test fails, crashes or never
  ends, with a line to run them again (`std/gen.vow`, [how small](docs/internals/properties.md)).
- `vow test` does not run a test again that can only pass again, because nothing it reaches has changed. `--rerun` runs all.
- `vow test --schedules N` runs a test with threads in up to `N` orders of them, in all if there are no more, with made up time. It finds results that are wrong in
  some orders, and deadlocks exactly, and tells the simplest order that fails step by step, with a line to run it again.
- `vow effects` says what a program and each of its dependencies reach of the system: files, network, clock and so on. With `allow` in
  `vow.pkg`, a program or a dependency that reaches more is refused.
- `vow lsp`, a language server, with an extension for VS Code and setups for other editors, and
  `vow query`, which gives the same facts to agents: types, goals, what is in scope. A rename changes nothing but names:
  what is found by its name, such as `T.free` by `?`, goes along, or the rename is refused with the reason.
- `vow fmt` writes the same text again for what it wrote, wherever there are comments.
- `vow guide`: the guide for agents out of the compiler, whole or in parts, and for the usual codes of errors a program that has it
  with its repair; diagnostics end with the command. `vow help CMD` has the options of one command and an example. `vow new`
  writes an `AGENTS.md`. A skill in `skills/vow`.
- The site at https://xnetcat.github.io/vow/, whose pages a Vow program makes from the documents (`site/build.vow`).
- Documents for people who are new: installing, a first program, a tour in ten steps, how to prove things, tests, and tables for those
  who know Python, TypeScript, Rust, Go or C (`docs/INSTALL.md` to `docs/FROM.md`).
- The compiler and both checkers as a WebAssembly module, for a page that checks and runs programs without a server
  ([`site/play`](site/play/README.md)).

### The standard library

- Strings, arrays, narrow arrays, vectors, lists, hash maps with a secret per process, sorting.
- Queues, heaps, sets and ordered maps; big whole numbers, decimal numbers, calendar dates.
- `std/search.vow`: words and bytes in a text, 32 places at once. `std/regex.vow` looks with it for the words that every match must have,
  which makes such expressions 20 to 60 times as fast, and `std/json.vow` goes over strings and white space with vectors.
- Regular expressions in linear time, URLs, base64, CSV, gzip, UUIDs, versions, paths, logs, command lines with `--help`.
- Markdown as on GitHub, to a tree, to HTML that is safe for texts from others, and to plain text (`std/md.vow`).
- The shortest list of changes between two sequences or texts, with a proof that it leads from the one to the other, and patches in
  the unified format, made and applied (`std/diff.vow`).
- TOML 1.0: reading with the line and column of what is wrong, and writing (`std/toml.vow`).
- Files, arguments, time, random numbers, TCP and UDP, TLS 1.3, an HTTP/1.1 server and client with HTTPS, JSON,
  HTML.
- `par let`, `spawn` and channels, without data races, on every native target and in WebAssembly, where threads are
  workers of the browser, Node, Bun or Deno. `std/shared.vow`: a value that several threads use in turn, and
  `http.serve_with`, a server whose threads each have a state.
- `std/task.vow`: tokens with deadlines that end every wait (channels, cells, sleeping, sockets), and groups that return when all their calls have:
  all results, the first error, the first success, the first of all, a queue of jobs. `http.serve_until` finishes what it has begun and ends, such as at Ctrl-C.
- `std/model.vow`, a model checker: it goes through every state of a protocol and prints a shortest way to one that is wrong or
  has no next one.
- A page in the browser and its server from one program.
- `examples/tools`: `vgrep`, which prints what ripgrep prints, and `vjq`, which prints what jq prints, with measurements against both
  (`bench/tools`).

### Around it

- Licence: Apache-2.0 with the LLVM exception, so that built programs can be distributed without
  the notices of the compiler.
- Release archives for Linux and macOS on x86-64 and ARM64, with an install script, CI, and
  highlighting for VS Code.
