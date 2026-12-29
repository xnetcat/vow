# Dates, languages, formats, numbers and search

Modules for data that comes from outside or goes there. [`LIBRARY.md`](LIBRARY.md) has the containers, plain text and the other modules. The examples are checked by
`crates/cli/tests/guide.rs`; what each module is tested against stands in its first lines. Times on this page were measured on 25 December 2026 unless it says otherwise.

## 1. Dates

`std/calendar.vow` ([`LIBRARY.md`](LIBRARY.md#stdcalendarvow)) counts days and has moments with an offset from UTC. These two know where clocks change, and what
people write.

### `std/zone.vow`

Time zones by name.

| Function | What it does |
|---|---|
| `zone.open(name)` | `ok(z)` for a name such as `Europe/Berlin`; `missing` if there is none, `broken` if its file is damaged. |
| `zone.local()`, `zone.utc()` | The zone of this machine (`TZ`, `/etc/localtime`), and UTC. |
| `zone.posix(rule)`, `zone.of_today(name)` | A zone from a rule such as `CET-1CEST,M3.5.0,M10.5.0/3`, and from the table in the compiler alone. |
| `zone.told(z, m)`, `zone.moment(z, seconds, nanosecond)`, `zone.of_ns(z, ns)` | A `calendar.Moment` with the offset that holds in the zone then. |
| `zone.at(z, date, hour, minute, second)` | The moment at which clocks show this: `one(m)`, `twice(first, second)` in the hour that comes twice in autumn, `skipped(before, after)` in the one that is left out in spring. |
| `zone.pick(local)` | One of them: the first of two, and 03:30 for a 02:30 that is left out. |
| `zone.kind_at(z, seconds)`, `zone.label(z, kind)`, `zone.next_change(z, seconds)` | The offset in seconds and whether it is summer time; its name, `CEST`; when clocks change next. |
| `zone.free(z)`, `zone.clone(z)` | |

The files of the system, `/usr/share/zoneinfo`, know all changes of the past. Where there are none, as in a page, `zone.open` takes the rules of today, which are in the
compiler (14 kB, time zone database 2026f). They are right from `z.since` on, in seconds since 1970; for a moment before that they say what would hold if the rules had always
been the same. `z.since` is never before 1970, since files of one version differ there: those of macOS have a past of its own for some zones that
are links to others elsewhere. Old names such as `US/Eastern`, for which not every system has files, are known everywhere.

```vow
import "std/zone.vow";

// prints: 2026-03-29T01:59:59+01:00
// prints: 2026-03-29T03:00:00+02:00
// prints: left out
proc main() -> i64 {
  let ok(z) = zone.open("Europe/Berlin") else { missing => 1, broken => 2 };
  std.print_line(calendar.text(zone.moment(z, 1774745999, 0)));
  std.print_line(calendar.text(zone.moment(z, 1774746000, 0)));
  match zone.at(z, calendar.Date.date(2026, 3, 29), 2, 30, 0) {
    one(m) => print_line("once"),
    twice(first, second) => print_line("twice"),
    skipped(before, after) => print_line("left out"),
  };
  zone.free(z);
  0
}
```

### `std/dates.vow`

Patterns as in C and Python: `%Y-%m-%d %H:%M:%S`. The first lines of the module list all parts.

| Function | What it does |
|---|---|
| `dates.format(m, pattern)`, `dates.format_in(z, m, pattern)`, `dates.format_date(d, pattern)` | A moment at its own offset or in a zone, and a date alone, as a text. |
| `dates.parse(s, pattern, offset)`, `dates.parse_in(z, s, pattern)` | `ok(moment)` or `wrong(at)`, the byte that does not fit. `offset` or the zone says what is meant when the text has none. |
| `dates.parse_date(s, pattern)` | A `calendar.Date`, or `none`. |
| `dates.add(m, span)`, `dates.add_in(z, m, span)` | A `dates.Span.span(months, days, seconds, nanosecond)` later. In a zone a day later is the same time by the clock. |
| `dates.between(a, b)` | Months and days from one date to another. |
| `dates.span_text(x)`, `dates.parse_span(s)` | ISO 8601: `P1Y2M3DT4H5M6.5S`. |
| `dates.duration_text(ns)`, `dates.parse_duration(s)` | Nanoseconds as settings write them: `1h30m`, `250ms`. Each `i64` is written so that it reads back; `none` for a text that does not fit into one. |
| `dates.week(day)`, `dates.day_of_week(w)`, `dates.weeks_in(year)`, `dates.day_of_year(d)` | Weeks of ISO 8601. |
| `dates.month_name(n)`, `dates.day_name(n)` | `January` for 1, `Sunday` for 0. |

A date that does not exist and a weekday that is not that of the date are `wrong`. Names are English only.

```vow
import "std/dates.vow";

// prints: Saturday, 31 January 2026, 23:59
// prints: 2026-02-28
// prints: 9
// prints: 1h30m
proc main() -> i64 {
  let ok(m) = dates.parse("31.01.2026 23:59", "%d.%m.%Y %H:%M", 0) else { wrong(at) => 1 };
  std.print_line(dates.format(m, "%A, %-d %B %Y, %H:%M"));
  std.print_line(dates.format(dates.add(m, dates.Span.span(1, 0, 0, 0)), "%F"));
  match dates.parse("31.02.2026", "%d.%m.%Y", 0) { ok(m) => Unit.unit, wrong(at) => print_line(at - 1) };
  let ns = option.or(dates.parse_duration("90m"), 0);
  std.print_line(dates.duration_text(ns));
  0
}
```

### `std/cron.vow`

When something is due that happens again and again, by the five fields of cron: minute, hour, day of the month, month and day of the week.

| Function | What it does |
|---|---|
| `cron.parse(s)` | `ok(schedule)` for `*/15 8-17 * * MON-FRI` or `@daily`, `wrong(field)` with the number of the field that is wrong. |
| `cron.next(c, z, seconds)` | The first moment after `seconds` at which it is due in the zone, or `none` for a day such as 30 February. |
| `cron.is_due(c, date, hour, minute)` | Whether it is due when clocks show this. |

A job at 02:30 is due once in every night: at 03:30 when clocks leave out this hour, and at the first of the two when they repeat it. A job of every hour or every
minute is due in both.

```vow
import "std/cron.vow";
import "std/dates.vow";

// prints: Sun 29 Mar 03:30 CEST
// prints: Mon 30 Mar 02:30 CEST
proc main() -> i64 {
  let ok(c) = cron.parse("30 2 * * *") else { wrong(field) => 1 };
  let ok(z) = zone.open("Europe/Berlin") else { missing => 1, broken => 2 };
  let first = option.or(cron.next(c, z, 1774738800), 0);
  let second = option.or(cron.next(c, z, first), 0);
  std.print_line(dates.format_in(z, zone.moment(z, first, 0), "%a %-d %b %H:%M %Z"));
  std.print_line(dates.format_in(z, zone.moment(z, second, 0), "%a %-d %b %H:%M %Z"));
  zone.free(z);
  0
}
```

### `std/rrule.vow`

Dates that come again, by the rules that calendars and iCalendar files have (`RRULE` in RFC 5545).

| Function | What it does |
|---|---|
| `rrule.parse(s)` | `ok(rule)`, or `wrong(at)` with the byte where the error is. All parts of the RFC are read; what it does not allow together is refused. |
| `rrule.start(rule, zone, moment)` | A walk through the times from this moment on. |
| `rrule.next(w)` | `at(w, m)`, the next moment and the walk for the one after it; or `end`. |
| `rrule.free(rule)`, `rrule.free_walk(w)` | |

A time that the clock leaves out is as much later as the clock jumps, and one that comes twice is the first of both.
Each moment is later than the one before it: on the day when 2:00 becomes 3:00 an hourly rule gives that moment once, and `COUNT` counts it once. Nothing comes before the start.
An `UNTIL` with `Z` is a moment; without it, it is a time on the clock. A `BYSECOND` of 60 is read as 59, because there are no leap seconds here. `INTERVAL` and `COUNT` are at
most 1,000,000.

The times are those of a clock on the wall, so 9:00 stays 9:00 when clocks change. The moment of the start is only one of the times if it fits the rule. Exceptions (`EXDATE`, `RDATE`) are
up to the program. A rule that never fits, such as every 30 February, is found out in less than a second.

```vow
import "std/rrule.vow";

// prints: Fri 30 January
// prints: Fri 27 February
proc main() -> i64 {
  let ok(rule) = rrule.parse("FREQ=MONTHLY;BYDAY=-1FR;COUNT=2") else {
    wrong(at) => {
      print_line($"error at byte {at}");
      1
    },
  };
  let z = zone.utc();
  let start = calendar.at(calendar.Date.date(2026, 1, 1), 12, 0, 0, 0);
  loop (w: rrule.Walk = rrule.start(rule, z, start)) -> Unit {
    match rrule.next(w) {
      end => break(Unit.unit),
      at(w, m) => {
        let s = dates.format(m, "%a %d %B");
        print_line(s);
        Str.drop(s);
        continue(w)
      },
    }
  };
  zone.free(z);
  rrule.free(rule);
  0
}
```

## 2. Languages

### `std/unicode.vow`

What Unicode 17 says of characters and texts. A character is a number, its code point; `std/encoding.vow` makes texts into characters and back.

| Function | What it does |
|---|---|
| `unicode.category(c)`, `unicode.category_number(c)` | One of the 30 kinds, `unicode.Category.lu` for a capital letter, or its number. |
| `unicode.is_letter(c)`, `unicode.is_upper(c)`, `unicode.is_lower(c)`, `unicode.is_mark(c)`, `unicode.is_punctuation(c)`, `unicode.is_symbol(c)`, `unicode.is_space(c)` | |
| `unicode.is_word(c)` | Whether `\w` means it, by UTS 18. |
| `unicode.digit(c)`, `unicode.is_digit(c)` | The value of a digit of any script, or -1. |
| `unicode.upper(s)`, `unicode.lower(s)`, `unicode.title(s)` | A text with other letters: `STRASSE` for `straße`, `σίσυφος` for `ΣΊΣΥΦΟΣ`. |
| `unicode.fold(s)`, `unicode.same_ignoring_case(a, b)` | One text for all that differ only in case, for keys; comparing by it. |
| `unicode.next_same(c)`, `unicode.fold_char(c)` | The letters that `(?i)` takes for the same, one after the other; one for all of them. |
| `unicode.nfc(s)`, `unicode.nfd(s)`, `unicode.nfkc(s)`, `unicode.nfkd(s)`, `unicode.is_nfc(s)` | Normal forms. |
| `unicode.without_marks(s)` | `Creme brulee` for `Crème brûlée`. |
| `unicode.count(s)`, `unicode.clusters(s)`, `unicode.cluster_end(s, i)`, `unicode.start(s, n)` | What a reader sees as one character: how many, each as a text, where one ends, and the first `n`. |
| `unicode.words(s)`, `unicode.word_end(s, i)` | Words and numbers; where a word, a row of spaces or a sign ends (UAX 29). |
| `unicode.width(s)`, `unicode.cut(s, columns)`, `unicode.pad(s, columns)` | The columns of a terminal. |

Bytes that are not UTF-8 stay as they are. There are no rules for single languages: the Turkish `i`, words of Thai and Chinese, which take a dictionary, and the order of words in a
dictionary are missing. The tables take 60 kB of a program that uses all of them; the notice of Unicode is in `std/unitables.vow`.

```vow
import "std/unicode.vow";

// prints: STRASSE
// prints: true
// prints: 3
// prints: |日本 |
proc main() {
  std.print_line(unicode.upper("straße"));
  print_line(unicode.same_ignoring_case("ΣΊΣΥΦΟΣ", "σίσυφος"));
  print_line(unicode.count("👩‍👩‍👧 é"));
  let s = unicode.pad("日本語", 5);
  print_line($"|{s}|");
  Str.drop(s);
}
```

## 3. Formats

`std/json.vow` ([`WEB.md`](WEB.md)), `std/toml.vow` and `std/csv.vow` ([`LIBRARY.md`](LIBRARY.md)) are older than this text. Modules here that read values of any form
give a `json.Value`, so what `derive (json)` makes of a type works with all of them.

### `std/yaml.vow`

YAML 1.2, all of it, except that the names in an object are strings.

| Function | What it does |
|---|---|
| `yaml.parse(s)` | `ok(v)`, a `json.Value`, or `error(e)`. |
| `yaml.parse_all(s)` | All documents of a text, which `---` separates. |
| `yaml.message(s, e)` | The error in words, with its line and column. |
| `yaml.read(s, T.from_json)`, `yaml.write(x, T.to_json)` | A value of a type with `derive (json)`. |
| `yaml.to_str(v)` | A `json.Value` as YAML. Takes it. |

`yes`, `no` and `on` are strings, and so are dates. Every reader of YAML 1.1, where they are not, gets them in quotes. A tag that is not one of the language
stays as a name: `!Ref a` is `{"!Ref": "a"}`. A name that comes twice, more than 256 levels, and aliases that stand for more than ten million values are errors. All that an alias brings counts, by its bytes: names and tags, too, what `<<` only looks at, and for
`yaml.parse_all` the documents together. Comments are not
kept.

```vow
import "std/yaml.vow";

type Server : Own { server(host: Str, port: i64, tags: vec.Vec(Str)) } derive (free, json)

// prints: host: tea
// prints: port: 80
// prints: tags:
// prints:   - new
// prints:   - fast
// prints: line 2, column 1: this name has a value already
proc main() -> i64 {
  let ok(x) = yaml.read("host: tea\nport: 80 # as ever\ntags: [new, fast]", Server.from_json) else {
    error(why) => {
      std.print_line(why);
      1
    },
  };
  std.print(yaml.write(x, Server.to_json));
  Server.free(x);
  std.print_line(yaml.message("port: 1\nport: 2", yaml.Error.error(13, 8)));
  0
}
```

### `std/msgpack.vow` and `std/cbor.vow`

MessagePack, and CBOR (RFC 8949). Both have the same functions; for `msgpack` read `cbor`, too.

| Function | What it does |
|---|---|
| `msgpack.write(x, T.to_json)`, `msgpack.read(s, T.from_json)` | The bytes of a value of a type with `derive (json)`, and back. |
| `msgpack.parse(s)`, `msgpack.to_str(v)` | Bytes to a `pack.Value` and back, for data of any form: bytes, times, tags, keys that are no strings. |
| `msgpack.next(s, i)` | The value at byte `i` and where it ends, for several in a row. |
| `cbor.canonical(v)` | The one form that signatures ask for: the same bytes for the same value, with sorted keys. |
| `pack.to_json(v)`, `pack.of_json(v)`, `pack.get(v, name)`, `pack.free(v)`, `pack.message(e)` | `std/pack.vow`, which comes with either: the `json.Value` that says the same, the place of a name in a map, an error in words. |

Numbers and lengths are written in the shortest form, floats in fewer bytes where these are exact. A string whose bytes are not UTF-8 is written as bytes. A length in the data is only
believed as far as there are bytes, and more than 256 levels are an error. In CBOR each part of a text in parts has to be UTF-8 by itself.

```vow
import "std/msgpack.vow";

type Point : Own { point(x: i64, name: Str) } derive (free, json)

// prints: 15
// prints: .x: a whole number is expected
proc main() {
  let p = Point.point(300, "tea");
  let bytes = msgpack.write(p, Point.to_json);
  print_line(Str.len(bytes));
  Point.free(p);
  Str.drop(bytes);
  match msgpack.read("\x81\xa1x\xa1y", Point.from_json) {
    ok(p) => Point.free(p),
    error(why) => std.print_line(why),
  }
}
```

### `std/protobuf.vow`

Protocol Buffers. The program has the text of the `.proto` file, and there is no code to generate: a message is read and written as a type with `derive (json)` whose fields have the
names of the file.
[`vproto`](../apps/vproto/README.md) writes types and procs for the messages of a file instead: the program does not need the file then, and a field that the file does not have is an error of the compiler.

| Function | What it does |
|---|---|
| `protobuf.schema(file)`, `protobuf.schemas(files)` | `ok(p)`, what one file or several declare, or `error(why)` with the line. |
| `protobuf.write(p, name, x, T.to_json)`, `protobuf.read(p, name, s, T.from_json)` | The bytes of the message `name`, with its package, and back. |
| `protobuf.encode(p, name, v)`, `protobuf.decode(p, name, s)` | The same with a `json.Value`. |
| `protobuf.decode_most(p, name, s, most)` | The same with another limit for the values that are not in the bytes. |
| `protobuf.push_int(out, number, n)`, `protobuf.push_bytes(out, number, s)`, `protobuf.field(s, i, end)` and others | Single fields, without a file. |
| `protobuf.free(p)` | |

Fields that are `optional`, messages, or in a `oneof` are an `option`; an `enum` is a type whose constructors have the names of its values; a `map` is a `map.Map`; `bytes` are a `Str`.
A value that does not fit, a field that the message does not have, and two values for one `oneof` are errors that say where. proto3 and proto2 are read; groups and extensions are not, and there
is no gRPC. Fields that the file does not have are skipped when a message is read. Of two
entries of a map with one key the last counts. A number that is too large for a `float` is an error.

`std/laws/protobuf.vow` proves that `protobuf.varint` reads the number that `protobuf.push_varint` wrote, whatever follows it (`varint_back`), and that
`protobuf.unzigzag` undoes `protobuf.zigzag` (`unzigzag_back`). That whole messages come back is tested.

A field that is missing in the bytes has a value in the object, so two bytes can become a message with a hundred fields. `protobuf.decode` and `protobuf.read` allow for 1,000,000 such
values and four more for each byte; what needs more is an error.

```vow
import "std/protobuf.vow";

type Item : Own { item(name: Str, sizes: vec.Vec(i64), note: option.Owned(Str)) } derive (free, json)

// prints: 14
// prints: tea
proc main() -> i64 {
  let file = "syntax = \"proto3\"; message Item { string name = 1; repeated int32 sizes = 2; optional string note = 3; }";
  let r = protobuf.schema(file);
  Str.drop(file);
  let ok(p) = r else {
    error(why) => {
      std.print_line(why);
      1
    },
  };
  let x = Item.item("tea", vec.push(vec.new(i64), 300), option.Owned.some("hot"));
  let bytes = match protobuf.write(p, "Item", x, Item.to_json) { ok(s) => s, error(why) => why };
  print_line(Str.len(bytes));
  Item.free(x);
  match protobuf.read(p, "Item", bytes, Item.from_json) {
    ok(y) => {
      print_line(y.name);
      Item.free(y)
    },
    error(why) => std.print_line(why),
  };
  Str.drop(bytes);
  protobuf.free(p);
  0
}
```

### `std/xml.vow`

XML 1.0. A document is a tree of `xml.Node`: `element(name, attributes, children)`, `text(s)`, `comment(s)` and `instruction(name, s)`.

| Function | What it does |
|---|---|
| `xml.parse(s)`, `xml.message(s, e)` | `ok(root)`, or an error with its place, and that error in words. |
| `xml.to_str(x)`, `xml.pretty(x)` | The text on one line, or a line for each element. |
| `xml.first(x, path)`, `xml.str(x, path, other)` | The text of the first element that `book/title` leads to, or of an attribute, `book/@id`; if there is none, `none` or `other`. `*` is any name. |
| `xml.each(x, path, run)` | Calls `run` with every such element. |
| `xml.attribute(x, name)`, `xml.text_of(x)`, `xml.Node.free(x)` | One attribute; all text inside. |
| `xml.with_namespaces(x)` | The same tree with names such as `{http://www.w3.org/2000/svg}path` in place of prefixes; `none` if a prefix is not declared, or `xml` or `xmlns` is declared as something else. |

What XML does not have is written as U+FFFD: bytes that are not UTF-8, control characters, U+FFFE and U+FFFF. Names are written as they are, so a program that takes them from outside
has to look at them. `with_namespaces` gives `none`, too, if namespaces with 256 bytes or more would take more than 64 MB in all names together.

What a DOCTYPE declares is read over, so nothing is fetched and no entity grows; an entity other than the five of XML and numbers is an error. So are another encoding than UTF-8 and more than
256 levels. 7.5 MB are read in 0.13 s, and Python's expat, which is written in C, takes 0.2 s.

```vow
import "std/xml.vow";

// prints: Tea for 3
// prints: line 1, column 7: this closes an element that is not the last one opened
proc main() -> i64 {
  let ok(x) = xml.parse("<shop><item price=\"3\"><name>Tea</name></item></shop>") else { error(_) => 1 };
  xml.each(x, "item", proc(ref item: xml.Node) => {
    let name = xml.str(item, "name", "?");
    let price = xml.str(item, "@price", "?");
    std.print_line($"{name} for {price}");
    Str.drop(name);
    Str.drop(price)
  });
  xml.Node.free(x);
  match xml.parse("<a><b></a>") {
    ok(x) => xml.Node.free(x),
    error(e) => std.print_line(xml.message("<a><b></a>", e)),
  };
  0
}
```

### `std/jwt.vow`

JSON Web Tokens: signing and checking them, with HS256 to HS512, RS256 to RS512, PS256 to PS512, ES256 and ES384. There is no encryption (JWE) and no EdDSA. The cryptography is that
of [`TLS.md`](TLS.md), which nobody from outside has looked at.

| Function | What it does |
|---|---|
| `jwt.secret(alg, s)`, `jwt.pem(alg, file)` | `ok(key)` or `error(why)`: a key from a secret, or from a file in PEM: a private key, a public one, or a certificate. |
| `jwt.write(key, x, T.to_json)`, `jwt.sign(key, claims)` | `ok(token)` for a value of a type with `derive (json)`, or for a `json.Value`. |
| `jwt.read(key, token, rules, T.from_json)`, `jwt.verify(key, token, rules)` | The claims, or why they are not to be believed. |
| `jwt.now()`, `jwt.Rules.rules(now, leeway, issuer, audience, endless)` | The rules for this moment; or a time in seconds, by how many seconds clocks may differ, what `iss` and `aud` have to be, and whether a token may come without `exp`. |
| `jwt.keys(file)`, `jwt.verify_any(keys, token, rules)` | The keys in a JWK set, as a server that signs publishes it, and a check with the one that the token names. |
| `jwt.header(token)`, `jwt.with_id(key, id)` | The header, which nobody has checked; the key with a `kid`. |

A key is made for one algorithm. A token that names another one, or `none`, is refused, so a public key cannot be passed off as a secret. `exp`, `nbf` and `iat` are always looked at, and
a token with an `aud` is refused if the rules do not say whom the program is. **A token without `exp` is good for ever, and is refused** unless `endless` in the rules is `true`;
`jwt.now()` has `false`. In a JWK set a key whose `use` is not `sig`, whose `key_ops` do not have `verify`, or whose curve is not that of its algorithm is left out. A secret shorter than the hash is refused.

```vow
import "std/jwt.vow";

type Claims : Own { claims(sub: Str, exp: i64) } derive (free, json)

// prints: ann
// prints: the token has expired
proc main() -> i64 {
  let ok(key) = jwt.secret(jwt.Alg.hs256, "a secret of at least 32 bytes, as it must be") else {
    error(why) => {
      std.print_line(why);
      1
    },
  };
  let c = Claims.claims("ann", 1000);
  let token = match jwt.write(key, c, Claims.to_json) { ok(s) => s, error(why) => why };
  Claims.free(c);
  loop (now: i64 = 999) -> Unit {
    let rules = jwt.Rules.rules(now, 0, "", "", false);
    match jwt.read(key, token, rules, Claims.from_json) {
      ok(c) => {
        print_line(c.sub);
        Claims.free(c)
      },
      error(why) => std.print_line(why),
    };
    jwt.free_rules(rules);
    if now < 1000 { continue(now + 1) } else { break(Unit.unit) }
  };
  Str.drop(token);
  jwt.free(key);
  0
}
```

### `std/jsonrpc.vow`

JSON-RPC 2.0, for servers and clients. It works on texts, so that they can come over HTTP, a socket or a pipe.

```vow
import "std/jsonrpc.vow";

// The state of this server is a sum. `params` is `null` if a call has none.
proc serve(sum: i64, ref method: Str, ref params: json.Value) -> jsonrpc.Served(i64) {
  if method == "add" {
    let sum = sum + json.int(params, "n", 0);
    jsonrpc.Served.served(sum, jsonrpc.Reply.result(json.Value.int(sum)))
  } else {
    jsonrpc.Served.served(sum, jsonrpc.no_method(method))
  }
}

proc main() -> i64 {
  let call = jsonrpc.call(1, "add", json.put_int(json.object(), "n", 5));
  print_line(call);
  let answer(sum, out) = jsonrpc.answer(call, 0, serve);
  print_line(out);
  match jsonrpc.read(out) {
    result(id, x) => {
      let n = json.as_int(x, 0);
      print($"the sum is {n}\n");
      json.free(id);
      json.free(x)
    },
    other => jsonrpc.free(other),
  };
  Str.drop(call);
  Str.drop(out);
  if sum == 5 { 0 } else { 1 }
}
// prints: {"jsonrpc":"2.0","id":1,"method":"add","params":{"n":5}}
// prints: {"jsonrpc":"2.0","result":5,"id":1}
// prints: the sum is 5
```

| | |
| --- | --- |
| `jsonrpc.answer(s, state, serve)` | The new state and what is to be sent back; that is empty for calls that want no answer. Lists of calls, texts that are no JSON and calls that are none are dealt with. An `id` goes back as it came, also a number that no `i64` or float holds. |
| `Reply.result(v)`, `Reply.error(code, why)`, `Reply.error_with(code, why, data)`, `jsonrpc.no_method(name)`, `jsonrpc.bad_params(why)` | What a method gives. |
| `jsonrpc.call(id, method, params)`, `jsonrpc.notify(method, params)`, `jsonrpc.together(calls)` | The texts a client sends. |
| `jsonrpc.read(s)`, `jsonrpc.read_all(s)` | `result(id, value)`, `error(id, code, why, data)` or `bad(why)`; all of them for calls that were sent together. |
| `jsonrpc.frame(s)`, `jsonrpc.unframe(s, at, most)` | Messages one after the other, each with its `Content-Length`, as language servers send them. One that is longer than `most`, or has two lengths that differ, is refused before it is read. |

### `std/grammar.vow`

Reads formats of your own. A grammar is a text with rules; `grammar.read` checks it, and `grammar.parse` makes a tree of a text or says where it does not
fit and what was expected there.

```vow
import "std/grammar.vow";

// What node `i` of the tree is worth.
proc value(ref g: grammar.Grammar, ref t: grammar.Tree, ref s: Str, i: i64) -> i64 {
  let n = grammar.node(t, i);
  let part = grammar.text(s, n);
  let r = if n.rule == grammar.rule(g, "number") {
    option.or(i64, text.parse_i64(part), 0)
  } else {
    let product = n.rule == grammar.rule(g, "product");
    loop (k: i64 = i + 1, r: i64 = if product { 1 } else { 0 }) -> i64 {
      if k < n.next {
        let x = value(g, t, s, k);
        continue(grammar.node(t, k).next, if product { r * x } else { r + x })
      } else {
        break(r)
      }
    }
  };
  Str.drop(part);
  r
}

proc try(ref g: grammar.Grammar, ref s: Str) -> Unit {
  match grammar.parse(g, s) {
    ok(t) => {
      let shown = grammar.show(g, t, s);
      let r = value(g, t, s, 0);
      print($"{r} from {shown}\n");
      Str.drop(shown);
      grammar.free_tree(t)
    },
    wrong(e) => {
      let m = grammar.message(g, s, e);
      print($"{m}\n");
      Str.drop(m);
      grammar.free_error(e)
    },
  }
}

proc main() -> i64 {
  let rules = r"""
    sum     = product ('+' product)*
    product = _value ('*' _value)*
    _value  = number / '(' sum ')'
    number := [0-9]+
    _      := [ \n]*
    """;
  let r = match grammar.read(rules) {
    ok(g) => {
      try(g, "2 * (3 + 4)");
      try(g, "2 * + 4");
      grammar.free(g);
      0
    },
    wrong(at, why) => {
      print($"byte {at}: {why}\n");
      Str.drop(why);
      1
    },
  };
  Str.drop(rules);
  r
}
// prints: 14 from (sum (product (number "2") (sum (product (number "3")) (product (number "4")))))
// prints: line 1, column 5: expected number or "("
```

| In a grammar | Fits |
| --- | --- |
| `'abc'` `"abc"` | this text; escapes are `\n \t \r \\ \" \' \] \- \^ \u{e9}` |
| `[a-z_]` `[^"]` `.` | one of these characters, any but these, any |
| `a b` | one after the other |
| `a / b` | the first one that fits; a longer one has to stand before its beginning |
| `a*` `a+` `a?` | any number, one or more, one or none |
| `&a` `!a` | nothing, if `a` fits here or does not |
| `name = ..` | a rule; what the rule `_` takes is skipped before each of its parts |
| `name := ..` | a word: nothing is skipped in it, and it has nothing below it in the tree |
| `_name = ..` | a rule that is not in the tree; what is below it is |

What a rule found at a place is remembered, so a text takes no longer when there are many ways to read it. For most grammars the time grows with the length of the text; where a
part looks far ahead and then does not fit, again from each place, as in `("a"* "b" / .)*`, it grows with the square.

A rule that would call itself without having read anything (`sum = sum "+" x`) is an error of the grammar. JSON of 4.65 MB was read into a tree of 1.6
million nodes in 0.6 s. Parts of rules may stand in each other 600 deep, which is
about 140 lists in each other in JSON, and a text that goes deeper is refused; `grammar.parse_deep(g, rule, s, depth)` takes another number. In a browser
1000 is too much for the stack, natively 4000 is not.

## 4. Numbers

[`LIBRARY.md`](LIBRARY.md) has integers of any length (`std/bigint.vow`) and decimal numbers (`std/decimal.vow`).

### `std/rational.vow`

Fractions of integers of any length. Nothing is rounded.

| Function | What it does |
|---|---|
| `rational.of(num, den)`, `rational.make(a, b)`, `rational.of_int(n)` | A fraction in its lowest terms: from two `i64`, where `den` is proved not to be 0; from two `bigint.Int`, or `none`; from one. |
| `rational.parse(s)`, `rational.text(a)` | Reads `3/4`, `-2`, `1.25` and `2.5e-3`; writes `3/4` and `-2`. |
| `add`, `sub`, `mul`, `div`, `pow(a, n)` | `div` and `pow` give `none` where they would divide by 0. |
| `compare(a, b)`, `eq`, `sign`, `is_whole`, `neg`, `abs` | |
| `rational.of_f64(x)`, `rational.to_f64(a)` | Exactly what a float is; the nearest float. |
| `rational.limited(a, most)` | The nearest fraction whose lower number is at most `most`. |
| `rational.round(a, how)`, `rational.to_decimal(a, scale, how)` | A whole number, or one with `scale` decimal places, with a `decimal.Rounding`. |

```vow
import "std/rational.vow";

proc show(a: rational.Rat) -> Unit {
  let s = rational.text(a);
  print_line(s);
  Str.drop(s);
  rational.free(a)
}

// prints: 1/2
// prints: 3602879701896397/36028797018963968
// prints: 22/7
proc main() -> i64 {
  let a = rational.of(1, 3);
  let b = rational.of(1, 6);
  show(rational.add(a, b));
  rational.free(a);
  rational.free(b);
  match rational.of_f64(0.1) { none => Unit.unit, some(x) => show(x) };
  match rational.parse("3.14159") {
    none => Unit.unit,
    some(x) => {
      show(rational.limited(x, 10));
      rational.free(x)
    },
  };
  0
}
```

### `std/matrix.vow`

Dense matrices of floats, with their sizes in their types: `matrix.Matrix(2, 3)` has 2 rows and 3 columns. A product of sizes that do not fit is an error when the program is checked, and
so is a row or column out of bounds. A side is at most 1000000 long. A vector is a matrix with one column.

| Function | What it does |
|---|---|
| `matrix.new(h, w, x)`, `matrix.identity(n)`, `matrix.of(h, w, fn(r, c) => ..)` | One number everywhere; ones on the diagonal; a function of row and column. |
| `matrix.of_vec(h, w, v)` | The numbers of a vector, row by row, or `none` if there are not `h * w`. |
| `at(a, r, c)`, `set(a, r, c, x)`, `map(a, f)`, `scale(a, x)`, `clone`, `text`, `free` | `set`, `map` and `scale` take the matrix and give it back changed. |
| `add`, `sub`, `mul`, `transpose`, `add_scaled(a, x, b)`, `dot`, `norm` | `add_scaled` is `a + x b`. |
| `matrix.solve(a, b)`, `matrix.inverse(a)`, `matrix.det(a)` | `none` where there is no single answer. By elimination with the largest pivot. |
| `matrix.fit(a, b)` | Least squares: the `x` for which `a x` is nearest to `b`. |
| `matrix.eigen(a)` | The eigenvalues of a symmetric matrix, the smallest first, and a matrix whose columns are the vectors. |

There are no sparse matrices, no complex numbers and no eigenvalues of other matrices. The product of two matrices of 400 by 400 takes 10 ms, the inverse 17 ms.

```vow
import "std/matrix.vow";

// Two apples and a pear are 4, an apple and three pears are 7.
//
// prints: 1.0
// prints: 2.0
proc main() -> i64 {
  let a = matrix.set(matrix.set(matrix.new(2, 2, 1.0), 0, 0, 2.0), 1, 1, 3.0);
  let b = matrix.set(matrix.new(2, 1, 4.0), 1, 0, 7.0);
  match matrix.solve(a, b) {
    none => std.print_line("no single answer"),
    some(x) => {
      let s = matrix.text(x);
      print(s);
      Str.drop(s);
      matrix.free(x)
    },
  };
  matrix.free(a);
  matrix.free(b);
  0
}
```

### `std/stats.vow`

Statistics of floats in a `vec.Vec(f64)`. Sums carry what a float misses, so that small numbers beside large ones count, and a variance far from 0 is right. Where a sum or a square
is too large for a float and the result is not, the result is right, too: the deviation of 1e200 and -1e200.

| Function | What it does |
|---|---|
| `stats.sum(v)`, `stats.mean(v)` | `mean` wants `0 < vec.len(v)`, known when the program is checked. |
| `variance`, `deviation`, `variance_all`, `deviation_all` | For a sample (divided by n - 1, at least two numbers), and for all there is (divided by n). |
| `stats.sorted(v)`, `stats.sort(v)` | The numbers in order, of a copy or of `v` itself: a `stats.Ordered`, with a proof of the order. |
| `median(s)`, `least(s)`, `greatest(s)`, `quantile(s, i, n, how)` | Of a `stats.Ordered`. `quantile(s, 95, 100, stats.Method.inclusive)` is the 95th percentile; `exclusive` allows for numbers beyond the sample. |
| `covariance(x, y)`, `correlation(x, y)`, `line(x, y)` | Of two series of the same length, which is checked with the program. `line` gives slope and start by least squares. `none` where a series is all one number. |
| `stats.histogram(v, from, to, n)` | How many lie in each of `n` parts of the same width. |
| `stats.running()`, `add(r, x)`, `join(a, b)`, `running_variance(r)` | Count, mean, variance, least and greatest of a stream that is not kept. A NaN in it stays. The variance is `inf` where the sum of the squares is above 1.8e308. |
| `stats.cdf(x)`, `pdf(x)`, `inverse(p)`, `erf(x)`, `erfc(x)` | The normal distribution with mean 0 and deviation 1, to 13 digits or more; `inverse` next to a chance of 0.5, where it is almost 0, is right to 1e-16 instead. |

There are no tests of hypotheses and no other distributions.

```vow
import "std/stats.vow";

// Milliseconds of six requests.
//
// prints: mean 26.5, median 12.0
// prints: 9 in 10 are below 57.0
proc main() {
  let v = vec.push(vec.push(vec.push(vec.new(f64), 12.0), 100.0), 11.0);
  let v = vec.push(vec.push(vec.push(v, 14.0), 10.0), 12.0);
  if 0 < vec.len(v) {
    let s = stats.sorted(v);
    print_line($"mean {stats.mean(v)}, median {stats.median(s)}");
    print_line($"9 in 10 are below {stats.quantile(s, 9, 10, stats.Method.inclusive)}");
    stats.free(s)
  }
  vec.drop(v);
}
```

### `std/fft.vow`

The discrete Fourier transform for any length. The count is in the type: `fft.Signal(n)` has `n` complex numbers, in the arrays `re` and `im`.

| Function | What it does |
|---|---|
| `fft.real(v)`, `fft.of(n, fn(i) => math.Two.mk(x, y))` | From floats, and from a function that gives both parts of number `i`. |
| `fft.forward(s)`, `fft.inverse(s)` | Element `k` becomes the sum of all `x[j] e^(-2 pi i j k / n)`; the way back divides by `n`. |
| `fft.at(s, i)`, `s.re[i]`, `s.im[i]`, `fft.free(s)` | One number. |
| `fft.convolve(a, b)` | The product of two polynomials with these coefficients, or a signal through a filter. |

2^20 numbers take 49 ms on one core, where FFTW takes 23 ms without a plan made by measuring. A length that is no power of two takes about eight times as long.

```vow
import "std/fft.vow";

// 11 * 111 by the digits, the lowest first.
//
// prints: 1 2 2 1
proc main() {
  let a = vec.push(vec.push(vec.new(f64), 1.0), 1.0);
  let b = vec.push(vec.push(vec.push(vec.new(f64), 1.0), 1.0), 1.0);
  let p = fft.convolve(a, b);
  for i in 0..vec.len(p) { print($"{if i == 0 { "" } else { " " }}{f64.to_i64(f64.round(p[i]))}") }
  print_line("");
  vec.drop(a);
  vec.drop(b);
  vec.drop(p);
}
```

## 5. Graphs, caches and search

[`LIBRARY.md`](LIBRARY.md) has maps, sets, queues and heaps.

### `std/graph.vow`

Graphs with the nodes 0 to n - 1. An edge is a `graph.Edge(n)`: that both ends are nodes and that the weight is not negative is known when the program is checked.

| Function | What it does |
|---|---|
| `graph.of(n, edges)`, `graph.both(n, edges)` | A graph from a vector of edges; in the second one each edge also leads back. |
| `graph.steps(g, from)` | For each node over how many edges the shortest way leads, -1 for none. |
| `graph.paths(g, from)`, `graph.path(p, to)` | The shortest ways by weight: `p.distance[i]`, `p.before[i]`; the nodes on one of them. A distance is -1 where there is no way, and 9223372036854775807 where the way is that long or longer. |
| `graph.order(g)` | `order(nodes)`, in which every edge leads forward, or `cycle(nodes)`, which is why there is none. |
| `graph.groups(g)` | Which nodes can reach each other: `r.of[i]` is a number below `r.count`. For a graph made with `both`, its connected parts. |
| `graph.tree(n, edges)` | The cheapest edges that connect what all of them connect. |
| `graph.degree(g, i)`, `graph.reversed(g)` | How many edges leave a node; every edge the other way round. |
| `free`, `free_paths`, `free_order`, `free_groups` | |

The shortest ways in a graph of a million nodes and 3.6 million edges take 0.8 s, the number of edges 0.1 s. No function goes deeper into the stack for a longer way.

```vow
import "std/graph.vow";

// Task 3 needs 1 and 2, and both need 0.
//
// prints: [0, 1, 2, 3]
proc main() {
  let e = vec.push(vec.push(vec.new(graph.Edge(4)), graph.Edge.edge(0, 1, 0)), graph.Edge.edge(0, 2, 0));
  let g = graph.of(4, vec.push(vec.push(e, graph.Edge.edge(1, 3, 0)), graph.Edge.edge(2, 3, 0)));
  match graph.order(g) {
    order(v) => {
      let s = vec.show(v, fn(x) => $"{x}");
      print_line(s);
      Str.drop(s);
      vec.drop(v)
    },
    cycle(v) => {
      std.print_line("they wait for each other");
      vec.drop(v)
    },
  }
  graph.free(g);
}
```

### `std/arena.vow`

Values that name each other: lists in two directions, graphs, trees with a way up. A value holds the names of others, small numbers that may be copied, so there may
be cycles. The arena owns the values. `examples/playlist.vow` is a list in two directions, `examples/friends.vow` a graph.

| Function | What it does |
|---|---|
| `arena.new(T)`, `arena.add(a, value)` | An empty one; `added(a, id)`, where `id` is the name of the value from now on. |
| `arena.at(a, id)` | The value where it is, `some(value)`, or `none` when it was taken out. |
| `arena.update(a, id, f)` | Puts `f(value)` in its place. Nothing happens when there is none. |
| `arena.take(a, id)` | `taken(a, value)` with an `option.Owned(T)`. The name finds nothing from now on, also when another value gets the place. |
| `arena.has(a, id)`, `arena.len(a)`, `arena.free(a, drop)` | |
| `arena.id_of(a, i)`, `arena.NONE` | The name of value `i`, for `i in 0..arena.len(a)` in no order that means something; the name of no value. |

A name belongs to the arena that gave it. In another one it finds some value or none.

```vow
import "std/arena.vow";

// prints: 7
proc main() {
  let added(a, x) = arena.add(arena.new(i64), 6);
  let a = arena.update(a, x, fn(n) => n + 1);
  match arena.at(a, x) { some(n) => io.print_i64(n), none => print_line("gone") }
  arena.free(a, fn(_) => Unit.unit);
}
```

### `std/lru.vow`

A map with a limit. When it is full, the entry that was not used for the longest time goes. The keys are texts.

| Function | What it does |
|---|---|
| `lru.new(V, most)` | An empty one with room for `most` entries. |
| `lru.find(c, key)` | `hit(c, i)`, where the value is `c.m.values[i]`, or `miss(c)`. The entry is now the one used last. |
| `lru.set(c, key, value, drop)` | Puts a value there. What has to go is given to `drop`. |
| `lru.put(c, key, value)` | The same, but gives back what had to go: `nothing(c)` or `entry(c, key, value)`. |
| `lru.remove(c, key)`, `lru.pop(c)` | Take out one entry, and the one that was not used for the longest time. |
| `lru.has(c, key)`, `lru.len(c)`, `lru.each(c, run)`, `lru.free(c, drop)` | `has` does not count as a use. `each` begins with the entry used last. |

```vow
import "std/lru.vow";

// prints: b is gone
proc main() {
  let free = fn(_: i64) => Unit.unit;
  let c = lru.set(lru.set(lru.new(i64, 2), "a", 1, free), "b", 2, free);
  let c = match lru.find(c, "a") { hit(c, _) => c, miss(c) => c };
  let c = lru.set(c, "c", 3, free);
  print_line(if lru.has(c, "b") { "b is there" } else { "b is gone" });
  lru.free(c, free);
}
```

### `std/trie.vow`

A map from texts that can look for the beginning of one. For whole keys a map is faster.

| Function | What it does |
|---|---|
| `trie.new(V)`, `trie.set(t, key, value, drop)`, `trie.put(t, key, value)` | `put` gives an old value back: `fresh(t)` or `replaced(t, old)`. |
| `trie.place(t, key)`, `trie.get(t, key, other)`, `trie.has(t, key)` | `at(i)`, where the value is `t.values[i]`, or `absent`; the value, if it may be copied. |
| `trie.longest(t, s, from)` | The longest key that stands in `s` at byte `from`: `key(end, i)` or `none`. |
| `trie.under(t, prefix, most)` | The keys that begin with `prefix`, in the order of their bytes. |
| `trie.from(t, prefix)`, `trie.next(t, w)` | The same one after the other, with their values. |
| `trie.remove(t, key)`, `trie.len(t)`, `trie.free(t, drop)` | |

```vow
import "std/trie.vow";

// prints: +44 United Kingdom
proc main() {
  let t = trie.set(trie.new(Str), "+4", "somewhere in Europe", Str.drop);
  let t = trie.set(t, "+44", "United Kingdom", Str.drop);
  match trie.longest(t, "+442071234567", 0) {
    none => print_line("nowhere"),
    key(end, i) => {
      let code = text.slice("+442071234567", 0, end);
      print_line($"{code} {t.values[i]}");
      Str.drop(code)
    },
  }
  trie.free(t, Str.drop);
}
```

### `std/bloom.vow`

A set of texts that takes about 10 bits for each and is sometimes wrong. `false` means that a text was never added. `true` is wrong for the part of other texts that `new` was given.

| Function | What it does |
|---|---|
| `bloom.new(count, wrong)` | Empty, for `count` texts; `wrong` is 0.01 for one wrong `true` in a hundred. |
| `bloom.add(b, s)`, `bloom.has(b, s)` | |
| `bloom.of(bits, hashes, seed)` | One that was saved, from its fields `b.bits`, `b.hashes` and `b.seed`. The bits are the same on every machine. |
| `bloom.clone(b)`, `bloom.free(b)` | |

```vow
import "std/bloom.vow";

// prints: true false
proc main() {
  let b = bloom.add(bloom.new(1000, 0.01), "ann@example.org");
  print_line($"{bloom.has(b, "ann@example.org")} {bloom.has(b, "bob@example.org")}");
  bloom.free(b);
}
```

### `std/fuzzy.vow`

Texts that are nearly the same, and search with a few letters, as in the list of files of an editor. Characters are counted, not bytes.

| Function | What it does |
|---|---|
| `fuzzy.distance(a, b)`, `fuzzy.typos(a, b)` | How many characters to put in, take out or change; `typos` counts two neighbours in the wrong order once. |
| `fuzzy.likeness(a, b)` | 1 for the same texts, 0 for texts with nothing in common. |
| `fuzzy.closest(word, words)` | The place of the one that was probably meant, or `none` if all are too far away. |
| `fuzzy.find(query, s)` | `found(score, at)` with the places of the letters, for showing them, or `none`. |
| `fuzzy.rank(query, texts, most)` | The texts that fit best: `h.place` and `h.score`. |

`find` gives more for letters at the start of words and next to each other. Its places are those with the best score. A lower-case letter in the query also stands for the upper-case one.
`rank` looks through a million names in 0.1 s.

```vow
import "std/fuzzy.vow";

// prints: Did you mean install?
// prints: src/get_file.vow
proc main() {
  let names = vec.push(vec.push(vec.new(Str), "remove"), "install");
  match fuzzy.closest("isntall", names) {
    none => Unit.unit,
    some(i) => if i in 0..vec.len(names) { print_line($"Did you mean {names[i]}?") },
  }
  vec.free_all(names, Str.drop);
  let files = vec.push(vec.push(vec.new(Str), "src/budget_of.vow"), "src/get_file.vow");
  let hits = fuzzy.rank("getf", files, 1);
  for h in hits { if h.place in 0..vec.len(files) { print_line(files[h.place]) } }
  vec.drop(hits);
  vec.free_all(files, Str.drop);
}
```

