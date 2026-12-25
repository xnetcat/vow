# Dates, languages, formats and numbers

Modules for data that comes from outside or goes there. [`LIBRARY.md`](LIBRARY.md) has the containers, plain text and the other modules. The examples are checked by
`crates/cli/tests/guide.rs`; what each module is tested against stands in its first lines.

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
compiler (13 kB, time zone database 2026f). They are right from `z.since` on, in seconds since 1970; for a moment before that they say what would hold if the rules had always
been the same.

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
| `dates.duration_text(ns)`, `dates.parse_duration(s)` | Nanoseconds as settings write them: `1h30m`, `250ms`. |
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
