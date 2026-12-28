### The standard library

- `std/calendar.vow`, `std/dates.vow`, `std/zone.vow`, `std/cron.vow`, `std/rrule.vow`: a day, a time, a count or an offset at the end
  of its type no longer stops the program. What does not fit into an `i64` is the first or the last number that does, as with
  `time.after`. Days, dates, weekdays, weeks and what a rule of a zone says are right for every number.
- `dates.span_text` writes a span whose nanoseconds are a second or more, or have another sign than its seconds: 5 seconds and
  -300,000,000 nanoseconds are `PT4.7S`.
- `cron.is_due` is `false` at an hour or a minute that no clock shows; it took them modulo 64 and could say `true`.
- `regex.find_after`, `regex.captures`, `regex.each_after` and `regex.each_groups`: a start before the text is its beginning (it found
  nothing), and a start or a next place far behind it finds nothing without stopping the program. `regex.group` of a group that there is
  not is empty for every number.
- `text.nth`, `csv.field`, `csv.is` and `cbor.next` answer for every index.
- `blake3.finish` and `blake3.derive` with a length that there is no room for end the program with `out of memory`; beyond 2^60 they
  gave an empty text.
- `rational.pow` with the exponent -2^63 gives 1 for 1 and -1 (it gave `none`).
- `decimal.compare`, `decimal.eq` and a `decimal.div` whose quotient is far below the last digit no longer calculate the power of ten
  between two scales, which could take minutes and much memory.
- `std/ui`: `layout.px`, shares of the parent, the shapes, distances, blurs and percentages of `paint.box`, `paint.border`,
  `paint.shadow` and `paint.stamp`, and the times of `std/ui/motion.vow` can be any number.
- `http.serve` and its relatives start at most 1024 threads; with far more they answered nobody or the program ended.
- The comments of `chan.new` and of `order` and `docs/THREADS.md` say that the memory of all places of a channel is taken at once.

### What has to be changed in a program from 0.2.0, 0.2.1 or 0.2.2

- A program that relied on `regex.find_after(r, s, from)` to find nothing for a `from` below 0 tests `from` itself.

### The compiler and the tools

- A build for x86-64 could end with an internal error (E3999) where the optimiser, after copying the end of a loop, left a choice between
  two constants, as `good && same` can become.
