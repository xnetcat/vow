### The standard library

- `std/zone.vow`: time zones by name, from the files of the system, and from a table of 13 kB in the compiler where there are none. Hours that come twice or never are told apart.
- `std/dates.vow`: formats of dates (`%d.%m.%Y %H:%M`) for writing and reading, spans of months and days, durations such as `1h30m`, and weeks of ISO 8601.
- `std/cron.vow`: when `30 2 * * MON-FRI` is due next, also in nights when clocks change.
- `std/unicode.vow`: letters, digits and case of all scripts, normal forms, words, what a reader sees as one character, and the columns of a terminal.
