# vjq

`vjq [-r] [-c] FILTER [FILE...]` has this part of the language of jq:

| | |
|---|---|
| paths | `.` `.name` `."name"` `.[f]` `.[f:g]` `.[]` `f?` |
| putting together | `f \| g` `f, g` `(f)` `[f]` `{name: f, name, "name": f, (f): g}` `"text \(f)"` |
| operators | `+ - * / %` `== != < <= > >=` `and or` `//` |
| functions | `empty not length type values keys keys_unsorted has contains to_entries from_entries with_entries map select add first last min max min_by max_by sort sort_by group_by unique unique_by reverse tostring tonumber tojson ascii_downcase ascii_upcase startswith endswith ltrimstr rtrimstr split join` |

Everything else is refused by its name before anything is read, with the status 3: ``vjq: error in the filter at byte 0: `reduce` is not in vjq``.
Results, messages of errors and the exit status are those of jq (package 1.7.1-3ubuntu0.24.04.4). A number that is only passed on or compared keeps all its digits.

What is different from jq:

- A text has to be JSON as RFC 8259 has it. jq also takes `nan`, `01`, `.5`, `5.` and `+1`. What is wrong with a text is said in other words, with the line and the column.
- Values can be 10,000 deep, in jq 256.
- Each file is read on its own; jq puts them together, so that `1` at the end of one and `2` in the next are `12`.
- A number with more than 17 digits is rounded once when something is calculated with it; jq rounds two times and is sometimes one unit off.
- `.[[1]]`, `.5` and `1.` in a filter are errors, and a filter that begins with `-` has to come after `--`.
- `{a: length?}` is read; jq 1.7 wants brackets, `{a: (length?)}`.
- `tonumber` takes what is a number in JSON, and says what is wrong in other words.
- A file and its results are in memory, up to about four times the size of the file.

If the values stand on lines of their own, a text is read on all processors, in pieces of whole lines.
