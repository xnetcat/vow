# vjq

`vjq [OPTION...] FILTER [FILE...]` picks, changes and prints values of JSON with the language of `jq`.

```
$ vjq -r '.[] | select(.stars > 100) | "\(.name): \(.stars)"' repos.json
$ vjq '.dependencies |= with_entries(select(.key | startswith("std/")))' package.json
$ vjq -n 'reduce inputs as $r ({}; .[$r.type] += 1)' events.json
$ vjq -r '.rows[] | [.id, .name, .price] | @csv' orders.json
```

| | |
|---|---|
| paths | `.` `..` `.name` `."name"` `.[f]` `.[f:g]` `.[]` `f?` `path paths getpath setpath delpaths del pick to_entries from_entries with_entries` |
| putting together | `f \| g` `f, g` `[f]` `{name: f, name, $x, (f): g}` `"text \(f)"` `f as [$a, {b: $c}] ?// $a \| g` |
| operators | `+ - * / %` `== != < <= > >=` `and or not` `//` `= \|= += -= *= /= %= //=` |
| control | `if elif else end` `try catch` `error` `reduce` `foreach` `label` `break` `def` `limit first last nth until while repeat recurse range isempty input inputs halt halt_error` |
| lists and objects | `length keys values map map_values add any all min max sort group_by unique (.._by) flatten reverse has in contains inside index indices transpose combinations walk bsearch IN INDEX JOIN tostream fromstream truncate_stream` |
| text | `split join test match capture scan splits sub gsub ltrimstr rtrimstr trim startswith endswith ascii_downcase ascii_upcase explode implode tojson fromjson tostring tonumber` |
| formats | `@text @json @csv @tsv @html @uri @sh @base64 @base64d`, also in front of a string |
| dates | `now todate fromdate gmtime mktime strftime strptime` |
| numbers | `floor ceil round trunc sqrt cbrt pow exp exp2 exp10 log log2 log10 sin cos tan asin acos atan atan2 sinh cosh tanh fmin fmax fmod hypot ldexp frexp modf ..` |
| the rest | `type env $ENV $ARGS $__loc__ input_filename input_line_number debug stderr` |

The options are those of jq: `-n -s -R -r -j --raw-output0 -a -c --tab --indent -S -C -M --unbuffered -f -e --arg --argjson --slurpfile --rawfile --args --jsonargs`.
On a screen it prints in the colours of jq, unless `NO_COLOR` is set.

Results, most messages of errors and the exit status are those of jq (package 1.7.1-3ubuntu0.24.04.4): 900 command lines are compared byte for byte. A number that
is only passed on or compared keeps all its digits. A filter that is wrong stops vjq before anything is read, with the status 3 and the
place: ``vjq: error in the filter at byte 4: `foo/0` is not in vjq``.

## Different from jq

- Not there: `import` and `include`, `localtime` and `strflocaltime`, `gamma` and the Bessel functions, `fma`, `asinh acosh atanh expm1 log1p`, SQL-like functions, `--stream`
  and `--seq`. `?//` cannot stand in `reduce` and `foreach`.
- Expressions are those of [`std/regex.vow`](../../docs/LIBRARY.md#stdregexvow): no `(?=..)`, no `\1`, and `\w`, `\d` and the flag `i` are for ASCII. A search takes linear time.
  The flag `l` is refused. `$` is the end of the text and nothing else; in jq also the place before a line feed there, and `\Z` is not there.
- A repeat of what can match nothing: for `"ab"`, `(a*)*b` has `a` in its group, and in jq the empty text behind it. With the flag `n`, `(|a)+` matches `aa` in `"aab"` as one, and in jq as two.
- A group that took no part in a match is `null`. In jq 1.7 it is `""` when the whole match is empty.
- `1 | repeat(. * 2)` gives 1, 2, 4, 8, .. as the manual has it; the package of Ubuntu gives 2, 2, 2, ..
- A text has to be JSON as RFC 8259 has it. jq also takes `nan`, `01`, `.5`, `5.` and `+1`. What is wrong with a text is said in other words, with the line and the column.
- `index`, `rindex` and `indices` of a text count characters, as jq 1.8 does; jq 1.7 counts bytes.
- Values can be 10,000 deep, in jq 256. Parentheses, brackets and functions of a filter can be 256 deep. A function that calls itself can do so some 1,000 times before its first call has ended, in jq some 100,000 times;
  beyond that an error says so. A call at the end of a function does not count. In a module (`--target wasm`) it is as deep as the stack of the engine goes.
- `reduce` and `foreach` with several values at the start, as in `reduce .[] as $x (0, 10; . + $x)`, go through the input for each of them. jq 1.7 has lost it after the first: `Cannot iterate over null`.
- Each file is read on its own; jq puts them together, so that `1` at the end of one and `2` in the next are `12`.
- A number with more than 17 digits is rounded once when something is calculated with it; jq rounds two times and is sometimes one unit off.
- What a filter changes is copied, except for the state of a `reduce` that adds to it or sets a member. So `fromstream` of a value with 200,000 members, or a `reduce` that deletes from an object as large
  as that, takes minutes where jq needs seconds.
- A file and its results are in memory, up to about four times the size of the file. So `tail -f log | vjq .` prints nothing before the end.

If the values stand on lines of their own, a text is read on all processors, in pieces of whole lines; not with `input` and `inputs`, `-n`, `-s`, `-R` or `-e`.

## How it runs

A value is one number: what it is, and where it stands in the text that was read or in a memory that only grows and is cut off after each
result. So a filter that only picks copies nothing. A filter with one result is called like a function. One with many hands each result
to what waits for it before it makes the next, so `first(range(1; infinite))` ends and `.[] | f` keeps nothing. The state of a `reduce` is
changed where it stands when nothing else can see it, and names in a large object are found in a table.

## Speed

Measured on 26 December 2026. `python3 apps/bench.py vjq` makes 30 MB of JSON, records with 20 members, and measures: the median time of 3 runs, taken in turns on a machine with 8 processors
that was also busy with other work, the instructions without those of the kernel, and the most memory. `lines` has a record on each line, `list` has all in one
array. The output was the same bytes in every row. jq uses one processor; vjq uses all of them for `lines`, except in the row with `inputs`.

| | vjq | jq | |
|---|--:|--:|--:|
| lines: `-c .`<br>read and written | 282 ms<br>1,332 M<br>77 MB | 2,004 ms<br>10,354 M<br>4 MB | 7.1 times |
| lines: `-r .actor.login`<br>one member | 78 ms<br>926 M<br>31 MB | 910 ms<br>4,718 M<br>3 MB | 11.7 times |
| lines: `-c select(.score > 50) \| {id, title}`<br>some records | 177 ms<br>1,093 M<br>32 MB | 1,040 ms<br>5,095 M<br>4 MB | 5.9 times |
| lines: `-r select(.tags \| contains(["story"])) \| .title \| ascii_upcase`<br>a test on a list | 143 ms<br>1,121 M<br>30 MB | 968 ms<br>5,239 M<br>4 MB | 6.8 times |
| lines: `-r "\(.id): \(.title \| gsub("[aeiou]"; "*"))"`<br>text put together, and replaced | 525 ms<br>5,142 M<br>36 MB | 17,489 ms<br>65,022 M<br>4 MB | 33.3 times |
| lines: `-c .stats.stars += 1 \| del(.tags)`<br>changed | 238 ms<br>2,253 M<br>65 MB | 2,739 ms<br>13,373 M<br>3 MB | 11.5 times |
| lines: `-n -c reduce inputs as $r ({}; .[$r.type] += 1)`<br>counted by a name | 257 ms<br>1,023 M<br>70 MB | 1,396 ms<br>6,938 M<br>3 MB | 5.4 times |
| list: `.`<br>read and written, pretty-printed | 565 ms<br>1,681 M<br>82 MB | 2,584 ms<br>9,890 M<br>179 MB | 4.6 times |
| list: `map(select(.public)) \| length`<br>counted | 355 ms<br>1,272 M<br>55 MB | 1,891 ms<br>4,919 M<br>167 MB | 5.3 times |
| list: `-c group_by(.type) \| map({type: .[0].type, stars: map(.stats.stars) \| add})`<br>grouped and added | 494 ms<br>1,499 M<br>56 MB | 2,139 ms<br>5,863 M<br>172 MB | 4.3 times |
| list: `-c sort_by(.created_at) \| .[-3:] \| map(.id)`<br>sorted by a text | 405 ms<br>1,336 M<br>58 MB | 1,983 ms<br>5,530 M<br>172 MB | 4.9 times |
