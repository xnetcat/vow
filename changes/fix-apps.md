### The compiler and the tools

- `vjq`: `nth(n; f)` gives nothing when `f` ends before that place; it gave the last value. `limit` and `nth` with a number that is no whole one do as jq does. The flags `x` and `s` keep
  matches of nothing, and `n` goes on to the next match that has something in it. A time beyond what a calendar has is an error. `abs` gives back what is no number.
- `vawk`: a field that is only read, or in which `sub` and `gsub` find nothing, leaves the line as it was. `$0` after a change of a field, and the keys of `for (k in a)`, are texts in a comparison.
  New are `and`, `or`, `xor`, `lshift`, `rshift`, `compl` and `strtonum`, and `getline` puts a line into a field that is not there yet.
- `vsed`: a `*` behind `\<`, `\>`, `\b`, `\B`, `` \` `` or `\'` is a character, and so is a `^`.
- `vdiff`: `-T`, `-t`, `-e`, `-y`, `-s`, `-a` and `--label` together print what GNU diff prints.
- `vtoml`: `set`, `del` and `fmt` refuse what is no regular file, and `fmt` settles in one pass in files with CRLF.
- `vgrep -i` finds letters beyond ASCII in both sizes.
- Messages of all tools show names, options and other words of the command line without what a terminal would obey, and names that a tool adds to its output on a terminal, too,
  also on the console of Windows.
- `vjq`: `todate`, `strftime` and `gmtime` of a time before 1970 with a fraction give what jq gives. `vawk`: `gensub` with a number counts empty matches as gawk does, and the place of
  `getline a[NR]` and `getline $NR` is that from before the line is read.
- Four of the tools are compared with jq, gawk, GNU sed and GNU diff on random work in each run of the tests.

### The standard library

- `std/args`: its messages show bytes that are no UTF-8, and U+0080 to U+009F, as `?`.
- `regex.compile_some`: an expression without its empty matches. `regex.compile_letters`: without regard to case for more letters than those of ASCII.
