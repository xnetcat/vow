# vgrep and vjq

Two programs that show [vectors in a program](../../docs/VECTORS.md#vectors-that-a-program-names) at work: a `grep` like ripgrep and a
`jq`. Each has a part of what its example has, and in that part prints the same bytes. The cases in
[`crates/cli/tests/tools`](../../crates/cli/tests/tools) hold what ripgrep 14.1 and jq 1.7 printed; `crates/cli/tests/tools.rs` compares.

```sh
vow build examples/tools/vgrep/vgrep.vow -o vgrep
vow build examples/tools/vjq/vjq.vow -o vjq
./vgrep -n '[a-z]+_lock\(' /usr/src
./vgrep --json 'todo' . | ./vjq -r 'select(.type == "match") | .data.path.text'
```

Both also run as a WebAssembly module under Node (`--target wasm`), and build for ARM64.

## vgrep

`vgrep [-n] [-i] [-l | -c | --json] [-A N] [-B N] [-C N] EXPRESSION [PATH...]` prints what `rg --sort path` prints with these options, with
the same exit status: 0 if a line matches, 1 if none does, 2 after an error. It leaves out hidden files, binary files and what
`.gitignore`, `.ignore`, `.rgignore` and `.git/info/exclude` name, and searches on all processors.

What is different from ripgrep:

- `\w`, `\d`, `\s`, `\b` and `-i` are for ASCII; in ripgrep for all of Unicode.
- Files in UTF-16 are taken for binary files. A file with a zero byte anywhere is one; ripgrep prints the matches that it finds before it
  comes to the zero.
- A file is read as a whole, so it has to fit into the memory, and nothing is printed from a pipe before it ends.
- The files always come in the order of their names, and the output of all files is held back until it is their turn.
- `core.excludesFile` of git is not read. A rule with a path in a `.gitignore` above the directory where the search
  begins holds there, as in git; in ripgrep 14.1 it does not.

## vjq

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

## Against ripgrep and jq

[`bench/tools/README.md`](../../bench/tools/README.md) has the tables. In short, in cycles of all threads:

- **A directory** (the headers of Linux, 16,000 files, 70 MB): vgrep takes 0.5 to 0.9 of the cycles of ripgrep in the program, and
  fewer in the kernel. In time ripgrep is mostly ahead, but not of vgrep when it has to sort its output, too.
- **One file of 57 MB:** vgrep takes 0.4 to 0.9 of the cycles where the expression has a word, and more than ripgrep where it has none
  (1.9 times), where the word is on many lines (1.6), or has only two letters (1.7).
- **JSON of 100 MB:** vjq takes 0.13 to 0.19 of the cycles of jq and a quarter to an eighth of its time, on all processors where the
  values stand on lines. For these jq needs 3 MB of memory and vjq the size of the file; for one large list vjq needs less.
