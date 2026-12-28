# vgrep

`vgrep [OPTION...] EXPRESSION [PATH...]` prints the lines that have a match, as `rg --sort path` does. The exit status is 0 if there
is one, 1 if there is none, and 2 after an error.

```
$ vgrep -n 'fn half\(' apps
$ vgrep -tc -g '!*.h' -w -C2 EXPORT_SYMBOL .
$ vgrep -o -r '$2 $1' '(\w+)=(\w+)' settings
$ tail -f log | vgrep -i error
```

A directory is searched with everything below it, on all processors. It leaves out hidden files, binary files, and what
`.gitignore`, `.ignore`, `.rgignore` and `.git/info/exclude` name. Without a path it reads what is piped into it, or searches the current
directory. A pipe is printed as it comes; a file of 8 MB or more is searched in pieces at the same time.

| | options |
|---|---|
| what to look for | `-e` and `-f` (also several), `-F`, `-i`, `-S`, `-s`, `-w`, `-x`, `-v`, `-m`, `-a`, `--binary` |
| what to print | `-n` `-N` `-H` `-I` `--heading` `--no-heading` `--column` `-b` `-o` `-r` `-A` `-B` `-C` `--context-separator` `--no-context-separator` `--passthru` `--vimgrep` `--json` `--trim` `-M` `--max-columns-preview` `-0` `--color` `-p` `--stats` |
| only names or numbers | `-l`, `--files-without-match`, `-c`, `--count-matches`, `--include-zero`, `-q`, `--files`, `--type-list` |
| where to look | `-g` `--iglob` `-t` `-T` `-.` `-L` `-d` `--max-filesize` `--ignore-file` `--no-ignore` `--no-ignore-vcs` `--no-ignore-dot` `--no-ignore-parent` `-u` `--sort path` `--sortr path` `--no-messages` |

On a screen it prints colours, headings and the numbers of lines, as ripgrep does.

## Different from ripgrep

- `\w`, `\d`, `\s` and `\b` are for ASCII; in ripgrep for all of Unicode. `(?u)` in the expression makes them those of all languages. `-i`, `-S`
  and `(?i)` are for the letters of all languages, except that `k` and `s` do not find the sign for Kelvin and the long `ſ`.
- `-w` is for the letters of all languages, as in ripgrep. Where the text is not all ASCII it costs more than in text that is: `-c -e 'мир|ёж'`
  on 26 MB of Russian, French and English words took 1.0 thousand million instructions, and 0.5 with words of ASCII only.
- The files always come in the order of their names, which in ripgrep takes `--sort path` and one processor.
- Not there: `-P`, `-U`, `-z`, `-E`, `--pre`, `--type-add`, `--colors`, `--hyperlink-format`, `-j`, and a configuration file. `taskset` keeps it to fewer processors.
- An option with a value can only come once, and of options that contradict each other the order does not count: `-N` wins over `-n`, `-s` over `-i`,
  `-x` over `-w`.
- More than 20 words, as `-F -f words` has them, are looked for by a method of their own, for any number of words. With an empty line among them they are
  one expression, which ends with "the expression is too large" from about 1,000 words on. Without `-F` they are words if none has a character that
  means something in an expression. With `-i` and a letter beyond ASCII among them they are one expression, too.
- With `-w` and `-x` and with several `-e` each expression has to be complete by itself: `a)|(b` is refused.
- An expression can have `(?i)`, `(?m)`, `(?s)`, but not `(?x)`, `(?U)` or `\pL`; these are refused with an error.
- Files in UTF-16 are taken for binary files. In a directory a file with a zero byte in its first 4 MB is left out;
  behind that, what was found before is printed with the warning of ripgrep. There the limit is 64 KB. With `-l` both stop at the first match.
- A rule in a `.gitignore` that is no glob counts nothing, without a message. Braces can be in each other, which ripgrep 14.1 refuses. A
  glob whose braces stand for more than a million characters, such as `{a,b}` 20 times, is refused, or counts nothing in a file.
- Rules are read from files of at most 16 MB. A `.gitignore` that is a pipe or a device has none; ripgrep waits for it.
- `core.excludesFile` of git is not read. A rule with a path in a `.gitignore` above the directory where the search
  begins holds there, as in git; in ripgrep 14.1 it does not.
- `\A` and `\z` are `^` and `$`. ripgrep 14.1 finds the same lines with them, but `-o`, `--column`, `--count-matches` and `-r` take them for the ends
  of the text there: `rg -o '\Ad'` prints `def`, `vgrep` prints `d`.
- `zz.*foo|fo+` finds all of `zz foo`, as in Perl; ripgrep 14.1 finds `foo`.

## Speed

Measured on 26 December 2026. `python3 apps/bench.py vgrep` makes the files and measures: the median time of 5 runs, taken in turns on a machine with 8 processors that was also busy
with other work, and the instructions of the program without those of the kernel. Times here differ by a third from one measurement to the next. ripgrep is 14.1.0; the output of `vgrep` was the same bytes as that of `rg --sort=path` in
every row.

A directory with 8,000 files, 35 MB, most of it C:

| | vgrep | rg --sort=path | rg | grep -rE |
|---|--:|--:|--:|--:|
| `mutex_lock_rcu`<br>a word that is nowhere | 556 ms<br>72 M | 311 ms<br>166 M | 354 ms<br>149 M | 254 ms<br>45 M |
| `kmalloc_wait`<br>one word | 648 ms<br>70 M | 796 ms<br>164 M | 341 ms<br>146 M | 423 ms<br>48 M |
| `-l mutex_lock`<br>names of files only | 262 ms<br>73 M | 674 ms<br>185 M | 483 ms<br>168 M | 267 ms<br>30 M |
| `-c return`<br>a frequent word, counted | 268 ms<br>197 M | 938 ms<br>271 M | 405 ms<br>255 M |  |
| `(?i)export_symbol`<br>small and capital letters | 267 ms<br>102 M | 561 ms<br>224 M | 253 ms<br>207 M | 345 ms<br>299 M |
| `[a-z]+_lock\(`<br>a word behind letters | 270 ms<br>203 M | 608 ms<br>288 M | 288 ms<br>267 M | 257 ms<br>472 M |
| `EXPORT_SYMBOL_GPL\|Copyright\|zone_queue`<br>one of three words | 238 ms<br>136 M | 476 ms<br>230 M | 336 ms<br>212 M | 355 ms<br>281 M |
| `struct\s+\w+_operations\s*\{`<br>words and classes | 434 ms<br>179 M | 801 ms<br>235 M | 361 ms<br>217 M | 319 ms<br>186 M |
| `0x[0-9a-f]{8}\b`<br>only two letters to look for | 568 ms<br>820 M | 862 ms<br>564 M | 588 ms<br>531 M | 1,473 ms<br>3,590 M |
| `[A-Z][a-z]+ [A-Z][a-z]+ <`<br>no word at all | 360 ms<br>110 M | 546 ms<br>212 M | 426 ms<br>194 M | 272 ms<br>200 M |

`vgrep` prints the files in order, which `rg` only does with `--sort=path`, and then with one thread. Against that it took less time in 9 of 10 rows,
and against `rg` without an order in 6 of 10. It took fewer instructions than both in 9 rows; `0x[0-9a-f]{8}\b`, where hardly a letter can be looked for,
takes half as many again. `grep` was faster in 5 of the 9 rows it can do; it reads no `.gitignore`.

One file of 28 MB:

| | vgrep | rg |
|---|--:|--:|
| `mutex_lock_rcu` | 344 ms<br>23 M | 153 ms<br>16 M |
| `kmalloc_wait` | 63 ms<br>21 M | 63 ms<br>14 M |
| `-c return` | 70 ms<br>120 M | 54 ms<br>80 M |
| `(?i)export_symbol` | 144 ms<br>39 M | 59 ms<br>46 M |
| `[a-z]+_lock\(` | 88 ms<br>117 M | 44 ms<br>79 M |
| `EXPORT_SYMBOL_GPL\|Copyright\|zone_queue` | 66 ms<br>65 M | 30 ms<br>46 M |
| `struct\s+\w+_operations\s*\{` | 141 ms<br>107 M | 57 ms<br>55 M |
| `0x[0-9a-f]{8}\b` | 207 ms<br>671 M | 223 ms<br>296 M |
| `[A-Z][a-z]+ [A-Z][a-z]+ <` | 82 ms<br>46 M | 62 ms<br>35 M |

ripgrep is faster here in 7 of 9 rows, with fewer instructions in 8. It maps the file and needs 33 MB of memory, `vgrep` reads it in parts and needs 4 to 12 MB.

The same file, and `-c -F -f words`. One in 50 is a word of the file, the others are such words backwards. Here the cycles of the program stand below the time:

| | vgrep | rg | grep |
|---|--:|--:|--:|
| 100 words | 73 ms<br>637 M | 116 ms<br>377 M | 449 ms<br>1,630 M |
| 1,000 words | 96 ms<br>852 M | 123 ms<br>393 M | 515 ms<br>1,901 M |
| 10,000 words | 209 ms<br>1,788 M | 446 ms<br>1,579 M | 575 ms<br>2,053 M |

`vgrep` is faster because it uses all processors for one large file; its cycles are 1.1 to 2.2 times those of `rg`. A text that is made against this method is slow: 5 MB of the letter `a`
and 31 words of 1,000 letters `a` and another end took 11 s, and `rg` 0.04 s.
