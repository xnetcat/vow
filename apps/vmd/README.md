# vmd

`vmd [OPTION]... [FILE]...` shows Markdown in a terminal, and `vmd --html` turns it into HTML. Without a file it reads the input.

```console
$ vmd -w 44 notes.md
Tea
━━━

• hot water
• leaves (https://example.org/leaves)

Kind  │ Minutes
──────┼────────
green │       2
$ vmd --html notes.md > notes.html
$ vmd --page README.md > page.html
```

It reads what GitHub does: CommonMark 0.31 with tables, `~~text~~`, tasks and bare addresses; `--commonmark` leaves these out. `vmd --headings` prints the
headings with their anchors.

In the terminal, lines are broken between words, tables and lists too, after `-w N` columns, or as many as `COLUMNS` says, or 80. Addresses stand behind their texts. There
are colours if the output is a terminal, and `NO_COLOR` is not set; `--color=always` prints them into a pipe. Control characters in a document are printed as pictures (`␛`), so a file cannot move the
cursor, change the title of the window or hide a line.

`--html` writes HTML in the document as text, and leaves out addresses that are not `http`, `https`, `mailto`, `tel` or relative. A picture may also stand in the document itself (`data:image/..`), so the result is safe for a text from anybody. `--raw` keeps
both. `--page` adds a head with the first heading as title and a small style.

What is missing: the width of the terminal itself is not asked for (`COLUMNS` has to be exported), code has one colour, and there are no footnotes, no `[!NOTE]`, and no pager.
`--html --raw --commonmark` gives the bytes of `markdown-it` 3.0 but for two things: a last line in a block of HTML or an open code block gets its line end, and addresses with `javascript:`
stay.

## Speed

Measured on 26 December 2026. `python3 apps/bench.py --runs 2 --size 4 vmd` prints these tables: medians of two runs on a virtual machine with much other work on it, so the
instructions say more than the times. Pandoc writes other HTML than the other two; that of markdown-it differs from that of vmd by the `id` of each heading.

### A document of 1.2 MB

| | | time | instructions | cycles | kernel | memory | output |
|---|---|--:|--:|--:|--:|--:|---|
| to HTML | vmd | 380 ms | 107 M | 87 M | 45 M | 11 MB | **not the same** |
|  | pandoc | 36,962 ms | 15,261 M | 14,414 M | 1,716 M | 285 MB | 1,567,846 bytes |
|  | markdown-it | 4,058 ms | 5,040 M | 3,350 M | 471 M | 62 MB | **not the same** |
| for a terminal | vmd | 576 ms | 952 M | 471 M | 60 M | 11 MB | 1,734,847 bytes |
