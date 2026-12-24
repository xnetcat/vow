# Vow in an editor

`vow lsp` is the language server: any editor that speaks LSP can use it. Put `vow` in your `PATH`
and set the editor up as below.

| | |
|---|---|
| Diagnostics | while you type, from the texts in the editor: those of `vow check`, and with an unfinished declaration also those of the others |
| Hover | the type, with conditions as they are written (`0 <= i`, not `Eq(Bool, 0 <= i, true)`); for a name its declaration and comment; for `?` and a failed `auto` the goal and what is in scope: the variables that the program can name, and as `fact:` what is proved without a name |
| Go to definition, references | in all files of the program and the workspace, packages and the library. A function that `derive` writes is at its word in the clause. When the program of a file that has the name does not load (an unfinished `import`, no `vow.lock`), its references are not known, and the editor shows a message with the file |
| Symbols | of the file and the workspace |
| Completion | names in scope, members after `std.`, fields after `x.`, in a `match` the constructors that have no arm yet, and after `derive (` the words that are not there yet |
| Signature help | for functions, constructors and variables that are functions |
| Rename | variables, fields, constructors and declarations in all files; see below |
| Formatting | as `vow fmt` |
| Semantic tokens | types, constructors, functions, parameters, variables and fields told apart |
| Code actions | add the missing arms of a `match`, import the module that has a name, write what the message of an error says |

**Rename.** What belongs to a declaration by its name is renamed with it: the functions that `derive`
writes for a type or that are written for it by hand (`T.free`), the laws of a function that `auto`
finds by their names (`f_nonneg`), and the operations of the service with those of the module in
`provide S = m`. Every file that has one of the names, edited or not, must mean the same afterwards. If one
would not, nothing is renamed and the message says why:

- the new name is taken, or means something else somewhere;
- `?`, `auto`, `derive` or `provide` would find another function, or none, and so do something else;
- somebody outside knows the name: `main`, a test, an `export`, the first part of the names of a package;
- the program of a file that has the name does not load.

The functions of `derive (show, json)` print the names of constructors and fields, so what they print
changes with these.

A file is checked as `vow check FILE` checks it, so a module that only makes sense in a program
shows the same errors as there. Files on disk are read when no editor has them open. The files of a
workspace are the regular files in it that end in `.vow`: not a device, nor a link that leads out of
it. Definitions in the library open as a copy in `~/.cache/vow/library`.

## VS Code

From a clone, link the extension into the extensions folder and restart VS Code:

```sh
ln -s "$PWD/editors/vscode" ~/.vscode/extensions/xnetcat.vow-0.1.0
```

If `vow` is not in the `PATH` of VS Code, set `vow.path`. A workspace that you do not trust cannot
set it. The command "Vow: Restart the language server" does that; the output channel "Vow" has
what went wrong.

## Neovim

Version 0.11 or newer, in `init.lua`:

```lua
vim.filetype.add({ extension = { vow = "vow" } })
vim.lsp.config("vow", { cmd = { "vow", "lsp" }, filetypes = { "vow" }, root_markers = { "vow.pkg", ".git" } })
vim.lsp.enable("vow")
```

Neovim has keys for most of it: `K` hover, `grn` rename, `grr` references, `gra` code actions,
`CTRL-]` definition. Completion while typing and formatting when saving have to be turned on:

```lua
vim.api.nvim_create_autocmd("LspAttach", {
  callback = function(event)
    vim.lsp.completion.enable(true, event.data.client_id, event.buf, { autotrigger = true })
    vim.api.nvim_create_autocmd("BufWritePre", {
      buffer = event.buf,
      callback = function() vim.lsp.buf.format() end,
    })
  end,
})
```

## Helix

In `~/.config/helix/languages.toml`:

```toml
[language-server.vow]
command = "vow"
args = ["lsp"]

[[language]]
name = "vow"
scope = "source.vow"
file-types = ["vow"]
roots = ["vow.pkg"]
comment-token = "//"
indent = { tab-width = 2, unit = "  " }
language-servers = ["vow"]
auto-format = true
```

Helix takes its colours from a Tree-sitter grammar, and there is none for Vow yet.

## Zed

Zed starts language servers only from extensions. Run "zed: install dev extension" and choose
`editors/zed` of a clone; Zed builds it, for which it needs Rust from rustup. The colours come from
the server, in `settings.json`:

```json
{
  "languages": { "Vow": { "semantic_tokens": "full" } },
  "lsp": { "vow": { "binary": { "path": "/path/to/vow" } } }
}
```

The second line is needed only when `vow` is not in the `PATH`.

## Other editors

Start `vow lsp` for files that end in `.vow`; it speaks over standard input and output and needs no
options. Positions are in UTF-8, UTF-16 or UTF-32, whichever the client offers. The first workspace
folder says where the cache of checked declarations is, and in which files references and names to
import are looked for.

## How long things take

The server checks again only what changed and what is built on it. In `std/tls.vow`, the largest
module of the library (2,740 lines, 30 files with what it imports), on a busy machine with twelve
threads, in milliseconds:

| | median | nine of ten below |
|---|---|---|
| Open, nothing checked before | 1,700 to 3,000 | |
| Open, checked before | 300 to 500 | |
| Keystroke, until the diagnostics are there | 50 to 70 | 100 to 200 |
| Completion right after a keystroke | 25 | 60 to 125 |
| Hover right after a keystroke | 25 | 100 |
| Hover, completion, signature help, definition | below 15 | 60 |
| References in the workspace | 25 | 110 |
| Rename in `examples/` | 2 to 65, in `webapp` 350 | 200, in `webapp` 1,200 |
| Formatting | 300 | 500 |

A keystroke takes longer than 100 ms when the declaration itself is slow to check (`tls.seal` alone
takes 90 ms, the slowest in the library, `rsa.secret`, half a second), or when many others compute
with it. A name that most programs of the workspace have, such as a constructor `error`, needs the
types of all of them: the first search takes some seconds for sixty programs, the next ones half a
second. A rename that changes what `?`, `auto` or a `provide` finds by its name checks every program that
has the name twice, which takes as long as `vow check` of them. To measure again, but for the rename:
`cargo test --release -p vow-cli --test lsp -- --ignored --nocapture latency`.
