# Vow in an editor

`vow lsp` is a language server for every editor that speaks LSP. Put `vow` in your `PATH` and set the editor up as below.

## VS Code

From a clone, link the extension into the folder of extensions and restart VS Code:

```sh
ln -s "$PWD/editors/vscode" ~/.vscode/extensions/xnetcat.vow-0.3.1
```

Set `vow.path` if `vow` is not in the `PATH` of VS Code; a workspace that you do not trust cannot set it. "Vow: Restart the language server" is a
command, and the output channel "Vow" has what went wrong. `vow.lint` and `vow.hints` are the [options](#options) below. Buttons above tests, benchmarks and `main` run
them in a terminal. To apply the fixes of `vow lint` when you save:

```json
{ "editor.codeActionsOnSave": { "source.fixAll.vow": "explicit" } }
```

## Neovim

Version 0.11 or newer, in `init.lua`:

```lua
vim.filetype.add({ extension = { vow = "vow" } })
vim.lsp.config("vow", { cmd = { "vow", "lsp" }, filetypes = { "vow" }, root_markers = { "vow.pkg", ".git" } })
vim.lsp.enable("vow")
```

`K` is hover, `grn` rename, `grr` references, `gra` code actions, `CTRL-]` definition. Completion while typing and formatting when saving
have to be turned on, and inlay hints with `vim.lsp.inlay_hint.enable(true)`:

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

Run "zed: install dev extension" and choose `editors/zed` of a clone. Zed builds it, for which it needs Rust from rustup. In `settings.json`, the first line
turns the colours on, and the second is for a `vow` that is not in the `PATH`:

```json
{
  "languages": { "Vow": { "semantic_tokens": "full" } },
  "lsp": { "vow": { "binary": { "path": "/path/to/vow" } } }
}
```

## Other editors

Start `vow lsp` for files that end in `.vow`. It speaks over standard input and output, and needs no options. Positions are in UTF-8, UTF-16 or UTF-32, whichever the
client offers.

## What it does

| | |
|---|---|
| Diagnostics | those of `vow check` while you type, also when another declaration is unfinished |
| Hover | type, declaration and comment of a name; for `?` and a failed `auto` the goal and what is in scope |
| Definition, references | in the program, the workspace, packages and the library, which opens as a copy in `~/.cache/vow/library`. What a `derive` made is at its word behind the type |
| Symbols | of the file and the workspace |
| Completion | names, members after `std.`, fields after `x.`, the constructors that a `match` lacks, the words of `derive (`, also those of imported files |
| Signature help | for functions, constructors and variables that are functions |
| Rename | in all files; see below |
| Formatting | as `vow fmt` |
| Semantic tokens | types, constructors, functions, parameters, variables and fields told apart |
| Code actions | add the missing arms of a `match`, import the module that has a name, write what the message of an error says, apply the fix of a finding of `vow lint`. `source.fixAll.vow` applies all of them in the file |
| Lint | what `vow lint` finds, as warnings with the name of the rule, a while after a file was opened or saved. They go away with the next change |
| Inlay hints | the types that nobody wrote: of a `let`, of the `x` in `for x in v`, of the variables of a pattern and of the parameters of a lambda. A name that takes the rest of a `match` (`other => ..`) has none. With `"hints": "all"` also the arguments that a call leaves out (`_` for one that has no name there) |
| Code lenses | "Run", "Run test" and "Run benchmark" above `main`, a test and a `bench` block, for clients that have the commands (below) |

A file is checked as by `vow check FILE`. The files of a workspace are the regular files in it that end in `.vow`.

**Rename** takes along what belongs to a declaration by its name: the functions that `derive` writes (`T.free`), the laws that `auto` finds
(`f_nonneg`), and the operations of a service with those of the modules that provide it. Every file must mean the same afterwards. If one would not, nothing
is renamed, and the message says why: the new name is taken, somebody outside knows the old one (`main`, a test, an `export`), or a file
that has it does not load. What a `derive` makes of the names changes with them: the texts of `derive (show, json)`, the names of the options of `derive (cli)` and of
the columns of `derive (row)`, and whatever a `derive` of your own reads. So after such a rename an old command line, table or JSON text may no longer fit, and nothing says so.

## Options

In `initializationOptions` of the request `initialize`:

| | |
|---|---|
| `"lint": false` | nothing of `vow lint` |
| `"hints": "all"` | inlay hints for arguments, too |
| `"commands": true` | the client has the commands `vow.run`, `vow.test` and `vow.bench`, and gets code lenses. Each has one argument, `{"file": PATH, "name": NAME}`: `vow.test` is `vow test PATH --filter NAME --exact`, `vow.bench` the same with `vow bench`, and `vow.run` has no name |

## How long things take

Measured on 25 December 2026 in `std/tls.vow`, then 2,740 lines and 30 files with what it imports, on a busy machine with twelve
threads, in milliseconds. The server checks again only what changed and what is built on it. The comparison of the
bodies with the text ([`LANGUAGE.md` 9.6](LANGUAGE.md#96-checking-and-trust)) waits until nothing has come in for 300 ms.

| | Median | Nine of ten below |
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

A keystroke takes longer in a declaration that is slow to check: 90 ms for `tls.seal`, half a second for `rsa.secret`, then the slowest in the library. The
first search for a name that most programs of a workspace have, such as a constructor `error`, takes some seconds for sixty programs. To measure
again: `cargo test --release -p vow-cli --test lsp -- --ignored --nocapture latency`.
