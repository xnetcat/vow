# Install

Vow is one program, `vow`, with the standard library in it.

## Linux and macOS

```sh
curl -fsSL https://raw.githubusercontent.com/xnetcat/vow/main/install.sh | sh
vow --version
```

This puts `vow` into `~/.local/bin`, after comparing its SHA-256 with that of the release, and needs no `sudo`. If the directory is not in your
`PATH`, it says so. The [script](../../install.sh) is short; read it first if you like. It takes three variables:

| Variable | |
|---|---|
| `VOW_VERSION` | a tag such as `v0.1.0`; without it the latest release |
| `VOW_INSTALL_DIR` | another directory than `~/.local/bin` |
| `VOW_BASE_URL` | another place that has the archive and `SHA256SUMS` |

| System | |
|---|---|
| Linux on x86-64 and ARM64 | everything works |
| macOS on ARM64 | everything works |
| macOS on x86-64 | checks programs and builds for all targets; `vow run` and `vow test` do not work, because there is no native target |
| Windows | there is no release. Linux programs run there in WSL, which nobody has tried with Vow |

## From source

With Rust 1.100. There are no dependencies to download.

```sh
git clone https://github.com/xnetcat/vow
cd vow
cargo install --path crates/cli
```

The tests of pages and of WebAssembly need Node; writing Vow does not.

## Editors and agents

`vow lsp` is a language server. [Editors](../../docs/EDITORS.md) says how VS Code, Neovim, Helix and others use it. If you work with a coding agent, read
[Setting up an agent](../../docs/AGENT_SETUP.md): the guide it needs is in `vow` already.

## A newer version, and removing it

The same command again brings the latest release. To remove Vow:

```sh
rm ~/.local/bin/vow
rm -rf ~/.cache/vow
```

`~/.cache/vow` has packages that were fetched and a copy of the library for editors. The directory `.vow-cache` beside your programs has what was
checked already; you can delete it at any time, and the next check takes a little longer.

Next: [A first program](first.md).
