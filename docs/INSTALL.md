# Install

Vow is one program, `vow`: checker, compiler, formatter, tests and packages, with the standard library in it. It needs no other
compiler and no linker. To try it without installing anything, use the [playground](https://xnetcat.github.io/vow/play/).

## Linux and macOS

```sh
curl -fsSL https://raw.githubusercontent.com/xnetcat/vow/main/install.sh | sh
```

This downloads the latest release for your system, compares its SHA-256 with the one in the release, and puts `vow` into
`~/.local/bin`. It never asks for `sudo`. Then see whether your terminal finds it:

```sh
vow --version
```

If it says that there is no such command, `~/.local/bin` is not in your `PATH`; the last line of the installation says so, too. Add it
in the settings of your shell, for example in `~/.bashrc` or `~/.zshrc`, and open a new terminal:

```sh
export PATH="$HOME/.local/bin:$PATH"
```

The [script](../install.sh) is short, if you want to read it first. Three variables change what it does:

| Variable | |
|---|---|
| `VOW_VERSION` | installs this release, such as `v0.1.0`, and not the latest one |
| `VOW_INSTALL_DIR` | puts `vow` into this directory |
| `VOW_BASE_URL` | takes the archive and `SHA256SUMS` from this address |

They have to be there for `sh`, behind the `|`: `curl .. | VOW_VERSION=v0.1.0 sh`.

## Which systems

| System | Archive in the release | |
|---|---|---|
| Linux on x86-64 | `vow-x86_64-unknown-linux-musl.tar.gz` | everything works, on any distribution |
| Linux on ARM64 | `vow-aarch64-unknown-linux-musl.tar.gz` | everything works |
| macOS on Apple processors | `vow-aarch64-apple-darwin.tar.gz` | everything works, from macOS 11 |
| macOS on Intel processors | `vow-x86_64-apple-darwin.tar.gz` | checks programs and builds them for other systems. `vow run` and `vow test` do not work there |
| Windows | none | Linux programs run in WSL, but nobody has tried it with Vow |

An archive holds `vow` and the licence. Without the script it goes like this:

```sh
curl -fsSLO https://github.com/xnetcat/vow/releases/latest/download/vow-x86_64-unknown-linux-musl.tar.gz
curl -fsSLO https://github.com/xnetcat/vow/releases/latest/download/SHA256SUMS
sha256sum --check --ignore-missing SHA256SUMS
tar -xzf vow-x86_64-unknown-linux-musl.tar.gz vow
```

An older macOS has no `sha256sum`; there it is `shasum -a 256 --check --ignore-missing SHA256SUMS`.

Download the archive for a Mac with `curl`, as here or as the script does, and not with a browser. `vow` is not notarized by Apple, and macOS
stops such a program when it comes from a browser. If you have it from there already, `xattr -d com.apple.quarantine vow` lets it start.

## From source

With Rust 1.100. Nothing else is downloaded, because the compiler has no dependencies.

```sh
git clone https://github.com/xnetcat/vow
cd vow
cargo install --path crates/cli
```

## Editors and agents

`vow lsp` gives an editor errors while you type, completion and more. [Editors](EDITORS.md) says how to set up VS Code, Neovim,
Helix, Zed and others. If a coding agent writes your programs, read [Setting up an agent](AGENT_SETUP.md).

## A newer version, and removing it

The first command again brings the newest release. To remove Vow, delete the program and what it keeps:

```sh
rm ~/.local/bin/vow
rm -rf ~/.cache/vow
```

`~/.cache/vow` has the packages that were fetched, and a copy of the library for editors. If you built Vow from source, the first
line is `cargo uninstall vow-cli`. Besides that there is a directory `.vow-cache` where you ran `vow`. It remembers what was checked
already, and can be deleted at any time; the next check only takes longer.

Next: [A first program](FIRST.md).
