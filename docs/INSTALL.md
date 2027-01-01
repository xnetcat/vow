# Install

```sh
curl -fsSL https://raw.githubusercontent.com/xnetcat/vow/main/install.sh | sh
vow --version
```

The [script](../install.sh) downloads the latest release for your system, compares its SHA-256 with the one in the release, and puts one program, `vow`, into
`~/.local/bin`. It does not use `sudo`. On Windows, in PowerShell:

```powershell
irm https://raw.githubusercontent.com/xnetcat/vow/main/install.ps1 | iex
vow --version
```

[`install.ps1`](../install.ps1) does the same and puts `vow.exe` into `%LOCALAPPDATA%\Programs\Vow`, which it adds to your `PATH`. It needs no administrator. With `$env:VOW_TOOLS = 1` before it the tools of [`apps/`](../apps/README.md) come with it. Vow needs no other compiler and no linker.

If the second line says that there is no such command, `~/.local/bin` is not in your `PATH`. Add this to `~/.bashrc` or `~/.zshrc` and open a new terminal:

```sh
export PATH="$HOME/.local/bin:$PATH"
```

The [tools that are written in Vow](../apps/README.md), such as `vgrep` and `vjq`, come with

```sh
curl -fsSL https://raw.githubusercontent.com/xnetcat/vow/main/install.sh | sh -s -- --tools
```

All programs are tried before the first one is replaced. A program with the name of a tool that `install.sh` did not put there, say another `vfd`, stays, and
`install.sh` says so. `--tools --force` replaces it, too.

To try Vow without installing it, use the [playground](https://xnetcat.github.io/vow/play/).

## Which systems

| System | Archive in the release | |
|---|---|---|
| Linux on x86-64 | `vow-x86_64-unknown-linux-musl.tar.gz` | any distribution |
| Linux on ARM64 | `vow-aarch64-unknown-linux-musl.tar.gz` | any distribution |
| macOS on Apple processors | `vow-aarch64-apple-darwin.tar.gz` | from macOS 11 |
| macOS on Intel processors | `vow-x86_64-apple-darwin.tar.gz` | from macOS 11; a program can use 32 GiB of memory at most |
| Windows on x86-64 | `vow-x86_64-pc-windows-msvc.tar.gz` | from Windows 10, version 1809 |
| Windows on ARM64 | `vow-aarch64-pc-windows-msvc.tar.gz` | Windows 11; releases up to 0.3.1 do not have it, and `install.ps1` takes the one for x86-64 there, which Windows 11 runs, too |

On Windows a program has no windows of its own yet ([the list](internals/windows.md#what-is-missing)).

There is no `vow` for FreeBSD in the releases. Each of these makes programs for it (`--target freebsd-x86_64`), and `vow` can be built there from its source
([more](internals/freebsd.md#vow-on-freebsd)).

## Other ways

**Options of the script.** Put them in front of `sh`, behind the `|`: `curl .. | VOW_VERSION=v0.5.0 sh`. In PowerShell set them first: `$env:VOW_VERSION = 'v0.5.0'`.

| Variable | |
|---|---|
| `VOW_VERSION` | the release to install, such as `v0.5.0` |
| `VOW_INSTALL_DIR` | the directory for `vow` |
| `VOW_BASE_URL` | the address of the archives and `SHA256SUMS` |
| `VOW_KEEP_PATH` | `1`: do not change `PATH` (only Windows) |

**By hand.**

```sh
curl -fsSLO https://github.com/xnetcat/vow/releases/latest/download/vow-x86_64-unknown-linux-musl.tar.gz
curl -fsSLO https://github.com/xnetcat/vow/releases/latest/download/SHA256SUMS
sha256sum --check --ignore-missing SHA256SUMS
tar -xzf vow-x86_64-unknown-linux-musl.tar.gz vow
```

An older macOS has `shasum -a 256` instead of `sha256sum`. Do not download the archive for a Mac with a browser: `vow` is not notarized by Apple, and macOS stops
such a program when it comes from there. `xattr -d com.apple.quarantine vow` lets it start.

**From source**, with Rust 1.100. There are no dependencies to download.

```sh
git clone https://github.com/xnetcat/vow
cd vow
cargo install --path crates/cli
```

## Update and remove

`vow update` brings the newest release, and `vow update --check` says whether there is one. The first command again does the same. The tools that you
installed with `--tools`, or with `$env:VOW_TOOLS`, are renewed with it. Which these are, and the sum of each, is in the file `.vow-tools` beside them:
a tool that has another sum was changed by somebody else and stays as it is. A tool that is new in a release comes with `install.sh --tools`, or `install.ps1` with `$env:VOW_TOOLS = 1`. Until 0.3.0
`vow update` renewed only `vow`: run it once more after the first update. 0.1.0 has no `vow update`: run the first command to get from it to a newer one.
To remove Vow:

```sh
rm ~/.local/bin/vow
rm -rf ~/.cache/vow ~/.local/state/vow
rm -rf ~/Library/Application\ Support/vow  # on macOS
```

`~/.cache/vow` has the packages that were fetched and a copy of the library for editors. `~/.local/state/vow`, on macOS `~/Library/Application Support/vow`, has the key that your
`.vow-cache` directories are written with ([TRUST.md](TRUST.md)). If you built Vow from source, the first line is
`cargo uninstall vow-cli`. On Windows the program is in `%LOCALAPPDATA%\Programs\Vow` and the packages in
`%LOCALAPPDATA%\vow`. The directory `.vow-cache` where you ran `vow` remembers what was checked; you can delete it at any time. The key is in
`%LOCALAPPDATA%\vow-key`.

Next: [A first program](FIRST.md), [editors](EDITORS.md), or [setting up an agent](AGENT_SETUP.md).
