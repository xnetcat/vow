#!/bin/sh
# Installs the `vow` command from the releases of https://github.com/xnetcat/vow.
#
#   curl -fsSL https://raw.githubusercontent.com/xnetcat/vow/main/install.sh | sh
#   curl -fsSL https://raw.githubusercontent.com/xnetcat/vow/main/install.sh | sh -s -- --tools
#
# With `--tools` it also installs the tools that are written in Vow: vgrep, vjq and the others of apps/.
#
# It downloads the archive for this system and SHA256SUMS, checks the sum and puts `vow` into
# ~/.local/bin. It never uses sudo. The sums come from the same place as the archive: they
# catch a broken download, not a release that someone has tampered with.
#
#   VOW_VERSION      a tag such as v0.1.0 (default: the latest release)
#   VOW_INSTALL_DIR  where to put `vow` (default: ~/.local/bin)
#   VOW_BASE_URL     where the two files are, instead of the release on GitHub
#
# Everything is in functions that the last line calls, so that a script that arrives only
# in part does nothing.
set -eu

fail() {
  echo "vow install: $*" >&2
  exit 1
}

need() {
  command -v "$1" >/dev/null 2>&1 || fail "needs \`$1\`"
}

download() {
  if command -v curl >/dev/null 2>&1; then
    curl -fsSL ${VOW_HTTPS_ONLY:+--proto =https} -o "$2" "$1"
  elif command -v wget >/dev/null 2>&1; then
    wget -q ${VOW_HTTPS_ONLY:+--https-only} -O "$2" "$1"
  else
    fail "needs \`curl\` or \`wget\`"
  fi || fail "cannot download $1"
}

sha256() {
  if command -v sha256sum >/dev/null 2>&1; then
    sha256sum "$1"
  elif command -v shasum >/dev/null 2>&1; then
    shasum -a 256 "$1"
  else
    fail "needs \`sha256sum\` or \`shasum\`"
  fi | cut -d ' ' -f 1
}

platform() {
  case "$(uname -s) $(uname -m)" in
    "Linux x86_64") echo x86_64-unknown-linux-musl ;;
    "Linux aarch64") echo aarch64-unknown-linux-musl ;;
    "Darwin arm64") echo aarch64-apple-darwin ;;
    "Darwin x86_64") echo x86_64-apple-darwin ;;
    *) fail "there is no release for $(uname -s) on $(uname -m); build from source: https://github.com/xnetcat/vow" ;;
  esac
}

# Downloads the archive $1, checks its sum and unpacks it into $work/$2.
fetch() {
  want=$(awk -v file="$1" '$2 == file || $2 == "*" file { print $1 }' "$work/SHA256SUMS")
  [ -n "$want" ] || fail "this release has no $1; build from source: https://github.com/xnetcat/vow"
  download "$base/$1" "$work/$1"
  have=$(sha256 "$work/$1")
  [ "$want" = "$have" ] || fail "the checksum of $1 is $have, not $want; nothing was installed"
  mkdir "$work/$2"
  tar -xzf "$work/$1" -C "$work/$2"
}

# Puts the program $1 into $dir. `$1 $2` has to work.
place() {
  name=${1##*/}
  [ -f "$1" ] && [ ! -L "$1" ] || fail "the archive does not hold the file \`$name\`"
  [ ! -d "$dir/$name" ] || fail "$dir/$name is a directory"
  # Copied next to the target first and then renamed: a program that is running, or an
  # install that is interrupted, never sees half of a file.
  staged=$(mktemp "$dir/.vow.XXXXXX")
  cp "$1" "$staged"
  chmod 755 "$staged"
  "$staged" "$2" >/dev/null 2>&1 || fail "the downloaded \`$name\` does not run on this system"
  mv -f "$staged" "$dir/$name"
  staged=
}

main() {
  tools=
  for option in "$@"; do
    case "$option" in
      --tools) tools=yes ;;
      *) fail "there is no option $option, only --tools" ;;
    esac
  done
  need uname
  need tar
  need mktemp
  target=$(platform)
  if [ -n "${VOW_BASE_URL:-}" ]; then
    base=$VOW_BASE_URL
    VOW_HTTPS_ONLY=
  else
    VOW_HTTPS_ONLY=yes
    if [ -n "${VOW_VERSION:-}" ]; then
      base="https://github.com/xnetcat/vow/releases/download/$VOW_VERSION"
    else
      base="https://github.com/xnetcat/vow/releases/latest/download"
    fi
  fi
  [ -n "${VOW_INSTALL_DIR:-}" ] || [ -n "${HOME:-}" ] || fail "HOME is not set; set VOW_INSTALL_DIR"
  dir=${VOW_INSTALL_DIR:-$HOME/.local/bin}

  work=$(mktemp -d)
  staged=
  trap 'rm -rf "$work"; [ -z "$staged" ] || rm -f "$staged"' EXIT
  trap 'exit 1' HUP INT TERM

  download "$base/SHA256SUMS" "$work/SHA256SUMS"
  # Both are there and right before anything is installed.
  fetch "vow-$target.tar.gz" vow
  [ -z "$tools" ] || fetch "vow-tools-$target.tar.gz" tools
  mkdir -p "$dir"
  place "$work/vow/vow" --version
  echo "installed $dir/vow"
  if [ -n "$tools" ]; then
    installed=
    for program in "$work"/tools/*; do
      [ "${program##*/}" != LICENSE ] || continue
      place "$program" --help
      installed="$installed ${program##*/}"
    done
    echo "installed$installed in $dir"
  fi
  case ":${PATH:-}:" in
    *":$dir:"*) ;;
    *) echo "note: $dir is not in PATH" ;;
  esac
}

main "$@"
