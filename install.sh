#!/bin/sh
# Installs the `vow` command from the releases of https://github.com/xnetcat/vow.
#
#   curl -fsSL https://raw.githubusercontent.com/xnetcat/vow/main/install.sh | sh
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

# `wget --https-only` is about the links in pages, and lets a redirect lead to http. So it follows none
# here, and each address that it is led to has to begin with https://.
wget_https() {
  url=$1
  for _ in 1 2 3 4 5 6; do
    said=$(LC_ALL=C wget -nv -S --max-redirect=0 -O "$2" "$url" 2>&1) && return 0
    url=$(printf '%s\n' "$said" | tr -d '\r' | sed -n 's/^ *[Ll]ocation: *\([^ ]*\).*/\1/p' | tail -n 1)
    case $url in
      https://*) ;;
      *) return 1 ;;
    esac
  done
  return 1
}

download() {
  if command -v curl >/dev/null 2>&1; then
    curl -fsSL ${VOW_HTTPS_ONLY:+--proto =https} -o "$2" "$1"
  elif command -v wget >/dev/null 2>&1; then
    if [ -n "$VOW_HTTPS_ONLY" ]; then
      wget_https "$1" "$2"
    else
      wget -q -O "$2" "$1"
    fi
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

main() {
  need uname
  need tar
  need mktemp
  target=$(platform)
  archive="vow-$target.tar.gz"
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
  want=$(awk -v file="$archive" '$2 == file || $2 == "*" file { print $1 }' "$work/SHA256SUMS")
  [ -n "$want" ] || fail "this release has no $archive; build from source: https://github.com/xnetcat/vow"
  download "$base/$archive" "$work/$archive"
  have=$(sha256 "$work/$archive")
  [ "$want" = "$have" ] || fail "the checksum of $archive is $have, not $want; nothing was installed"

  tar -xzf "$work/$archive" -C "$work" vow
  [ -f "$work/vow" ] && [ ! -L "$work/vow" ] || fail "$archive does not hold the file \`vow\`"
  mkdir -p "$dir"
  # Copied next to the target first and then renamed: a `vow` that is running, or an
  # install that is interrupted, never sees half of a file.
  staged=$(mktemp "$dir/.vow.XXXXXX")
  cp "$work/vow" "$staged"
  chmod 755 "$staged"
  "$staged" --version >/dev/null 2>&1 || fail "the downloaded \`vow\` does not run on this system"
  [ ! -d "$dir/vow" ] || fail "$dir/vow is a directory"
  mv -f "$staged" "$dir/vow"
  staged=

  echo "installed $dir/vow"
  case ":${PATH:-}:" in
    *":$dir:"*) ;;
    *) echo "note: $dir is not in PATH" ;;
  esac
}

main "$@"
