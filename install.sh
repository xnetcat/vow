#!/bin/sh
# Installs the `vow` command from the releases of https://github.com/xnetcat/vow.
#
#   curl -fsSL https://raw.githubusercontent.com/xnetcat/vow/main/install.sh | sh
#   curl -fsSL https://raw.githubusercontent.com/xnetcat/vow/main/install.sh | sh -s -- --tools
#
# With `--tools` it also installs the tools that are written in Vow: vgrep, vjq and the others of apps/. A program
# of another origin that has the name of one of them stays, unless `--force` is there, too.
#
# It downloads the archive for this system and SHA256SUMS, checks the sum and puts `vow` into
# ~/.local/bin. It never uses sudo. The sums come from the same place as the archive: they
# catch a broken download, not a release that someone has tampered with.
#
#   VOW_VERSION      a tag such as v0.2.0 (default: the latest release)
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

# Copies the program $1 into $staged, beside the place where it belongs, and tries it: `$1 $2` has to work. Nothing
# is replaced yet.
stage() {
  name=${1##*/}
  [ -f "$1" ] && [ ! -L "$1" ] || fail "the archive does not hold the file \`$name\`; nothing was installed"
  [ ! -d "$dir/$name" ] || fail "$dir/$name is a directory; nothing was installed"
  cp "$1" "$staged/$name"
  chmod 755 "$staged/$name"
  "$staged/$name" "$2" </dev/null >/dev/null 2>&1 ||
    fail "the downloaded \`$name\` does not run on this system; nothing was installed"
}

# Whether there is something in the place of the tool $1 that this script did not put there. It writes down the sums
# of the tools that it installs.
foreign() {
  [ -e "$dir/$1" ] || [ -L "$dir/$1" ] || return 1
  [ -f "$dir/$1" ] && [ -f "$dir/$list" ] || return 0
  sum=$(sha256 "$dir/$1")
  ! grep -qx "$sum  $1" "$dir/$list"
}

main() {
  tools=
  force=
  for option in "$@"; do
    case "$option" in
      --tools) tools=yes ;;
      --force) force=yes ;;
      *) fail "there is no option $option, only --tools and --force" ;;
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
  trap 'rm -rf "$work"; [ -z "$staged" ] || rm -rf "$staged"' EXIT
  trap 'exit 1' HUP INT TERM

  download "$base/SHA256SUMS" "$work/SHA256SUMS"
  # Both are there and right before anything is installed.
  fetch "vow-$target.tar.gz" vow
  [ -z "$tools" ] || fetch "vow-tools-$target.tar.gz" tools
  mkdir -p "$dir"
  # Everything is copied next to its place and tried before the first program is replaced, and then each is renamed: a
  # program that is running, or an install that is interrupted, never sees half of a file.
  staged=$(mktemp -d "$dir/.vow.XXXXXX")
  list=.vow-tools
  stage "$work/vow/vow" --version
  installed=
  left=
  if [ -n "$tools" ]; then
    for program in "$work"/tools/*; do
      name=${program##*/}
      [ "$name" != LICENSE ] || continue
      stage "$program" --help
      if [ -z "$force" ] && foreign "$name"; then
        left="$left $name"
      else
        installed="$installed $name"
      fi
    done
    [ -n "$installed$left" ] || fail "the archive holds no tools; nothing was installed"
    for name in $installed; do
      echo "$(sha256 "$staged/$name")  $name"
    done > "$staged/$list"
    # Sums of tools that are not in this archive, or are left as they are, stay.
    if [ -f "$dir/$list" ]; then
      while read -r sum name; do
        case " $installed " in
          *" $name "*) ;;
          *) echo "$sum  $name" ;;
        esac
      done < "$dir/$list" >> "$staged/$list"
    fi
  fi
  mv -f "$staged/vow" "$dir/vow"
  echo "installed $dir/vow"
  if [ -n "$tools" ]; then
    # The list first: a tool that is not replaced after all is only taken for one of somebody else.
    mv -f "$staged/$list" "$dir/$list"
    for name in $installed; do
      mv -f "$staged/$name" "$dir/$name"
    done
    [ -z "$installed" ] || echo "installed$installed in $dir"
    for name in $left; do
      echo "left $dir/$name as it is: this script did not install it; --tools --force replaces it"
    done
  fi
  case ":${PATH:-}:" in
    *":$dir:"*) ;;
    *) echo "note: $dir is not in PATH" ;;
  esac
}

main "$@"
