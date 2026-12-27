#!/bin/sh
# Builds the release archive of `vow` for one target and tries it in an empty directory.
#
#   ci/package.sh x86_64-unknown-linux-musl dist
#
# Makes DIR/vow-TARGET.tar.gz with `vow` (`vow.exe`), LICENSE and the licence of the words of brotli, which are in
# `vow`, too. On Windows it runs in the shell of Git. The standard library and the scripts
# of web pages are part of the program, so nothing else is needed. The target has to be
# installed (`rustup target add TARGET`) and has to run on this system.
set -eu

target=$1
out=$2
root=$(cd "$(dirname "$0")/.." && pwd)
mkdir -p "$out"
out=$(cd "$out" && pwd)

cd "$root"
# The C library as a part of the program: a Windows without the tools of Microsoft may not have it.
case $target in *-windows-msvc) export RUSTFLAGS="${RUSTFLAGS:-} -C target-feature=+crt-static" ;; esac
# One unit of code for all crates takes twice as long to build, and a check with it a sixth less time.
export CARGO_PROFILE_RELEASE_LTO=fat CARGO_PROFILE_RELEASE_CODEGEN_UNITS=1
CARGO_PROFILE_RELEASE_STRIP=symbols cargo build --release -p vow-cli --target "$target"
built=$(cargo metadata --no-deps --format-version 1 | python3 -c 'import json,sys; print(json.load(sys.stdin)["target_directory"])' | tr -d '\r')
case $target in
  *-windows-*) built=$(cygpath -u "$built"); vow=vow.exe ;;
  *) vow=vow ;;
esac

work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
mkdir "$work/pack"
cp "$built/$target/release/$vow" LICENSE std/LICENSE-brotli "$work/pack/"
tar -czf "$out/vow-$target.tar.gz" -C "$work/pack" "$vow" LICENSE LICENSE-brotli

"$root/ci/smoke.sh" "$out/vow-$target.tar.gz"
