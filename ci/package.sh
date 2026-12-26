#!/bin/sh
# Builds the release archive of `vow` for one target and tries it in an empty directory.
#
#   ci/package.sh x86_64-unknown-linux-musl dist
#
# Makes DIR/vow-TARGET.tar.gz with `vow`, LICENSE and the licence of the words of brotli, which are in
# `vow`, too. The standard library and the scripts
# of web pages are part of the program, so nothing else is needed. The target has to be
# installed (`rustup target add TARGET`) and has to run on this system.
set -eu

target=$1
out=$2
root=$(cd "$(dirname "$0")/.." && pwd)
mkdir -p "$out"
out=$(cd "$out" && pwd)

cd "$root"
CARGO_PROFILE_RELEASE_STRIP=symbols cargo build --release -p vow-cli --target "$target"
binary=$(cargo metadata --no-deps --format-version 1 | python3 -c 'import json,sys; print(json.load(sys.stdin)["target_directory"])')/$target/release/vow

work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
mkdir "$work/pack"
cp "$binary" LICENSE std/LICENSE-brotli "$work/pack/"
tar -czf "$out/vow-$target.tar.gz" -C "$work/pack" vow LICENSE LICENSE-brotli

"$root/ci/smoke.sh" "$out/vow-$target.tar.gz"
