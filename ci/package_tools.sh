#!/bin/sh
# Builds the release archive with the tools of apps/ for one target and starts each of them. After ci/package.sh,
# which builds the compiler:
#
#   ci/package_tools.sh x86_64-unknown-linux-musl dist
#
# Makes DIR/vow-tools-TARGET.tar.gz with one program for each directory of apps/ that has a main.vow, and LICENSE.
# VOW: the compiler, if it is not where ci/package.sh leaves it.
set -eu

target=$1
out=$2
root=$(cd "$(dirname "$0")/.." && pwd)
case "$target" in
  x86_64-unknown-linux-musl) native=linux-x86_64 ;;
  aarch64-unknown-linux-musl) native=linux-arm64 ;;
  aarch64-apple-darwin) native=macos-arm64 ;;
  x86_64-apple-darwin) native=macos-x86_64 ;;
  x86_64-pc-windows-msvc) native=windows-x86_64 ;;
  aarch64-pc-windows-msvc) native=windows-arm64 ;;
  *) echo "package_tools: SKIPPED, Vow makes no programs for $target"; exit 0 ;;
esac
vow=${VOW:-$root/target/$target/release/vow}
case "$target" in *-windows-*) end=.exe ;; *) end= ;; esac
mkdir -p "$out"
out=$(cd "$out" && pwd)

work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
mkdir "$work/pack"
cp "$root/LICENSE" "$work/pack/"
cd "$root/apps"
for tool in */main.vow; do
  tool=${tool%/main.vow}
  "$vow" build "$tool/main.vow" --target "$native" -o "$work/pack/$tool$end" > /dev/null
done
tar -czf "$out/vow-tools-$target.tar.gz" -C "$work/pack" $(ls "$work/pack")

mkdir "$work/try"
tar -xzf "$out/vow-tools-$target.tar.gz" -C "$work/try"
cd "$work/try"
for tool in *; do
  [ "$tool" = LICENSE ] || env -i "./$tool" --help > /dev/null || { echo "package_tools: $tool does not start" >&2; exit 1; }
done
echo "package_tools: $(ls | grep -vc LICENSE) tools in $out/vow-tools-$target.tar.gz"
