#!/bin/sh
# Tries a release archive as it would be on another machine: unpacked in an empty directory,
# with an empty environment, away from this repository.
#
#   ci/smoke.sh dist/vow-x86_64-unknown-linux-musl.tar.gz
set -eu

archive=$(cd "$(dirname "$1")" && pwd)/$(basename "$1")
node=$(command -v node) || { echo "smoke: needs node" >&2; exit 1; }
work=$(mktemp -d)
home=$(mktemp -d)
trap 'rm -rf "$work" "$home"' EXIT
tar -xzf "$archive" -C "$work"
cd "$work"
for file in LICENSE LICENSE-brotli; do
  [ -s "$file" ] || { echo "smoke: the archive has no $file" >&2; exit 1; }
done

vow() {
  if [ -f vow.exe ]; then
    env -i USERPROFILE="$home" SYSTEMROOT="$SYSTEMROOT" TEMP="$work" TMP="$work" PATH=/usr/bin:/bin \
      VOW_CACHE_KEY="the key of the smoke test, which hides nothing" "$work/vow.exe" "$@"
  else
    env -i HOME="$home" PATH=/usr/bin:/bin "$work/vow" "$@"
  fi
}

cat > hello.vow <<'VOW'
import "std/vec.vow";
import "std/text.vow";

proc main() -> i64 {
  let v = vec.push(i64, vec.push(i64, vec.new(i64), 7), 8);
  std.print_line(std.push_i64("sum ", vec.len(i64, v) * 21));
  vec.drop(i64, v);
  0
}
VOW
cat > page.vow <<'VOW'
import "std/ui.vow";

type Model : Own { model(pokes: i64) }
type Msg { poke }

proc init(ref data: Str, ref url: Str) -> ui.Step(Model, Msg) { ui.done(Model, Msg, Model.model(0)) }

proc update(s: Model, m: Msg, ref input: ui.Input) -> ui.Step(Model, Msg) {
  let model(n) = s;
  match m { poke => ui.done(Model, Msg, Model.model(n + 1)) }
}

fn view(ref s: Model) -> html.Node(Msg) { html.label(Msg, "p", "a page") }

fn free(s: Model) -> Unit { match s { model(n) => Unit.unit } }

export proc page.start(data: Str, url: Str) -> ui.Page(Model, Msg) { ui.start(Model, Msg, data, url, init) }
export proc page.step(p: ui.Page(Model, Msg), event: Str) -> ui.Page(Model, Msg) {
  ui.step(Model, Msg, p, event, update, view)
}
export proc page.stop(p: ui.Page(Model, Msg)) -> Unit { ui.stop(Model, Msg, p, free) }
VOW

vow check hello.vow
# The second time from the cache, with the key that the first one made in the new home. Windows has none but that of VOW_CACHE_KEY.
again=$(vow check hello.vow 2>&1)
case $again in *warning*|*" 0 reused"*) echo "smoke: $again" >&2; exit 1 ;; *reused*) ;; *) echo "smoke: $again" >&2; exit 1 ;; esac
vow build hello.vow --target wasm -o hello.wasm
vow build page.vow --target web -o site
for file in index.html 'app.*.js' 'app.*.wasm'; do
  # shellcheck disable=SC2116 # echo expands the pattern
  [ -s "$(echo site/$file)" ] || { echo "smoke: site/$file is missing" >&2; exit 1; }
done
"$node" --input-type=module -e '
  import { readFileSync } from "node:fs";
  const printed = [];
  let memory;
  const { instance } = await WebAssembly.instantiate(readFileSync("hello.wasm"), { vow: new Proxy({}, {
    get: (_, name) => name.startsWith("secret") ? 1n
      : name === "print_bytes" ? (a, n) => printed.push(Buffer.from(memory.buffer, Number(a), Number(n)).toString())
      : () => {},
  }) });
  memory = instance.exports.memory;
  instance.exports.main();
  if (printed.join("") !== "sum 42\n") throw new Error(`wasm printed ${JSON.stringify(printed)}`);
'
got=$(vow run hello.vow | tail -n 1)
[ "$got" = "sum 42" ] || { echo "smoke: the native program printed $got" >&2; exit 1; }
echo "smoke: ok"
