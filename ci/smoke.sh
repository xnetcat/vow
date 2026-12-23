#!/bin/sh
# Tries a release archive as it would be on another machine: unpacked in an empty directory,
# with an empty environment, away from this repository.
#
#   ci/smoke.sh dist/vow-x86_64-unknown-linux-musl.tar.gz
set -eu

archive=$(cd "$(dirname "$1")" && pwd)/$(basename "$1")
node=$(command -v node) || { echo "smoke: needs node" >&2; exit 1; }
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
tar -xzf "$archive" -C "$work"
cd "$work"

vow() {
  env -i HOME="$work" PATH=/usr/bin:/bin "$work/vow" "$@"
}

cat > hello.vow <<'VOW'
import "std/vec.vow";
import "std/text.vow";

proc main() -> i64 {
  let v = vec.push(i64, vec.new(i64), 40);
  let v = vec.push(i64, v, 2);
  let s = std.push_i64("sum ", vec.at(i64, v, 0) + vec.at(i64, v, 1));
  std.print_line(s);
  vec.free(i64, v);
  0
}
VOW
cat > page.vow <<'VOW'
import "std/ui.vow";

type Msg { poke }

fn step(m: Msg, n: i64) -> i64 { match m { poke => n + 1 } }

fn view(ref n: i64) -> html.Html(Msg) {
  html.button1(html.on_click(Msg, Msg.poke), html.text(Msg, std.push_i64("pokes ", n)))
}

export proc page.start(ref saved: Str, ref path: Str) -> ui.Page(i64, Msg) {
  ui.begin(i64, Msg, 0, view, saved)
}

export proc page.step(p: ui.Page(i64, Msg), ref event: Bytes(n), ghost n: i64) -> ui.Page(i64, Msg) {
  ui.turn(i64, Msg, p, step, view, event, n)
}

export proc page.stop(p: ui.Page(i64, Msg)) -> Unit { ui.close_scalar(i64, Msg, p) }
VOW

vow check hello.vow
vow build hello.vow --target wasm -o hello.wasm
vow build page.vow --target web -o site
for file in index.html vow.js vow-ui.js; do
  [ -s "site/$file" ] || { echo "smoke: site/$file is missing" >&2; exit 1; }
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
if [ "$(uname -s) $(uname -m)" = "Linux x86_64" ]; then
  got=$(vow run hello.vow | tail -n 1)
  [ "$got" = "sum 42" ] || { echo "smoke: the native program printed $got" >&2; exit 1; }
else
  echo "smoke: SKIPPED vow run: native programs are x86-64 Linux only"
fi
echo "smoke: ok"
