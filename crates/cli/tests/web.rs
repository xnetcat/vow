//! The browser loader (`web/vow.js`) driven under Node with stub imports, against modules
//! built by the real `vow` binary: the demo program in `examples/web/` and a small
//! program that exercises every value type and `abort`.

mod common;

use common::*;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Duration;

fn node_available() -> bool {
    Command::new("node").arg("--version").output().map(|o| o.status.success()).unwrap_or(false)
}

fn work_dir(name: &str) -> PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("web-{}-{name}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("create work dir");
    dir
}

/// Builds `source` to WebAssembly with the real binary and returns the `.wasm` path.
fn build_wasm(source: &Path, dir: &Path, name: &str) -> PathBuf {
    let out = dir.join(format!("{name}.wasm"));
    let res = vow(&["build", source.to_str().unwrap(), "--target", "wasm", "-o", out.to_str().unwrap()]);
    assert_eq!(res.status, Some(0), "vow build {} failed:\n{}{}", source.display(), res.stdout, res.stderr);
    out
}

/// Runs a Node ES module whose body may use `loadVow`, `VowAbort`, `assert` and `readFileSync`;
/// it must print nothing on success.
fn node(dir: &Path, name: &str, body: &str) {
    let loader = root().join("web/vow.js");
    let script = format!(
        "import {{ loadVow, VowAbort, VowHandle }} from {loader:?};\nimport assert from \"node:assert/strict\";\n\
         import {{ readFileSync }} from \"node:fs\";\n{body}\n"
    );
    let path = dir.join(format!("{name}.mjs"));
    std::fs::write(&path, script).unwrap();
    let res = run_cmd(Command::new("node").arg(&path), Duration::from_secs(60));
    assert!(res.status == Some(0) && !res.timed_out, "node {name} failed:\n{}{}", res.stdout, res.stderr);
}

const KINDS: &str = r#"
extern proc host.say(n: i64, ref s: Str, ok: Bool) -> Bool = "host" "say";
extern proc host.num() -> i64 = "host" "num";

export proc square(x: i64) -> i64 { x * x }
export proc negate(b: Bool) -> Bool { if b { false } else { true } }
export proc speak(n: i64) -> Bool {
  let s = "h\xc3\xa9llo, w\xc3\xb6rld";
  let r = host.say(n, s, true);
  Str.drop(s);
  r
}
export proc hello() -> Unit {
  let s = "printed";
  io.print_str(s);
  Str.drop(s);
  io.print_i64(42)
}
export proc fetch() -> i64 { host.num() }
export proc boom(n: i64) -> i64 {
  if 0 <= n with h {
    let a = Array.new(i64, n, 0, h);
    Array.drop(i64, n, a);
    1
  } else { 0 }
}
proc main() -> i64 { 0 }
"#;

#[test]
fn automaton_rows_and_no_leaks() {
    if !node_available() {
        eprintln!("skipping: node is not installed");
        return;
    }
    let dir = work_dir("automaton");
    let wasm = build_wasm(&root().join("examples/web/automaton.vow"), &dir, "automaton");
    node(
        &dir,
        "automaton",
        &format!(
            r####"
const rows = [];
const liveDuring = [];
const app = await loadVow(readFileSync({wasm:?}), {{
  imports: {{ "page.row": {{ params: ["i64", "str"], fn: (step, text) => {{ rows.push([step, text]); liveDuring.push(app.live().blocks); }} }} }},
  exports: {{ render: {{ params: ["i64", "i64", "i64", "i64"], result: "i64" }} }},
}});
// Rule 90 from one cell in the middle of 7: a Sierpinski triangle.
assert.equal(app.exports.render(90, 7, 4, 0), 4);
assert.deepEqual(rows, [[0, "...#..."], [1, "..#.#.."], [2, ".#...#."], [3, "#.#.#.#"]]);
assert.deepEqual(liveDuring, [3, 3, 3, 3]); // two cell arrays and the row string
assert.deepEqual(app.live(), {{ blocks: 0, bytes: 0 }});
assert.ok(app.memory instanceof WebAssembly.Memory);

// Rule 255 fills the row; an edge cell has dead neighbours outside the row.
rows.length = 0;
assert.equal(app.exports.render(255, 3, 2, 0), 2);
assert.deepEqual(rows, [[0, ".#."], [1, "###"]]);

// A seed gives a reproducible row that is not the single-cell row.
rows.length = 0;
app.exports.render(30, 16, 1, 5);
const seeded = rows[0][1];
rows.length = 0;
app.exports.render(30, 16, 1, 5);
assert.equal(rows[0][1], seeded);
assert.notEqual(seeded, "...............#");
assert.match(seeded, /^[#.]{{16}}$/);

// Out-of-range arguments are refused without drawing, and still leak nothing.
rows.length = 0;
for (const args of [[256, 8, 8, 0], [-1, 8, 8, 0], [90, 0, 8, 0], [90, 4097, 8, 0], [90, 8, -1, 0], [90, 8, 8, -1]]) {{
  assert.equal(app.exports.render(...args), -1, String(args));
}}
assert.equal(rows.length, 0);
assert.equal(app.exports.render(90, 8, 0, 0), 0);

// The largest accepted width, many generations, then everything is freed again.
rows.length = 0;
assert.equal(app.exports.render(110, 4096, 50, 0), 50);
assert.equal(rows.length, 50);
assert.ok(rows.every(([, t]) => t.length === 4096));
assert.deepEqual(app.live(), {{ blocks: 0, bytes: 0 }});

// Wrong argument counts and unsafe numbers are rejected before the program runs.
assert.throws(() => app.exports.render(1, 2), TypeError);
assert.throws(() => app.exports.render(2 ** 53, 8, 1, 0), TypeError);
"####
        ),
    );
}

#[test]
fn value_types_stdout_and_abort() {
    if !node_available() {
        eprintln!("skipping: node is not installed");
        return;
    }
    let dir = work_dir("kinds");
    let src = dir.join("kinds.vow");
    std::fs::write(&src, KINDS).unwrap();
    let wasm = build_wasm(&src, &dir, "kinds");
    node(
        &dir,
        "kinds",
        &format!(
            r##"
const seen = [];
const out = [];
const sigs = {{
  square: {{ params: ["i64"], result: "i64" }},
  negate: {{ params: ["bool"], result: "bool" }},
  speak: {{ params: ["i64"], result: "bool" }},
  hello: {{ params: [] }},
  fetch: {{ params: [], result: "big" }},
  boom: {{ params: ["i64"], result: "i64" }},
}};
const load = () => loadVow(readFileSync({wasm:?}), {{
  stdout: (t) => out.push(t),
  imports: {{
    "host.say": {{ params: ["i64", "str", "bool"], result: "bool", fn: (n, s, ok) => {{ seen.push([n, s, ok]); return true; }} }},
    "host.num": {{ params: [], result: "big", fn: () => 2n ** 62n }},
  }},
  exports: sigs,
}});
const app = await load();

// Strings arrive decoded as UTF-8; Bool both ways; Unit exports return undefined.
assert.equal(app.exports.speak(7), true);
assert.deepEqual(seen, [[7, "h\u00e9llo, w\u00f6rld", true]]);
assert.equal(app.exports.negate(true), false);
assert.equal(app.exports.negate(false), true);
assert.equal(app.exports.hello(), undefined);
assert.deepEqual(out, ["printed", "42\n"]);

// i64 rule: safe numbers round-trip as numbers, BigInts are accepted, nothing rounds silently.
assert.equal(app.exports.square(12), 144);
assert.equal(app.exports.square(-3n), 9);
assert.equal(app.exports.fetch(), 2n ** 62n);
assert.throws(() => app.exports.square(1.5), TypeError);
assert.throws(() => app.exports.square(2 ** 53), TypeError);
assert.throws(() => app.exports.square(2n ** 63n), TypeError);
assert.throws(() => app.exports.square(94906266), RangeError); // 94906266 ** 2 > 2 ** 53
assert.deepEqual(app.live(), {{ blocks: 0, bytes: 0 }});

// abort throws VowAbort with the code: a request over the allocator's limit ends with 134.
assert.equal(app.exports.boom(10), 1);
assert.throws(() => app.exports.boom(2 ** 40), (e) => e instanceof VowAbort && e instanceof Error && e.code === 134);
"##
        ),
    );
}

#[test]
fn floats_are_numbers() {
    if !node_available() {
        eprintln!("skipping: node is not installed");
        return;
    }
    let dir = work_dir("floats");
    let src = dir.join("floats.vow");
    std::fs::write(
        &src,
        r#"
extern proc host.scale(x: f64, n: i64) -> f64 = "host" "scale";
export fn half(x: f64) -> f64 { x /. 2.0 }
export proc scaled(x: f64, n: i64) -> f64 { host.scale(x, n) +. 0.5 }
export fn above(x: f64, y: f64) -> Bool { x >. y }
export fn whole(x: f64) -> i64 { f64.to_i64(x) }
export fn nan() -> f64 { f64.from_bits(-1) }
proc main() -> i64 { 0 }
"#,
    )
    .unwrap();
    let wasm = build_wasm(&src, &dir, "floats");
    node(
        &dir,
        "floats",
        &format!(
            r##"
const seen = [];
const load = (scale, sigs) => loadVow(readFileSync({wasm:?}), {{ imports: {{ "host.scale": scale }}, exports: sigs }});
const scale = {{ params: ["f64", "i64"], result: "f64", fn: (x, n) => {{ seen.push([x, n]); return x * n; }} }};
const app = await load(scale, {{
  half: {{ params: ["f64"], result: "f64" }},
  scaled: {{ params: ["f64", "i64"], result: "f64" }},
  above: {{ params: ["f64", "f64"], result: "bool" }},
  whole: {{ params: ["f64"], result: "i64" }},
  nan: {{ params: [], result: "f64" }},
}});
assert.equal(app.exports.half(5), 2.5);
assert.ok(Object.is(app.exports.half(-0), -0));
assert.equal(app.exports.half(Infinity), Infinity);
assert.ok(Number.isNaN(app.exports.half(NaN)) && Number.isNaN(app.exports.nan()));
assert.equal(app.exports.scaled(0.25, 6), 2);
assert.deepEqual(seen, [[0.25, 6]]);
assert.equal(app.exports.above(1.5, 1), true);
assert.equal(app.exports.above(NaN, 1), false);
assert.equal(app.exports.whole(-7.9), -7);
assert.equal(app.exports.whole(NaN), 0);
// Only numbers are floats.
for (const bad of [1n, "1", undefined, null, {{}}]) assert.throws(() => app.exports.half(bad), TypeError);
// The wrong kind in a declaration is an error, never a rounded value.
for (const wrong of [{{ half: {{ params: ["i64"], result: "f64" }} }}, {{ whole: {{ params: ["f64"], result: "f64" }} }}, {{ nan: {{ params: [], result: "i64" }} }}]) {{
  await assert.rejects(load(scale, wrong), /in the program: it cannot be/);
}}
for (const params of [["i64", "i64"], ["big", "i64"], ["bool", "i64"], ["f64", "f64"]]) {{
  const app = await load({{ ...scale, params }}, {{ scaled: {{ params: ["f64", "i64"], result: "f64" }} }});
  assert.throws(() => app.exports.scaled(1, 1), TypeError);
}}
"##
        ),
    );
}

#[test]
fn load_time_failures() {
    if !node_available() {
        eprintln!("skipping: node is not installed");
        return;
    }
    let dir = work_dir("link");
    let src = dir.join("kinds.vow");
    std::fs::write(&src, KINDS).unwrap();
    let wasm = build_wasm(&src, &dir, "kinds");
    node(
        &dir,
        "link",
        &format!(
            r##"
const bytes = readFileSync({wasm:?});
const say = {{ params: ["i64", "str", "bool"], result: "bool", fn: () => true }};
const num = {{ params: [], result: "big", fn: () => 1n }};
const good = {{ "host.say": say, "host.num": num }};
const rejects = async (options, pattern) =>
  assert.rejects(loadVow(bytes, options), (e) => e instanceof Error && pattern.test(e.message), String(pattern));

await rejects({{ imports: {{}} }}, /imports "host\.(say|num)" but no import/);
await rejects({{ imports: {{ "host.say": say }} }}, /imports "host\.num" but no import/);
await rejects({{ imports: {{ ...good, "host.extra": num }} }}, /declared import "host\.extra" is not imported/);
await rejects({{ imports: {{ ...good, "host.say": {{ params: ["i64", "nope", "bool"], fn: () => 1 }} }} }}, /unknown type "nope"/);
await rejects({{ imports: {{ ...good, "host.say": {{ params: ["i64", "str", "bool"] }} }} }}, /needs a function/);
await rejects({{ imports: good, exports: {{ missing: {{ params: [] }} }} }}, /no exported function "missing"/);
await rejects({{ imports: good, exports: {{ square: {{ params: ["i64", "i64"], result: "i64" }} }} }}, /takes 1 parameters, declared 2/);
await rejects({{ imports: good, exports: {{ square: {{ params: ["str"], result: "i64" }} }} }}, /"square": parameter 1 is "i64" in the program: it cannot be "str"/);
await rejects({{ imports: good, exports: {{ square: {{ params: ["f64"], result: "i64" }} }} }}, /parameter 1 is "i64" in the program: it cannot be "f64"/);
await rejects({{ imports: good, exports: {{ square: {{ params: ["i64"], result: "f64" }} }} }}, /the result is "i64" in the program/);
await rejects({{ imports: good, exports: {{ square: {{ params: ["handle"], result: "i64" }} }} }}, /is no handle/);
await rejects({{ imports: good, exports: {{ square: {{ params: ["i64"], result: "view" }} }} }}, /only for parameters of an import/);
await rejects({{ imports: good, exports: {{ memory: {{ params: [] }} }} }}, /no exported function "memory"/);
await assert.rejects(loadVow(new Uint8Array([1, 2, 3]), {{ imports: good }}), WebAssembly.CompileError);
await assert.rejects(loadVow(new Response("nope", {{ status: 404 }}), {{ imports: good }}), /HTTP 404/);

// A Promise of a Response is accepted.
const app = await loadVow(Promise.resolve(new Response(bytes)), {{ imports: good }});
assert.deepEqual(app.live(), {{ blocks: 0, bytes: 0 }});
"##
        ),
    );
}

/// An application's state as a handle, and strings in both directions.
const HANDLES: &str = r#"
import "std/vec.vow";

type Item : Own { item(name: Str, n: i64) }
type State : Own { state(items: vec.Vec(Item), last: Str), empty }
type Other : Own { other(x: i64) }
extern proc page.visit(n: i64, ref raw: Str) -> Unit = "page" "visit";

fn drop_item(i: Item) -> Unit { match i { item(name, n) => Str.drop(name) } }
export fn start() -> State { State.empty }
export fn add(s: State, name: Str, n: i64) -> State {
  match s {
    empty => State.state(vec.push(Item, vec.new(Item), Item.item(Str.clone(name), n)), name),
    state(items, last) => { let u = Str.drop(last); State.state(vec.push(Item, items, Item.item(Str.clone(name), n)), name) },
  }
}
export fn len(ref s: State) -> i64 { match s { empty => 0, state(items, last) => vec.len(Item, items) } }
export fn last(ref s: State) -> Str { match s { empty => "", state(items, last) => Str.clone(last) } }
export proc visit(ref s: State) -> Unit { let t = last(s); page.visit(len(s), t); Str.drop(t) }
export proc visit_owned(s: State) -> State { visit(s); s }
export fn free(s: State) -> Unit {
  match s { empty => Unit.unit, state(items, last) => { let u = Str.drop(last); vec.free_all(Item, items, drop_item) } }
}
export fn other(x: i64) -> Other { Other.other(x) }
export fn other_free(o: Other) -> i64 { match o { other(x) => x } }
export fn size(ref s: Str) -> i64 { Str.len(s) }
export fn twice(s: Str) -> Str { let t = Str.clone(s); let r = Str.concat(s, t); let u = Str.drop(t); r }
export fn grid(n: i64) -> vec.Vec(i64) { vec.push(i64, vec.new(i64), n) }
export fn grid_free(v: vec.Vec(i64)) -> i64 { let n = vec.len(i64, v); let u = vec.drop(i64, v); n }
export fn hash(ref s: Str) -> i64 { -9223372036854775807 }
export proc boom(s: State) -> i64 {
  free(s);
  Array.drop(i64, 1099511627776, Array.new(i64, 1099511627776, 0, refl(Bool, true)));
  1
}
proc main() -> i64 { 0 }
"#;

#[test]
fn handles_are_used_once_and_strings_cross_both_ways() {
    if !node_available() {
        eprintln!("skipping: node is not installed");
        return;
    }
    let dir = work_dir("handles");
    let src = dir.join("handles.vow");
    std::fs::write(&src, HANDLES).unwrap();
    let wasm = build_wasm(&src, &dir, "handles");
    node(
        &dir,
        "handles",
        &format!(
            r##"
const bytes = readFileSync({wasm:?});
let visit = () => {{}};
const load = (exports) => loadVow(bytes, {{ imports: {{ "page.visit": {{ params: ["i64", "view"], fn: (n, raw) => visit(n, raw) }} }}, exports }});
const app = await load({{ hash: {{ params: ["str"], result: "big" }} }});
const x = app.exports; // the module describes them: nothing had to be declared
const idle = {{ blocks: 0, bytes: 0 }};

let s = x.start();
assert.ok(s instanceof VowHandle && s.type === "State" && !s.used);
for (let i = 0; i < 100; i++) {{
  const next = x.add(s, `n\u00e4me ${{i}} \u{{1f600}}`, i);
  assert.ok(s.used && !next.used);
  s = next;
}}
assert.equal(x.len(s), 100);
assert.equal(x.last(s), "n\u00e4me 99 \u{{1f600}}");

// A call with anything but the one handle it may have throws before the program runs, and uses nothing up.
const o = x.other(5);
const elsewhere = (await load()).exports.start();
const refused = (f, pattern) => {{
  const before = app.live();
  assert.throws(f, (e) => e instanceof Error && pattern.test(e.message), String(pattern));
  assert.deepEqual(app.live(), before);
}};
refused(() => x.free(o), /expected a handle of type State, got one of type Other/);
refused(() => x.other_free(s), /expected a handle of type Other/);
refused(() => x.free(elsewhere), /belongs to another program/);
for (const forged of [5, 5n, {{}}, null, undefined, "State", new Proxy(s, {{}}), Object.create(s), {{ ...s }}, structuredClone(s)]) {{
  refused(() => x.free(forged), /expected a handle of type State/);
  refused(() => x.len(forged), /expected a handle of type State/);
}}
assert.throws(() => new VowHandle({{ address: 8n }}), TypeError);
refused(() => x.add(s, 5, 1), /expected a string or a Uint8Array/);
refused(() => x.add(s, "a", 1.5), /safe integer/);
refused(() => x.add(s, "a"), /takes 3 arguments/);
assert.ok(!s.used && !o.used);
const old = s;
s = x.add(s, "", 1);
refused(() => x.free(old), /this State was used before/);
refused(() => x.len(old), /this State was used before/);
assert.equal(x.last(s), "");

// While a call borrows a value, a function it calls may borrow it too, but not take it.
const seen = [];
visit = (n) => {{
  seen.push(n, x.len(s));
  refused(() => x.free(s), /borrowed by a call that is still running/);
}};
x.visit(s);
x.visit(s);
assert.deepEqual(seen, [101, 101, 101, 101]);
// A string without a copy, valid during the call.
s = x.add(s, new Uint8Array([255, 0, 65]), 0);
visit = (n, raw) => assert.deepEqual([...raw], [255, 0, 65]);
x.visit(s);
x.free(s);
assert.equal(x.other_free(o), 5);
assert.deepEqual(app.live(), idle);

// Strings: every byte arrives, a byte order mark and lone surrogates (as U+FFFD) included.
assert.equal(x.size("\u00e9"), 2);
for (const t of ["", "a", "\u00e9\u{{10ffff}}\0", "\ufeffa", "x".repeat(100000)]) assert.equal(x.twice(t), t + t);
assert.equal(x.twice("\ud800"), "\ufffd\ufffd");
assert.equal(x.grid_free(x.grid(3)), 1);
assert.equal(x.hash("a"), -(2n ** 63n) + 1n); // declared "big"
assert.deepEqual(app.live(), idle);
const raw = await load({{ twice: {{ params: ["bytes"], result: "bytes" }}, free: {{ params: ["handle"] }} }});
assert.deepEqual(raw.exports.twice(new Uint8Array([255])), new Uint8Array([255, 255]));
raw.exports.free(raw.exports.start());
await assert.rejects(load({{ free: {{ params: ["i64"] }} }}), /parameter 1 is a handle in the program/);
await assert.rejects(load({{ twice: {{ params: ["i64"], result: "str" }} }}), /is "str" in the program: it cannot be "i64"/);
await assert.rejects(load({{ twice: {{ params: ["str"], result: "i64" }} }}), /the result is "str" in the program/);

// Taking a value in a callback of the call that owns it is refused, and stops the program: it was
// interrupted midway.
s = x.start();
visit = () => x.free(s);
assert.throws(() => x.visit_owned(s), /this State was used before/);
assert.throws(() => x.start(), /has stopped/);
// So does running out of memory.
const last = await load();
assert.throws(() => last.exports.boom(last.exports.start()), (e) => e instanceof VowAbort && e.code === 134);
assert.throws(() => last.exports.size("a"), (e) => /has stopped/.test(e.message) && e.cause instanceof VowAbort);
"##
        ),
    );
}

/// A recursion that is too deep ends an `export` with the words and the number that a native program ends with, also one
/// with threads, and the program has stopped then.
#[test]
fn an_overflow_of_the_stack_has_its_name() {
    let dir = work_dir("web-deep");
    let deep = "export fn deep(n: i64) -> i64 decreases n { if n <= 0 { 0 } else { i64.xor(deep(n - 1) * 3, n) + 1 } }\n";
    let threads = "export proc other(n: i64) -> i64 { let ends(s, r) = chan.new(i64, 1); chan.close(s); chan.finish(i64, r, fn(v: i64) => Unit.unit); n }\n";
    for (name, src) in [("deep", deep.to_string()), ("deep-threads", format!("import \"std/chan.vow\";\n{deep}{threads}"))] {
        let source = dir.join(format!("{name}.vow"));
        std::fs::write(&source, &src).unwrap();
        let wasm = build_wasm(&source, &dir, name);
        node(
            &dir,
            name,
            &format!(
                r##"
const app = await loadVow(readFileSync({wasm:?}), {{}});
assert.equal(app.exports.deep(1), 2);
const is = (e) => e instanceof VowAbort && e.code === 139 && e.message === "stack overflow: the recursion is too deep" && e.cause instanceof Error;
assert.throws(() => app.exports.deep(1e9), is);
assert.throws(() => app.exports.deep(1), (e) => /has stopped/.test(e.message) && is(e.cause));
process.exit(0);
"##
            ),
        );
    }
}

/// What a function of the host throws is its own error, whatever it says. Only the recursion of the program is the program's.
#[test]
fn errors_of_imports_stay_what_they_are() {
    if !node_available() {
        eprintln!("skipping: node is not installed");
        return;
    }
    let dir = work_dir("imports-throw");
    let src = "extern proc host(n: i64) -> i64 = \"js\" \"host\";
export proc once(n: i64) -> i64 { host(n) }
export proc deep(n: i64) -> i64 { if n <= 0 { 0 } else { let r = deep(n - 1); i64.xor(host(n) + r * 3, n) } }
export proc down(n: i64) -> i64 { if n <= 0 { 0 } else { let h = host(n); let r = down(n - 1); i64.xor(h + r * 3, n) } }
";
    let threads = "export proc other(n: i64) -> i64 { let ends(s, r) = chan.new(i64, 1); chan.close(s); chan.finish(i64, r, fn(v: i64) => Unit.unit); n }\n";
    for (name, src) in [("throw", src.to_string()), ("throw-threads", format!("import \"std/chan.vow\";\n{src}{threads}"))] {
        let source = dir.join(format!("{name}.vow"));
        std::fs::write(&source, &src).unwrap();
        let wasm = build_wasm(&source, &dir, name);
        node(
            &dir,
            name,
            &format!(
                r##"
const again = (n) => 1 + again(n + 1);
const throwing = [
  () => {{ throw new Error("the call stack of the host"); }},
  () => {{ throw new TypeError("Maximum call stack size exceeded"); }},
  () => {{ throw new RangeError("Maximum call stack size exceeded"); }},
  () => {{ throw new RangeError("Maximum call stack size exceeded by far"); }},
  () => again(0),
  () => {{ throw "too much recursion"; }},
];
const load = (fn) => loadVow(readFileSync({wasm:?}), {{ imports: {{ "js.host": {{ params: ["i64"], result: "i64", fn }} }}, ended: () => {{}} }});
for (const f of throwing) for (const way of ["exports", "call"]) {{
  let thrown;
  const app = await load((n) => {{ try {{ return f(n); }} catch (error) {{ thrown = error; throw error; }} }});
  let seen;
  try {{ if (way === "call") await app.call("once", 1); else app.exports.once(1); }} catch (error) {{ seen = error; }}
  assert(thrown !== undefined && seen === thrown, `${{way}} ${{f}}: ${{seen}}`);
}}
// The program goes too deep, with imports on the way or without.
const full = (e) => e instanceof VowAbort && e.code === 139 && e.cause instanceof RangeError;
for (const name of ["deep", "down"]) {{
  const app = await load((n) => n & 1);
  assert.throws(() => app.exports[name](1e9), full, name);
}}
process.exit(0);
"##
            ),
        );
    }
}

/// Externs whose module and name contain dots, two of which join to the same dotted key,
/// and names that collide with object prototype properties.
const DOTTED: &str = r#"
extern proc one(n: i64) -> i64 = "a.b" "c";
extern proc two(n: i64) -> i64 = "a" "b.c";
extern proc three(n: i64) -> i64 = "my.host" "log";
extern proc four(n: i64) -> i64 = "constructor" "__proto__";
extern proc five(n: i64) -> i64 = "m" "params";
extern proc again(n: i64) -> i64 = "a.b" "c";

export proc run() -> i64 { one(1) + two(2) + three(3) + four(4) + five(5) + again(6) }
proc main() -> i64 { 0 }
"#;

#[test]
fn imports_with_dots_and_ambiguous_keys() {
    if !node_available() {
        eprintln!("skipping: node is not installed");
        return;
    }
    let dir = work_dir("dotted");
    let src = dir.join("dotted.vow");
    std::fs::write(&src, DOTTED).unwrap();
    let wasm = build_wasm(&src, &dir, "dotted");
    node(
        &dir,
        "dotted",
        &format!(
            r##"
const bytes = readFileSync({wasm:?});
const times = (k) => ({{ params: ["i64"], result: "i64", fn: (n) => k * n }});
const exports = {{ run: {{ params: [], result: "i64" }} }};
const rest = {{ "my.host.log": times(100), constructor: {{ ["__proto__"]: times(1000) }}, m: {{ params: times(10000) }} }};
const ab = {{ "a.b": {{ c: times(1) }}, a: {{ "b.c": times(10) }} }};
const rejects = async (imports, pattern) =>
  assert.rejects(loadVow(bytes, {{ imports, exports }}), (e) => e instanceof Error && pattern.test(e.message), String(pattern));

// ("a.b","c") and ("a","b.c") stay apart; a dotted key works when it fits one import.
const app = await loadVow(bytes, {{ imports: {{ ...ab, ...rest }}, exports }});
assert.equal(app.exports.run(), 1 + 20 + 300 + 4000 + 50000 + 6);
const flat = {{ ...ab, ...rest, "constructor.__proto__": times(1000), "m.params": times(10000) }};
delete flat.constructor;
delete flat.m;
assert.equal((await loadVow(bytes, {{ imports: flat, exports }})).exports.run(), 54327);

await rejects({{ "a.b.c": times(1), ...rest }}, /"a\.b\.c" is ambiguous.*\["a\.b","c"\].*\["a","b\.c"\]|"a\.b\.c" is ambiguous.*\["a","b\.c"\].*\["a\.b","c"\]/);
await rejects({{ "a.b": {{ c: times(1) }}, ...rest }}, /no import with that name.*\["a","b\.c"\]/);
await rejects({{ ...ab, ...rest, "my.host": {{ log: times(1) }} }}, /declared twice/);
await rejects({{ ...ab, ...rest, "a.b.d": times(1) }}, /declared import "a\.b\.d" is not imported/);
await rejects({{ ...ab, ...rest, a: {{ "b.c": times(10), d: times(1) }} }}, /declared import "a\.d" is not imported/);
await rejects({{ ...ab, ...rest, zz: {{}} }}, /declared import "zz" is not imported/);
await rejects({{ ...ab, ...rest, "my.host.log": {{ result: "i64", fn: () => 1n }} }}, /needs params/);
"##
        ),
    );
}

/// The outside world as the loader gives it: in Node, and where there is no Node, as in a
/// browser. The operations are called directly, on a memory of this test.
#[test]
fn the_loader_implements_the_outside_world() {
    if !node_available() {
        eprintln!("skipped: no node");
        return;
    }
    let dir = work_dir("world");
    let loader = root().join("web/vow.js");
    let script = format!(
        r#"
import {{ systemCalls }} from {loader:?};
import assert from "node:assert/strict";
const memory = new ArrayBuffer(65536);
const bytes = new Uint8Array(memory);
const put = (at, s) => {{ bytes.set(new TextEncoder().encode(s + "\0"), at); return BigInt(at); }};
const text = (at, n) => new TextDecoder().decode(bytes.slice(at, at + Number(n)));
const world = (options) => {{
  const written = [];
  const sys = systemCalls({{ memory: () => memory, output: (stream, b) => written.push([stream, new TextDecoder().decode(b)]), ...options }});
  return {{ written, sys: (n, ...a) => sys(BigInt(n), ...[...a, 0, 0, 0, 0, 0, 0].slice(0, 6).map(BigInt)) }};
}};
const real = globalThis.process;
for (const browser of [false, true]) {{
  if (browser) globalThis.process = undefined;
  const {{ sys, written }} = world({{ stdin: "input", args: ["a", "ü"], env: {{ A: "b", C: "" }} }});
  if (browser) globalThis.process = real;
  // Streams.
  assert.equal(sys(0, 0, 100, 3), 3n);
  assert.equal(sys(0, 0, 103, 50), 2n);
  assert.equal(sys(0, 0, 105, 50), 0n);
  assert.equal(text(100, 5), "input");
  assert.equal(sys(1, 1, put(200, "out"), 3), 3n);
  assert.equal(sys(1, 2, 200, 2), 2n);
  assert.deepEqual(written, [[1, "out"], [2, "ou"]]);
  // Handles: a copy lives on when the first is closed, and none is used after it.
  const copy = sys(72, 1, 1030, 3);
  assert.equal(copy, 3n);
  assert.equal(sys(3, 1), 0n);
  assert.equal(sys(3, 1), -9n);
  assert.equal(sys(1, 1, 200, 1), -9n);
  assert.equal(sys(1, copy, 200, 1), 1n);
  assert.equal(sys(3, copy), 0n);
  for (const h of [-1, 99, 2n ** 40n]) assert.equal(sys(0, h, 0, 1), -9n);
  // Arguments and environment.
  const list = (name) => {{
    const h = sys(2, put(300, name), 0, 0);
    assert.ok(h >= 3n);
    const n = sys(0, h, 400, 1000);
    assert.equal(sys(3, h), 0n);
    return text(400, n);
  }};
  assert.equal(list("/proc/self/cmdline"), "vow-program\0a\0ü\0");
  assert.equal(list("/proc/self/environ"), "A=b\0C=\0");
  // Clocks and random bytes.
  assert.equal(sys(228, 0, 500), 0n);
  assert.ok(Math.abs(Number(new DataView(memory).getBigInt64(500, true)) - Date.now() / 1000) < 100);
  assert.equal(sys(228, 7, 500), -22n);
  bytes.fill(0, 600, 701);
  assert.equal(sys(318, 600, 100), 100n);
  assert.ok(bytes.slice(600, 700).some((b) => b !== 0) && bytes[700] === 0);
  // Files are for Node only, and sockets for neither.
  const files = [[2, put(700, "/nothing/here"), 0, 0], [4, 700, 800], [83, 700, 511], [87, 700], [82, 700, 700]];
  for (const f of files) assert.equal(sys(...f), browser ? -38n : -2n, f);
  for (const n of [41, 42, 43, 44, 45, 48, 49, 50, 51, 52, 54, 60, 9, 1000]) assert.equal(sys(n), -38n, n);
  // An address outside of the memory is no error of the world: the module is broken.
  for (const a of [[0, 0, 65536, 1], [0, 0, -1, 1], [0, 0, 0, 65537], [1, 2, 65530, 10], [228, 0, 65530], [318, 65530, 10]]) {{
    assert.throws(() => sys(...a), RangeError, a);
  }}
  bytes.fill(1);
  assert.throws(() => sys(2, 100, 0, 0), RangeError);
}}
"#
    );
    let path = dir.join("world.mjs");
    std::fs::write(&path, script).unwrap();
    let res = run_cmd(Command::new("node").arg(&path), Duration::from_secs(60));
    assert!(res.status == Some(0), "{}{}", res.stdout, res.stderr);
    std::fs::remove_dir_all(&dir).unwrap();
}

const MAPPED: &str = r#"
import "std/intmap.vow";
import "std/map.vow";

export proc numbers(n: i64) -> i64 {
  let m = loop (i: i64 = 0, m: intmap.Map(i64) = intmap.new(i64)) -> intmap.Map(i64) {
    if i < n { continue(i + 1, intmap.set(i64, m, i * 4096, i)) } else { break(m) }
  };
  let r = intmap.len(i64, m) * 1000 + intmap.get(i64, m, 4096 * 7, 0 - 1);
  intmap.free(i64, m, fn(c: i64) => Unit.unit);
  r
}
export proc words(n: i64) -> i64 {
  let m = loop (i: i64 = 0, m: map.Map(i64) = map.new(i64)) -> map.Map(i64) {
    if i < n {
      let w = Str.push("", 97 + i64.rem(i, 7));
      let m = map.update(i64, m, w, 0, fn(c: i64) => c + 1);
      Str.drop(w);
      continue(i + 1, m)
    } else { break(m) }
  };
  let a = "a";
  let r = map.len(i64, m) * 1000 + map.get(i64, m, a, 0);
  Str.drop(a);
  map.free(i64, m, fn(c: i64) => Unit.unit);
  r
}
proc main() -> i64 { 0 }
"#;

const MARKUP: &str = r#"
import "std/html.vow";

export proc page(key: i64) -> i64 {
  let e = html.key(i64, html.text(i64, html.el(i64, "p"), "a < b"), key);
  let out = html.render(i64, e);
  html.free(i64, e);
  let n = Str.len(out);
  Str.drop(out);
  n
}
proc main() -> i64 { 0 }
"#;

/// The secret of the hash maps is five `i64` globals `vow.secret0` .. that the loader draws for each
/// instance: a module imports those that it reads and nothing else, and one without maps none.
#[test]
fn a_module_imports_the_words_of_the_secret_that_it_reads() {
    if !node_available() {
        eprintln!("skipping: node is not installed");
        return;
    }
    let dir = work_dir("secret");
    let keyed = MARKUP.replace("html.key(i64, html.text(i64, html.el(i64, \"p\"), \"a < b\"), key)", "{ let k = if key < 5 { \"a\" } else { \"b\" }; let e = html.key_text(i64, html.text(i64, html.el(i64, \"p\"), \"a < b\"), k); Str.drop(k); e }");
    assert_ne!(keyed, MARKUP);
    let mut built = Vec::new();
    for (name, text) in [("mapped", MAPPED), ("markup", MARKUP), ("keyed", keyed.as_str())] {
        let src = dir.join(format!("{name}.vow"));
        std::fs::write(&src, text).unwrap();
        built.push(build_wasm(&src, &dir, name));
    }
    let [mapped, markup, keyed] = &built[..] else { unreachable!() };
    node(
        &dir,
        "secret",
        &format!(
            r#"
const globals = (path) => {{
  const all = WebAssembly.Module.imports(new WebAssembly.Module(readFileSync(path)));
  const words = all.filter((i) => i.kind !== "function").map((i) => `${{i.module}}.${{i.name}}:${{i.kind}}`);
  return words.sort();
}};
const words = (ks) => ks.map((k) => `vow.secret${{k}}:global`);
assert.deepEqual(globals({mapped:?}), words([0, 1, 2, 3, 4]));
assert.deepEqual(globals({markup:?}), []);
assert.deepEqual(globals({keyed:?}), words([3, 4]));

// Each instance has its own words, and the maps work with any of them.
const exports = {{ numbers: {{ params: ["i64"], result: "i64" }}, words: {{ params: ["i64"], result: "i64" }}, page: {{ params: ["i64"], result: "i64" }} }};
const load = async (path, names) => (await loadVow(readFileSync(path), {{ exports: Object.fromEntries(names.map((n) => [n, exports[n]])) }})).exports;
for (let k = 0; k < 3; k++) {{
  const app = await load({mapped:?}, ["numbers", "words"]);
  assert.equal(app.numbers(5000), 5000 * 1000 + 7);
  assert.equal(app.words(100), 7 * 1000 + 15);
}}
assert.equal((await load({markup:?}, ["page"])).page(3), "<p>a &lt; b</p>".length);
assert.equal((await load({keyed:?}, ["page"])).page(3), "<p>a &lt; b</p>".length);
"#
        ),
    );
    std::fs::remove_dir_all(&dir).unwrap();
}

/// `--loader`: the module comes with what runs it, a file with only `export`s is a module too, and nobody's file is overwritten.
#[test]
fn a_module_comes_with_what_loads_it() {
    let dir = TempDir::new("web-loader");
    let write = |name: &str, text: &str| std::fs::write(dir.path(name), text).expect("write");
    write("hello.vow", "proc main() -> i64 { print_line($\"hello, {40 + 2}\"); 7 }\n");
    write("lib.vow", "export fn add(a: i64, b: i64) -> i64 { a + b }\n");
    write("team.vow", "import \"std/par.vow\";\nproc show(n: i64) { print_line(n); }\nproc main() { spawn show(3); }\n");
    let build = |name: &str, more: &[&str]| {
        let file = dir.path(name);
        let mut args = vec!["build", s(&file), "--target", "wasm"];
        args.extend(more);
        vow(&args)
    };
    let there = |name: &str| dir.path(name).exists();
    assert_eq!(build("lib.vow", &[]).status, Some(0));
    assert!(!there("vow.js"));

    let out = build("hello.vow", &["--loader"]);
    assert!(out.status == Some(0) && out.stdout.contains(", and vow.js beside it"), "{}{}", out.stdout, out.stderr);
    assert!(there("vow.js") && !there("vow-threads.js"));
    // A second time it replaces its own file.
    assert_eq!(build("lib.vow", &["--loader"]).status, Some(0));
    let run = "import { readFile } from \"node:fs/promises\";\nimport { loadVow } from \"./vow.js\";\n\
        const lib = await loadVow(readFile(\"lib.wasm\"));\nconsole.log(lib.exports.add(2, 3), await lib.main());\n\
        const app = await loadVow(readFile(\"hello.wasm\"));\nprocess.exitCode = await app.main();\n";
    write("run.mjs", run);
    let out = run_cmd(std::process::Command::new("node").arg("run.mjs").current_dir(dir.path("")), Duration::from_secs(60));
    assert_eq!((out.status, &*out.stdout), (Some(7), "5 0\nhello, 42\n"), "{}", out.stderr);

    let out = build("team.vow", &["--loader"]);
    assert_eq!(out.status, Some(0), "{}", out.stderr);
    assert!(there("vow-threads.js") && there("vow-worker.js"));

    std::fs::remove_file(dir.path("lib.wasm")).expect("remove");
    for mine in [&b"export const mine = 1;\n"[..], b"", b"\xff\xfe\n\x00"] {
        std::fs::write(dir.path("vow.js"), mine).expect("write");
        let out = build("lib.vow", &["--loader"]);
        assert!(out.status == Some(2) && out.stderr.contains("is there already"), "{}", out.stderr);
        assert!(std::fs::read(dir.path("vow.js")).expect("read") == mine && !there("lib.wasm"));
    }

    // An executable begins somewhere, and it has no use for a loader.
    let file = dir.path("lib.vow");
    let out = vow(&["build", s(&file)]);
    assert!(out.status == Some(1) && out.stderr.contains("E3001") && out.stderr.contains("add `proc main() { .. }`"), "{}", out.stderr);
    let out = vow(&["build", s(&file), "--loader"]);
    assert!(out.status == Some(2) && out.stderr.contains("--loader is an option of --target wasm"), "{}", out.stderr);
}

/// JavaScript proves nothing, so an export tests its conditions, and one that has no test is refused.
#[test]
fn an_export_tests_its_conditions() {
    let dir = work_dir("conditions");
    let source = dir.join("conditions.vow");
    let src = "export fn div(a: i64, b: i64) -> i64 where b != 0 { i64.div(a, b) }
export fn at(s: Str, i: i64) -> i64 where 0 <= i, i < Str.len(s) { let c = s[i]; Str.drop(s); c }
export fn last(ref s: Str) -> i64 where 0 < Str.len(s) { s[Str.len(s) - 1] }
type Full : Own = Str where 0 < Str.len(self)
type Box : Own { box(s: Str) }
export fn full() -> Full { \"xyz\" }
export fn box(s: Str) -> Box { Box.box(s) }
export fn end(ref f: Full) -> i64 { f[Str.len(f) - 1] }
";
    std::fs::write(&source, src).expect("write");
    let wasm = build_wasm(&source, &dir, "conditions");
    node(
        &dir,
        "conditions",
        &format!(
            r#"
const load = async () => (await loadVow(readFileSync({wasm:?}))).exports;
const x = await load();
assert.deepEqual([x.div(7, 2), x.at("abc", 1), x.last("abc")], [3, 98, 99]);
assert.equal(x.end(x.full()), 122);
assert.throws(() => x.end(x.box("")), TypeError);
for (const wrong of [(x) => x.div(7, 0), (x) => x.at("abc", 3), (x) => x.at("abc", -1), (x) => x.last("")]) {{
  const x = await load();
  assert.throws(() => wrong(x), (e) => e instanceof VowAbort && e.code === 133);
}}
"#
        ),
    );
    let promise = "export fn p(n: i64, ghost p: (i: i64) -> Eq(Bool, i64.lt(i * 0, n), true)) -> i64 { n }";
    std::fs::write(&source, promise).expect("write");
    let out = vow(&["build", s(&source), "--target", "wasm", "-o", s(&dir.join("none"))]);
    assert!(out.status == Some(1) && out.stderr.contains("error[E4048]"), "{}", out.stderr);
    assert_eq!(vow(&["check", s(&source)]).status, Some(0));
}
