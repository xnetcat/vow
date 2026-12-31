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

/// `web/vow.js` as a module of Node names it: on Windows a path with a drive is none.
fn loader() -> String {
    let path = root().join("web/vow.js").display().to_string();
    if cfg!(windows) {
        format!("file:///{}", path.trim_start_matches(r"\\?\").replace('\\', "/"))
    } else {
        path
    }
}

/// Runs a Node ES module whose body may use `loadVow`, `VowAbort`, `assert` and `readFileSync`;
/// it must print nothing on success.
fn node(dir: &Path, name: &str, body: &str) {
    let loader = loader();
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

// A sum that does not fit stops the program too, and the error says where it is.
const other = await load();
assert.throws(() => other.exports.square(2n ** 62n), (e) => e instanceof VowAbort && e.code === 134 && /kinds\.vow:\d+:\d+/.test(e.message) && !/out of memory/.test(e.message));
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

/// A function of the page ends the program while a call of it is under way, and catches the error. That call goes no further.
#[test]
fn a_call_under_way_ends_with_the_program() {
    if !node_available() {
        eprintln!("skipping: node is not installed");
        return;
    }
    let dir = work_dir("ended-within");
    let src = "extern proc poke(n: i64) = \"page\" \"poke\";
extern proc save(n: i64) = \"page\" \"save\";
export fn twice(n: i64) -> i64 { n * 2 }
export proc outer(n: i64) -> i64 { poke(n); save(n); n + 1 }
export proc last(n: i64) -> i64 { poke(n); n + 1 }
";
    let threads = "export proc other(n: i64) -> i64 { let ends(s, r) = chan.new(i64, 1); chan.close(s); chan.finish(i64, r, fn(v: i64) => Unit.unit); n }\n";
    for (name, src) in [("ended", src.to_string()), ("ended-threads", format!("import \"std/chan.vow\";\n{src}{threads}"))] {
        let source = dir.join(format!("{name}.vow"));
        std::fs::write(&source, &src).unwrap();
        let wasm = build_wasm(&source, &dir, name);
        node(
            &dir,
            name,
            &format!(
                r##"
const alone = {alone};
let app, caught, saved;
const sig = {{ params: ["i64"], result: "unit" }};
const load = (poke) => loadVow(readFileSync({wasm:?}), {{ ended: () => {{}}, imports: {{
  "page.poke": {{ ...sig, fn: poke }}, "page.save": {{ ...sig, fn: () => saved++ }},
}} }});
// Another call that ends well changes nothing.
app = await load((n) => {{ caught = app.exports.twice(n); }});
saved = 0;
assert.deepEqual([app.exports.outer(4), app.exports.last(4), caught, saved], [5, 5, 8, 1]);
const ways = [[() => app.exports.twice(2n ** 62n), (e) => e instanceof VowAbort && e.code === 134]];
if (alone) ways.push([() => app.stop(), (e) => e.message === "the program was stopped"]);
for (const [end, is] of ways) for (const name of ["outer", "last"]) for (const how of ["exports", "call"]) {{
  if (how === "call" && !alone) continue; // which runs in a worker
  app = await load(() => {{ try {{ end(); }} catch (e) {{ caught = e; }} }});
  saved = 0;
  let seen;
  try {{ if (how === "call") await app.call(name, 7); else app.exports[name](7); }} catch (e) {{ seen = e; }}
  assert(seen && is(seen) && saved === 0, `${{end}} ${{name}} ${{how}}: ${{seen}}, saved ${{saved}}`);
  assert.throws(() => app.exports.twice(1), /has stopped/);
}}
process.exit(0);
"##,
                alone = name == "ended",
            ),
        );
    }
}

/// `app.stop()` ends a call that is under way with an error, for whoever awaits it. A page that does not await the call has asked for the end, and
/// Node goes on. After `main` has returned, a call of the raw exports of the module goes to its end, functions of the page and all.
#[test]
fn a_program_that_the_page_stops() {
    if !node_available() {
        eprintln!("skipping: node is not installed");
        return;
    }
    let dir = work_dir("stopped-by-page");
    let src = "extern proc poke(n: i64) = \"page\" \"poke\";
export proc go(n: i64) -> i64 { poke(n); n + 1 }
proc main() -> i64 { poke(0); 3 }
";
    let threads = "export proc other(n: i64) -> i64 { let ends(s, r) = chan.new(i64, 1); chan.close(s); chan.finish(i64, r, fn(v: i64) => Unit.unit); n }\n";
    let source = dir.join("stops.vow");
    std::fs::write(&source, src).unwrap();
    let stoppable = dir.join("stoppable.wasm");
    let res = vow(&["build", source.to_str().unwrap(), "--target", "wasm", "--stoppable", "-o", stoppable.to_str().unwrap()]);
    assert_eq!(res.status, Some(0), "{}{}", res.stdout, res.stderr);
    let with_threads = dir.join("stops_threads.vow");
    std::fs::write(&with_threads, format!("import \"std/chan.vow\";\n{src}{threads}")).unwrap();
    for (name, wasm, options) in [
        ("plain", build_wasm(&source, &dir, "plain"), ""),
        ("stoppable", stoppable, "patience: 5000,"),
        ("threads", build_wasm(&with_threads, &dir, "threads"), ""),
    ] {
        node(
            &dir,
            name,
            &format!(
                r##"
const unseen = [];
process.on("unhandledRejection", (e) => unseen.push(e.message));
const load = (fn) => loadVow(readFileSync({wasm:?}), {{ {options} ended: () => {{}}, imports: {{ "page.poke": {{ params: ["i64"], result: "unit", fn }} }} }});
const pause = (time) => new Promise((resolve) => setTimeout(resolve, time));
let app, closed;
for (const begin of [() => app.main(), () => app.call("go", 1)]) {{
  closed = null;
  app = await load(() => {{ app.stop(); closed = app.stop(); }});
  begin();
  while (!closed) await pause(5);
  await closed;
  await pause(20);
  assert.deepEqual(unseen, []);
  app = await load(() => {{ app.stop(); }});
  await assert.rejects(begin(), /the program was stopped/);
  // Any other error that nobody awaits is one that nobody has seen.
  app = await load(() => {{ throw new Error("of the page"); }});
  begin();
  while (unseen.length === 0) await pause(5);
  assert.deepEqual(unseen.splice(0), ["of the page"]);
  // Also when the same function has stopped the program before.
  if (app.threads) continue;
  app = await load(() => {{ app.stop(); throw new Error("of the page"); }});
  await assert.rejects(begin(), /of the page/);
}}
let calls = 0;
app = await load(() => {{ calls++; }});
assert.equal(await app.main(), 3);
assert.throws(() => app.exports.go(1), /has stopped/);
if (!app.threads) assert.deepEqual([app.instance.exports.go(1n), calls], [2n, 2]);
// The time between two such calls is not that of the program.
if ({name:?} === "stoppable") {{
  app = await loadVow(readFileSync({wasm:?}), {{ patience: 1000, imports: {{ "page.poke": {{ params: ["i64"], result: "unit", fn: () => {{}} }} }} }});
  for (let i = 0; i < 2; i++) {{
    assert.equal(app.instance.exports.go(1n), 2n);
    await pause(1300);
  }}
}}
process.exit(0);
"##
            ),
        );
    }
}

/// Without `stdout` and `output` the bytes that a program prints are those of the native one, text or not. Who asks for text gets all
/// of it, with U+FFFD for what is none.
#[test]
fn what_is_printed_arrives_as_it_is() {
    if !node_available() {
        eprintln!("skipping: node is not installed");
        return;
    }
    let dir = work_dir("printed-bytes");
    let source = dir.join("bytes.vow");
    let src = r#"import "std/fs.vow";
proc main() -> i64 {
  print("\xef\xbb\xbfid\xff\x00\x80A\n");
  let _ = io.flush();
  io.print_i64(-7);
  let _ = io.flush();
  match io.stdout() {
    ok(h) => { let s = "\xfe\x8b\x08\x00\xc3"; let _ = io.write_all(h, s); Str.drop(s); io.close(h); },
    error(code) => {},
  };
  print("\xa9 end\xc3");
  3
}
"#;
    std::fs::write(&source, src).unwrap();
    let wasm = build_wasm(&source, &dir, "bytes");
    node(
        &dir,
        "bytes",
        &format!(
            r##"
import {{ spawnSync }} from "node:child_process";
const want = Buffer.from("efbbbf6964ff0080410a2d370afe8b0800c3a920656e64c3", "hex");
const alone = `import {{ loadVow }} from {loader:?};
import {{ readFileSync }} from "node:fs";
process.exitCode = await (await loadVow(readFileSync(process.argv[1]))).main();`;
const ran = spawnSync(process.execPath, ["--input-type=module", "-e", alone, {wasm:?}]);
assert.deepEqual([ran.stdout.toString("hex"), ran.stderr.toString(), ran.status], [want.toString("hex"), "", 3]);
let text = "", bytes = [];
assert.equal(await (await loadVow(readFileSync({wasm:?}), {{ stdout: (t) => {{ text += t; }} }})).main(), 3);
assert.equal(text, new TextDecoder("utf-8", {{ ignoreBOM: true }}).decode(want));
assert(text.startsWith("\ufeffid\ufffd") && text.endsWith("\u00e9 end\ufffd"), JSON.stringify(text));
await (await loadVow(readFileSync({wasm:?}), {{ output: (stream, b) => {{ assert.equal(stream, 1); bytes.push(b); }} }})).main();
assert.equal(Buffer.concat(bytes).toString("hex"), want.toString("hex"));
"##,
            loader = loader(),
        ),
    );
}

/// Numbers of 64 bits that do not fit into 32, or are below zero, mean on the web what they mean on Linux.
#[test]
fn numbers_of_64_bits() {
    if !node_available() {
        eprintln!("skipping: node is not installed");
        return;
    }
    let dir = work_dir("numbers-of-64-bits");
    let source = dir.join("ends.vow");
    let src = "import \"std/process.vow\";\nimport \"std/env.vow\";\nimport \"std/text.vow\";\nexport proc ends(n: i64) -> i64 { process.end(n); 7 }
proc main() -> i64 {
  let ok(all) = env.args() else { error(code) => 9 };
  let word = text.nth(all, 0, \"\");
  text.drop_list(all);
  let n = option.or(text.parse_i64(word), 0);
  Str.drop(word);
  ends(n)
}
";
    std::fs::write(&source, src).unwrap();
    let wasm = build_wasm(&source, &dir, "ends");
    // The end of a program is a number from 0 to 255, and what is above it is not the address of a message.
    let numbers = [0, 5, 255, 256, 300, -1, -200, 1 << 20, (1 << 31) + 3, (1 << 32) + 4, (1 << 53) + 1, i64::MIN + 6, i64::MAX];
    if cfg!(target_os = "linux") {
        let native = dir.join("ends");
        assert_eq!(vow(&["build", s(&source), "-o", s(&native)]).status, Some(0));
        for n in numbers {
            let out = run_cmd(Command::new(&native).arg(n.to_string()), Duration::from_secs(20));
            assert_eq!(out.status, Some((n & 255) as i32), "{n}");
        }
    }
    let list: Vec<String> = numbers.iter().map(|n| format!("{n}n")).collect();
    let body = format!(
        "for (const n of [{}]) {{
  const m = await loadVow(readFileSync({wasm:?}));
  assert.throws(() => m.exports.ends(n), (e) => e instanceof VowAbort && e.code === Number(n & 255n) && !e.message.includes(\"undefined\"), String(n));
}}",
        list.join(", ")
    );
    node(&dir, "ends", &body);
    // Lengths of 2 GiB and more, in memory that nobody touches.
    let file = dir.join("short.txt");
    std::fs::write(&file, "short\0").unwrap();
    let body = format!(
        r#"
import {{ systemCalls }} from {loader:?};
const memory = new WebAssembly.Memory({{ initial: 1, maximum: 65536 }});
memory.grow(40000);
const sys = systemCalls({{ memory: () => memory.buffer }});
const open = (path, flags) => {{
  new Uint8Array(memory.buffer).set(new TextEncoder().encode(path + "\0"), 8);
  return sys(2n, 8n, flags, 0n, 0n, 0n, 0n);
}};
const n = 2200000000n;
const from = open({file:?}, 0n);
assert(from > 2n, String(from));
assert.equal(sys(0n, from, 100n, n, 0n, 0n, 0n), 6n);
assert.equal(new TextDecoder().decode(new Uint8Array(memory.buffer, 100, 5)), "short");
if (process.platform !== "win32") {{
  const to = open("/dev/null", 1n);
  assert.equal(sys(1n, to, 100n, n, 0n, 0n, 0n), 0x7ffff000n);
}}
"#,
        loader = loader(),
    );
    node(&dir, "lengths", &body);
}

/// A place behind the end of every file is an error, and the place before stays.
#[test]
fn a_place_that_no_file_has() {
    if !node_available() {
        eprintln!("skipping: node is not installed");
        return;
    }
    let dir = work_dir("far-seek");
    let source = dir.join("seek.vow");
    let src = r#"import "std/fs.vow";
proc say(x: io.Value) { match x { ok(n) => print_line($"ok {n}"), error(c) => print_line($"error {c}") }; }
proc refused(ref h: io.Handle, n: i64) { say(fs.seek(h, n)); say(fs.position(h)); }
proc main() -> i64 {
  match fs.open_with("far.txt", 66, 420) {
    error(c) => c,
    ok(h) => {
      say(fs.seek(h, 5));
      refused(h, 9223372036854775807);
      refused(h, 9007199254740993);
      refused(h, 9007199254740992);
      refused(h, -1);
      say(fs.seek(h, 9007199254740991));
      io.close(h);
      0
    },
  }
}
"#;
    std::fs::write(&source, src).unwrap();
    let wasm = build_wasm(&source, &dir, "seek");
    node(
        &dir,
        "seek",
        &format!(
            r##"
process.chdir({dir:?});
let text = "";
assert.equal(await (await loadVow(readFileSync({wasm:?}), {{ stdout: (t) => {{ text += t; }} }})).main(), 0);
assert.equal(text, "ok 5\n" + "error 22\nok 5\n".repeat(4) + "ok 9007199254740991\n");
"##
        ),
    );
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
    let loader = loader();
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
    assert!(there("vow-threads.js") && there("vow-worker.js") && there("vow-net.js"));

    std::fs::remove_file(dir.path("lib.wasm")).expect("remove");
    for mine in [&b"export const mine = 1;\n"[..], b"", b"\xff\xfe\n\x00"] {
        std::fs::write(dir.path("vow.js"), mine).expect("write");
        let out = build("lib.vow", &["--loader"]);
        assert!(out.status == Some(2) && out.stderr.contains("is there already"), "{}", out.stderr);
        assert!(std::fs::read(dir.path("vow.js")).expect("read") == mine && !there("lib.wasm"));
    }

    // The types of the exports and those of vow.js would be one file.
    std::fs::remove_file(dir.path("vow.js")).expect("remove");
    let before = std::fs::read(dir.path("vow.d.ts")).expect("the types");
    for name in ["vow.wasm", "VOW.wasm"] {
        let out = build("lib.vow", &["--loader", "-o", s(&dir.path(name))]);
        assert!(out.status == Some(2) && out.stderr.contains("choose another name"), "{}", out.stderr);
        assert!(std::fs::read(dir.path("vow.d.ts")).expect("read") == before && !there("vow.js"));
    }
    assert_eq!(build("lib.vow", &["-o", s(&dir.path("vow.wasm"))]).status, Some(0), "without the loader there is no such file");

    // An executable begins somewhere, and it has no use for a loader.
    let file = dir.path("lib.vow");
    let out = vow(&["build", s(&file)]);
    assert!(out.status == Some(1) && out.stderr.contains("E3001") && out.stderr.contains("add `proc main() { .. }`"), "{}", out.stderr);
    let out = vow(&["build", s(&file), "--loader"]);
    assert!(out.status == Some(2) && out.stderr.contains("--loader is an option of --target wasm"), "{}", out.stderr);
}

/// `--loader` also writes types for TypeScript: those of vow.js, and those of the exports. Where Deno is, its checker reads them.
#[test]
fn a_module_comes_with_its_types() {
    let dir = TempDir::new("web-types");
    let write = |name: &str, text: &str| std::fs::write(dir.path(name), text).expect("write");
    write(
        "kinds.vow",
        "type Tally : Own { mk(n: i64, name: Str) }\n\
         export fn tally.new(name: Str) -> Tally { Tally.mk(0, name) }\n\
         export fn tally.add(t: Tally, n: i64, new: Bool) -> Tally { match t { mk(m, name) => Tally.mk(if new { n } else { m + n }, name) } }\n\
         export fn tally.count(ref t: Tally) -> i64 { match t { mk(n, name) => n } }\n\
         export fn tally.end(t: Tally) -> Str { match t { mk(n, name) => name } }\n\
         export fn half(x: f64, this: f64) -> f64 { x *. this }\n\
         export fn even(n: i64) -> Bool { i64.rem(n, 2) == 0 }\n\
         export fn twice(n: i64, n: i64, n2: i64, n: f64) -> i64 { n2 }\n\
         export fn unnamed(_: i64, _: i64) -> i64 { 7 }\n\
         export proc nothing() { }\n",
    );
    let out = vow(&["build", s(&dir.path("kinds.vow")), "--target", "wasm", "--loader", "--stoppable"]);
    assert_eq!(out.status, Some(0), "{}", out.stderr);
    let types = std::fs::read_to_string(dir.path("kinds.d.ts")).expect("types");
    let interface = types.split_once("export interface").expect("an interface").1;
    assert_eq!(
        interface,
        " Exports {\n  \"even\"(n: number | bigint): boolean;\n  \"half\"(x: number, this$: number): number;\n  \"nothing\"(): undefined;\n  \
         \"tally.add\"(t: /* used up */ VowHandle<\"Tally\">, n: number | bigint, new$: boolean): VowHandle<\"Tally\">;\n  \
         \"tally.count\"(t: VowHandle<\"Tally\">): number;\n  \"tally.end\"(t: /* used up */ VowHandle<\"Tally\">): string;\n  \
         \"tally.new\"(name: string | Uint8Array): VowHandle<\"Tally\">;\n  \
         \"twice\"(n: number | bigint, n3: number | bigint, n2: number | bigint, n4: number): number;\n  \"unnamed\"(_: number | bigint, _2: number | bigint): number;\n}\n"
    );
    let good = "import { loadVow, VowAbort, type VowHandle } from \"./vow.js\";\nimport type { Exports } from \"./kinds.d.ts\";\n\
        import { readFile } from \"node:fs/promises\";\n\
        const app = await loadVow<Exports>(readFile(new URL(\"kinds.wasm\", import.meta.url)), { stdout: (s) => { s.length; }, patience: 100 });\n\
        const t: VowHandle<\"Tally\"> = app.exports[\"tally.add\"](app.exports[\"tally.new\"](\"n\"), 2, false);\n\
        const n: number = await app.call(\"tally.count\", t);\nconst name: string = app.exports[\"tally.end\"](t);\n\
        const status: number = await app.main();\nconsole.log(n, name, status, new VowAbort(3).code);\n\
        const any = await loadVow(await WebAssembly.compile(new Uint8Array(await readFile(new URL(\"kinds.wasm\", import.meta.url)))));\nconsole.log(any.exports.even(2));\n";
    write("good.ts", good);
    let deno = |args: &[&str]| {
        let mut c = std::process::Command::new("deno");
        run_cmd(c.args(args).current_dir(dir.path("")).env("NO_COLOR", "1").env_remove("FORCE_COLOR"), Duration::from_secs(60))
    };
    if std::process::Command::new("deno").arg("--version").output().is_err() {
        println!("skipped: the check of the types, for which there is no Deno");
        return;
    }
    let out = deno(&["check", "good.ts"]);
    assert_eq!(out.status, Some(0), "{}", out.stderr);
    let out = deno(&["run", "--allow-read", "good.ts"]);
    assert_eq!((out.status, &*out.stdout), (Some(0), "2 n 0 3\ntrue\n"), "{}", out.stderr);
    let wrong = [
        ("app.exports.even(\"2\")", "TS2345"),
        ("app.exports.even()", "TS2554"),
        ("app.exports.odd(2)", "TS2339"),
        ("app.exports[\"tally.end\"]({ type: \"Tally\", used: false })", "TS2345"),
        ("await app.call(\"half\", 1)", "TS2554"),
        ("await loadVow(new Uint8Array(), { stdin: 3 })", "TS2322"),
    ];
    let text: String = wrong.iter().map(|(line, _)| format!("{line};\n")).collect();
    write("wrong.ts", &format!("{good}{text}"));
    let out = deno(&["check", "wrong.ts"]);
    let found: Vec<&str> = out.stderr.lines().filter_map(|l| l.strip_prefix("TS").and_then(|l| l.split(' ').next())).collect();
    assert_eq!(found, wrong.iter().map(|(_, code)| &code[2..]).collect::<Vec<_>>(), "{}", out.stderr);
}

/// `examples/hosts`: one program in a server of Node, and in a worker, whose host is Node as far as it is like Cloudflare's: no
/// module is compiled while it runs, a `.wasm` file is imported as one that is, and there is no `process`.
#[test]
fn examples_for_hosts() {
    let dir = TempDir::new("web-hosts");
    for name in ["node.mjs", "worker.mjs"] {
        std::fs::copy(root().join("examples/hosts").join(name), dir.path(name)).expect("copy");
    }
    let main = root().join("examples/hosts/main.vow");
    let out = vow(&["build", s(&main), "--target", "wasm", "--loader", "-o", s(&dir.path("shop.wasm"))]);
    assert_eq!(out.status, Some(0), "{}", out.stderr);
    // A program that ends itself when the order is "break", and then answers nothing more.
    let vow_js = std::fs::read_to_string(dir.path("vow.js")).expect("the loader");
    assert_eq!(vow_js.matches("export async function loadVow(").count(), 1);
    let breaks = r#"
        export async function loadVow(module) {
          const { exports } = await load(module);
          let over = false;
          return { exports: { quote(order) {
            over ||= new TextDecoder().decode(order) === "break";
            if (over) throw new Error("the program has ended");
            return exports.quote(order);
          } } };
        }"#;
    std::fs::write(dir.path("vow.js"), vow_js.replace("export async function loadVow(", "async function load(") + breaks).expect("write");
    let run = |name: &str, script: &str| {
        std::fs::write(dir.path(name), script).expect("write");
        let out = run_cmd(std::process::Command::new("node").arg(name).current_dir(dir.path("")), Duration::from_secs(60));
        assert_eq!((out.status, &*out.stdout), (Some(0), "done\n"), "{name}: {}", out.stderr);
    };
    const CHECK: &str = r#"
        const order = (items) => JSON.stringify({ items });
        const cases = [
          [order([{ price: 250, count: 2 }]), { sum: 500, pay: 500 }],
          [order([{ price: 5000, count: 3 }]), { sum: 15000, pay: 13500 }],
          [order([]), { sum: 0, pay: 0 }],
          [order([{ price: 1, count: 0 }]), { error: "a price or a count is out of range" }],
          ["\u00fc", { error: "line 1, column 1: a value is expected here" }],
        ];
        for (const [body, want] of cases) {
          const answer = await ask({ method: "POST", body });
          assert.equal(answer.headers.get("content-type"), "application/json");
          assert.deepEqual([answer.status, await answer.json()], [200, want]);
        }
        assert.equal((await ask({})).status, 405);
        assert.equal((await ask({ method: "POST", body: "x".repeat(200_000) })).status, 413);
        // A body without an end is not waited for.
        const stop = new AbortController(), zeros = new Uint8Array(10_000);
        const endless = new ReadableStream({ async pull(c) { await new Promise(setImmediate); c.enqueue(zeros); } });
        assert.equal((await ask({ method: "POST", body: endless, duplex: "half", signal: stop.signal })).status, 413);
        stop.abort();
        assert.equal((await ask({ method: "POST", body: "break" })).status, 500);
        const all = await Promise.all(Array.from({ length: 50 }, (_, i) => ask({ method: "POST", body: order([{ price: i, count: 1 }]) }).then((r) => r.json())));
        assert.deepEqual(all.map((a) => a.pay), all.map((_, i) => i));
        console.log("done");
    "#;
    run(
        "server_test.mjs",
        &format!(
            r#"import assert from "node:assert/strict";
        import {{ spawn }} from "node:child_process";
        const server = spawn(process.execPath, ["node.mjs", "0"], {{ stdio: ["ignore", "pipe", "inherit"] }});
        process.on("exit", () => server.kill());
        const at = String((await server.stdout[Symbol.asyncIterator]().next()).value).trim();
        const ask = (init) => fetch(at, init);
        const {{ connect }} = await import("node:net");
        for (const end of ["destroy", "resetAndDestroy"]) {{
          const c = connect(new URL(at).port, "127.0.0.1");
          await new Promise((r) => c.write("POST / HTTP/1.1\r\nhost: here\r\ncontent-length: 1000\r\n\r\n{{", r));
          await new Promise((r) => setTimeout(r, 50));
          c[end]();
        }}
        {CHECK}
        process.exit(0);"#
        ),
    );
    run(
        "worker_test.mjs",
        &format!(
            r#"import assert from "node:assert/strict";
        import {{ register }} from "node:module";
        register("data:text/javascript," + encodeURIComponent(`export async function load(url, context, next) {{
          if (!url.endsWith(".wasm")) return next(url, context);
          const read = "readFileSync(new URL(" + JSON.stringify(url) + "))";
          return {{ format: "module", shortCircuit: true, source: 'import {{ readFileSync }} from "node:fs"; export default new WebAssembly.Module(' + read + ");" }};
        }}`));
        const {{ default: worker }} = await import("./worker.mjs");
        // Node loads its own requests, which have a module, when the first is made.
        await new Response(new Request("https://shop.example/").body).text();
        const refuse = () => {{ throw new Error("Wasm code generation disallowed by embedder"); }};
        WebAssembly.compile = refuse;
        WebAssembly.compileStreaming = refuse;
        WebAssembly.Module = new Proxy(WebAssembly.Module, {{ construct: refuse }});
        delete globalThis.process;
        const ask = (init) => worker.fetch(new Request("https://shop.example/", init));
        const broken = new ReadableStream({{ pull(c) {{ c.error(new Error("gone")); }} }});
        assert.equal((await ask({{ method: "POST", body: broken, duplex: "half" }})).status, 400);
        {CHECK}"#
        ),
    );
}

/// Programs that do not end, each in another way: nothing but the counting stops them.
const ENDLESS: &str = r#"
// They wrap around: a sum that does not fit would end them.
export proc turns(n: i64) -> i64 { loop (i: i64 = n) -> i64 { if i == n - 1 { break(i) } else { continue(i64.xor(i *% 3, 5)) } } }

export proc counted(n: i64) -> i64 { loop (i: i64 = 0) -> i64 { if i == -1 { break(n) } else { continue(i +% 2) } } }

// Loops of 1000 turns in each other, none of which counts for itself.
proc inner(n: i64) -> i64 { for i in 0..1000 with s: i64 = n { i64.xor(s *% 31, i) } }

proc middle(n: i64) -> i64 { for i in 0..1000 with s: i64 = n { s +% inner(s) } }

export proc nested(n: i64) -> i64 {
  for i in 0..1000 with s: i64 = n { for j in 0..1000 with s: i64 = s { s +% middle(s) } }
}

fn fib(n: i64) -> i64 decreases n { if n < 2 { n } else { fib(n - 1) + fib(n - 2) } }

export proc calls(n: i64) -> i64 { fib(n) }

rec {
  proc even(n: i64, left: i64) -> i64 { if left == 0 { n } else { odd(n *% 3 +% 1, left - 1) +% odd(n, left - 1) } }

  proc odd(n: i64, left: i64) -> i64 { if left == 0 { n } else { even(n *% 5, left - 1) +% even(n -% 7, left - 1) } }
}

export proc circle(n: i64) -> i64 { even(n, 90) }

proc nothing(n: i64) -> i64 { n - n }

export proc fine(n: i64) -> i64 { nothing(inner(n)) }
DOUBLING
proc main() {}
"#;

/// A limit that a module cannot keep is an error, and not something that does nothing.
#[test]
fn a_limit_needs_a_module_that_can_be_ended() {
    let dir = work_dir("limit");
    let source = dir.join("limit.vow");
    std::fs::write(&source, "export fn next(n: i64) -> i64 { n + 1 }\n").unwrap();
    let build = |name: &str, options: &[&str]| {
        let out = dir.join(name);
        let res = vow(&[&["build", source.to_str().unwrap(), "--target", "wasm", "-o", out.to_str().unwrap()], options].concat());
        assert_eq!(res.status, Some(0), "{}{}", res.stdout, res.stderr);
        out
    };
    let (plain, stoppable) = (build("plain.wasm", &[]), build("stoppable.wasm", &["--stoppable"]));
    node(
        &dir,
        "limit",
        &format!(
            r#"const [plain, stoppable] = [readFileSync({plain:?}), readFileSync({stoppable:?})];
            await assert.rejects(loadVow(plain, {{ patience: 200 }}), /built without `--stoppable`.*`vow build --stoppable`/);
            await assert.rejects(loadVow(await WebAssembly.compile(plain), {{ patience: 0 }}), /--stoppable/);
            for (const options of [{{}}, {{ patience: undefined }}, {{ patience: Infinity }}, {{ usually: 200 }}]) assert.equal((await loadVow(plain, options)).exports.next(1), 2);
            assert.equal((await loadVow(stoppable, {{ patience: 200 }})).exports.next(1), 2);"#
        ),
    );
}

#[test]
fn a_program_that_never_ends_is_stopped() {
    let dir = work_dir("endless");
    // No loop and no recursion, but every function calls the one before it twice.
    let mut doubling = String::from("proc d0(n: i64) -> i64 { i64.xor(i64.div(n, 3) *% 7, i64.rem(n, 11)) }\n");
    for i in 1..70 {
        let turns = if i % 9 == 0 { "for i in 0..3 with n: i64 = n { i64.xor(n, i64.div(n, 5 + i64.and(i, 7))) }" } else { "n +% 1" };
        doubling += &format!("proc d{i}(n: i64) -> i64 {{ let a = d{}(n); d{}(i64.xor(a, {turns})) }}\n", i - 1, i - 1);
    }
    doubling += "export proc doubling(n: i64) -> i64 { d69(n) }\n";
    let source = dir.join("endless.vow");
    std::fs::write(&source, ENDLESS.replace("DOUBLING", &doubling)).unwrap();
    for options in [&["--stoppable"][..], &["--stoppable", "--small"], &["--stoppable", "--no-opt"], &["--stoppable", "--no-simd"]] {
        let name = format!("endless{}", options.concat());
        let out = dir.join(format!("{name}.wasm"));
        let mut args = vec!["build", source.to_str().unwrap(), "--target", "wasm", "-o", out.to_str().unwrap()];
        args.extend(options);
        let res = vow(&args);
        assert_eq!(res.status, Some(0), "{options:?}:\n{}{}", res.stdout, res.stderr);
        node(
            &dir,
            &name,
            &format!(
                r#"const bytes = readFileSync({out:?});
                for (const [name, n] of [["turns", 1], ["counted", 0], ["nested", 1], ["calls", 90], ["circle", 1], ["doubling", 1000003]]) {{
                  const app = await loadVow(bytes, {{ patience: 200 }});
                  const from = performance.now(); // the time of `fine` counts, too
                  assert.equal(app.exports.fine(n), 0);
                  assert.throws(() => app.exports[name](n), {{ name: "VowPatience", message: /did not end within 200 milliseconds/ }}, name);
                  const took = performance.now() - from;
                  assert(took >= 195 && took < 4000, `${{name}} was stopped after ${{took}} ms`);
                  assert.throws(() => app.exports.fine(1), /has stopped/);
                }}
                // Each call counts for itself, also without a pause between them.
                const app = await loadVow(bytes, {{ patience: 200 }});
                for (const from = performance.now(); performance.now() - from < 500;) assert.equal(app.exports.fine(7), 0);
                for (const from = performance.now(); performance.now() - from < 400; await new Promise((r) => setTimeout(r))) {{
                  for (let i = 0; i < 100; i++) assert.equal(app.exports.fine(i), 0);
                }}
                assert.equal(await app.main(), 0);"#
            ),
        );
    }
    let calls = "extern proc ask(n: i64) -> i64 = \"page\" \"ask\";\nproc spin(n: i64) -> i64 { loop (i: i64 = n) -> i64 { if i == 0 { break(0) } else { continue(i64.or(i *% 3, 1)) } } }\n\
                 proc turns(n: i64, k: i64) -> i64 { loop (i: i64 = k, s: i64 = n) -> i64 { if i < 1 { break(i64.and(s, 1023)) } else { continue(i - 1, i64.xor(s *% 31, i)) } } }\n\
                 export proc asks(n: i64) -> i64 { loop (k: i64 = 0) -> i64 { if k == n { break(turns(k, 1000000)) } else { let a = ask(k); continue(k + 1) } } }\n\
                 export proc spins() -> i64 { spin(1) }\nexport proc small(n: i64) -> i64 { turns(n, 1000000) }\n";
    let source_of_calls = dir.join("asks.vow");
    std::fs::write(&source_of_calls, calls).unwrap();
    let out = dir.join("asks.wasm");
    let res = vow(&["build", source_of_calls.to_str().unwrap(), "--target", "wasm", "--stoppable", "-o", out.to_str().unwrap()]);
    assert_eq!(res.status, Some(0), "{}{}", res.stdout, res.stderr);
    node(
        &dir,
        "asks",
        &format!(
            r#"const bytes = readFileSync({out:?});
            const block = (ms) => {{ for (const from = performance.now(); performance.now() - from < ms;); return 0; }};
            const load = async (fn) => {{ const app = await loadVow(bytes, {{ patience: 200, imports: {{ page: {{ ask: {{ params: ["i64"], result: "i64", fn: (n) => fn(app, n) }} }} }} }}); return app; }};
            const late = {{ name: "VowPatience" }};
            // The user takes a while to answer, and then the program goes on.
            let app = await load(() => block(500));
            app.exports.asks(2);
            await app.call("asks", 1);
            // What the page calls meanwhile does not count that time either, and adds to the call around it.
            app = await load((app) => {{ block(300); app.exports.small(1); return 0; }});
            app.exports.asks(2);
            // A loop that calls the page ends, whether that takes no time, a moment or a while.
            for (const ms of [0, 1, 30]) {{
              app = await load(() => block(ms));
              const from = performance.now();
              assert.throws(() => app.exports.asks(-1), late);
              const took = performance.now() - from;
              assert(took >= 200 && took < 8000, `${{ms}}: ${{took}}`);
            }}
            // So does a loop inside of such a call.
            app = await load((app) => app.exports.spins());
            assert.throws(() => app.exports.asks(1), late);
            // Without `app`, what one turn of the event loop does is one call.
            app = await load(() => 0);
            assert.throws(() => app.instance.exports.spins(), late);"#
        ),
    );
    let without = build_wasm(&source, &dir, "without");
    node(&dir, "without", &format!("assert(!readFileSync({without:?}).includes('tick'));"));
    for args in ["wasm --small --no-opt", "macos-arm64 --small", "linux-x86_64 --stoppable", "web --stoppable"] {
        let args: Vec<&str> = ["build", source.to_str().unwrap(), "--target"].into_iter().chain(args.split(' ')).collect();
        let res = vow(&args);
        assert!(res.status == Some(2) && res.stderr.contains(args[4]), "{args:?}: {:?} {}", res.status, res.stderr);
    }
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
