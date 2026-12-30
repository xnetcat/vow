//! The modules of the standard library that are written in Vow alone: containers, text formats, numbers.
//! `tests/std/NAME.vow` holds the tests of `std/NAME.vow`. Each file runs under `vow test`, and once more
//! as one program for WebAssembly under Node, where a heap block that is still in use at the end fails it.

mod common;
use common::*;

use std::process::Command;
use std::time::Duration;

/// Runs the tests of `tests/std/NAME.vow` on both targets.
fn passes(name: &str) {
    let file = root().join(format!("crates/cli/tests/std/{name}.vow"));
    let text = std::fs::read_to_string(&file).expect("read");
    let tests: Vec<&str> = text
        .lines()
        .filter_map(|l| l.strip_prefix("proc ")?.split_once("() -> Bool"))
        .map(|(n, _)| n)
        .filter(|n| n.starts_with("test."))
        .collect();
    assert_eq!(tests.len(), text.matches("proc test.").count(), "{name}: a test that this function does not see");
    let native = run_cmd(Command::new(vow_bin()).args(["test", s(&file), "--timeout", "100"]), Duration::from_secs(300));
    assert_eq!(native.status, Some(0), "{name}:\n{}{}", native.stdout, native.stderr);
    assert!(native.stdout.contains(&format!("{} passed, 0 failed", tests.len())), "{name}:\n{}", native.stdout);

    let dir = TempDir::new(name);
    let calls: String =
        tests.iter().map(|t| format!("  io.print_str(if {t}() {{ \"\\nok {t}\\n\" }} else {{ \"\\nfailed {t}\\n\" }});\n")).collect();
    let all = dir.path("all.vow");
    std::fs::write(&all, format!("{text}\nproc main() -> i64 {{\n{calls}  0\n}}\n")).expect("write");
    let wasm = dir.path("all.wasm");
    let built = vow(&["build", s(&all), "--target", "wasm", "-o", s(&wasm)]);
    assert_eq!(built.status, Some(0), "{name}:\n{}", built.stderr);
    let threads = std::fs::read(&wasm).expect("read").windows(11).any(|w| w == b"vow.threads");
    let runner = root().join("crates/cli/tests/run_wasm.mjs");
    let mut node = if threads { in_engine("node", &wasm) } else { Command::new("node") };
    let out = if threads { node.env("VOW_LIVE", "1") } else { node.arg(&runner).arg(&wasm) };
    let out = run_cmd(out, Duration::from_secs(300));
    assert_eq!(out.status, Some(0), "{name} in WebAssembly:\n{}{}", out.stdout, out.stderr);
    assert!(!threads || out.stderr == "live: {\"blocks\":0,\"bytes\":0}\n", "{name} in WebAssembly:\n{}", out.stderr);
    for t in &tests {
        assert!(out.stdout.contains(&format!("\nok {t}\n")), "{name}: {t} in WebAssembly");
    }
}

/// No module adds an assumption: the kernel proves all of it from the laws of the library.
fn adds_nothing_to_trust(name: &str) {
    let text = std::fs::read_to_string(root().join(format!("std/{name}.vow"))).expect("read");
    for line in text.lines() {
        assert!(!line.starts_with("axiom ") && !line.starts_with("builtin "), "std/{name}.vow: {line}");
    }
}

macro_rules! modules {
    ($($name:ident)*) => {
        const WITH_TESTS: &[&str] = &[$(stringify!($name)),*];
        $(
        #[test]
        fn $name() {
            adds_nothing_to_trust(stringify!($name));
            passes(stringify!($name));
        }
        )*
    };
}

modules! { cookie deque heap set intset ordmap encoding url args cli row regex bigint decimal csv log path uuid semver gzip calendar md toml diff fake fake_http model search sums json zone dates cron unicode yaml msgpack cbor protobuf xml jwt rational matrix stats fft graph lru trie bloom fuzzy rrule grammar jsonrpc checksum blake3 inflate deflate lz4 snappy zstd brotli xz archive tar zip image png jpeg gif sort sorted map api soa cells vt tui arena winpath }

/// A hash of more bytes than there is room for ends at once, as `sha3.shake` does: it gives no text of no bytes, and does
/// not fill the memory first.
#[test]
fn a_length_that_cannot_be_had() {
    let dir = TempDir::new("blake3-length");
    for n in ["9223372036854775807", "1152921504606846977", "1000000000000000"] {
        let source = dir.path("length.vow");
        let program = format!(
            "import \"std/blake3.vow\";\nproc main() {{\n  let h = blake3.finish(blake3.start(), {n});\n  print_line(Str.len(h));\n  Str.drop(h);\n}}\n"
        );
        std::fs::write(&source, program).expect("write");
        let out = run_cmd(Command::new(vow_bin()).args(["run", s(&source)]), Duration::from_secs(60));
        assert_ne!(out.status, Some(0), "{n}:\n{}", out.stdout);
        assert!(out.stderr.contains("out of memory"), "{n}:\n{}{}", out.stdout, out.stderr);
    }
}

/// What `\b` under `(?u)` finds, beside Rust's `regex` crate. It is a part of `std/regex.vow`.
#[test]
fn regex_words() {
    passes("regex_words");
}

/// The hashes of `std/crypto`, for every length around the end of a block.
#[test]
fn sha() {
    passes("sha");
}

/// What unpacks data or reads a picture takes every number as its limit.
#[test]
fn any_limit() {
    passes("any_limit");
}

/// The numbers of a fixed width.
#[test]
fn widths() {
    for module in ["u8", "u16", "u32", "u64", "i8", "i16", "i32", "i128", "usize"] {
        adds_nothing_to_trust(module);
    }
    passes("widths");
    passes("widths_ends");
}

/// The transform behind long products, which `tests/std/bigint.vow` tests.
#[test]
fn ntt() {
    adds_nothing_to_trust("ntt");
}

/// What `auto` knows of `vec.Vec`, whose laws are part of what is trusted.
#[test]
fn vec() {
    passes("vec");
    passes("parts");
    passes("ip");
}

/// The elements of a `text.List`. The module has builtins of its own, so it is not one of those that add nothing.
#[test]
fn text() {
    passes("text");
}

/// Searches of several modules that may not go on beyond their part of a text.
#[test]
fn searches() {
    passes("searches");
}

/// The keys and the colours of a terminal. The rest of `std/term.vow` needs one: `tests/term.rs`.
#[test]
fn term() {
    passes("term");
}

/// What makes values for tests, which talks to `vow test` through two functions that are built in.
#[test]
fn gen() {
    passes("gen");
}

/// Compares `std/NAME.vow` with Node: `tests/std/peer/NAME.mjs` makes random and damaged inputs and knows
/// the answers, `tests/std/peer/NAME.vow` answers them.
fn agrees_with_node(name: &str) {
    let peer = root().join("crates/cli/tests/std/peer");
    let dir = TempDir::new(&format!("peer-{name}"));
    // Without the ending Node does not find it on Windows.
    let program = dir.path(&format!("peer{}", std::env::consts::EXE_SUFFIX));
    let built = vow(&["build", s(&peer.join(format!("{name}.vow"))), "--target", native(), "-o", s(&program)]);
    assert_eq!(built.status, Some(0), "{name}:\n{}", built.stderr);
    let out = run_cmd(Command::new("node").arg(peer.join(format!("{name}.mjs"))).arg(&program), Duration::from_secs(300));
    assert_eq!(out.status, Some(0), "{name}:\n{}{}", out.stdout, out.stderr);
    out.stdout.lines().filter(|l| l.starts_with("skipped")).for_each(|l| println!("{l}"));
}

macro_rules! peers {
    ($($test:ident $name:ident)*) => {$(
        #[test]
        fn $test() {
            agrees_with_node(stringify!($name));
        }
    )*};
}

peers! { encoding_like_node encoding url_like_node url args_like_node args regex_like_node regex bigint_like_node bigint decimal_like_node decimal csv_like_node csv log_like_node log path_like_node path paths_of_windows_like_node winpath uuid_like_node uuid semver_like_node semver gzip_like_node gzip calendar_like_node calendar unicode_like_node unicode checksum_like_node checksum blake3_like_reference blake3 lz4_like_reference lz4 zstd_like_node zstd brotli_like_node brotli xz_like_liblzma xz archives_like_reference archive image_like_floating_point image png_like_reference png jpeg_like_floating_point jpeg gif_like_reference gif streams_like_one_call pieces }

/// Uses of the library that its types are there to refuse: each file in `tests/std/rejected` fails with the code in its first line only.
#[test]
fn what_the_types_of_the_library_refuse() {
    let mut n = 0;
    for file in std::fs::read_dir(root().join("crates/cli/tests/std/rejected")).expect("read") {
        let file = file.expect("read").path();
        let text = std::fs::read_to_string(&file).expect("read");
        let code = text.lines().next().and_then(|l| l.strip_prefix("// expect: ")).expect("an `// expect: CODE` line");
        let r = vow(&["check", s(&file)]);
        assert_eq!(r.status, Some(1), "{}", file.display());
        assert!(r.stderr.contains(&format!("error[{code}]")) && r.stderr.contains("\n1 error(s)"), "{}: {}", file.display(), r.stderr);
        n += 1;
    }
    assert!(n > 2, "{n} files");
}

/// Compares `std/NAME.vow` with Python and what it has in its own library: `ci/data_test.py` makes the inputs and knows the answers.
fn agrees_with_python(name: &str) {
    let dir = TempDir::new(&format!("python-{name}"));
    let program = dir.path("peer");
    let source = root().join(format!("crates/cli/tests/std/peer/{name}.vow"));
    let built = vow(&["build", s(&source), "--target", native(), "-o", s(&program)]);
    assert_eq!(built.status, Some(0), "{name}:\n{}", built.stderr);
    let out = run_cmd(Command::new("python3").arg(root().join("ci/data_test.py")).arg(name).arg(&program), Duration::from_secs(300));
    assert_eq!(out.status, Some(0), "{name}:\n{}{}", out.stdout, out.stderr);
    for why in out.stdout.lines().filter_map(|l| l.strip_prefix("left out: ")) {
        println!("skipped: {why}");
    }
}

macro_rules! pythons {
    ($($test:ident $name:ident)*) => {$(
        #[test]
        fn $test() {
            agrees_with_python(stringify!($name));
        }
    )*};
}

pythons! { zone_like_python zone dates_like_python dates cron_like_python cron yaml_like_python yaml msgpack_like_python msgpack cbor_like_python cbor protobuf_like_python protobuf xml_like_python xml jwt_like_python jwt rational_like_python rational matrix_like_python matrix stats_like_python stats fft_like_python fft graph_like_python graph lru_like_python lru trie_like_python trie bloom_like_python bloom fuzzy_like_python fuzzy rrule_like_python rrule grammar_like_python grammar jsonrpc_like_python jsonrpc damaged_like_python damaged }

/// Every function of these modules that docs/LIBRARY.md and docs/DATA.md name is declared, in the module or among its laws.
#[test]
fn the_library_text_names_what_is_there() {
    let read = |name: &str| std::fs::read_to_string(root().join(name)).expect("read");
    let text = read("docs/LIBRARY.md") + &read("docs/DATA.md");
    // The laws of a module may stand in several files, such as those of `bigint`.
    let laws: String = vow_files(&root().join("std/laws")).iter().map(|p| std::fs::read_to_string(p).expect("read")).collect();
    let mut seen = 0;
    for name in text.split(|c: char| !(c.is_ascii_alphanumeric() || c == '_' || c == '.')) {
        let Some((module, item)) = name.trim_end_matches('.').split_once('.') else { continue };
        if item == "vow" || !WITH_TESTS.contains(&module) {
            continue;
        }
        let mut source = std::fs::read_to_string(root().join(format!("std/{module}.vow"))).expect("read");
        source += &laws;
        let item = item.split('.').next().unwrap_or(item);
        let declared = ["fn", "proc", "type", "service", "const", "interface"].iter().any(|k| {
            source.lines().any(|l| {
                l.strip_prefix(&format!("{k} {module}.{item}"))
                    .is_some_and(|rest| !rest.starts_with(|c: char| c.is_ascii_alphanumeric() || c == '_'))
            })
        });
        assert!(declared, "the documents name `{module}.{item}`, which std/{module}.vow does not declare");
        seen += 1;
    }
    assert!(seen > 20, "{seen} names");
}

/// The laws of maps prove what is so and nothing else: the same text with one word changed is refused.
#[test]
fn the_laws_of_maps_prove_no_more_than_is_so() {
    let dir = TempDir::new("map_laws");
    let program = |claim: &str, uses: &str| {
        let file = dir.path("main.vow");
        let text = format!(
            "import \"std/map.vow\";\nimport \"std/laws/map.vow\";\n\
             fn claim(ghost m: map.Map(i64), ghost a: Str, ghost b: Str, ghost right: map.Right(i64, m)) -> {claim}\n  \
             where room: map.len(m) < 3221225472, ne: !Str.eq(a, b) {{\n  ghost let is = {uses};\n  auto\n}}\n\
             proc main() -> i64 {{ 0 }}\n"
        );
        std::fs::write(&file, text).expect("write");
        vow(&["check", s(&file)]).status == Some(0)
    };
    let same = "map.get_set(right, a, 7, 0)";
    let other = "map.get_set_other(right, a, 7, b, 0)";
    assert!(program("map.get(map.set(m, a, 7), a, 0) == 7", same));
    assert!(!program("map.get(map.set(m, a, 7), a, 0) == 8", same));
    assert!(!program("map.get(map.set(m, a, 7), b, 0) == 7", same));
    assert!(program("map.get(map.set(m, a, 7), b, 0) == map.get(m, b, 0)", other));
    assert!(!program("map.get(map.set(m, a, 7), a, 0) == map.get(m, a, 0)", other));
    assert!(!program("map.get(map.set(m, a, 7), a, 0) == map.get(m, a, 0)", "map.get_set_other(right, a, 7, a, 0)"));
    assert!(!program("map.len(map.set(m, a, 7)) == map.len(m) + 1", "map.len_put(map.set_put(right, a, 7))"));
    let old = "fn(old) => match old { none => 1, some(n) => n +% 1 }";
    let same = format!("map.get_change(right, a, {old}, 0)");
    let changed = |at: &str, is: &str| format!("map.get(map.change(m, a, {old}), {at}, 0) == {is}");
    assert!(program(&changed("a", "map.look(m, a, 1, fn(n) => n +% 1)"), &same));
    assert!(!program(&changed("a", "map.look(m, a, 0, fn(n) => n +% 1)"), &same));
    assert!(!program(&changed("a", "map.look(m, b, 1, fn(n) => n +% 1)"), &same));
    let other = |key: &str| format!("map.get_change_other(right, a, {old}, {key}, 0)");
    assert!(program(&changed("b", "map.get(m, b, 0)"), &other("b")));
    assert!(!program(&changed("b", "map.get(m, a, 0)"), &other("b")));
    assert!(!program(&changed("a", "map.get(m, a, 0)"), &other("a")));
}

/// The laws of queues prove what is so and nothing else.
#[test]
fn the_laws_of_queues_prove_no_more_than_is_so() {
    let dir = TempDir::new("deque_laws");
    let program = |claim: &str, uses: &str| {
        let file = dir.path("main.vow");
        let text = format!(
            "import \"std/deque.vow\";\nimport \"std/laws/deque.vow\";\nimport \"std/laws/lawseq.vow\";\n\
             fn claim(ghost d: deque.Deque(i64), ghost a: i64, ghost b: i64) -> Eq(lawseq.Seq(i64), {claim})\n  \
             where room: 0 <= deque.len(d) && deque.len(d) < 1000, some: 2 < deque.len(d) {{\n  ghost let is = {uses};\n  auto\n}}\n\
             proc main() -> i64 {{ 0 }}\n"
        );
        std::fs::write(&file, text).expect("write");
        vow(&["check", s(&file)]).status == Some(0)
    };
    let back = "deque.items_push_back(i64, d, a)";
    assert!(program("deque.items(deque.push_back(d, a)), lawseq.append(deque.items(d), lawseq.one(a))", back));
    assert!(!program("deque.items(deque.push_back(d, a)), lawseq.append(deque.items(d), lawseq.one(b))", back));
    assert!(!program("deque.items(deque.push_back(d, a)), lawseq.Seq.more(a, deque.items(d))", back));
    let front = "deque.items_pop_front(i64, d)";
    let (rest, value) = ("deque.items(deque.pop_front(d).rest)", "deque.pop_front(d).value");
    assert!(program(&format!("deque.items(d), lawseq.Seq.more({value}, {rest})"), front));
    assert!(!program(&format!("deque.items(d), {rest}"), front));
    assert!(!program(&format!("deque.items(d), lawseq.append({rest}, lawseq.one({value}))"), front));
    let swap = "deque.items_swap(i64, d, 1, a)";
    assert!(program("deque.items(deque.swap(d, 1, a).rest), lawseq.set(deque.items(d), 1, a)", swap));
    assert!(!program("deque.items(deque.swap(d, 1, a).rest), lawseq.set(deque.items(d), 2, a)", swap));
    assert!(!program("deque.items(deque.swap(d, 1, a).rest), deque.items(d)", swap));
}

#[test]
fn the_laws_of_ordered_maps_prove_no_more_than_is_so() {
    let dir = TempDir::new("ordmap_laws");
    let program = |claim: &str, given: &str, uses: &str| {
        let file = dir.path("main.vow");
        let text = format!(
            "import \"std/laws/ordmap.vow\";\nimport \"std/laws/lawseq.vow\";\nimport \"std/laws/ordtree.vow\";\nimport \"std/ordmap.vow\";\nimport \"std/sort.vow\";\n\
             fn le(x: i64, y: i64) -> Bool {{ x <= y }}\n\
             fn claim(ghost order: sort.Preorder(i64, le), ghost m: ordmap.Map(i64, i64, le), ghost right: ordmap.Right(i64, i64, le, m), ghost a: i64, ghost b: i64)\n  \
             -> {claim} where room: ordmap.room(i64, i64, le, m){given} {{\n  ghost let is = {uses};\n  auto\n}}\n\
             proc main() -> i64 {{ 0 }}\n"
        );
        std::fs::write(&file, text).expect("write");
        vow(&["check", s(&file)]).status == Some(0)
    };
    let set = "ordmap.set(i64, i64, le, m, a, 5)";
    let same = "ordmap.get_set(order, m, a, 5, 0, right, room)";
    assert!(program(&format!("ordmap.get({set}, a, 0) == 5"), "", same));
    assert!(!program(&format!("ordmap.get({set}, a, 0) == 6"), "", same));
    assert!(!program(&format!("ordmap.get({set}, b, 0) == 5"), "", same));
    let other = "ordmap.get_set_other(order, m, a, 5, b, 0, right, room, auto)";
    assert!(program(&format!("ordmap.get({set}, b, 0) == ordmap.get(m, b, 0)"), ", ne: a != b", other));
    assert!(!program(&format!("ordmap.get({set}, b, 0) == ordmap.get(m, b, 0)"), ", ne: a <= b", other));
    assert!(!program(&format!("ordmap.get({set}, b, 0) == ordmap.get(m, a, 0)"), ", ne: a != b", other));
    let insert = "ordmap.done(ordmap.insert(i64, i64, le, m, a, 5)).m";
    let same = "ordmap.get_insert(order, m, a, 5, 0, right, room)";
    assert!(program(&format!("ordmap.get({insert}, a, 0) == 5"), "", same));
    assert!(!program(&format!("ordmap.get({insert}, b, 0) == 5"), "", same));
    let other = "ordmap.get_insert_other(order, m, a, 5, b, 0, right, room, auto)";
    assert!(program(&format!("ordmap.get({insert}, b, 0) == ordmap.get(m, b, 0)"), ", ne: a != b", other));
    assert!(!program(&format!("ordmap.get({insert}, b, 0) == ordmap.get(m, b, 0)"), ", ne: a <= b", other));
    let has = "ordmap.has_insert(order, m, a, 5, right, room)";
    assert!(program(&format!("ordmap.has({insert}, a)"), "", has));
    assert!(!program(&format!("ordmap.has({insert}, b)"), "", has));
    let len = "ordmap.len_is(i64, i64, le, m, right)";
    assert!(program("ordmap.len(m) == lawseq.len(ordmap.items(i64, i64, le, m))", "", len));
    assert!(!program("ordmap.len(m) == lawseq.len(ordmap.items(i64, i64, le, m)) +% 1", "", len));
    // The entry at the place that `ordmap.first` or `ordmap.last` gives, and that of a list.
    let end = |place: &str, of: &str| {
        let there = format!("ordmap.there(i64, i64, le, m, ordmap.{place}(i64, i64, le, m)).entry");
        format!("Eq(lawseq.Opt(ordtree.Entry(i64, i64)), {there}, lawseq.{of}(ordmap.items(i64, i64, le, m), lawseq.Opt.none()))")
    };
    for (place, not) in [("first", "last"), ("last", "first")] {
        let law = format!("ordmap.{place}_is(i64, i64, le, m, right)");
        assert!(program(&end(place, place), "", &law), "{place}");
        assert!(!program(&end(place, not), "", &law), "{place}");
        assert!(!program(&end(not, place), "", &law), "{place}");
    }
}

/// `ordmap.Right` says how many entries there are: with another number the map is not right.
#[test]
fn an_ordered_map_with_a_wrong_number_of_entries_is_not_right() {
    let dir = TempDir::new("ordmap_count");
    let file = dir.path("main.vow");
    let with = |count: &str| {
        let text = format!(
            "import \"std/laws/ordmap.vow\";\nimport \"std/ordmap.vow\";\nimport \"std/vec.vow\";\n\
             fn le(x: i64, y: i64) -> Bool {{ x <= y }}\n\
             fn claim(ghost nodes: vec.Vec(ordmap.Node(i64, i64)), ghost spare: vec.Vec(i64), ghost root: i64, ghost height: i64,\n  \
             ghost a: i64, ghost b: i64, right: ordmap.Right(i64, i64, le, ordmap.Map.map(i64, i64, le, nodes, spare, root, height, a)))\n  \
             -> ordmap.Right(i64, i64, le, ordmap.Map.map(i64, i64, le, nodes, spare, root, height, {count})) {{\n  \
             match right {{ right(low, high, empty, tree, count) => ordmap.Right.right(\n    \
             i64, i64, le, ordmap.Map.map(i64, i64, le, nodes, spare, root, height, {count}), low, high, empty, tree, count) }}\n}}\n\
             proc main() -> i64 {{ 0 }}\n"
        );
        std::fs::write(&file, text).expect("write");
        vow(&["check", s(&file)])
    };
    let (same, other) = (with("a"), with("b"));
    assert_eq!(same.status, Some(0), "{}{}", same.stdout, same.stderr);
    assert_ne!(other.status, Some(0));
    assert!(other.stderr.contains("E2002") || other.stdout.contains("E2002"), "{}{}", other.stdout, other.stderr);
}

/// All names of the library are taken, and a program that was right before the laws had lists has its own `seq.*`.
#[test]
fn a_program_with_a_module_seq_of_its_own_uses_the_laws() {
    let dir = TempDir::new("own_seq");
    let file = dir.path("main.vow");
    std::fs::write(
        &file,
        "import \"std/laws/intmap.vow\";\nimport \"std/laws/map.vow\";\nimport \"std/laws/ordcut.vow\";\n\
         type seq.Seq { nil, cons(head: i64, tail: seq.Seq) }\n\
         fn seq.len(s: seq.Seq) -> i64 {\n  match s {\n    nil => 0,\n    cons(h, t) => 1 +% seq.len(t),\n  }\n}\n\
         proc main() -> i64 { seq.len(seq.Seq.cons(1, seq.Seq.nil)) }\n",
    )
    .expect("write");
    let r = vow(&["check", s(&file)]);
    assert_eq!(r.status, Some(0), "{}{}", r.stdout, r.stderr);
}

/// The laws of `std/laws/ordcut.vow`: the key that was taken out is gone, the others have what they had, and no more.
#[test]
fn the_laws_of_what_is_taken_out_of_an_ordered_map_prove_no_more_than_is_so() {
    let dir = TempDir::new("ordcut_laws");
    let program = |claim: &str, given: &str, uses: &str| {
        let file = dir.path("main.vow");
        let text = format!(
            "import \"std/laws/ordcut.vow\";\nimport \"std/laws/ordmap.vow\";\nimport \"std/laws/lawseq.vow\";\nimport \"std/ordmap.vow\";\nimport \"std/sort.vow\";\n\
             fn le(x: i64, y: i64) -> Bool {{ x <= y }}\n\
             fn claim(ghost order: sort.Preorder(i64, le), ghost m: ordmap.Map(i64, i64, le), ghost u: ordmap.Map(i64, i64, le),\n  \
             ghost right: ordmap.Right(i64, i64, le, m), ghost a: i64, ghost b: i64, ghost left: ordmap.Left(i64, i64),\n  \
             ghost w: ordcut.Without(i64, i64, le, m, a, left, u), ghost k: i64, ghost v: i64,\n  \
             ghost first: Eq(ordmap.Removed(i64, i64, le), ordmap.pop_first(i64, i64, le, m), ordmap.Removed.removed(i64, i64, le, u, k, v)))\n  \
             -> {claim}{given} {{\n  {uses}\n}}\n\
             proc main() -> i64 {{ 0 }}\n"
        );
        std::fs::write(&file, text).expect("write");
        vow(&["check", s(&file)]).status == Some(0)
    };
    let gone = "ghost let is = ordcut.get_without(order, m, u, a, left, 7, w); auto";
    assert!(program("ordmap.get(u, a, 7) == 7", "", gone));
    assert!(!program("ordmap.get(u, b, 7) == 7", "", gone));
    assert!(!program("ordmap.get(m, a, 7) == 7", "", gone));
    let other = "ghost let is = ordcut.get_without_other(order, m, u, a, left, b, 7, right, w, auto); auto";
    assert!(program("ordmap.get(u, b, 7) == ordmap.get(m, b, 7)", " where ne: a != b", other));
    assert!(!program("ordmap.get(u, b, 7) == ordmap.get(m, b, 7)", " where ne: a <= b", other));
    let items = |entries: &str| format!("Eq(lawseq.Seq(ordtree.Entry(i64, i64)), ordmap.items(i64, i64, le, m), {entries})");
    let popped = "eq.trans(ordcut.pop_first_removed(i64, i64, le, m, u, k, v, right, first).is, auto)";
    let rest = "ordmap.items(i64, i64, le, u)";
    assert!(program(&items(&format!("lawseq.Seq.more(ordtree.Entry.entry(k, v), {rest})")), "", popped));
    assert!(!program(&items(&format!("lawseq.append({rest}, lawseq.one(ordtree.Entry.entry(k, v)))")), "", popped));
    assert!(!program(&items(rest), "", popped));
}

/// `sort.stable_keeps` is about the stable sort and about elements that may both stand first.
#[test]
fn the_laws_of_sorting_prove_no_more_than_is_so() {
    let dir = TempDir::new("sort_laws");
    let program = |sort: &str, tie: &str, less: &str| {
        let file = dir.path("main.vow");
        let text = format!(
            "import \"std/sort.vow\";\nimport \"std/laws/sort.vow\";\nimport \"std/vec.vow\";\n\
             type P : Own {{ p(n: i64, id: i64) }}\nfn le(ref a: P, ref b: P) -> Bool {{ a.n <= b.n }}\n\
             fn order() -> sort.Preorder(P, le) {{\n  \
             sort.Preorder.preorder(P, le, fn(x, y, ghost no) => auto, fn(x, y, z, ghost xy, ghost yz) => auto)\n}}\n\
             fn claim(ref v: vec.Vec(P), i: i64, j: i64) -> sort.place(vec.len(v), {sort}_sorted(v, le).swaps, i)\n  \
             {less} sort.place(vec.len(v), {sort}_sorted(v, le).swaps, j)\n  \
             where 0 <= i, i < j, j < vec.len({sort}(v, le)), room: vec.len(v) < 1000,\n    \
             tie: vec.at({sort}(v, le), i).n {tie} vec.at({sort}(v, le), j).n {{\n  \
             sort.stable_keeps(P, v, le, order(), i, j)\n}}\nproc main() -> i64 {{ 0 }}\n"
        );
        std::fs::write(&file, text.replace("sort.vec_sorted", "sort.sorted")).expect("write");
        vow(&["check", s(&file)]).status == Some(0)
    };
    assert!(program("sort.stable", "==", "<"));
    assert!(!program("sort.stable", "<=", "<"), "elements that are not equal may have changed places");
    assert!(!program("sort.stable", "==", ">"));
    assert!(!program("sort.vec", "==", "<"), "`sort.vec` is not stable");
}

/// `examples/times.vow` with arguments, on both targets: what it prints, the help text, and an error.
#[test]
fn the_example_with_arguments() {
    let file = root().join("examples/times.vow");
    let dir = TempDir::new("times");
    let (exe, wasm) = (dir.path("times"), dir.path("times.wasm"));
    for (target, to) in [(native(), &exe), ("wasm", &wasm)] {
        let built = vow(&["build", s(&file), "--target", target, "-o", s(to)]);
        assert_eq!(built.status, Some(0), "{}", built.stderr);
    }
    let runner = root().join("crates/cli/tests/run_wasm.mjs");
    let help = "Usage: times [OPTIONS] ROWS\n\nPrints a table of products.\n\nArguments:\n  ROWS                How many rows. From 1 to 1000.\n\nOptions:\n";
    for (args, status, starts, error) in [
        (&["2", "--columns=3", "-nt", "Six", "-b", ", "][..], 0, "Six\n1: 1, 2, 3\n2: 2, 4, 6\n", ""),
        (&["2"], 0, "1\t2\n2\t4\n", ""),
        (&["2", "--help"], 0, help, ""),
        (&["2", "-c", "0"], 2, "", "times: -c: \"0\" is not a whole number from 1 to 1000\nTry 'times --help'.\n"),
        (&[], 2, "", "times: ROWS is missing\nTry 'times --help'.\n"),
    ] {
        let native = run_cmd(Command::new(&exe).args(args), Duration::from_secs(60));
        assert_eq!((native.status, native.stderr.as_str()), (Some(status), error), "{args:?}");
        assert!(native.stdout.starts_with(starts) && native.stdout.is_empty() == starts.is_empty(), "{args:?}:\n{}", native.stdout);
        let web = run_cmd(Command::new("node").arg(&runner).arg(&wasm).args(args), Duration::from_secs(60));
        assert_eq!((web.status, web.stderr.as_str()), (Some(0), error), "{args:?} in WebAssembly");
        assert_eq!(web.stdout, format!("{}main: {status}\n", native.stdout), "{args:?} in WebAssembly");
    }
}

/// `examples/todo.vow` with arguments: what it says, in which file it writes, and that bash completes
/// its commands, options and choices.
#[test]
fn the_example_with_commands() {
    let file = root().join("examples/todo.vow");
    let dir = TempDir::new("todo");
    let exe = dir.path("todo");
    let built = vow(&["build", s(&file), "--target", native(), "-o", s(&exe)]);
    assert_eq!(built.status, Some(0), "{}", built.stderr);
    let list = dir.path("list.txt");
    let run = |args: &[&str]| {
        let mut c = Command::new(&exe);
        let out = run_cmd(c.args(args).env("TODO_FILE", &list), Duration::from_secs(60));
        (out.status, out.stdout, out.stderr)
    };
    let said = |status: i32, out: &str, err: &str| (Some(status), out.to_string(), err.to_string());
    assert_eq!(run(&["list"]), said(0, "", ""));
    assert_eq!(run(&["add", "water the plants", "--priority", "high"]), said(0, "", ""));
    assert_eq!(
        run(&["add", "-pLOW", "x"]).2,
        "todo add: --priority: \"LOW\" is none of low, normal, high\n`todo add --help` shows how it is used\n"
    );
    assert_eq!(run(&["add", "sleep"]), said(0, "", ""));
    assert_eq!(run(&["done", "1"]), said(0, "", ""));
    assert_eq!(run(&["list"]), said(0, "2. sleep (normal)\n", ""));
    assert_eq!(run(&["list", "-an", "1"]), said(0, "1. x water the plants (high)\n", ""));
    assert_eq!(run(&["done", "0"]), said(2, "", "todo done: this does not hold: 1 <= number\n`todo done --help` shows how it is used\n"));
    assert_eq!(run(&["done", "7"]), said(1, "", "there is no number 7\n"));
    assert_eq!(run(&["--file", s(&dir.path("no")), "list"]), said(0, "", ""));
    assert_eq!(run(&["--version"]), said(0, "todo 1.0\n", ""));
    assert_eq!(std::fs::read_to_string(&list).expect("the list"), "x water the plants (high)\nsleep (normal)\n");
    // What bash offers for the last word. The `bash` that Windows finds first is the one of its Linux, which may not be there.
    if cfg!(windows) {
        println!("skipped: completions in bash");
        return;
    }
    let ask = r#"eval "$("$TODO" --completions bash)"
c() { COMP_WORDS=("$@"); COMP_CWORD=$(($#-1)); COMPREPLY=(); _todo; echo "${COMPREPLY[*]}"; }
c todo ""; c todo a; c todo -f add ""; c todo add x --p; c todo add x -p ""; c todo list -"#;
    let out = run_cmd(Command::new("bash").args(["--norc", "-c", ask]).env("TODO", &exe), Duration::from_secs(60));
    assert_eq!(
        (out.stdout.as_str(), out.stderr.as_str()),
        (
            "add list done --file -f --help\nadd\nadd list done --file -f --help\n--priority\nlow normal high\n--all -a --most -n --help\n",
            ""
        )
    );
}

/// `examples/pages.vow` makes the pages of two files that link to each other, and says which file it could not read.
#[test]
fn the_example_that_makes_pages() {
    let dir = TempDir::new("pages");
    let (exe, a, b, out) = (dir.path("pages"), dir.path("a.md"), dir.path("b.md"), dir.path("site"));
    let built = vow(&["build", s(&root().join("examples/pages.vow")), "--target", native(), "-o", s(&exe)]);
    assert_eq!(built.status, Some(0), "{}", built.stderr);
    std::fs::write(&a, "# One & \\<two>\n\n## Next\n\n[to b](b.md#there) [out](https://c.d/e.md) <b>\n").expect("write");
    std::fs::write(&b, "no heading").expect("write");
    let missing = dir.path("c.md");
    // `std/path.vow` takes names apart at `/`.
    let args = [&out, &a, &b, &missing].map(|p| s(p).replace(std::path::MAIN_SEPARATOR, "/"));
    let run = run_cmd(Command::new(&exe).args(args), Duration::from_secs(60));
    assert_eq!((run.status, run.stdout.as_str()), (Some(1), ""));
    assert!(run.stderr.ends_with("c.md: no such file or directory\n"), "{}", run.stderr);
    let page = |name: &str| std::fs::read_to_string(out.join(name)).expect("read");
    let start = "<!DOCTYPE html>\n<html lang=\"en\">\n<meta charset=\"utf-8\">\n<title>";
    let want = concat!(
        "One &amp; &lt;two&gt;</title>\n<nav>\n<ul>\n<li><a href=\"#next\">Next</a></li>\n</ul>\n</nav>\n<main>\n",
        "<h1 id=\"one--two\"><a href=\"#one--two\">One &amp; &lt;two&gt;</a></h1>\n<h2 id=\"next\"><a href=\"#next\">Next</a></h2>\n",
        "<p><a href=\"b.html#there\">to b</a> <a href=\"https://c.d/e.md\">out</a> &lt;b&gt;</p>\n</main>\n</html>\n",
    );
    assert_eq!(page("a.html"), format!("{start}{want}"));
    assert_eq!(page("b.html"), format!("{start}b.html</title>\n<nav>\n<ul>\n</ul>\n</nav>\n<main>\n<p>no heading</p>\n</main>\n</html>\n"));
}

/// `examples/toml2json.vow`: the JSON of a file with each kind of value, and an error with its place.
#[test]
fn the_example_that_makes_json_of_toml() {
    let dir = TempDir::new("toml2json");
    let (exe, good, bad) = (dir.path("toml2json"), dir.path("good.toml"), dir.path("bad.toml"));
    let built = vow(&["build", s(&root().join("examples/toml2json.vow")), "--target", native(), "-o", s(&exe)]);
    assert_eq!(built.status, Some(0), "{}", built.stderr);
    std::fs::write(&good, "a = [1, 2.5, true, nan]\n[[b.c]]\nd = 1979-05-27\n[[b.c]]\n'e\"' = 07:32:00.5\n").expect("write");
    std::fs::write(&bad, "a = 1\n[b\n").expect("write");
    let convert = |file: &std::path::Path| run_cmd(Command::new(&exe).arg(file), Duration::from_secs(60));
    let run = convert(&good);
    assert_eq!((run.status, run.stderr.as_str()), (Some(0), ""));
    assert_eq!(run.stdout, "{\"a\":[1,2.5,true,null],\"b\":{\"c\":[{\"d\":\"1979-05-27\"},{\"e\\\"\":\"07:32:00.5\"}]}}\n");
    let run = convert(&bad);
    assert_eq!((run.status, run.stdout.as_str()), (Some(1), ""));
    assert!(run.stderr.ends_with("bad.toml: line 2, column 3: a `]` is expected here\n"), "{}", run.stderr);
}

/// `examples/udiff.vow`: a patch of two files, the second file again from the first one and the patch, and a patch that does not fit.
#[test]
fn the_example_that_makes_patches() {
    let dir = TempDir::new("udiff");
    let (exe, old, new, patch) = (dir.path("udiff"), dir.path("old"), dir.path("new"), dir.path("patch"));
    let built = vow(&["build", s(&root().join("examples/udiff.vow")), "--target", native(), "-o", s(&exe)]);
    assert_eq!(built.status, Some(0), "{}", built.stderr);
    std::fs::write(&old, "1\n2\n3\n4\n5\n6\n").expect("write");
    std::fs::write(&new, "1\n2\n3\n4\nx\n6").expect("write");
    let udiff = |args: &[&std::ffi::OsStr]| run_cmd(Command::new(&exe).current_dir(&dir.0).args(args), Duration::from_secs(60));
    let run = udiff(&["old".as_ref(), "new".as_ref()]);
    let hunk = "@@ -2,5 +2,5 @@\n 2\n 3\n 4\n-5\n-6\n+x\n+6\n\\ No newline at end of file\n";
    assert_eq!((run.status, run.stdout.as_str()), (Some(1), format!("--- old\n+++ new\n{hunk}").as_str()));
    std::fs::write(&patch, &run.stdout).expect("write");
    let run = udiff(&["--apply".as_ref(), old.as_os_str(), patch.as_os_str()]);
    assert_eq!((run.status, run.stdout.as_str()), (Some(0), "1\n2\n3\n4\nx\n6"));
    let run = udiff(&["--apply".as_ref(), new.as_os_str(), patch.as_os_str()]);
    assert_eq!((run.status, run.stdout.as_str()), (Some(2), ""));
    assert!(run.stderr.ends_with("patch: line 7: the text has another line here\n"), "{}", run.stderr);
    assert_eq!(udiff(&[old.as_os_str(), old.as_os_str()]).status, Some(0));
}

/// What was checked once is taken from the cache in every program that imports it: each declaration of the library has one
/// entry, which is found again. (`crates/play` packs these entries and relies on it.)
#[test]
fn every_module_is_checked_once() {
    let dir = TempDir::new("once");
    let cache = vow_cache::Cache::open(&dir.path("cache")).expect("a cache");
    // The declarations of a program with the module that both checkers had to look at.
    let checked = |module: &str| {
        let loaded = vow_cli::load::load("p.vow", Some(format!("import \"std/{module}\";\n")), vow_cli::FIRST_USER_FILE);
        let env = vow_cache::CachedEnv::with_recheck(Some(cache.clone()));
        let program = vow_cli::check_loaded(Box::new(env), &loaded.expect("the modules"));
        assert!(program.diags.is_empty(), "{:?}", program.diags[0]);
        program.checker.rechecked().expect("a second checker")
    };
    let modules = || vow_cli::STD_MODULES.iter().map(|(name, _)| *name);
    let all: usize = modules().map(checked).sum();
    let mut packed = std::collections::BTreeSet::new();
    cache.pack(&mut packed).expect("the entries");
    assert!(all > 4000 && all == packed.len(), "{all} declarations were checked, and {} have an entry", packed.len());
    let again: Vec<&str> = modules().filter(|m| checked(m) > 0).collect();
    assert_eq!(again, [""; 0], "these are checked again");
}

/// The laws of `std/laws/protobuf.vow` and `std/laws/encoding.vow`: what was written is read, at its place, and nothing else.
#[test]
fn the_laws_of_what_is_read_back_prove_no_more_than_is_so() {
    let dir = TempDir::new("back_laws");
    let program = |claim: &str, given: &str, uses: &str| {
        let file = dir.path("main.vow");
        let text = format!(
            "import \"std/laws/encoding.vow\";\nimport \"std/laws/protobuf.vow\";\nimport \"std/laws/text.vow\";\n\
             fn claim(ghost t: Str, ghost s: Str, ghost n: i64, ghost k: i64, {given}) -> {claim} where room: Str.len(s) < 1000 {{\n  {uses}\n}}\n\
             proc main() -> i64 {{ 0 }}\n"
        );
        std::fs::write(&file, text).expect("write");
        vow(&["check", s(&file)]).status == Some(0)
    };
    let begins = "ghost begins: text.Begins(t, protobuf.push_varint(s, n))";
    let uses = "ghost let len = begins.len; ghost let is = protobuf.varint_back(t, s, n, Str.len(t), begins); auto";
    let read = |at: &str, value: &str| {
        format!("Eq(protobuf.Varint, protobuf.varint(t, {at}, Str.len(t)), protobuf.Varint.varint({value}, Str.len(protobuf.push_varint(s, n))))")
    };
    assert!(program(&read("Str.len(s)", "n"), begins, uses));
    assert!(!program(&read("Str.len(s)", "k"), begins, uses));
    assert!(!program(&read("0", "n"), begins, uses));
    // The text has to begin with the number, and to hold all of it.
    assert!(!program(&read("Str.len(s)", "n"), "ghost begins: text.Begins(t, s)", uses));
    let short = "ghost let is = protobuf.varint_back(t, s, n, Str.len(s), begins); auto";
    assert!(!program(&read("Str.len(s)", "n"), begins, short));

    let begins = "ghost begins: text.Begins(t, text.push_char(s, n))";
    let uses = "ghost let put = encoding.char_back(s, n, auto); ghost let is = put.see(t, begins); auto";
    let seen = |value: &str| {
        format!("Eq(encoding.Seen, encoding.seen_at(t, Str.len(s), Str.len_nonneg(s)), encoding.Seen.seen({value}, encoding.size({value}), false))")
    };
    assert!(program(&seen("encoding.written(n)"), begins, uses));
    // `n` may be no character, and then U+FFFD stands there.
    assert!(!program(&seen("n"), begins, uses));
    assert!(program(&seen("n"), &format!("{begins}, ghost real: encoding.real(n)"), uses));
    let chars = "ghost v: vec.Vec(i64), ghost few: vec.len(v) < 1000";
    let all = "ghost real: (ghost j: i64) -> (ghost lo: 0 <= j) -> (ghost hi: j < vec.len(v)) -> encoding.real(vec.at(v, j))";
    let back = "Eq(vec.Vec(i64), encoding.chars(encoding.of_chars(v)), v)";
    assert!(program(back, &format!("{chars}, {all}"), "encoding.chars_back(v, real)"));
    assert!(!program(back, chars, "encoding.chars_back(v, fn(ghost j, ghost lo, ghost hi) => auto)"));
}

/// The laws of `std/laws/bigmul.vow`: a product is worth the product, its sign follows from both, and long numbers are not covered.
#[test]
fn the_laws_of_products_of_big_numbers_prove_no_more_than_is_so() {
    let dir = TempDir::new("bigmul_laws");
    let program = |claim: &str, digits: &str, uses: &str| {
        let file = dir.path("main.vow");
        let text = format!(
            "import \"std/laws/bigint.vow\";\nimport \"std/laws/bigmul.vow\";\n\
             fn claim(ref a: bigint.Int, ref b: bigint.Int, wa: bigint.Within(a, {digits}), wb: bigint.Within(b, {digits})) -> {claim} {{\n  {uses}\n}}\n\
             proc main() -> i64 {{ 0 }}\n"
        );
        std::fs::write(&file, text).expect("write");
        vow(&["check", s(&file)]).status == Some(0)
    };
    let sum = |part: &str, x: [&str; 4]| {
        format!(
            "Eq(natural.N, bigint.{part}(bigint.mul(a, b)), natural.add(natural.mul(bigint.{}(a), bigint.{}(b)), natural.mul(bigint.{}(a), bigint.{}(b))))",
            x[0], x[1], x[2], x[3]
        )
    };
    let law = |name: &str, digits: &str| format!("bigmul.{name}(a, b, {digits}, {digits}, wa, wb, refl(Bool, true))");
    let above = sum("above", ["above", "above", "below", "below"]);
    let below = sum("below", ["above", "below", "below", "above"]);
    assert!(program(&above, "200", &law("mul_above", "200")));
    assert!(program(&below, "200", &law("mul_below", "200")));
    assert!(!program(&below, "200", &law("mul_above", "200")));
    assert!(!program(&sum("above", ["above", "above", "above", "below"]), "200", &law("mul_above", "200")));
    // Beyond 200 by 1000 digits the program goes another way, of which nothing is proved.
    assert!(!program(&above, "201", &law("mul_above", "201")));
    let size = "bigint.Within(bigint.mul(a, b), 400)";
    assert!(program(size, "200", &law("mul_within", "200")));
    assert!(!program("bigint.Within(bigint.mul(a, b), 399)", "200", &law("mul_within", "200")));
}

/// The laws of `std/laws/bigdiv.vow`: the parts of a division by one digit, and not for a divisor that may be 0 or longer.
#[test]
fn the_laws_of_division_of_big_numbers_prove_no_more_than_is_so() {
    let dir = TempDir::new("bigdiv_laws");
    let program = |claim: &str, digits: &str, some: &str, uses: &str| {
        let file = dir.path("main.vow");
        let text = format!(
            "import \"std/laws/bigint.vow\";\nimport \"std/laws/bigdiv.vow\";\n\
             fn claim(ref a: bigint.Int, ref b: bigint.Int, wa: bigint.Within(a, 1000), wb: bigint.Within(b, {digits}){some}) -> {claim} {{\n  {uses}\n}}\n\
             proc main() -> i64 {{ 0 }}\n"
        );
        std::fs::write(&file, text).expect("write");
        vow(&["check", s(&file)]).status == Some(0)
    };
    let some = ", ghost some: 0 < b.m.len";
    let is = "bigdiv.Divides(a, b, bigint.div(a, b), bigint.rem(a, b))";
    let law = "bigdiv.div_is(a, b, 1000, wa, wb, some)";
    assert!(program(is, "1", some, law));
    // The parts change places, or the quotient is given for the remainder.
    assert!(!program("bigdiv.Divides(b, a, bigint.div(a, b), bigint.rem(a, b))", "1", some, law));
    assert!(!program("bigdiv.Divides(a, b, bigint.rem(a, b), bigint.div(a, b))", "1", some, law));
    // Nothing is said of a divisor that is 0 or has two digits.
    assert!(!program(is, "2", some, law));
    assert!(!program(is, "1", "", "bigdiv.div_is(a, b, 1000, wa, wb, auto)"));
    let less = |x: &str, y: &str| format!("natural.Less(bigint.value({x}.m), bigint.value({y}.m))");
    assert!(program(&less("bigint.rem(a, b)", "b"), "1", some, &format!("{law}.less")));
    assert!(!program(&less("b", "bigint.rem(a, b)"), "1", some, &format!("{law}.less")));
    assert!(program("bigint.Within(bigint.div(a, b), 1000)", "1", some, "bigdiv.div_within(a, b, 1000, wa, wb, some)"));
    assert!(!program("bigint.Within(bigint.div(a, b), 999)", "1", some, "bigdiv.div_within(a, b, 1000, wa, wb, some)"));
    assert!(program("bigint.Within(bigint.rem(a, b), 1)", "1", some, "bigdiv.rem_within(a, b, 1000, wa, wb, some)"));
}

/// The laws of `change` in `std/laws/intmap.vow`: what the function makes of the old value or of none, and only at its key.
#[test]
fn the_laws_of_a_changed_value_prove_no_more_than_is_so() {
    let dir = TempDir::new("change_laws");
    let program = |claim: &str, given: &str, uses: &str| {
        let file = dir.path("main.vow");
        let text = format!(
            "import \"std/intmap.vow\";\nimport \"std/laws/intmap.vow\";\nimport \"std/option.vow\";\n\
             fn more(old: option.Owned(i64)) -> i64 {{ match old {{ none => 1, some(x) => x +% 1 }} }}\n\
             fn claim(ghost m: intmap.Map(i64), ghost right: intmap.Right(i64, m), ghost a: i64, ghost b: i64) -> {claim}\n  \
             where room: intmap.len(m) < 1000{given} {{\n  ghost let is = {uses};\n  auto\n}}\n\
             proc main() -> i64 {{ 0 }}\n"
        );
        std::fs::write(&file, text).expect("write");
        vow(&["check", s(&file)]).status == Some(0)
    };
    let at = |none: i64, by: i64| {
        format!("Eq(i64, intmap.get(intmap.change(m, a, more), a, 0), intmap.look(i64, i64, m, a, {none}, fn(x: i64) => x +% {by}))")
    };
    let here = "intmap.get_change(right, a, more, 0)";
    assert!(program(&at(1, 1), "", here));
    assert!(!program(&at(0, 1), "", here));
    assert!(!program(&at(1, 2), "", here));
    let other = "intmap.get_change_other(right, a, more, b, 0)";
    let kept = "intmap.get(intmap.change(m, a, more), b, 0) == intmap.get(m, b, 0)";
    assert!(program(kept, ", ne: a != b", other));
    assert!(!program(kept, ", ne: a <= b", other));
}
