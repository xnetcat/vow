//! Arguments that a call leaves to an instance (`le: (ref a: T, ref b: T) -> Bool by std.Ord.le`, docs/LANGUAGE.md 5.14):
//! what the library takes that way, what it means, and what does not get through.

mod common;
use common::*;
use vow_cli::load::{load, load_module};

const ALL: &str = "import \"std/hash.vow\";
import \"std/heap.vow\";
import \"std/ordmap.vow\";
import \"std/sort.vow\";
import \"std/table.vow\";
import \"std/vec.vow\";
";

fn file(files: &[(&str, &str)]) -> (TempDir, String) {
    let dir = TempDir::new("by");
    for (name, text) in files {
        std::fs::write(dir.path(name), text).expect("write");
    }
    let main = s(&dir.path(files[0].0)).to_string();
    (dir, main)
}

fn runs(text: &str) -> String {
    let (_dir, main) = file(&[("main.vow", text)]);
    let out = vow(&["run", &main]);
    assert_eq!(out.status, Some(0), "{}\n{text}", out.stderr);
    out.stdout
}

/// Each program has one error, with the code and the words.
fn refused(cases: &[(&str, &str, &str)]) {
    for (text, code, says) in cases {
        let (_dir, main) = file(&[("main.vow", &format!("{ALL}{text}"))]);
        let out = vow(&["check", &main]).stderr;
        assert!(
            out.contains(code) && out.contains("1 error(s)") && out.contains(says),
            "expected one {code} with {says:?}:\n{out}\n{text}"
        );
    }
}

/// `Str`, numbers, and a type of the program with derived instances, in every container that takes them.
#[test]
fn a_call_takes_what_the_type_has() {
    let text = r#"
type Card : Own { card(suit: i64, name: Str) } derive (eq, cmp, hash, clone, free)
instance std.Ord(Card) by derive
instance std.Equal(Card) by derive
instance table.Key(Card) by derive
instance std.Show(Card) { fn show(a) { $"{a.suit}{a.name}" } }

fn cards() -> vec.Vec(Card) {
  vec.push(vec.push(vec.push(vec.new(Card), Card.card(3, "a")), Card.card(1, "z")), Card.card(1, "b"))
}

// For every type with an order: what `by` takes is what the caller has.
fn all(ghost T: Own, v: vec.Vec(T)) -> vec.Vec(T) where T: std.Ord { sort.stable(v) }
fn most(ghost T: Own, v: vec.Vec(T)) -> heap.Heap(T) where T: std.Ord { heap.of_vec(v) }

fn count(m: ordmap.Map(i64, i64), word: i64) -> ordmap.Map(i64, i64) {
  ordmap.set(m, word, ordmap.get(m, word, 0) +% 1)
}

proc main() {
  // With the type in front and without.
  let v = all(sort.vec(i64, sort.vec(vec.push(vec.push(vec.push(vec.new(i64), 3), 1), 2))));
  print_line($"{vec.len(v)} {vec.eq(v, v)}");
  let v = sort.vec(v, fn(a, b) => b <= a);
  vec.each(v, proc(i, x) => print_line(x));
  vec.drop(v);

  let m = count(count(count(ordmap.new(), 2), 1), 2);
  ordmap.each(m, proc(k, n) => print_line($"{k} {n}"));
  ordmap.free(m, fn(k) => Unit.unit, fn(n) => Unit.unit);

  let c = sort.vec(cards());
  vec.each(c, proc(i, ref x) => print_line(x));
  let w = cards();
  let before = vec.eq(c, w);
  let w = all(w);
  print_line($"{before} {vec.eq(c, w)}");
  vec.free_all(c, Card.free);
  let h = most(w);
  if 0 < heap.len(h) {
    let first(rest, x) = heap.pop_first(h);
    print_line(x);
    Card.free(x);
    heap.free(rest, Card.free);
  } else {
    heap.free(h, Card.free);
  }

  let k = Card.card(3, "a");
  let q = Card.card(1, "z");
  let t = table.set(table.set(table.set(table.new(Card, i64), k, 5), q, 6), k, 7);
  let at = match table.find(t, k, table.Key.hash(k)) { absent => -1, at(i) => t.values[i] };
  print_line($"{table.len(t)} {at} {table.eq(t, t)}");
  Card.free(k);
  Card.free(q);
  table.free(t, Card.free, fn(n) => Unit.unit);
}
"#;
    let says = "3 true\n3\n2\n1\n1 1\n2 2\n1b\n1z\n3a\nfalse true\n1b\n2 7 true\n";
    assert_eq!(runs(&format!("{ALL}{text}")), says);
}

/// The laws of a sort and of a map take those of the order from the instance: nothing but the values is written.
#[test]
fn a_law_takes_the_laws_of_the_instance() {
    let imports = "import \"std/laws/ordmap.vow\";\nimport \"std/laws/ordtree.vow\";\nimport \"std/laws/sort.vow\";\n";
    let text = "
type Card { card(suit: i64, number: i64) } derive (cmp)
instance std.Ord(Card) by derive

fn found(ghost m: ordmap.Map(Card, i64), ghost right: ordmap.Right(Card, i64, m), ghost key: Card, ghost value: i64)
  -> Eq(i64, ordmap.get(ordmap.set(m, key, value), key, 0), value) where ordmap.room(m) {
  ordmap.get_set(m, key, value, 0, right)
}
fn found_of(ghost K: Type, ghost m: ordmap.Map(K, i64), ghost right: ordmap.Right(K, i64, m), ghost key: K, ghost value: i64)
  -> Eq(i64, ordmap.get(ordmap.set(m, key, value), key, 0), value) where K: std.Ord, ordmap.room(m) {
  ordmap.get_set(m, key, value, 0, right)
}
fn rising(ghost m: ordmap.Map(Card, i64), ghost right: ordmap.Right(Card, i64, m))
  -> ordtree.Sorted(Card, i64, fn(ref a, ref b) => std.Ord.le(a, b), ordmap.items(m)) {
  ordmap.items_sorted(right)
}
fn starts() -> ordmap.Right(Card, i64, ordmap.new(Card, i64)) { ordmap.right_new() }

fn in_order(ghost v: vec.Vec(Card), ghost i: i64, ghost j: i64) -> std.Ord.le(sort.vec(v)[i], sort.vec(v)[j])
  where 0 <= i, i <= j, j < vec.len(sort.vec(v)) {
  sort.vec_ordered(v, i, j)
}
fn same_ones(ref v: vec.Vec(Card)) -> sort.Moves(Card, v, sort.vec(v), fn(i) => sort.place(vec.len(v), sort.sorted(v).swaps, i)) {
  sort.vec_moves(v)
}
fn given(v: vec.Vec(Str)) -> sort.Sorted(Str, v) { sort.sorted(v) }
";
    let checked = |text: &str| {
        let (_dir, main) = file(&[("main.vow", &format!("{imports}{ALL}{text}"))]);
        vow(&["check", &main])
    };
    let out = checked(text);
    assert_eq!(out.status, Some(0), "{}", out.stderr);
    assert!(out.stdout.contains("axioms used: none"), "{}", out.stdout);
    // The laws of one order say nothing of a map in another.
    let down = text.replace(
        "ghost m: ordmap.Map(Card, i64), ghost right: ordmap.Right(Card, i64, m), ghost key",
        "ghost m: ordmap.Map(Card, i64, down), ghost right: ordmap.Right(Card, i64, down, m), ghost key",
    );
    let down = down.replace("fn found(", "fn down(a: Card, b: Card) -> Bool { b.suit <= a.suit }\nfn found(");
    let out = checked(&down);
    assert!(out.stderr.contains("E2002") && out.stderr.contains("sort.Preorder(Card, "), "{}", out.stderr);
}

#[test]
fn what_no_instance_gives() {
    refused(&[
        ("type P { p(a: i64) }\nfn f(v: vec.Vec(P)) -> vec.Vec(P) { sort.vec(v) }", "E1128", "write `instance std.Ord(P) by derive`"),
        ("type P { p(a: i64) }\nfn f(ref m: ordmap.Map(P, i64)) -> i64 { ordmap.len(m) }", "E1128", "no instance `std.Ord(P)`"),
        ("fn f(ghost T: Own, v: vec.Vec(T)) -> vec.Vec(T) { sort.vec(v) }", "E1128", "`where T: std.Ord`"),
        (
            "type P { p(a: i64) }\nfn f(t: table.Table(P, i64), k: P) -> table.Table(P, i64) { table.set(t, k, 1) }",
            "E1128",
            "no instance `table.Key(P)`",
        ),
        // An order that is none is no instance, so nothing is sorted by it.
        (
            "type P { p(a: i64) }\ninstance std.Ord(P) { fn le(a, b) { a.a < b.a } }\nfn f(v: vec.Vec(P)) -> vec.Vec(P) { sort.vec(v) }",
            "E2035",
            "le_total",
        ),
        // The order of a type that contains itself is written by hand; then the calls take it.
        ("type T : Own { leaf, node(x: i64, l: T, r: T) } derive (cmp, free)\ninstance std.Ord(T) by derive", "E1129", "contains itself"),
    ]);
}

/// A sort is no order of what it sorts: the call is one of the function that is being declared.
#[test]
fn an_order_that_asks_for_itself() {
    let text = format!(
        "{ALL}type W {{ w(v: i64) }}
instance std.Ord(W) {{ fn le(a, b) {{ let v = vec.push(vec.push(vec.new(W), a), b); let u = vec.drop(sort.vec(v)); true }} }}\n"
    );
    let (_dir, main) = file(&[("main.vow", &text)]);
    let out = vow(&["check", &main]).stderr;
    assert!(out.contains("E2011") && out.contains("`W.std.Ord.le` terminates"), "{out}");
}

/// Two orders of one type are two types of maps, and no call takes one for the other.
#[test]
fn a_map_has_one_order() {
    let down = "ordmap.Map(i64, i64, fn(a, b) => b <= a)";
    refused(&[
        (&format!("fn f(m: {down}) -> ordmap.Map(i64, i64) {{ m }}"), "E2002", "expected: ordmap.Map(i64, i64, "),
        (
            &format!("fn f(ref m: {down}) -> i64 {{ 0 }}\nfn g(ref m: ordmap.Map(i64, i64)) -> i64 {{ f(m) }}"),
            "E2002",
            "actual: ordmap.Map(i64, i64, ",
        ),
        // The type that is expected does not decide what runs.
        (&format!("fn f() -> {down} {{ ordmap.new() }}"), "E2002", "expected: ordmap.Map(i64, i64, "),
        ("fn f(h: heap.Heap(i64, fn(a, b) => b <= a)) -> heap.Heap(i64) { h }", "E2002", "expected: heap.Heap(i64, "),
    ]);
    // A call reads the order off the map that it gets, so it needs none, whatever it is.
    let text = format!(
        "{ALL}fn down(a: i64, b: i64) -> Bool {{ b <= a }}
fn put(m: ordmap.Map(i64, i64, down), k: i64) -> ordmap.Map(i64, i64, down) {{ ordmap.set(m, k, ordmap.get(m, k, 0) +% 1) }}
proc main() {{
  let m = put(put(put(ordmap.new(down), 1), 2), 1);
  ordmap.each(m, proc(k, n) => print_line($\"{{k}} {{n}}\"));
  ordmap.free(m, fn(k) => Unit.unit, fn(n) => Unit.unit);
}}
"
    );
    assert_eq!(runs(&text), "2 1\n1 2\n");
}

/// A computation that every call would repeat is still written: only a function is taken off a type.
#[test]
fn a_function_that_computes_before_it_is_called() {
    let of = |le: &str| {
        format!(
            "{ALL}fn slow(k: i64) -> i64 decreases k {{ if 0 < k {{ slow(k - 1) }} else {{ 0 }} }}
fn near(k: i64, a: i64, b: i64) -> Bool {{ a <= b +% k }}
fn f(k: i64, ref m: ordmap.Map(i64, i64, {le})) -> i64 {{ ordmap.get(m, 1, 0) }}\n"
        )
    };
    let says = |le: &str| {
        let (_dir, main) = file(&[("main.vow", &of(le))]);
        vow(&["check", &main]).stderr
    };
    for le in ["fn(a, b) => near(k, a, b)", "fn(a, b) => near(3, b, a)", "fn(a, b) => slow(a) <= slow(b)"] {
        assert_eq!(says(le), "", "{le}");
    }
    for le in ["fn(a, b) => near(slow(k), a, b)", "fn(a, b) => a +% slow(k) <= b"] {
        assert!(says(le).contains("E2070"), "{le}: {}", says(le));
    }
}

/// The instance is the same whoever calls, and a second one is an error wherever it stands.
#[test]
fn instances_of_two_files() {
    let seat = "import \"std/ordmap.vow\";
type seat.Seat { at(row: i64) }
instance std.Ord(seat.Seat) { fn le(a, b) { b.row <= a.row } }
fn seat.one(row: i64) -> ordmap.Map(seat.Seat, i64) { ordmap.set(ordmap.new(seat.Seat, i64), seat.Seat.at(row), row) }
";
    let main = "import \"./seat.vow\";
import \"std/ordmap.vow\";
proc main() {
  let m = ordmap.set(seat.one(3), seat.Seat.at(8), 8);
  ordmap.each(m, proc(k, n) => print_line(n));
  ordmap.free(m, fn(k) => Unit.unit, fn(n) => Unit.unit);
}
";
    let (_dir, path) = file(&[("main.vow", main), ("seat.vow", seat)]);
    let out = vow(&["run", &path]);
    assert_eq!(out.stdout, "8\n3\n", "{}", out.stderr);
    let second = format!("{main}instance std.Ord(seat.Seat) {{ fn le(a, b) {{ a.row <= b.row }} }}\n");
    let (_dir, path) = file(&[("main.vow", &second), ("seat.vow", seat)]);
    let out = vow(&["check", &path]).stderr;
    assert!(out.contains("E1125") || out.contains("E1124"), "{out}");
}

/// Numbers with a range have the order of their base, and types with parameters that of their parts.
#[test]
fn refined_narrow_and_nested_types() {
    let text = "import \"std/u8.vow\";
type Month = i64 where 1 <= self && self <= 12
type Pair(A: Own, B: Own) : Own { pair(a: A, b: B) }
instance std.Ord(Pair(A: Own, B: Own)) where A: std.Ord, B: std.Ord by derive

fn months(v: vec.Vec(Month)) -> vec.Vec(Month) { sort.vec(v) }
fn put(m: ordmap.Map(Month, u8), k: Month, x: u8) -> ordmap.Map(Month, u8) { ordmap.set(m, k, x) }
fn pairs(v: vec.Vec(Pair(Str, Pair(Bool, Month)))) -> vec.Vec(Pair(Str, Pair(Bool, Month))) { sort.vec(v) }

proc main() {
  let v = sort.vec(vec.push(vec.push(vec.new(u8), 200), 7));
  vec.each(v, proc(i, x) => print_line(x));
  vec.drop(v);
  let w = months(vec.push(vec.push(vec.new(Month), 11), 2));
  vec.each(w, proc(i, x) => print_line(x));
  vec.drop(w);
  let m = put(put(ordmap.new(), 5, 50), 4, 40);
  ordmap.each(m, proc(k, n) => print_line(n));
  ordmap.free(m, fn(k) => Unit.unit, fn(n) => Unit.unit);
  let p = vec.push(vec.new(Pair(Str, Pair(Bool, Month))), Pair.pair(\"b\", Pair.pair(true, 3)));
  let p = pairs(vec.push(vec.push(p, Pair.pair(\"b\", Pair.pair(false, 9))), Pair.pair(\"a\", Pair.pair(true, 1))));
  vec.each(p, proc(i, ref x) => print_line($\"{x.a} {x.b.a} {x.b.b}\"));
  vec.free_all(p, fn(x) => match x { pair(a, b) => { let u = Str.drop(a); match b { pair(_, _) => u } } });
}
";
    let text = format!("{ALL}{text}");
    assert_eq!(runs(&text), "7\n200\n2\n11\n40\n50\na true 1\nb false 9\nb true 3\n");
}

/// What may stand behind `by`, and where the word may stand.
#[test]
fn the_declaration() {
    refused(&[
        ("fn f(ghost T: Own, le: (ref a: T, ref b: T) -> Bool by std.Ord.less) -> i64 { 0 }", "E1122", "found `std.Ord.less`"),
        ("fn f(ghost T: Own, le: (ref a: T, ref b: T) -> Bool by std.Ord.le_total) -> i64 { 0 }", "E1122", "found `std.Ord.le_total`"),
        // These would be default values.
        ("fn five() -> i64 { 5 }\nfn f(x: i64 by five) -> i64 { x }", "E1122", "found `five`"),
        ("fn next(a: i64) -> i64 { a }\nfn f(x: i64 by next) -> i64 { x }", "E1122", "found `next`"),
        ("proc now() -> i64 { 5 }\nfn f(x: i64 by now) -> i64 { x }", "E1122", "found `now`"),
        ("fn f() -> i64 { let g = fn(x: i64 by std.Ord.le) => x; g(1) }", "E0100", "found identifier `by`"),
        ("type A { a(x: i64 by std.Ord.le) }", "E0100", "found identifier `by`"),
        (
            "fn f(ghost T: Own, ref a: T, le: (ref a: T) -> Bool by std.Ord.le) -> Bool { le(a) }\nfn g(x: i64) -> Bool { f(x) }",
            "E2071",
            "the call leaves an argument out",
        ),
        // The parameter is no condition: a function that calls itself has to give it or to ask for the instance.
        (
            "fn f(ghost T: Own, ref a: T, ref b: T, le: (ref a: T, ref b: T) -> Bool by std.Ord.le) -> Bool { f(a, b) }",
            "E1128",
            "`where T: std.Ord`",
        ),
        ("fn f(v: vec.Vec(i64)) -> vec.Vec(i64) { sort.vec(v = v, order = fn(a, b) => b <= a) }", "E0126", "`le`"),
    ]);
    // `by` is a name everywhere else.
    assert_eq!(runs("fn f(by: i64) -> i64 { let by = by + 1; by }\nproc main() { print_line(f(by = 2)); }\n"), "3\n");
}

/// What an editor shows for a call, and `vow expand` writes, is the function; the text in full checks like the short one.
#[test]
fn a_call_in_full() {
    let text = "import \"std/sort.vow\";\nfn f(v: vec.Vec(i64)) -> vec.Vec(i64) { sort.vec(v) }\nproc main() { vec.drop(f(vec.new())); }\n";
    let text = format!("import \"std/vec.vow\";\n{text}");
    let (dir, main) = file(&[("main.vow", &text)]);
    let out = vow(&["expand", &main]);
    let full = "fn f(v: vec.Vec(i64)) -> vec.Vec(i64) { sort.vec(i64, v, fn(ref a, ref b) => std.Ord.le(a, b)) }";
    assert!(out.stdout.contains(full), "{}{}", out.stdout, out.stderr);
    std::fs::write(dir.path("full.vow"), text.replace("fn f(v: vec.Vec(i64)) -> vec.Vec(i64) { sort.vec(v) }", full)).expect("write");
    let out = vow(&["check", s(&dir.path("full.vow"))]);
    assert_eq!(out.status, Some(0), "{}", out.stderr);
}

/// A program is as small with the instance as with the comparison in its place, for numbers, texts and a derived type.
#[test]
fn an_instance_in_the_library_costs_nothing() {
    let card = "type Card { card(suit: i64, number: i64) } derive (cmp)\ninstance std.Ord(Card) by derive\n";
    let size = |ty: &str, le: &str| {
        let main = format!(
            "{ALL}{card}proc main() {{
  let v = sort.vec(vec.new({ty}){});
  vec.free_all(v, fn(x) => {});
  let m = ordmap.new({ty}, i64{});
  ordmap.free(m, fn(x) => {}, fn(n) => Unit.unit);
}}\n",
            le,
            if ty == "Str" { "Str.drop(x)" } else { "Unit.unit" },
            le,
            if ty == "Str" { "Str.drop(x)" } else { "Unit.unit" }
        );
        let (dir, main) = file(&[("main.vow", &main)]);
        let wasm = dir.path("main.wasm");
        let out = vow(&["build", &main, "-o", s(&wasm)]);
        assert_eq!(out.status, Some(0), "{}", out.stderr);
        std::fs::metadata(wasm).expect("a module").len()
    };
    for (ty, le) in [("i64", "fn(a, b) => a <= b"), ("Str", "fn(ref a, ref b) => a <= b"), ("Card", "fn(a, b) => a <= b")] {
        assert_eq!(size(ty, ""), size(ty, &format!(", {le}")), "{ty}");
    }
}

/// `std/operators.vow` is loaded, and its laws are checked, only for a program that may take an instance.
#[test]
fn the_module_of_the_operators_is_loaded_when_a_call_asks() {
    let has = |text: &str| {
        let loaded = load("main.vow", Some(format!("{ALL}{text}")), 2).unwrap_or_else(|_| panic!("{text}"));
        assert!(loaded.diags.is_empty(), "{:?}", loaded.diags);
        loaded.files.iter().any(|f| f.path.ends_with("operators.vow"))
    };
    for text in [
        "fn f(v: vec.Vec(i64)) -> vec.Vec(i64) { sort.vec(v) }",
        "fn f(v: vec.Vec(i64)) -> vec.Vec(i64) { sort.vec(i64, v) }",
        "fn f(v: vec.Vec(i64)) -> vec.Vec(i64) { sort.vec (v) }",
        "fn f(m: ordmap.Map(Str, i64)) -> i64 { 0 }",
        "fn f(a: heap.Heap(i64), b: ordmap.Map(\n  Str, // , ,\n  i64,\n)) -> i64 { 0 }",
        "fn f(v: vec.Vec(i64)) -> vec.Vec(i64) { sort.vec(vec.push(v, i64.min(1, 2))) }",
        "// std.Show",
        "type low { low }\nfn f(v: vec.Vec(low)) -> vec.Vec(low) { sort.vec(low, v) }",
        "fn f() -> i64 { sort.vec(",
    ] {
        assert!(has(text), "{text}");
    }
    for text in [
        "fn f(v: vec.Vec(i64)) -> vec.Vec(i64) { sort.vec(v, fn(a, b) => b <= a) }",
        "fn f(v: vec.Vec(i64)) -> vec.Vec(i64) { sort.vec(i64, v, le) }",
        "fn f(v: vec.Vec(i64)) -> vec.Vec(i64) { sort.vec(v, le) }",
        "fn f(m: ordmap.Map(Str, i64, sort.str_le)) -> i64 { ordmap.len(m) }",
        "fn f(v: vec.Vec(i64)) -> i64 { my.sort.vec(v) }",
        "fn f(v: vec.Vec(i64)) -> i64 { vec.len(v) }",
    ] {
        assert!(!has(text), "{text}");
    }
    // A module of the library that has such parameters does not need it.
    for module in ["sort.vow", "ordmap.vow", "heap.vow", "table.vow", "vec.vow", "map.vow", "hash.vow"] {
        let text = std::fs::read_to_string(root().join("std").join(module)).expect("read");
        assert!(load_module(module, text, 2).files.iter().all(|f| !f.path.ends_with("operators.vow")), "{module}");
    }
}
