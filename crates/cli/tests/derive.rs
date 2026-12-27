//! `vow expand`, and `derive` through the command line: both checkers, `vow fmt` and the errors.

mod common;
use common::*;

const PROGRAM: &str = r#"import "std/gen.vow";
import "std/hash.vow";
import "std/json.vow";
import "std/list.vow";
import "std/map.vow";
import "std/option.vow";
import "std/table.vow";
import "std/text.vow";
import "std/vec.vow";

type Point { point(x: i64, y: i64) } derive (free, clone, eq, cmp, hash, show, json, gen)

// A comment that stays.
type Pair(A: Own, B: Own) : Own { pair(a: A, b: B) } derive (free, clone, eq, cmp, hash, show, json, gen)

type Tree : Own {
  leaf,
  node(name: Str, at: Point, kids: vec.Vec(Tree), next: Tree),
} derive (free, clone, eq, cmp, hash, show, json, gen)

type Low { low(n: i64, ghost h: Eq(Bool, 0 <= n, true)) } derive (free, clone, eq, cmp, hash, show, json, gen)

type Use : Own {
  use(p: Pair(Str, Tree), by: map.Map(option.Owned(Str)), l: list.List(Str), low: Low),
} derive (free, clone, eq, show, json, gen)

proc main() -> i64 {
  let kid = Tree.node("kid", Point.point(3, 4), vec.new(Tree), Tree.leaf);
  let tree = Tree.node("a", Point.point(1, 2), vec.push(Tree, vec.new(Tree), kid), Tree.leaf);
  let by = map.change(option.Owned(Str), map.new(option.Owned(Str)), "k", fn(old: option.Owned(option.Owned(Str))) => {
    option.Owned.free(option.Owned(Str), old, fn(x: option.Owned(Str)) => option.Owned.free(Str, x, Str.drop));
    option.Owned.some(Str, "v")
  });
  let u = Use.use(Pair.pair(Str, Tree, "p", tree), by, list.List.cons(Str, "l", list.List.nil(Str)), Low.low(5, auto));
  let j = json.write(Use, u, Use.to_json);
  io.print_str(j);
  io.print_str("\n");
  match json.read(Use, j, Use.from_json) {
    ok(v) => {
      io.print_i64(if Use.eq(u, v) { 1 } else { 0 });
      let s = Use.show(v);
      io.print_str(s);
      Str.drop(s);
      Use.free(v)
    },
    error(why) => { io.print_str(why); Str.drop(why) },
  };
  Str.drop(j);
  Use.free(u);
  // JSON has U+FFFD for bytes that are not UTF-8, and two keys may become one that way.
  let made = gen.check(Use, 5, 60, Use.gen, proc(u: Use) => {
    let j = json.write(Use, u, Use.to_json);
    let same = match json.read(Use, j, Use.from_json) {
      ok(v) => { let k = json.write(Use, v, Use.to_json); let r = Str.eq(j, k) || text.contains(j, "\u{fffd}"); Str.drop(k); Use.free(v); r },
      error(why) => { Str.drop(why); false },
    };
    Str.drop(j);
    Use.free(u);
    same
  });
  io.print_i64(made);
  0
}
"#;

const OUTPUT: &str = "{\"p\":{\"a\":\"p\",\"b\":{\"node\":{\"name\":\"a\",\"at\":{\"x\":1,\"y\":2},\"kids\":[{\"node\":{\"name\":\"kid\",\"at\":{\"x\":3,\"y\":4},\"kids\":[],\"next\":\"leaf\"}}],\"next\":\"leaf\"}}},\"by\":{\"k\":\"v\"},\"l\":[\"l\"],\"low\":{\"n\":5}}
1
use(pair(\"p\", node(\"a\", point(1, 2), [node(\"kid\", point(3, 4), [], leaf)], leaf)), {\"k\": some(\"v\")}, [\"l\"], low(5))-1";

fn run(dir: &TempDir, name: &str, text: &str) {
    let file = dir.path(name);
    std::fs::write(&file, text).expect("write");
    let o = vow(&["run", s(&file)]);
    assert_eq!((o.status, o.stdout.trim_end()), (Some(0), OUTPUT), "{}", o.stderr);
}

/// What `vow expand` prints is a program: put in the place of the `derive`s, it is the same one.
#[test]
fn what_expand_prints_can_stand_in_the_file() {
    let dir = TempDir::new("expand");
    run(&dir, "a.vow", PROGRAM);
    let o = vow(&["expand", s(&dir.path("a.vow"))]);
    assert_eq!(o.status, Some(0), "{}", o.stderr);
    // The comments name the word and the type, in the order of the file.
    let first = |ty: &str| o.stdout.find(&format!("// `free` of `{ty}`\n")).unwrap_or_else(|| panic!("{ty}: {}", o.stdout));
    let types = ["Point", "Pair", "Tree", "Low", "Use"];
    let starts: Vec<usize> = types.iter().map(|t| first(t)).collect();
    assert!(starts.is_sorted() && starts[0] == 0, "{starts:?}");
    let mut plain = String::new();
    let mut rest = PROGRAM;
    for (n, _) in types.iter().enumerate() {
        let (before, after) = rest.split_once(" derive (").expect("a derive");
        let end = starts.get(n + 1).copied().unwrap_or(o.stdout.len());
        plain += &format!("{before}\n{}", &o.stdout[starts[n]..end]);
        rest = after.split_once(")\n").expect("its end").1;
    }
    plain += rest;
    assert!(!plain.contains("derive ("), "{plain}");
    run(&dir, "b.vow", &plain);
    // It has the layout of `vow fmt`.
    let laid_out = dir.path("c.vow");
    std::fs::write(&laid_out, &o.stdout).expect("write");
    let o = vow(&["fmt", "--check", s(&laid_out)]);
    assert_eq!((o.status, o.stdout.as_str()), (Some(0), ""), "{}", o.stderr);
}

#[test]
fn expand_prints_only_what_the_file_derives() {
    let dir = TempDir::new("expand");
    let write = |name: &str, text: &str| {
        std::fs::write(dir.path(name), text).expect("write");
        dir.path(name)
    };
    write("other.vow", "type Other { other } derive (eq)\n");
    let file = write("a.vow", "import \"std/option.vow\";\nimport \"other.vow\";\nfn f(x: Other) -> Other { x }\n");
    let o = vow(&["expand", s(&file)]);
    assert_eq!((o.status, o.stdout.as_str()), (Some(0), ""), "{}", o.stderr);
    let file = write("b.vow", "import \"other.vow\";\ntype B { b(x: Other) } derive (eq)\n");
    let o = vow(&["expand", s(&file)]);
    let text = "// `eq` of `B`
fn B.eq(a: B, b: B) -> Bool { match a { b(a_x) => match b { b(b_x) => Other.eq(a_x, b_x) } } }
";
    assert!(o.status == Some(0) && o.stdout.starts_with(text), "{}{}", o.stdout, o.stderr);
    // A program with an error, one that cannot be read, and bad arguments.
    let file = write("c.vow", "type C { c(x: Missing) } derive (eq)\n");
    let o = vow(&["expand", s(&file)]);
    assert!(o.status == Some(1) && o.stdout.is_empty() && o.stderr.contains("E1001"), "{}", o.stderr);
    assert_eq!(vow(&["expand", s(&dir.path("none.vow"))]).status, Some(2));
    assert_eq!(vow(&["expand"]).status, Some(2));
    assert_eq!(vow(&["expand", s(&file), s(&file)]).status, Some(2));
    assert_eq!(vow(&["expand", "--json"]).status, Some(2));
}

#[test]
fn errors_point_at_the_field_or_the_word() {
    let dir = TempDir::new("derive-errors");
    let check = |text: &str| {
        let file = dir.path("a.vow");
        std::fs::write(&file, text).expect("write");
        let o = vow(&["check", s(&file)]);
        assert_eq!(o.status, Some(1), "{}", o.stdout);
        let errors = o.stderr.matches("error[").count();
        (errors, o.stderr)
    };
    // The module is not imported.
    let (n, text) = check("type A { a(x: i64) } derive (hash)\n");
    assert!(n == 1 && text.contains("a.vow:1:30: error[E1041]: cannot derive `hash` for `A`: it needs `hash.add`"), "{text}");
    assert!(text.contains("add `import \"std/hash.vow\";`"), "{text}");
    // Of a file that is not imported.
    std::fs::write(dir.path("t.vow"), "type T { t }\nfn T.eq(a: T, b: T) -> Bool { true }\n").expect("write");
    std::fs::write(dir.path("u.vow"), "import \"t.vow\";\ntype U { u(x: T) }\n").expect("write");
    let (n, text) = check("import \"u.vow\";\ntype A { a(x: U) } derive (eq)\n");
    assert!(n == 1 && text.contains("a.vow:2:12: error[E1041]") && text.contains("field `x` needs `U.eq`, which does not exist"), "{text}");
    // Errors that the kernel finds in what was written name the word, and `vow expand`.
    let (n, text) = check("import \"std/json.vow\";\ntype A { a(x: i64, ghost h: Eq(i64, x, 0)) } derive (json)\n");
    assert!(n == 1 && text.contains("a.vow:2:54: error[E2035]"), "{text}");
    assert!(text.contains("this is in what `derive` wrote for `json`; `vow expand` prints it"), "{text}");
    // A type that is refused is one error, not one for each function derived for it.
    let (n, text) = check("type A { no(f: (A) -> i64) } derive (free, clone)\ntype B { b(s: Str) } derive (free, clone, show)\n");
    assert!(n == 2 && text.contains("error[E2010]") && text.contains("error[E2028]"), "{text}");
}

/// `derive (` is laid out after the `}`, and its words over lines when they do not fit.
#[test]
fn fmt_lays_out_a_derive() {
    let dir = TempDir::new("derive-fmt");
    let file = dir.path("a.vow");
    let before = "type A{a(x:i64),b}derive(eq,cmp ,
  show)
type Long:Own{long(first:Str,second:Str,third:Str,fourth:Str),short}derive(free,clone,eq,show) // here
fn derive(x: i64) -> i64 { x }
fn f(x: i64) -> i64 { let a = if x == 0 { 1 } else { 2 }; derive(a) }
";
    let after = "type A { a(x: i64), b } derive (eq, cmp, show)
type Long : Own {
  long(first: Str, second: Str, third: Str, fourth: Str),
  short,
} derive (free, clone, eq, show) // here
fn derive(x: i64) -> i64 { x }
fn f(x: i64) -> i64 {
  let a = if x == 0 { 1 } else { 2 };
  derive(a)
}
";
    std::fs::write(&file, before).expect("write");
    let o = vow(&["fmt", s(&file)]);
    assert_eq!(o.status, Some(0), "{}", o.stderr);
    assert_eq!(std::fs::read_to_string(&file).expect("read"), after);
    assert_eq!(vow(&["fmt", "--check", s(&file)]).status, Some(0));
}

/// The types of the library whose functions have names of their own.
#[test]
fn types_of_the_library() {
    let dir = TempDir::new("derive-library");
    let file = dir.path("a.vow");
    let imports = "import \"std/table.vow\";\nimport \"std/html.vow\";\nimport \"std/site.vow\";\nimport \"std/http.vow\";\nimport \"std/tls.vow\";\nimport \"std/fun.vow\";\nimport \"std/chan.vow\";\nimport \"std/json.vow\";\n";
    let text = "type A : Own {
  a(
    t: table.Table(Str, vec.Vec(Str)), n: html.Node(i64), s: site.Site, q: http.Request, r: http.Response, h: http.Headers,
    i: tls.Identity, f: fun.Proc(i64, i64), o: fun.Once(Str, Str), c: chan.Sender(Str), v: json.Value, b: Bytes(8), w: Array(i64, 4),
  ),
} derive (free)
type B : Own { b(t: table.Table(Str, Str), i: tls.Identity, c: chan.Sender(Str)) } derive (clone)
type C : Own { c(t: table.Table(Str, Str)) } derive (show)
";
    std::fs::write(&file, format!("{imports}{text}")).expect("write");
    let o = vow(&["check", s(&file)]);
    assert_eq!(o.status, Some(0), "{}", o.stderr);
    // What closes a handle says whether it worked, so it is not for `derive` to throw that away.
    std::fs::write(&file, format!("{imports}type A : Own {{ a(h: io.Handle) }} derive (free)")).expect("write");
    let o = vow(&["check", s(&file)]);
    assert!(o.status == Some(1) && o.stderr.contains("field `h` needs `io.Handle.free`, which does not exist"), "{}", o.stderr);
}

/// Containers, numbers and names of the library: `eq` and `cmp` of a number go by its value, so 1.50 is 1.5.
#[test]
fn containers_and_numbers_of_the_library() {
    let dir = TempDir::new("derive-containers");
    let file = dir.path("a.vow");
    let text = r#"import "std/deque.vow";
import "std/heap.vow";
import "std/set.vow";
import "std/intset.vow";
import "std/ordmap.vow";
import "std/url.vow";
import "std/bigint.vow";
import "std/decimal.vow";
import "std/semver.vow";
import "std/regex.vow";
import "std/csv.vow";
import "std/uuid.vow";
import "std/calendar.vow";

fn before(ref a: Str, ref b: Str) -> Bool { std.cmp_str(a, b) <= 0 }
type Bag : Own {
  bag(
    d: deque.Deque(Str), n: deque.Deque(i64), h: heap.Heap(Str, before), s: set.Set, i: intset.Set, m: ordmap.Map(Str, vec.Vec(Str), before),
    u: url.Url, r: regex.Regex, row: csv.Row,
  ),
} derive (free)
type Price : Own { price(of: decimal.Dec, count: bigint.Int, id: uuid.Uuid) } derive (free, clone, eq, cmp)
type Release : Own { release(v: semver.Version, at: calendar.Moment) } derive (free, cmp)

fn price(s: Str, count: i64) -> Price {
  let of = match decimal.parse(s) { some(d) => d, none => decimal.Dec.dec(bigint.of(0), 0) };
  Str.drop(s);
  Price.price(of, bigint.of(count), uuid.Uuid.mk(1, 2))
}
proc main() -> i64 {
  let a = price("1.50", 3);
  let b = Price.clone(a);
  let c = price("1.5", 4);
  io.print_i64(if Price.eq(a, b) { 1 } else { 0 });
  io.print_i64(if Price.eq(a, c) { 1 } else { 0 });
  io.print_i64(Price.cmp(a, c));
  io.print_i64(Price.cmp(c, b));
  Price.free(a);
  Price.free(b);
  Price.free(c);
  0
}
"#;
    std::fs::write(&file, text).expect("write");
    let o = vow(&["run", s(&file)]);
    assert_eq!((o.status, &*o.stdout), (Some(0), "1\n0\n-1\n1\n"), "{}", o.stderr);
    // A deque frees its elements with a `fn`, and that of a tree is a proc.
    let tree = "import \"std/deque.vow\";\ntype Tree : Own { tree(kids: vec.Vec(Tree)) } derive (free)\ntype Q : Own { q(d: deque.Deque(Tree)) } derive (free)\n";
    std::fs::write(&file, tree).expect("write");
    let o = vow(&["check", s(&file)]);
    assert!(o.status == Some(1) && o.stderr.contains("E1041") && o.stderr.contains("field `d` needs `deque.drain`"), "{}", o.stderr);
}

/// The condition of a `where` that has no name does not take that of a field.
#[test]
fn a_field_called_where() {
    let dir = TempDir::new("derive-where");
    let file = dir.path("p.vow");
    let src = "import \"std/json.vow\";
type T { mk(_where: i64, _where_: i64) where _where < _where_ } derive (eq, cmp, show, json)
proc main() {
  let j = json.write(T.mk(5, 6), T.to_json);
  match json.read(j, T.from_json) { ok(v) => print_line($\"{j} {v} {T.eq(v, T.mk(5, 6))}\"), error(why) => { print_line(why); Str.drop(why) } };
  Str.drop(j);
}
";
    std::fs::write(&file, src).expect("write");
    let out = vow(&["run", s(&file), "--no-cache"]);
    assert_eq!((out.status, out.stdout.as_str()), (Some(0), "{\"_where\":5,\"_where_\":6} mk(5, 6) true\n"), "{}", out.stderr);
}

/// Derived code calls the functions of the library, not those that a program gives their names, and
/// there is none that says whether two vectors are equal.
#[test]
fn only_functions_of_the_library() {
    let dir = TempDir::new("derive-library");
    let file = dir.path("p.vow");
    for (src, said) in [
        (
            "fn float.to_str(x: f64) -> Str { Str.concat(\"\", \"own\") }\ntype T { t(x: f64) } derive (show)",
            "field `x` needs `float.to_str`, which this file does not see",
        ),
        ("import \"std/simd.vow\";\ntype T { t(x: simd.f64x2) } derive (eq)", "field `x` needs `simd.f64x2.eq`, which vectors do not have"),
    ] {
        std::fs::write(&file, src).expect("write");
        let out = vow(&["check", s(&file), "--no-cache"]);
        assert!(out.status == Some(1) && out.stderr.contains("error[E1041]") && out.stderr.contains(said), "{}", out.stderr);
    }
}

/// The name of a field can be the first part of the name of a type, and the name of a type the first part of that of another one.
#[test]
fn names_that_begin_with_other_names() {
    let dir = TempDir::new("derive-names");
    let file = dir.path("p.vow");
    let words = "derive (free, clone, eq, cmp, hash, show, json, gen)";
    let head = "import \"std/gen.vow\";\nimport \"std/hash.vow\";\nimport \"std/json.vow\";\nimport \"std/option.vow\";\n";
    let src = format!(
        "{head}type shop.Line : Own {{ line(text: Str) }} {words}
type Order.kind : Own {{ none, some(value: Str) }} {words}
type Order : Own {{ order(shop: i64, line: shop.Line, option: Bool, last: option.Owned(shop.Line), kind: Order.kind) }} {words}
proc main() -> i64 {{
  let x = Order.order(1, shop.Line.line(\"ink\"), true, option.Owned.none(), Order.kind.some(\"a\"));
  let y = Order.clone(x);
  print_line(Order.show(y));
  print_line(json.write(y, Order.to_json));
  let same = Order.eq(x, y) && Order.cmp(x, y) == 0 && Order.hash(x) == Order.hash(y);
  Order.free(x);
  Order.free(y);
  if same {{ 0 }} else {{ 1 }}
}}
proc test.made(ref x: Order) -> Bool {{ Order.eq(x, x) }}
"
    );
    std::fs::write(&file, &src).expect("write");
    let out = vow(&["run", s(&file), "--no-cache"]);
    let said = "order(1, line(\"ink\"), true, none, some(\"a\"))\n\
                {\"shop\":1,\"line\":{\"text\":\"ink\"},\"option\":true,\"last\":null,\"kind\":{\"some\":{\"value\":\"a\"}}}\n";
    assert_eq!((out.status, out.stdout.as_str()), (Some(0), said), "{}", out.stderr);
    let out = vow(&["test", s(&file), "--no-cache"]);
    assert_eq!(out.status, Some(0), "{}{}", out.stdout, out.stderr);
    // A name with a dot that each of its values has in it again is found, too.
    std::fs::write(&file, format!("{head}type a.T : Own {{ t(next: a.T) }} derive (gen)\n")).expect("write");
    let out = vow(&["check", s(&file), "--no-cache"]);
    assert!(out.status == Some(1) && out.stderr.contains("error[E1060]"), "{}", out.stderr);
}

/// `with` for a value that has an owner is written as a `match`. A field it replaces has no variable there, since that could have the
/// name of a constructor.
#[test]
fn a_replaced_field_with_the_name_of_a_constructor() {
    let dir = TempDir::new("expand-with");
    let text = "type t.Way { left, right }
type t.Box : Own { box(n: i64, left: t.Way, s: Str) }

proc t.turn(b: t.Box) -> t.Box { b with { left = t.Way.right } }
proc t.up(b: t.Box) -> t.Box { b with { n = b.n + 1 } }
";
    let file = dir.path("a.vow");
    std::fs::write(&file, text).expect("write");
    let o = vow(&["expand", s(&file)]);
    assert_eq!(o.status, Some(0), "{}", o.stderr);
    let types = text.split_once("proc").expect("a proc").0;
    let full = dir.path("b.vow");
    std::fs::write(&full, format!("{types}{}", o.stdout)).expect("write");
    let checked = vow(&["check", s(&full), "--no-cache"]);
    assert_eq!(checked.status, Some(0), "{}\n{}", o.stdout, checked.stderr);
    assert!(o.stdout.contains("box(n, _, s) => t.Box.box(n, t.Way.right, s)"), "{}", o.stdout);
    assert!(o.stdout.contains("box(n, left, s) => t.Box.box(n + 1, left, s)"), "{}", o.stdout);
}

/// A path in a type that reads a field does so also when the type has a constructor with that name, or gets a function with it by a word
/// of the same `derive` (docs/LANGUAGE.md 3.5).
#[test]
fn a_field_with_the_name_of_the_type() {
    let dir = TempDir::new("derive-own-name");
    let file = dir.path("a.vow");
    let source = "import \"std/json.vow\";
import \"std/hash.vow\";
type A { a(n: i64, eq: i64, show: i64) } derive (eq, cmp, hash, show, clone, json)
type T { n(T: A, k: i64) where 0 <= T.n && T.eq <= k && T.show <= 9 } derive (eq, cmp, hash, show, clone, json)
proc read(ref text: Str) {
  match json.read(T, text, T.from_json) {
    ok(t) => print_line(T.show(t)),
    error(why) => { Str.drop(why); print_line(\"refused\") },
  }
}
proc main() {
  let t = T.n(A.a(3, 1, 4), 2);
  print_line(T.show(t));
  read(\"{\\\"T\\\":{\\\"n\\\":0,\\\"eq\\\":5,\\\"show\\\":9},\\\"k\\\":5}\");
  read(\"{\\\"T\\\":{\\\"n\\\":0,\\\"eq\\\":5,\\\"show\\\":9},\\\"k\\\":4}\");
  read(\"{\\\"T\\\":{\\\"n\\\":-1,\\\"eq\\\":5,\\\"show\\\":9},\\\"k\\\":5}\");
}
";
    std::fs::write(&file, source).expect("write");
    // The second time from the cache.
    for args in [&["run", s(&file), "--no-cache"][..], &["run", s(&file)], &["run", s(&file)]] {
        let out = vow(args);
        let said = "n(a(3, 1, 4), 2)\nn(a(0, 5, 9), 5)\nrefused\nrefused\n";
        assert_eq!((out.status, out.stdout.as_str()), (Some(0), said), "{args:?}{}", out.stderr);
    }
}

/// A function that is declared further down changes nothing before it: there the path is the field.
#[test]
fn a_field_with_the_name_of_a_later_function() {
    let dir = TempDir::new("later-name");
    let file = dir.path("a.vow");
    let source = "type Ring { ring(len: i64, cap: i64) }
fn room(ring: Ring) -> i64 where ring.len < ring.cap { ring.cap - ring.len }
fn ring.len(ring: Ring) -> i64 where 0 <= ring.len { match ring { ring(n, _) => n } }
proc ring.cap(ring: Ring) -> i64 where 0 <= ring.cap { match ring { ring(_, c) => c } }
proc main() -> i64 { let r = Ring.ring(3, 8); room(r) + ring.len(r) + ring.cap(r) }
";
    std::fs::write(&file, source).expect("write");
    let out = vow(&["run", s(&file), "--no-cache"]);
    assert_eq!(out.status, Some(16), "{}", out.stderr);
    // Behind it, and in its own body, the path is the function.
    let (head, main) = source.split_once("proc main").expect("main");
    for more in ["fn late(ring: Ring) -> i64 where ring.len < 9 { 0 }\n", "fn ring.w(ring: Ring) -> i64 { ring.w }\n"] {
        std::fs::write(&file, format!("{head}{more}proc main{main}")).expect("write");
        let out = vow(&["check", s(&file), "--no-cache"]);
        assert!(out.status == Some(1) && out.stderr.contains("this is a function"), "{more}{}", out.stderr);
    }
}

/// `derive (schema)`: the JSON Schema of a type, with its comments and those bounds that a schema can say.
#[test]
fn schemas() {
    let dir = TempDir::new("derive-schema");
    let file = dir.path("a.vow");
    let source = "import \"std/json.vow\";
import \"std/option.vow\";
import \"std/map.vow\";
type Level { low, high, // The most \\\"of\\\" all.
  top } derive (json, schema)
type Pair(A: Own, B: Own) : Own { pair(a: A, b: B) } derive (free, json, schema)
// Whom to greet.
type Hello : Own {
  hello(
    // The name,
    // as it is written.
    name: Str,
    times: i64, // how often
    mood: option.Option(Bool), tags: vec.Vec(Str), more: map.Map(f64), from: i64, to: i64, two: Pair(Str, vec.Vec(Str)),
  ) where 0 < times && times <= 10 && from <= to && 0 < Str.len(name) && Str.len(name) < 100,
} derive (free, json, schema)
type Shape { dot, circle(r: f64, ghost h: Eq(Bool, 0.0 <. r, true)) } derive (json, schema)
proc main() {
  print_line(json.to_str(Level.schema()));
  print_line(json.to_str(Hello.schema()));
  print_line(json.to_str(Shape.schema()));
}
"
    .replace("\\\"", "\"");
    std::fs::write(&file, source).expect("write");
    let o = vow(&["run", s(&file)]);
    assert_eq!(o.status, Some(0), "{}", o.stderr);
    let lines: Vec<&str> = o.stdout.lines().collect();
    assert_eq!(lines, SCHEMAS, "{}", o.stdout);
    let check = |source: &str| {
        std::fs::write(&file, source).expect("write");
        let o = vow(&["check", s(&file)]);
        assert_eq!(o.status, Some(1), "{}", o.stdout);
        o.stderr
    };
    let text = check("import \"std/json.vow\";\ntype T : Own { leaf, node(l: T, r: T) } derive (free, schema)\n");
    assert!(text.contains("error[E1042]"), "{text}");
    let text = check("type T { t(x: i64) } derive (schema)\n");
    assert!(text.contains("error[E1041]") && text.contains("add `import \"std/json.vow\";`"), "{text}");
    let text = check("import \"std/json.vow\";\ntype U { u(x: i64) }\ntype T { t(x: U) } derive (schema)\n");
    assert!(text.contains("error[E1041]") && text.contains("needs `U.schema`"), "{text}");
}

/// The schema has the names that `json` writes, and does not ask for a member that `json` does without. A comment may stand behind an option.
#[test]
fn schemas_follow_the_options_of_json() {
    let dir = TempDir::new("derive-schema");
    let file = dir.path("a.vow");
    let source = "import \"std/json.vow\";
type Kind { open @rename(\"is open\"), // Work goes on.
  closed @rename(\"done \\\"yes\\\"\"), other } derive (json, schema)
type Job : Own {
  job(
    id: i64 @rename(\"jobId\"), // its number
    note: Str @omit_empty,
    tries: i64 @default(3) @json.rename(\"max//tries\"), // how often
    kind: Kind,
  ) where 0 < id && tries < 10,
} derive (free, json, schema)
type Way : Own { by(road: Str) @rename(\"on\"), none } derive (free, json, schema)
proc main() {
  print_line(json.to_str(Kind.schema()));
  print_line(json.to_str(Job.schema()));
  print_line(json.to_str(Way.schema()));
  let job = Job.job(1, \"\", 2, Kind.closed, auto);
  print_line(json.to_str(Job.to_json(job)));
  Job.free(job);
  let way = Way.by(\"A 4\");
  print_line(json.to_str(Way.to_json(way)));
  Way.free(way)
}
";
    std::fs::write(&file, source).expect("write");
    let o = vow(&["run", s(&file)]);
    assert_eq!(o.status, Some(0), "{}", o.stderr);
    let want = [
        r#"{"anyOf":[{"type":"string","enum":["done \"yes\"","other"]},{"type":"string","enum":["is open"],"description":"Work goes on."}]}"#,
        r#"{"type":"object","properties":{"jobId":{"type":"integer","minimum":1,"description":"its number"},"note":{"type":"string"},"max//tries":{"type":"integer","maximum":9,"description":"how often"},"kind":{"anyOf":[{"type":"string","enum":["done \"yes\"","other"]},{"type":"string","enum":["is open"],"description":"Work goes on."}]}},"required":["jobId","kind"]}"#,
        r#"{"anyOf":[{"type":"string","enum":["none"]},{"type":"object","properties":{"on":{"type":"object","properties":{"road":{"type":"string"}},"required":["road"]}},"required":["on"]}]}"#,
        r#"{"jobId":1,"max//tries":2,"kind":"done \"yes\""}"#,
        r#"{"on":{"road":"A 4"}}"#,
    ];
    assert_eq!(o.stdout.lines().collect::<Vec<_>>(), want, "{}", o.stdout);
    // Without `json` there is no text that the option would be about.
    std::fs::write(&file, "import \"std/json.vow\";\ntype T { t(x: i64 @rename(\"y\")) } derive (schema)\n").expect("write");
    let o = vow(&["check", s(&file)]);
    assert!(o.status == Some(1) && o.stderr.contains("error[E1089]"), "{}", o.stderr);
}

/// The JSON of a refinement type is that of its value, and so is its schema.
#[test]
fn schemas_of_refinements() {
    let dir = TempDir::new("derive-schema-refined");
    let file = dir.path("a.vow");
    let source = "import \"std/json.vow\";
import \"std/option.vow\";

// A month,
// from January on.
type Month = i64 where 1 <= self && self <= 12 derive (json, schema)
type Name : Own = Str where 0 < Str.len(self) && Str.len(self) <= 20 derive (free, json, schema)
type Even = i64 where i64.and(self, 1) == 0 derive (json, schema)
type Digit = i64 where self in 0..10 derive (json, schema)
type Day : Own { day(
  // When.
  m: Month, who: Name, d: Digit) where m <= 6 } derive (free, json, schema)
proc main() {
  let m: Month = 3;
  print_line(json.to_str(Month.to_json(m)));
  print_line(json.to_str(Month.schema()));
  print_line(json.to_str(Name.schema()));
  print_line(json.to_str(Even.schema()));
  print_line(json.to_str(Digit.schema()));
  print_line(json.to_str(Day.schema()));
}
";
    std::fs::write(&file, source).expect("write");
    let o = vow(&["run", s(&file)]);
    assert_eq!(o.status, Some(0), "{}", o.stderr);
    let lines: Vec<&str> = o.stdout.lines().collect();
    assert_eq!(lines, REFINED, "{}", o.stdout);
}

const REFINED: &[&str] = &[
    "3",
    r#"{"type":"integer","minimum":1,"maximum":12,"description":"A month, from January on."}"#,
    r#"{"type":"string","minLength":1,"maxLength":20}"#,
    r#"{"type":"integer","description":"It holds: i64.and(self, 1) == 0."}"#,
    r#"{"type":"integer","minimum":0,"maximum":9}"#,
    // Two bounds and two descriptions: the narrower bound, and both texts in one member.
    r#"{"type":"object","properties":{"m":{"type":"integer","minimum":1,"maximum":6,"description":"When. A month, from January on."},"who":{"type":"string","minLength":1,"maxLength":20},"d":{"type":"integer","minimum":0,"maximum":9}},"required":["m","who","d"]}"#,
];

const SCHEMAS: &[&str] = &[
    r#"{"anyOf":[{"type":"string","enum":["low","top"]},{"type":"string","enum":["high"],"description":"The most \"of\" all."}]}"#,
    r#"{"type":"object","properties":{"name":{"type":"string","minLength":1,"maxLength":99,"description":"The name, as it is written."},"times":{"type":"integer","minimum":1,"maximum":10,"description":"how often"},"mood":{"anyOf":[{"type":"boolean"},{"type":"null"}]},"tags":{"type":"array","items":{"type":"string"}},"more":{"type":"object","additionalProperties":{"type":"number"}},"from":{"type":"integer"},"to":{"type":"integer"},"two":{"type":"object","properties":{"a":{"type":"string"},"b":{"type":"array","items":{"type":"string"}}},"required":["a","b"]}},"required":["name","times","tags","more","from","to","two"],"description":"Whom to greet. It holds: from <= to."}"#,
    r#"{"anyOf":[{"type":"string","enum":["dot"]},{"type":"object","properties":{"circle":{"type":"object","properties":{"r":{"type":"number"}},"required":["r"],"description":"It holds: 0.0 <. r."}},"required":["circle"]}]}"#,
];

/// A condition with many parts is long and not deep: it is read, tested and proved in functions, types and what `derive` makes of them.
#[test]
fn conditions_with_many_parts() {
    let dir = TempDir::new("many-parts");
    for n in [90, 150, 600] {
        let parts = |of: &str| (0..n).map(|i| format!("{of} != {i}")).collect::<Vec<_>>();
        let (chain, list, own) = (parts("x").join(" && "), parts("x").join(", "), parts("self").join(" && "));
        let text = format!(
            "import \"std/json.vow\";
type R = i64 where {own} derive (eq, json)
type T {{ t(x: i64) where {chain} }} derive (eq, json)
fn f(x: i64) -> i64 where {chain} {{ x }}
fn g(x: i64) -> i64 where {list} {{ x }}
proc test(x: i64) -> i64 {{ if {chain} {{ f(x) }} else {{ 0 - 1 }} }}
fn r(x: R) -> i64 {{ x.self }}
proc main() {{
  let n = match R.check(1000) {{ some(r) => r.self, none => 0 }};
  let m = match R.check(3) {{ some(r) => r.self, none => 0 }};
  print_line($\"{{f(1000)}} {{g(1000)}} {{test(1001)}} {{test(3)}} {{r(1002)}} {{T.t(1003).x}} {{n}} {{m}}\");
}}
"
        );
        let file = dir.path("a.vow");
        std::fs::write(&file, text.replace("import \"std/json.vow\";", "import \"std/json.vow\";\nimport \"std/option.vow\";"))
            .expect("write");
        let o = vow(&["run", s(&file)]);
        assert_eq!(
            (o.status, o.stdout.as_str()),
            (Some(0), "1000 1000 1001 -1 1002 1003 1000 0\n"),
            "{n}: {}",
            &o.stderr[..o.stderr.len().min(2000)]
        );
    }
}

/// `type T = A where c;` is written out as a type with a constructor, which has no `;`.
#[test]
fn expand_writes_a_refinement_in_full() {
    let dir = TempDir::new("expand-refinement");
    let text = "type M = i64 where 0 < self; derive (eq)\ntype N = i64 where self < 9;\ntype O = M where self < 7 derive (eq)\n";
    std::fs::write(dir.path("a.vow"), text).expect("write");
    let o = vow(&["expand", s(&dir.path("a.vow"))]);
    assert_eq!(o.status, Some(0), "{}", o.stderr);
    assert!(!o.stdout.contains("a bug in vow"), "{}", o.stdout);
    assert!(o.stdout.contains("{ of(self: i64, ghost _: Eq(Bool, 0 < self, true)) } derive (eq)\n"), "{}", o.stdout);
}
