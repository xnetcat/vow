//! `derive` (LANGUAGE.md 5.8): what it writes is checked like any other code, does what its name
//! says, and frees what it made. Every program runs in the interpreter, natively with and without the
//! optimiser and as WebAssembly, and must leave no block behind.

mod common;
use common::*;
use vow_backend::{Exit, Options, Target};

/// The modules that derived functions call, in the order of their imports.
const LIBRARY: [&str; 13] = [
    "std/option.vow",
    "std/vec.vow",
    "std/text.vow",
    "std/simd.vow",
    "std/float.vow",
    "std/list.vow",
    "std/table/key.vow",
    "std/table.vow",
    "std/map.vow",
    "std/intmap.vow",
    "std/fun.vow",
    "std/hash.vow",
    "std/json.vow",
];

const PRELUDE: &str = "
proc yes(x: Bool) -> Unit { io.print_str(if x { \"y\" } else { \"n\" }) }
proc text(s: Str) -> Unit { io.print_str(s); io.print_str(\"\\n\"); Str.drop(s) }
";

fn files(src: &str) -> Vec<String> {
    LIBRARY.iter().map(|m| m.to_string()).chain([format!("{PRELUDE}{src}")]).collect()
}

fn run(src: &str) -> String {
    let files = files(src);
    let (out, code) = run_all_files(&files.iter().map(String::as_str).collect::<Vec<_>>());
    assert_eq!(code, 0, "{out}");
    out
}

/// The codes and messages for a program that is refused.
fn refused(src: &str) -> Vec<(String, String)> {
    let files = files(src);
    match check_files(&files.iter().map(String::as_str).collect::<Vec<_>>()) {
        Ok(_) => panic!("accepted: {src}"),
        Err(d) => d.into_iter().map(|d| (d.code.to_string(), format!("{}\n{}", d.message, d.notes.join("\n")))).collect(),
    }
}

/// Every kind of field a program is likely to have, in one type that has more than one constructor.
#[test]
fn every_word_for_every_kind_of_field() {
    let out = run("
type Kind { small, sized(w: i64, h: f64) } derive (eq, cmp, hash, show, json)
type Address : Own { address(street: Str, no: i64) } derive (free, clone, eq, cmp, hash, show, json)
type User : Own {
  nobody,
  user(
    name: Str, home: Address, kind: Kind, on: Bool, score: f64, none: Unit, tags: vec.Vec(Str),
    more: option.Owned(Address), nick: option.Option(i64), rest: list.List(Str), nums: vec.Vec(i64),
  ),
} derive (free, clone, eq, cmp, hash, show, json)
type Tables : Own { tables(a: map.Map(Address), b: intmap.Map(Str)) } derive (free, clone, eq, show)

proc user(name: Str, w: i64) -> User {
  let tags = vec.push(Str, vec.push(Str, vec.new(Str), \"a\"), \"b\\\"c\");
  let more = option.Owned.some(Address, Address.address(\"x\", 1));
  let rest = list.List.cons(Str, \"l\", list.List.nil(Str));
  User.user(name, Address.address(\"Main\", 5), Kind.sized(w, 2.5), true, 1.5, Unit.unit, tags, more, option.Option.some(i64, 3), rest, vec.push(i64, vec.new(i64), 7))
}
proc main() -> i64 {
  let a = user(\"Ann\", 1);
  let b = User.clone(a);
  let c = user(\"Ann\", 2);
  let d = User.nobody;
  yes(User.eq(a, b)); yes(User.eq(a, c)); yes(User.eq(a, d)); yes(User.eq(d, d));
  yes(User.hash(a) == User.hash(b)); yes(User.hash(a) == User.hash(c)); yes(User.hash(a) == User.hash(d));
  io.print_str(\"\\n\");
  io.print_i64(User.cmp(a, b)); io.print_i64(User.cmp(a, c)); io.print_i64(User.cmp(c, a)); io.print_i64(User.cmp(d, a)); io.print_i64(User.cmp(a, d));
  text(User.show(a)); text(User.show(d));
  let j = json.write(User, a, User.to_json);
  io.print_str(j); io.print_str(\"\\n\");
  match json.read(User, j, User.from_json) { ok(x) => { yes(User.eq(x, a)); User.free(x) }, error(why) => text(why) };
  Str.drop(j);
  let j = json.write(User, d, User.to_json);
  io.print_str(j);
  match json.read(User, j, User.from_json) { ok(x) => { yes(User.eq(x, d)); User.free(x) }, error(why) => text(why) };
  Str.drop(j);
  User.free(a); User.free(b); User.free(c); User.free(d);
  io.print_str(\"\\n\");
  let t = Tables.tables(map.change(Address, map.new(Address), \"k\", fn(old: option.Owned(Address)) => { option.Owned.free(Address, old, Address.free); Address.address(\"s\", 1) }), intmap.change(Str, intmap.new(Str), 4, fn(old: option.Owned(Str)) => { option.Owned.free(Str, old, Str.drop); \"four\" }));
  let u = Tables.clone(t);
  yes(Tables.eq(t, u)); text(Tables.show(u));
  Tables.free(t); Tables.free(u);
  0
}");
    assert_eq!(
        out,
        "ynnyynn
0
-1
1
-1
1
user(\"Ann\", address(\"Main\", 5), sized(1, 2.5), true, 1.5, unit, [\"a\", \"b\\\"c\"], some(address(\"x\", 1)), some(3), [\"l\"], [7])
nobody
{\"user\":{\"name\":\"Ann\",\"home\":{\"street\":\"Main\",\"no\":5},\"kind\":{\"sized\":{\"w\":1,\"h\":2.5}},\"on\":true,\"score\":1.5,\"none\":null,\"tags\":[\"a\",\"b\\\"c\"],\"more\":{\"street\":\"x\",\"no\":1},\"nick\":3,\"rest\":[\"l\"],\"nums\":[7]}}
y\"nobody\"y
ytables({\"k\": address(\"s\", 1)}, {4: \"four\"})
"
    );
}

/// A type parameter becomes a function, and the types that a type is applied to become functions of
/// functions: procs, so that they can be written in place.
#[test]
fn type_parameters_become_functions() {
    let out = run("
type Pair(A: Own, B: Own) : Own { pair(a: A, b: B) } derive (free, clone, eq, cmp, hash, show, json)
type Box(T: Type) { box(x: T), empty } derive (free, clone, eq, cmp, hash, show, json)
type Use : Own { use(p: Pair(Str, Pair(Str, vec.Vec(Str))), b: Box(Box(i64)), v: vec.Vec(Pair(Str, Str))) } derive (free, clone, eq, cmp, hash, show, json)
proc main() -> i64 {
  let p = Pair.pair(Str, Str, \"a\", \"b\");
  let q = Pair.clone(Str, Str, p, Str.clone, Str.clone);
  yes(Pair.eq(Str, Str, p, q, Str.eq, Str.eq));
  io.print_i64(Pair.cmp(Str, Str, p, q, std.cmp_str, fn(ref a: Str, ref b: Str) => 0 - std.cmp_str(a, b)));
  text(Pair.show(Str, Str, p, std.show_str, fn(ref s: Str) => Str.clone(s)));
  // A proc in place of the function: it may do anything.
  text(Pair.show_with(Str, Str, p, proc(ref s: Str) => { io.print_str(s); std.show_str(s) }, std.show_str));
  Pair.free(Str, Str, p, Str.drop, Str.drop);
  Pair.free_with(Str, Str, q, proc(s: Str) => text(s), Str.drop);
  let inner = Pair.pair(Str, vec.Vec(Str), \"i\", vec.push(Str, vec.new(Str), \"v\"));
  let u = Use.use(Pair.pair(Str, Pair(Str, vec.Vec(Str)), \"o\", inner), Box.box(Box(i64), Box.box(i64, 4)), vec.push(Pair(Str, Str), vec.new(Pair(Str, Str)), Pair.pair(Str, Str, \"1\", \"2\")));
  let w = Use.clone(u);
  yes(Use.eq(u, w)); yes(Use.hash(u) == Use.hash(w)); io.print_i64(Use.cmp(u, w)); text(Use.show(w));
  let j = json.write(Use, w, Use.to_json);
  io.print_str(j);
  match json.read(Use, j, Use.from_json) { ok(x) => { yes(Use.eq(x, u)); Use.free(x) }, error(why) => text(why) };
  Str.drop(j); Use.free(u); Use.free(w);
  0
}");
    assert_eq!(
        out,
        "y0
pair(\"a\", b)
apair(\"a\", \"b\")
a
yy0
use(pair(\"o\", pair(\"i\", [\"v\"])), box(box(4)), [pair(\"1\", \"2\")])
{\"p\":{\"a\":\"o\",\"b\":{\"a\":\"i\",\"b\":[\"v\"]}},\"b\":{\"box\":{\"x\":{\"box\":{\"x\":4}}}},\"v\":[{\"a\":\"1\",\"b\":\"2\"}]}y"
    );
}

const RECURSIVE: &str = "
type Chain(T: Own) : Own { nil, cons(head: T, tail: Chain(T)) } derive (free, clone, eq, cmp, hash, show, json)
// The type inside itself is not the last field, and there is another constructor with one.
type Back : Own { stop(n: i64), left(rest: Back, s: Str), right(s: Str, rest: Back) } derive (free, clone, eq, cmp, hash, show, json)
type Tree(T: Own) : Own { leaf, node(l: Tree(T), x: T, r: Tree(T)) } derive (free, clone, eq, cmp, hash, show, json)
type Rose : Own { rose(name: Str, kids: vec.Vec(Rose)) } derive (free, clone, eq, cmp, hash, show, json)
type Expr : Own { num(n: i64), add(a: Expr, b: Expr), call(name: Str, args: vec.Vec(Expr)) } derive (free, clone, eq, cmp, hash, show, json)
";

#[test]
fn types_that_contain_themselves() {
    let out = run(&format!("{RECURSIVE}{}", "
proc tree(d: i64) -> Tree(Str) { if d == 0 { Tree.leaf(Str) } else { Tree.node(Str, tree(d - 1), Str.from_i64(d), tree(d - 1)) } }
proc main() -> i64 {
  let c = Chain.cons(Str, \"a\", Chain.cons(Str, \"b\", Chain.nil(Str)));
  let d = Chain.clone(Str, c, Str.clone);
  yes(Chain.eq(Str, c, d, Str.eq)); yes(Chain.hash(Str, c, table.hash_str) == Chain.hash(Str, d, table.hash_str));
  text(Chain.show(Str, d, std.show_str));
  let e = Chain.cons(Str, \"a\", Chain.nil(Str));
  yes(Chain.eq(Str, c, e, Str.eq)); io.print_i64(Chain.cmp(Str, c, e, std.cmp_str));
  let v = Chain.to_json(Str, c, json.of_str);
  match Chain.from_json(Str, v, json.read_str, Str.drop) { ok(x) => { yes(Chain.eq(Str, c, x, Str.eq)); Chain.free(Str, x, Str.drop) }, error(why) => text(why) };
  json.free(v);
  Chain.free(Str, c, Str.drop); Chain.free(Str, d, Str.drop); Chain.free(Str, e, Str.drop);

  let b = Back.left(Back.right(\"r\", Back.left(Back.stop(3), \"l\")), \"m\");
  let c = Back.clone(b);
  yes(Back.eq(b, c)); yes(Back.hash(b) == Back.hash(c)); io.print_i64(Back.cmp(b, c)); text(Back.show(c));
  Back.free(b); Back.free(c);

  let t = tree(3); let u = Tree.clone(Str, t, Str.clone); let w = tree(2);
  yes(Tree.eq(Str, t, u, Str.eq)); yes(Tree.eq(Str, t, w, Str.eq)); yes(Tree.hash(Str, t, table.hash_str) == Tree.hash(Str, u, table.hash_str));
  text(Tree.show(Str, w, std.show_str));
  Tree.free(Str, t, Str.drop); Tree.free(Str, u, Str.drop); Tree.free(Str, w, Str.drop);

  let kids = vec.push(Rose, vec.push(Rose, vec.new(Rose), Rose.rose(\"s\", vec.new(Rose))), Rose.rose(\"t\", vec.new(Rose)));
  let r = Rose.rose(\"r\", kids); let q = Rose.clone(r);
  yes(Rose.eq(r, q)); yes(Rose.hash(r) == Rose.hash(q)); io.print_i64(Rose.cmp(r, q)); text(Rose.show(q));
  let j = json.write(Rose, r, Rose.to_json);
  io.print_str(j);
  match json.read(Rose, j, Rose.from_json) { ok(x) => { yes(Rose.eq(r, x)); Rose.free(x) }, error(why) => text(why) };
  Str.drop(j); Rose.free(r); Rose.free(q);

  let e = Expr.add(Expr.num(1), Expr.call(\"f\", vec.push(Expr, vec.new(Expr), Expr.add(Expr.num(2), Expr.num(3)))));
  let f = Expr.clone(e); yes(Expr.eq(e, f)); text(Expr.show(f)); Expr.free(e); Expr.free(f);
  0
}"));
    assert_eq!(
        out,
        "yycons(\"a\", cons(\"b\", nil))
n1
yyy0
left(right(\"r\", left(stop(3), \"l\")), \"m\")
ynynode(node(leaf, \"1\", leaf), \"2\", node(leaf, \"1\", leaf))
yy0
rose(\"r\", [rose(\"s\", []), rose(\"t\", [])])
{\"name\":\"r\",\"kids\":[{\"name\":\"s\",\"kids\":[]},{\"name\":\"t\",\"kids\":[]}]}yyadd(num(1), call(\"f\", [add(num(2), num(3))]))
"
    );
}

/// The loops of a list: a million elements in a stack of a few megabytes, without the optimiser too.
#[test]
fn a_long_list_does_not_use_the_stack() {
    let src = files(&format!(
        "{RECURSIVE}{}",
        "
proc chain(k: i64) -> Chain(Str) {
  loop (i: i64 = 0, c: Chain(Str) = Chain.nil(Str)) -> Chain(Str) {
    if i < k { continue(i + 1, Chain.cons(Str, Str.from_i64(i), c)) } else { break(c) }
  }
}
proc back(k: i64) -> Back {
  loop (i: i64 = 0, c: Back = Back.stop(1)) -> Back {
    if i < k { continue(i + 1, if i64.rem(i, 2) == 0 { Back.left(c, \"\") } else { Back.right(\"\", c) }) } else { break(c) }
  }
}
proc main() -> i64 {
  let c = chain(1000000); let d = Chain.clone(Str, c, Str.clone);
  yes(Chain.eq(Str, c, d, Str.eq)); io.print_i64(Chain.cmp(Str, c, d, std.cmp_str));
  yes(Chain.hash(Str, c, table.hash_str) == Chain.hash(Str, d, table.hash_str));
  let s = Chain.show(Str, d, std.show_str); io.print_i64(Str.len(s)); Str.drop(s);
  Chain.free(Str, c, Str.drop); Chain.free(Str, d, Str.drop);
  // `free`, `eq` and `clone` of this one are loops for each constructor.
  let b = back(1000000); let e = Back.clone(b); yes(Back.eq(b, e)); Back.free(b); Back.free(e);
  0
}"
    ));
    let env = check_files(&src.iter().map(String::as_str).collect::<Vec<_>>()).unwrap_or_else(|d| panic!("{d:#?}"));
    let linux = vow_lower::lower_for(&env, Target::X86_64Linux).unwrap_or_else(|d| panic!("{d:#?}"));
    for (name, o) in [("plain", native(&linux)), ("optimised", native_with(&linux, &Options::default()))] {
        assert_eq!(o.exit, Exit::Return(0), "{name}");
        assert_eq!(String::from_utf8_lossy(&o.output), "y0\ny15888893\ny", "{name}");
    }
}

/// A ghost field is a proof about the other fields: a clone keeps it, nothing prints it, and reading
/// tests it.
#[test]
fn ghost_fields() {
    let out = run("
type Low { low(v: i64, ghost lo: Eq(Bool, 0 <= v, true), ghost hi: Eq(Bool, v < 10, true)) } derive (free, clone, eq, cmp, hash, show, json)
type Range : Own { range(from: i64, to: i64, name: Str, ghost ok: Eq(Bool, from <= to, true)) } derive (free, clone, eq, cmp, hash, show, json)
// The proof does not depend on what is read.
type Sure { sure(v: i64, ghost h: Eq(i64, v - v, 0)) } derive (json, show)
type About(T: Type, x: T) { about(n: i64, ghost h: Eq(T, x, x)) } derive (eq, clone, show)
// A proof that is not ghost.
type Held { held(v: i64, h: Eq(Bool, 0 <= v, true)) } derive (eq, clone, show, hash)
proc read(s: Str) -> Unit {
  match json.read(Low, s, Low.from_json) { ok(x) => text(Low.show(Low.clone(x))), error(why) => text(why) };
  Str.drop(s)
}
proc main() -> i64 {
  read(\"{\\\"v\\\": 3}\"); read(\"{\\\"v\\\": -1}\"); read(\"{\\\"v\\\": 10}\");
  let r = Range.range(1, 2, \"r\", auto); let q = Range.clone(r);
  yes(Range.eq(r, q)); text(Range.show(q));
  let j = json.write(Range, r, Range.to_json); io.print_str(j); io.print_str(\"\\n\"); Str.drop(j);
  // What was read before the test fails is freed.
  match json.read(Range, \"{\\\"from\\\": 3, \\\"to\\\": 2, \\\"name\\\": \\\"gone\\\"}\", Range.from_json) { ok(x) => Range.free(x), error(why) => text(why) };
  match json.read(Sure, \"{\\\"v\\\": 3}\", Sure.from_json) { ok(x) => text(Sure.show(x)), error(why) => text(why) };
  let a = About.about(i64, 4, 1, auto);
  yes(About.eq(i64, 4, a, a, fn(a: i64, b: i64) => a == b));
  text(Held.show(Held.clone(Held.held(3, auto))));
  Range.free(r); Range.free(q);
  0
}");
    assert_eq!(
        out,
        "low(3)
this does not hold: 0 <= v
this does not hold: v < 10
yrange(1, 2, \"r\")
{\"from\":1,\"to\":2,\"name\":\"r\"}
this does not hold: from <= to
sure(3)
yheld(3)
"
    );
}

/// The lemma that `eq` is right, used in a proof: the values are equal, so what holds for one holds
/// for the other.
#[test]
fn eq_gives_the_equation() {
    let out = run("
type Point { point(x: i64, y: i64) } derive (eq)
type Mark { none, at(p: Point, on: Bool), more(u: Unit, rest: Mark) } derive (eq)
fn weight(m: Mark) -> i64 { match m { none => 0, at(p, on) => match p { point(x, y) => x + y }, more(u, rest) => 1 + weight(rest) } }
fn same(a: Mark, b: Mark, ghost h: Eq(Bool, Mark.eq(a, b), true)) -> Eq(i64, weight(a), weight(b)) {
  eq.cong(Mark, i64, weight, a, b, Mark.eq_true(a, b, h))
}
fn pick(a: Point, b: Point) -> i64 {
  if Point.eq(a, b) with h {
    ghost let same: Eq(Point, a, b) = Point.eq_true(a, b, h);
    1
  } else { 0 }
}
proc main() -> i64 { io.print_i64(pick(Point.point(1, 2), Point.point(1, 2))); io.print_i64(pick(Point.point(1, 2), Point.point(2, 1))); 0 }");
    assert_eq!(out, "1\n0\n");
}

/// Types whose `eq` does not decide equality have no such lemma: for them it would be false (`0.0` and
/// `-0.0` are equal for `eq`), or say that two proofs are the same. `auto` proves the latter.
#[test]
fn eq_does_not_give_an_equation_it_cannot_prove() {
    for (ty, equal) in [
        ("type A { a(x: f64) } derive (eq)", false),
        ("type B { b(x: f64) } derive (eq) type A { a(b: B) } derive (eq)", false),
        ("type A { a(x: i64, ghost h: Eq(Bool, 0 <= x, true)) } derive (eq)", true),
        ("type A { a(x: i64, h: Eq(Bool, 0 <= x, true)) } derive (eq)", true),
        ("type A { a(x: i64, ghost h: i64) } derive (eq)", false),
        ("type A : Own { a(x: Str) } derive (eq)", false),
        ("type B { b } fn B.eq(a: B, b: B) -> Bool { true } type A { a(b: B) } derive (eq)", false),
    ] {
        let d = refused(&format!("{ty} fn use(a: A, b: A, ghost h: Eq(Bool, A.eq(a, b), true)) -> Eq(A, a, b) {{ A.eq_true(a, b, h) }}"));
        assert!(d.iter().any(|d| d.1.contains("A.eq_true")), "{ty}: {d:?}");
        let by_auto = format!("{ty} fn use(a: A, b: A, ghost h: Eq(Bool, A.eq(a, b), true)) -> Eq(A, a, b) {{ auto }}");
        let files = files(&by_auto);
        assert_eq!(check_files(&files.iter().map(String::as_str).collect::<Vec<_>>()).is_ok(), equal, "{ty}");
    }
}

/// Names of the program that the derived text uses too.
#[test]
fn names_do_not_clash() {
    let out = run("
type a : Own { b(x: Str, a: Str, h: i64, out: i64, v: i64, r: i64, why: Str, ok: Str, open: i64, json: Str, std: i64), h }
  derive (free, clone, eq, cmp, hash, show, json)
type G(x: Own, h: Own, out: Own, v: Own, b: Own, r: Own, why: Own, open: Own, x_y: Own, onto: Own, s: Own) : Own {
  end, cons(y: x, a: h, c: out, d: v, e: b, f: r, g: why, i: open, j: x_y, k: onto, l: s, rest: G(x, h, out, v, b, r, why, open, x_y, onto, s)),
} derive (free, clone, eq, cmp, hash, show, json)
type x.Kind { k(n: i64), v } derive (free, clone, eq, cmp, hash, show, json)
type out : Own { why(b: Str, onto: x.Kind) } derive (free, clone, eq, cmp, hash, show, json)
type v { open(h: x.Kind, r: x.Kind) } derive (free, clone, eq, cmp, hash, show, json)
type onto : Own { more(h: v, b: out, rest: onto), s } derive (free, clone, eq, cmp, hash, show, json)
type my.deep.Name { my, deep(n: i64) } derive (free, clone, eq, cmp, hash, show, json)
type Holds : Own { holds(n: my.deep.Name, g: a) } derive (free, clone, eq, cmp, hash, show, json)
proc main() -> i64 {
  let p = a.b(\"1\", \"2\", 3, 4, 5, 6, \"7\", \"8\", 9, \"10\", 11);
  let q = a.clone(p);
  yes(a.eq(p, q)); io.print_i64(a.cmp(p, q)); yes(a.hash(p) == a.hash(q)); text(a.show(q));
  let j = json.write(a, p, a.to_json);
  match json.read(a, j, a.from_json) { ok(x) => { yes(a.eq(x, p)); a.free(x) }, error(why) => text(why) };
  Str.drop(j); a.free(p);
  let k = onto.more(v.open(x.Kind.k(1), x.Kind.v), out.why(\"w\", x.Kind.v), onto.s);
  let l = onto.clone(k); yes(onto.eq(k, l)); io.print_i64(onto.cmp(k, l)); yes(onto.hash(k) == onto.hash(l)); text(onto.show(l));
  let j = json.write(onto, k, onto.to_json);
  match json.read(onto, j, onto.from_json) { ok(x) => { yes(onto.eq(x, k)); onto.free(x) }, error(why) => text(why) };
  Str.drop(j); onto.free(k); onto.free(l);
  let y = Holds.holds(my.deep.Name.deep(4), q); text(Holds.show(y)); Holds.free(y);
  0
}");
    assert_eq!(
        out,
        "y0
yb(\"1\", \"2\", 3, 4, 5, 6, \"7\", \"8\", 9, \"10\", 11)
yy0
ymore(open(k(1), v), why(\"w\", v), s)
yholds(deep(4), b(\"1\", \"2\", 3, 4, 5, 6, \"7\", \"8\", 9, \"10\", 11))
"
    );
}

/// Reading says where the text is wrong, and frees what it had read by then.
#[test]
fn reading_json_says_what_is_wrong() {
    let out = run("
type Item : Own { item(name: Str, n: i64, on: Bool, tags: list.List(Str), size: f64) } derive (free, json, show)
type Order : Own { order(items: vec.Vec(Item), by: map.Map(Item), to: option.Owned(Item)), none } derive (free, json, show)
proc read(s: Str) -> Unit {
  match json.read(Order, s, Order.from_json) { ok(x) => { text(Order.show(x)); Order.free(x) }, error(why) => text(why) };
  Str.drop(s)
}
proc item(s: Str) -> Unit {
  let s = Str.concat(std.append(\"{\\\"order\\\":{\\\"items\\\":[{\\\"name\\\":\\\"a\\\",\\\"n\\\":1,\\\"on\\\":true,\\\"tags\\\":[\\\"t\\\"],\\\"size\\\":2},\", s), \"],\\\"by\\\":{}}}\");
  read(s)
}
proc main() -> i64 {
  item(\"{\\\"name\\\":\\\"b\\\",\\\"n\\\":2,\\\"on\\\":false,\\\"tags\\\":[],\\\"size\\\":-0.5,\\\"other\\\":[1]}\");
  item(\"{\\\"name\\\":\\\"b\\\",\\\"n\\\":2.5}\");
  item(\"{\\\"name\\\":3}\");
  item(\"{\\\"name\\\":\\\"b\\\",\\\"n\\\":2,\\\"on\\\":1}\");
  item(\"{\\\"name\\\":\\\"b\\\",\\\"n\\\":2,\\\"on\\\":true,\\\"tags\\\":[\\\"x\\\",null]}\");
  item(\"{\\\"name\\\":\\\"b\\\",\\\"n\\\":2,\\\"on\\\":true,\\\"tags\\\":{}}\");
  item(\"{\\\"name\\\":\\\"b\\\",\\\"n\\\":2,\\\"on\\\":true,\\\"tags\\\":[\\\"x\\\"],\\\"size\\\":\\\"1\\\"}\");
  item(\"7\");
  read(\"{\\\"order\\\":{\\\"items\\\":[],\\\"by\\\":{\\\"k\\\":{\\\"name\\\":\\\"b\\\"}}}}\");
  read(\"{\\\"order\\\":{\\\"items\\\":[]}}\");
  read(\"{\\\"order\\\":[]}\"); read(\"{\\\"orders\\\":{}}\"); read(\"\\\"none\\\"\"); read(\"\\\"order\\\"\"); read(\"[]\"); read(\"{\"); read(\"\");
  0
}");
    assert_eq!(
        out,
        "order([item(\"a\", 1, true, [\"t\"], 2.0), item(\"b\", 2, false, [], -0.5)], {}, none)
.order.items[1].n: a whole number is expected
.order.items[1].name: a string is expected
.order.items[1].on: `true` or `false` is expected
.order.items[1].tags[1]: a string is expected
.order.items[1].tags: a list is expected
.order.items[1].size: a number is expected
.order.items[1]: an object is expected
.order.by.k.n: is missing
.order.by: is missing
.order: an object is expected
no constructor of `Order` is here
none
no constructor of `Order` is here
no constructor of `Order` is here
line 1, column 2: the text ends too early
line 1, column 1: the text ends too early
"
    );
}

/// What a type holds that is no plain data: a stored function is freed, and the rest has to be written
/// by hand.
#[test]
fn handles() {
    let out = run("
type Button : Own { button(label: Str, press: fun.Proc(Str, Unit)) } derive (free)
type Form : Own { form(all: vec.Vec(Button), last: option.Owned(Button)) } derive (free)
proc button(s: Str) -> Button {
  let kept = Str.clone(s);
  Button.button(s, fun.new(Str, Str, Unit, kept, proc(ref k: Str, a: Str) => text(std.append(a, Str.clone(k))), Str.drop))
}
proc press(ref f: Form) -> Unit {
  match f { form(_, last) => match last { some(b) => match b { button(_, press) => fun.call(Str, Unit, press, \"pressed \") }, none => Unit.unit } }
}
proc main() -> i64 {
  let f = Form.form(vec.push(Button, vec.push(Button, vec.new(Button), button(\"a\")), button(\"b\")), option.Owned.some(Button, button(\"c\")));
  press(f);
  Form.free(f);
  0
}");
    assert_eq!(out, "pressed c\n");
    let d = refused("type Button : Own { button(label: Str, press: fun.Proc(Str, Unit)) } derive (eq)");
    assert_eq!(d.len(), 1, "{d:?}");
    assert!(d[0].0 == "E1041" && d[0].1.contains("field `press` needs `fun.Proc.eq`, which does not exist"), "{d:?}");
}

/// Every error names the field and what is missing.
#[test]
fn errors_name_the_field_and_the_function() {
    for (src, code, text) in [
        ("type A { a } derive (free, copy)", "E1040", "expected a built-in word or a function that this file sees, found no `copy.derive`"),
        ("type A { a } derive (eq, eq)", "E1040", "found `eq` again"),
        ("type A { a } derive ()", "E0100", "expected a word such as `free` or `eq`"),
        (
            "type B { b } type A { a(x: B) } derive (eq)",
            "E1041",
            "field `x` needs `B.eq`, which does not exist\nwrite `B.eq` before `A`, or add `eq` to the `derive` of `B`",
        ),
        ("type B { b } type A { a(x: B) } derive (json)", "E1041", "cannot derive `to_json` for `A`: field `x` needs `B.to_json`"),
        ("type B : Own { b } type A : Own { a(x: vec.Vec(B)) } derive (clone)", "E1041", "field `x` needs `B.clone`"),
        ("type B : Own { b } type A : Own { a(x: B) } derive (free)", "E1041", "field `x` needs `B.free`"),
        (
            "type B { b } fn B.eq(x: i64) -> Bool { true } type A { a(x: B) } derive (eq)",
            "E1041",
            "needs `B.eq` with 2 parameters, found 1",
        ),
        ("type A : Own { a(x: map.Map(Str)) } derive (hash)", "E1041", "field `x` needs `hash.of_map`, which does not exist"),
        ("type A { a(f: (i64) -> i64) } derive (eq)", "E1042", "the type of field `f` has no name"),
        ("type A : Own { a(p: vec.Vec(proc(x: i64) -> i64)) } derive (show)", "E1042", "the type of field `p` has no name"),
        ("type A { a(n: i64, ghost m: i64) } derive (json)", "E1043", "the ghost field `m`"),
        ("type A { a(n: i64, ghost h: Eq(i64, n, 0)) } derive (json)", "E2035", "could not prove `h`"),
        (
            "type A : Own { eq(f: Str), b } derive (eq)",
            "E1003",
            "found `A.eq` which is already declared\nthis is in what `derive` wrote for `eq`",
        ),
        ("fn A.eq(x: i64) -> i64 { x } type A { a } derive (eq)", "E1003", "found `A.eq`"),
        // Not derived twice, and no way to hide that something is linear.
        ("type A { a(s: Str) } derive (clone)", "E2028", "field `s` has a linear type"),
    ] {
        let d = refused(src);
        assert!(d.iter().any(|d| d.0 == code && d.1.contains(text)), "{src}: {d:?}");
    }
}

/// A hash stands for the value in `std/ui/parts.vow`, so values that differ must not have the same one in every process: not two constructors, not fields that share their bytes
/// differently, not nested values, whose own hashes are added like numbers.
#[test]
fn different_values_have_different_hashes() {
    let out = run("
type Part : Own { open(id: i64, name: Str), done(id: i64, name: Str), yes(b: Bool), no(b: Bool), bare, also } derive (free, hash)
type In { p, q(x: i64) } derive (hash)
type Out { a(f: In), b(g: i64, h: In), c(h: In, g: i64), d(m: In, n: In) } derive (hash)
type Two : Own { two(x: Str, y: Str) } derive (free, hash)
type Lists : Own { lists(l: list.List(list.List(i64)), v: vec.Vec(vec.Vec(i64)), o: option.Option(option.Option(i64))) } derive (free, hash)
type Tree : Own { tree(kids: vec.Vec(Tree)) } derive (free, hash)
type Chain : Own { end, link(x: i64, next: Chain), twice(x: i64, y: i64, next: Chain) } derive (free, hash)

proc part(p: Part) -> i64 { let h = Part.hash(p); Part.free(p); h }
proc two(x: Str, y: Str) -> i64 { let t = Two.two(x, y); let h = Two.hash(t); Two.free(t); h }
proc chain(c: Chain) -> i64 { let h = Chain.hash(c); Chain.free(c); h }
proc tree(t: Tree) -> i64 { let h = Tree.hash(t); Tree.free(t); h }
proc lists(l: list.List(list.List(i64)), v: vec.Vec(vec.Vec(i64)), o: option.Option(option.Option(i64))) -> i64 {
  let x = Lists.lists(l, v, o);
  let h = Lists.hash(x);
  Lists.free(x);
  h
}
fn one(x: i64) -> vec.Vec(i64) { vec.push(i64, vec.new(i64), x) }
fn row(v: vec.Vec(vec.Vec(i64)), x: vec.Vec(i64)) -> vec.Vec(vec.Vec(i64)) { vec.push(vec.Vec(i64), v, x) }
fn twig(kids: vec.Vec(Tree), t: Tree) -> vec.Vec(Tree) { vec.push(Tree, kids, t) }
fn cell(x: i64, l: list.List(i64)) -> list.List(i64) { list.List.cons(i64, x, l) }
fn line(x: list.List(i64), l: list.List(list.List(i64))) -> list.List(list.List(i64)) { list.List.cons(list.List(i64), x, l) }

// Whether no two of them are the same.
proc apart(v: vec.Vec(i64)) {
  yes(for i in 0..vec.len(v) with ok: Bool = true {
    for j in 0..i with ok: Bool = ok { ok && vec.at(i64, v, i) != vec.at(i64, v, j) }
  });
  vec.drop(v)
}

proc main() -> i64 {
  let v = vec.new(i64);
  let v = for i in 0..4 with v: vec.Vec(i64) = v {
    vec.push(i64, vec.push(i64, v, part(Part.open(i, \"s\"))), part(Part.done(i, \"s\")))
  };
  let v = vec.push(i64, vec.push(i64, v, part(Part.yes(true))), part(Part.yes(false)));
  let v = vec.push(i64, vec.push(i64, v, part(Part.no(true))), part(Part.no(false)));
  apart(vec.push(i64, vec.push(i64, v, part(Part.bare)), part(Part.also)));

  let v = vec.push(i64, vec.new(i64), Out.hash(Out.a(In.p)));
  let v = for i in 0..8 with v: vec.Vec(i64) = v {
    let v = vec.push(i64, vec.push(i64, v, Out.hash(Out.a(In.q(i)))), Out.hash(Out.b(i, In.p)));
    let v = vec.push(i64, vec.push(i64, v, Out.hash(Out.c(In.p, i))), Out.hash(Out.b(i, In.q(i))));
    let v = vec.push(i64, vec.push(i64, v, Out.hash(Out.c(In.q(i), i))), Out.hash(Out.d(In.q(i), In.p)));
    vec.push(i64, v, Out.hash(Out.d(In.p, In.q(i))))
  };
  apart(v);

  let v = vec.push(i64, vec.push(i64, vec.new(i64), two(\"ab\", \"c\")), two(\"a\", \"bc\"));
  let v = vec.push(i64, vec.push(i64, v, two(\"\", \"abc\")), two(\"abc\", \"\"));
  let v = vec.push(i64, vec.push(i64, v, two(\"c\", \"ab\")), two(\"\", \"\"));
  let v = vec.push(i64, vec.push(i64, v, two(\"\\0\", \"\")), two(\"\", \"\\0\"));
  apart(vec.push(i64, vec.push(i64, v, two(\"\\0\\0\", \"\")), two(\"12345678\", \"\\0\")));

  let ln = list.List.nil(list.List(i64));
  let n = list.List.nil(i64);
  let vn = vec.new(vec.Vec(i64));
  let none = option.Option.none(option.Option(i64));
  let v = vec.push(i64, vec.new(i64), lists(ln, vn, none));
  let v = vec.push(i64, v, lists(line(cell(0, list.List.nil(i64)), list.List.nil(list.List(i64))), vec.new(vec.Vec(i64)), none));
  let v = vec.push(i64, v, lists(line(n, line(list.List.nil(i64), list.List.nil(list.List(i64)))), vec.new(vec.Vec(i64)), none));
  let v = vec.push(i64, v, lists(line(list.List.nil(i64), list.List.nil(list.List(i64))), vec.new(vec.Vec(i64)), none));
  let v = vec.push(i64, v, lists(line(cell(0, cell(0, list.List.nil(i64))), list.List.nil(list.List(i64))), vec.new(vec.Vec(i64)), none));
  let v = vec.push(i64, v, lists(list.List.nil(list.List(i64)), row(vec.new(vec.Vec(i64)), one(0)), none));
  let v = vec.push(i64, v, lists(list.List.nil(list.List(i64)), row(vec.new(vec.Vec(i64)), vec.new(i64)), none));
  let v = vec.push(i64, v, lists(list.List.nil(list.List(i64)), row(row(vec.new(vec.Vec(i64)), vec.new(i64)), vec.new(i64)), none));
  let v = vec.push(i64, v, lists(list.List.nil(list.List(i64)), row(row(vec.new(vec.Vec(i64)), one(0)), vec.new(i64)), none));
  let v = vec.push(i64, v, lists(list.List.nil(list.List(i64)), row(row(vec.new(vec.Vec(i64)), vec.new(i64)), one(0)), none));
  let some = fn(o: option.Option(i64)) => option.Option.some(option.Option(i64), o);
  let v = vec.push(i64, v, lists(list.List.nil(list.List(i64)), vec.new(vec.Vec(i64)), some(option.Option.none(i64))));
  apart(vec.push(i64, v, lists(list.List.nil(list.List(i64)), vec.new(vec.Vec(i64)), some(option.Option.some(i64, 0)))));

  // A tree in a tree in a tree, two next to each other in one, and one that has the two at different depths.
  let v = vec.push(i64, vec.new(i64), tree(Tree.tree(vec.new(Tree))));
  let v = vec.push(i64, v, tree(Tree.tree(twig(vec.new(Tree), Tree.tree(vec.new(Tree))))));
  let v = vec.push(i64, v, tree(Tree.tree(twig(vec.new(Tree), Tree.tree(twig(vec.new(Tree), Tree.tree(vec.new(Tree))))))));
  let v = vec.push(i64, v, tree(Tree.tree(twig(twig(vec.new(Tree), Tree.tree(vec.new(Tree))), Tree.tree(vec.new(Tree))))));
  let v = vec.push(i64, v, tree(Tree.tree(twig(twig(vec.new(Tree), Tree.tree(twig(vec.new(Tree), Tree.tree(vec.new(Tree))))), Tree.tree(vec.new(Tree))))));
  apart(vec.push(i64, v, tree(Tree.tree(twig(twig(vec.new(Tree), Tree.tree(vec.new(Tree))), Tree.tree(twig(vec.new(Tree), Tree.tree(vec.new(Tree)))))))));

  let v = vec.push(i64, vec.new(i64), chain(Chain.end));
  let v = for i in 0..3 with v: vec.Vec(i64) = v {
    let v = vec.push(i64, vec.push(i64, v, chain(Chain.link(i, Chain.end))), chain(Chain.twice(i, i, Chain.end)));
    let v = vec.push(i64, vec.push(i64, v, chain(Chain.twice(i, 1 - i, Chain.end))), chain(Chain.link(i, Chain.link(i, Chain.end))));
    v
  };
  let v = vec.push(i64, v, chain(Chain.link(0, Chain.link(1, Chain.end))));
  apart(vec.push(i64, v, chain(Chain.link(1, Chain.link(0, Chain.end)))));
  0
}");
    assert_eq!(out, "yyyyyy");
}
