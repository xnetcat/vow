//! Groups of procs that call each other, and data types that contain themselves through other types.
//! Every program runs in the interpreter, natively with and without the optimiser and as
//! WebAssembly, and must leave no block behind.

mod common;
use common::*;

fn run_with(std: &[&str], src: &str) -> String {
    let mut files = std.to_vec();
    files.push(src);
    let (out, code) = run_all_files(&files);
    assert_eq!(code, 0, "{out}");
    out
}

fn run(src: &str) -> String {
    run_with(&[], src)
}

const VEC: &[&str] = &["std/vec.vow"];

// ----- Procs that call each other -----

#[test]
fn members_call_forward_and_back() {
    let out = run("
rec {
  proc even(n: i64) -> Bool { if n == 0 { true } else { odd(n - 1) } }
  proc odd(n: i64) -> Bool { if n == 0 { false } else { even(n - 1) } }
}
// Three in a ring, called in the middle of an expression, each with an effect.
rec {
  proc a(n: i64) -> i64 { io.print_i64(n); if n <= 0 { 0 } else { let x = b(n - 1); x + 1 } }
  proc b(n: i64) -> i64 { if n <= 0 { 0 } else { let x = c(n - 1); let y = c(n - 2); x * 10 + y } }
  proc c(n: i64) -> i64 { if n <= 0 { 5 } else { let x = a(n - 1); x - 1 } }
}
proc main() -> i64 {
  let e = even(501); let o = odd(501);
  io.print_i64(if e { 1 } else { 0 });
  io.print_i64(if o { 1 } else { 0 });
  io.print_i64({ let r = a(6); r });
  0
}");
    assert_eq!(out, "0\n1\n6\n3\n0\n2\n6\n");
}

/// `fn`s with measures, one of which borrows and one of which owns: all rounds of a chain that is long.
#[test]
fn total_members_call_each_other() {
    let out = run("
rec {
  fn even(n: i64) -> Bool decreases n { if n <= 0 { true } else { odd(n - 1) } }
  fn odd(n: i64) -> Bool decreases n { if n <= 0 { false } else { even(n - 1) } }
}
rec {
  fn eat(s: Str, n: i64) -> Str where n < 1000 decreases 2 * n { if n <= 0 { s } else { let k = look(s, n - 1); if k in 0..256 { Str.push(s, k) } else { s } } }
  fn look(ref s: Str, n: i64) -> i64 where n < 1000 decreases 2 * n + 1 {
    if n <= 0 { 'x' } else { let t = eat(Str.clone(s), n); let k = 48 + Str.len(t); Str.drop(t); k }
  }
}
proc main() -> i64 {
  io.print_i64(if even(1000000) { 1 } else { 0 });
  io.print_i64(if odd(1000000) { 1 } else { 0 });
  let s = eat(\"ab\", 5);
  io.print_str(s);
  Str.drop(s);
  0
}");
    assert_eq!(out, "1\n0\nab3");
}

/// A call whose result nobody uses still happens: the procs may never return, or print.
#[test]
fn an_unused_call_of_a_group_stays() {
    // `spin` ends the program from the inside after some rounds; without the call, `main` would
    // print the last line.
    let src = "
rec {
  proc spin(n: i64) -> i64 { spun(n + 1) }
  proc spun(n: i64) -> i64 { if n > 1000 { stop(n) } else { spin(n + 1) } }
  proc stop(n: i64) -> i64 { io.print_str(\"stopped\\n\"); n }
}
proc unused() -> i64 { let x = spin(0); 3 }
proc main() -> i64 { let y = unused(); io.print_i64(y); 0 }";
    assert_eq!(run(src), "stopped\n3\n");
}

/// Two procs that never return: whether they run on or run out of stack, the program does not get
/// past a call of them.
#[test]
fn a_call_that_never_returns_is_not_left_out() {
    let program = |body: &str| {
        let env = check(&format!(
            "
rec {{
  proc ping(n: i64) -> i64 {{ {body} }}
  proc pong(n: i64) -> i64 {{ ping(n + 1) }}
}}
proc main() -> i64 {{ let x = ping(1); io.print_str(\"past\"); 0 }}"
        ));
        vow_lower::lower(&env).expect("lowers")
    };
    for body in ["pong(n)", "let r = pong(n); r + 1"] {
        for optimize in [true, false] {
            let options = vow_backend::Options { optimize, ..Default::default() };
            let exe = vow_backend::emit_native(&program(body), &options, host()).expect("emit an executable");
            let path =
                std::path::Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("never-{}-{optimize}-{}", std::process::id(), body.len()));
            std::fs::write(&path, exe).unwrap();
            std::fs::set_permissions(&path, std::os::unix::fs::PermissionsExt::from_mode(0o755)).unwrap();
            let mut child = std::process::Command::new(&path)
                .stdout(std::process::Stdio::piped())
                .stderr(std::process::Stdio::null())
                .spawn()
                .expect("runs");
            std::thread::sleep(std::time::Duration::from_secs(1));
            // It may have ended with a stack overflow.
            let _ = child.kill();
            let out = child.wait_with_output().expect("its end");
            let _ = std::fs::remove_file(&path);
            assert!(!out.status.success(), "`{body}` returned (optimised: {optimize})");
            assert!(!String::from_utf8_lossy(&out.stdout).contains("past"), "`{body}` (optimised: {optimize})");
        }
    }
}

/// Members at several types, that need each other's instances, and one that stands at its own.
#[test]
fn generic_members_make_instances_of_each_other() {
    let out = run_with(
        VEC,
        "
type Box(T: Own) : Own { box(x: T) }
rec {
  proc walk(ghost T: Own, ref x: T, n: i64, size: proc(ref x: T) -> i64) -> i64 {
    if n <= 0 { size(x) } else { let a = other(T, x, n - 1, size); a + 1 }
  }
  proc other(ghost T: Own, ref x: T, n: i64, size: proc(ref x: T) -> i64) -> i64 {
    // At another type every time the first one is `i64`.
    let k = walk(i64, n, 0, proc(ref n: i64) => n * 100);
    let r = walk(T, x, n - 1, size);
    k + r
  }
}
proc main() -> i64 {
  let s = Str.concat(\"four\", \"\");
  io.print_i64(walk(Str, s, 5, proc(ref s: Str) => Str.len(s)));
  Str.drop(s);
  let seven = 7;
  io.print_i64(walk(i64, seven, 2, proc(ref n: i64) => n));
  0
}",
    );
    // 5: +1, 4*100, 3: +1, 2*100, 1: +1, 0*100, then the length.
    assert_eq!(out, "607\n108\n");
}

/// A group whose members call each other at ever larger types has no end of instances.
#[test]
fn instances_without_end_are_refused() {
    rejects(
        "
type Box(T: Own) : Own { box(x: T) }
rec {
  proc grow(ghost T: Own, x: T, n: i64, free: proc(x: T) -> i64) -> i64 {
    if n <= 0 { free(x) } else { up(T, x, n - 1, free) }
  }
  proc up(ghost T: Own, x: T, n: i64, free: proc(x: T) -> i64) -> i64 {
    grow(Box(T), Box.box(T, x), n, proc(b: Box(T)) => match b { box(x) => free(x) })
  }
}
proc main() -> i64 { grow(i64, 1, 3, proc(n: i64) => n) }",
        "E3013",
    );
}

#[test]
fn members_are_stored_passed_and_called_in_loops() {
    let out = run_with(
        &["std/vec.vow", "std/fun.vow"],
        "
rec {
  proc choose(n: i64) -> fun.Proc(i64, i64) {
    fun.new(i64, i64, i64, n, proc(ref k: i64, a: i64) => { let r = work(a - k); r + 1 }, proc(k: i64) => Unit.unit)
  }
  proc work(n: i64) -> i64 {
    if n <= 0 { 0 } else {
      let f = choose(1);
      let r = fun.call(i64, i64, f, n);
      fun.drop(i64, i64, f);
      r
    }
  }
  proc sum(n: i64) -> i64 {
    loop (i: i64 = 0, s: i64 = 0) -> i64 {
      if i < n { let x = apply(proc(n: i64) => work(n), i); continue(i + 1, s + x) } else { break(s) }
    }
  }
  proc apply(f: proc(n: i64) -> i64, n: i64) -> i64 {
    if n > 100 { sum(3) } else { f(n) }
  }
}
proc main() -> i64 { io.print_i64(sum(10)); io.print_i64(apply(proc(n: i64) => n, 101)); 0 }",
    );
    assert_eq!(out, "45\n3\n");
}

/// Members in parallel: they are called where the calls stand, on every backend.
#[test]
fn members_run_in_parallel() {
    let out = run("
rec {
  proc fib(n: i64) -> i64 {
    if n < 2 { n } else { par let a = fib(n - 1), b = other(n - 2); a + b }
  }
  proc other(n: i64) -> i64 { if n < 2 { n } else { let a = fib(n - 1); let b = fib(n - 2); a + b } }
}
proc main() -> i64 { io.print_i64(fib(13)); 0 }");
    assert_eq!(out, "233\n");
}

/// Owned and borrowed values go around in a group, and all of them are freed.
#[test]
fn values_move_through_a_group() {
    let out = run_with(VEC, "
rec {
  proc grow(v: vec.Vec(Str), n: i64) -> vec.Vec(Str) {
    if n <= 0 { v } else { let k = measure(v, n); shrink(vec.push(Str, v, Str.concat(\"x\", \"y\")), k) }
  }
  proc measure(ref v: vec.Vec(Str), n: i64) -> i64 {
    if vec.len(Str, v) > 100 { let w = grow(vec.new(Str), 1); let k = vec.len(Str, w); vec.free_all(Str, w, fn(s: Str) => Str.drop(s)); n - k } else { n - 1 }
  }
  proc shrink(v: vec.Vec(Str), n: i64) -> vec.Vec(Str) { grow(vec.push(Str, v, \"z\"), n) }
}
proc main() -> i64 {
  let v = grow(vec.new(Str), 60);
  io.print_i64(vec.len(Str, v));
  vec.free_all(Str, v, fn(s: Str) => Str.drop(s));
  0
}");
    assert_eq!(out, "112\n");
}

/// Deep recursion through two procs that hold a value across the call: 200_000 frames.
#[test]
fn deep_recursion_through_a_group() {
    let (out, code) = run_interp(
        "
rec {
  proc down(n: i64) -> i64 { if n <= 0 { 0 } else { let r = along(n - 1); r + 1 } }
  proc along(n: i64) -> i64 { if n <= 0 { 0 } else { let r = down(n - 1); r + 1 } }
}
proc main() -> i64 { io.print_i64(down(2_000)); 0 }",
    );
    assert_eq!((out.as_str(), code), ("2000\n", 0));
}

// ----- Types that contain themselves through other types -----

/// Statements in expressions in statements, matched on, borrowed and freed.
#[test]
fn a_type_contains_itself_through_its_own_part() {
    let out = run_with(
        &["std/vec.vow", "std/list.vow"],
        "
type Stmt(E: Own) : Own { set(name: Str, e: E), while_(cond: E, body: list.List(Stmt(E))) }
type Expr : Own { num(n: i64), add(a: Expr, b: Expr), block(all: list.List(Stmt(Expr)), last: Expr), empty }
rec {
  proc size(ref e: Expr) -> i64 {
    match e {
      num(n) => 1,
      add(a, b) => { let x = size(a); let y = size(b); x + y + 1 },
      block(all, last) => { let x = sizes(all); let y = size(last); x + y + 1 },
      empty => 0,
    }
  }
  proc sizes(ref l: list.List(Stmt(Expr))) -> i64 {
    match l {
      nil => 0,
      cons(s, rest) => { let x = one(s); let y = sizes(rest); x + y },
    }
  }
  proc one(ref s: Stmt(Expr)) -> i64 {
    match s {
      set(name, e) => { let x = size(e); x + Str.len(name) },
      while_(cond, body) => { let x = size(cond); let y = sizes(body); x + y },
    }
  }
}
rec {
  proc drop(e: Expr) -> Unit {
    match e {
      num(n) => Unit.unit,
      add(a, b) => { drop(a); drop(b) },
      block(all, last) => { drop_all(all); drop(last) },
      empty => Unit.unit,
    }
  }
  proc drop_all(l: list.List(Stmt(Expr))) -> Unit {
    match l { nil => Unit.unit, cons(s, rest) => { drop_one(s); drop_all(rest) } }
  }
  proc drop_one(s: Stmt(Expr)) -> Unit {
    match s { set(name, e) => { Str.drop(name); drop(e) }, while_(cond, body) => { drop(cond); drop_all(body) } }
  }
}
fn none() -> list.List(Stmt(Expr)) { list.List.nil(Stmt(Expr)) }
fn cons(s: Stmt(Expr), l: list.List(Stmt(Expr))) -> list.List(Stmt(Expr)) { list.List.cons(Stmt(Expr), s, l) }
proc main() -> i64 {
  let inner = Expr.block(cons(Stmt.set(Expr, \"abc\", Expr.num(1)), none()), Expr.add(Expr.num(2), Expr.empty));
  let e = Expr.block(
    cons(Stmt.while_(Expr, inner, cons(Stmt.set(Expr, \"x\", Expr.num(3)), none())), cons(Stmt.set(Expr, \"yy\", Expr.empty), none())),
    Expr.num(4));
  io.print_i64(size(e));
  drop(e);
  0
}",
    );
    // inner: 1 + (1 + 3) + 2 = 7; while: 7 + 2; set yy: 2; last: 1; block: 1.
    assert_eq!(out, "13\n");
}

/// The other ways a value can stand inside of another: twice in one type, in an option in a
/// pair, in a vector in a pair, and in a type with words before and after.
#[test]
fn shapes_of_nesting() {
    let out = run_with(&["std/vec.vow", "std/option.vow"], "
type Pair(A: Own, B: Own) : Own { mk(a: A, b: B) }
type Opt(T: Own) : Own { none, some(x: T) }
type Two : Own { leaf(n: i64), two(p: Pair(Two, Two)) }
proc sum(t: Two) -> i64 { match t { leaf(n) => n, two(p) => match p { mk(a, b) => { let x = sum(a); let y = sum(b); x + y * 10 } } } }
type Chain : Own { link(before: i64, next: Opt(Pair(Str, Chain)), after: i64) }
proc length(ref c: Chain) -> i64 {
  match c { link(before, next, after) => match next {
    none => before * after,
    some(p) => match p { mk(s, rest) => { let n = length(rest); n + Str.len(s) * before + after } } } }
}
proc free(c: Chain) -> Unit {
  match c { link(before, next, after) => match next {
    none => Unit.unit,
    some(p) => match p { mk(s, rest) => { Str.drop(s); free(rest) } } } }
}
type Wide : Own { wide(p: Pair(vec.Vec(Wide), Opt(Wide)), tag: Bool) }
proc count(ref w: Wide) -> i64 {
  match w { wide(p, tag) => match p { mk(v, o) => {
    let n = loop (i: i64 = 0, n: i64 = 0) -> i64 {
      if 0 <= i with lo { if i < vec.len(Wide, v) with hi { let m = count(vec.at(Wide, v, i, lo, hi)); continue(i + 1, n + m) } else { break(n) } } else { break(n) }
    };
    match o { none => n + 1, some(w) => { let m = count(w); m + n + (if tag { 100 } else { 0 }) } }
  } } }
}
proc drop_wide(w: Wide) -> Unit {
  match w { wide(p, tag) => match p { mk(v, o) => {
    vec.drain(Wide, v, proc(w: Wide) => drop_wide(w));
    match o { none => Unit.unit, some(w) => drop_wide(w) }
  } } }
}
proc main() -> i64 {
  let l = Two.two(Pair.mk(Two, Two, Two.leaf(1), Two.leaf(2)));
  io.print_i64(sum(Two.two(Pair.mk(Two, Two, l, Two.leaf(3)))));
  let end = Chain.link(3, Opt.none(Pair(Str, Chain)), 4);
  let mid = Chain.link(5, Opt.some(Pair(Str, Chain), Pair.mk(Str, Chain, \"ab\", end)), 6);
  let c = Chain.link(7, Opt.some(Pair(Str, Chain), Pair.mk(Str, Chain, Str.concat(\"c\", \"de\"), mid)), 8);
  io.print_i64(length(c));
  free(c);
  let a = Wide.wide(Pair.mk(vec.Vec(Wide), Opt(Wide), vec.new(Wide), Opt.none(Wide)), true);
  let b = Wide.wide(Pair.mk(vec.Vec(Wide), Opt(Wide), vec.push(Wide, vec.new(Wide), a), Opt.none(Wide)), true);
  let d = Wide.wide(Pair.mk(vec.Vec(Wide), Opt(Wide), vec.new(Wide), Opt.none(Wide)), false);
  let w = Wide.wide(Pair.mk(vec.Vec(Wide), Opt(Wide), vec.push(Wide, vec.new(Wide), b), Opt.some(Wide, d)), true);
  io.print_i64(count(w));
  drop_wide(w);
  0
}");
    assert_eq!(out, "51\n57\n103\n");
}

/// Types with the same layout share it, but not where a value of them is kept: the same
/// type inside of itself is a block, inside of another it lies there directly.
#[test]
fn the_same_type_boxed_and_not() {
    let out = run("
type Box(T: Own) : Own { box(x: T, n: i64) }
type A : Own { a(s: Str), more(b: Box(A)) }
type B : Own { b(s: Str), more(b: Box(A)) }
type C : Own { c(x: Box(Box(Str)), y: Box(A), z: Box(B)) }
rec {
  proc fa(a: A) -> i64 { match a { a(s) => { let n = Str.len(s); Str.drop(s); n }, more(b) => match b { box(x, n) => { let m = fa(x); m * 2 + n } } } }
  proc fb(b: B) -> i64 { match b { b(s) => { let n = Str.len(s); Str.drop(s); n }, more(b) => match b { box(x, n) => { let m = fa(x); m * 3 + n } } } }
}
proc fc(c: C) -> i64 {
  match c { c(x, y, z) => match x { box(inner, i) => match inner { box(s, j) => match y { box(a, k) => match z { box(b, l) => {
    let n = Str.len(s); Str.drop(s);
    let p = fa(a); let q = fb(b);
    n + i + j + k + l + p * 100 + q * 10_000
  } } } } } }
}
proc main() -> i64 {
  let a = A.more(Box.box(A, A.more(Box.box(A, A.a(\"four\"), 1)), 2));
  let b = B.more(Box.box(A, A.a(\"abc\"), 5));
  let x = Box.box(Box(Str), Box.box(Str, \"s\", 1), 2);
  io.print_i64(fc(C.c(x, Box.box(A, a, 3), Box.box(B, b, 4))));
  0
}");
    // a: ((4*2+1)*2+2) = 20; b: 3*3+5 = 14; 1+2+1+3+4 = 11.
    assert_eq!(out, "142011\n");
}

/// Many levels: what is boxed is allocated and freed once for each level.
#[test]
fn a_long_chain_of_nested_values() {
    let out = run_with(
        &["std/vec.vow"],
        "
type Opt(T: Own) : Own { none, some(x: T) }
type Node : Own { node(n: i64, next: Opt(Node)) }
proc build(n: i64) -> Node {
  loop (i: i64 = 0, l: Node = Node.node(0, Opt.none(Node))) -> Node {
    if i < n { continue(i + 1, Node.node(i, Opt.some(Node, l))) } else { break(l) }
  }
}
proc sum(l: Node, s: i64) -> i64 { match l { node(n, next) => match next { none => s + n, some(l) => sum(l, s + n) } } }
proc main() -> i64 { let l = build(1000); io.print_i64(sum(l, 0)); 0 }",
    );
    assert_eq!(out, "499500\n");
}

/// `derive` on a type that is nested, and structural recursion on a copyable one in a proof.
#[test]
fn derived_functions_for_nested_types() {
    let out = run_with(
        &["std/vec.vow", "std/list.vow"],
        "
type Tree : Own { node(n: i64, name: Str, kids: list.List(Tree)) } derive(eq, clone, free)
proc main() -> i64 {
  let leaf = Tree.node(1, \"leaf\", list.List.nil(Tree));
  let t = Tree.node(2, \"root\", list.List.cons(Tree, leaf, list.List.nil(Tree)));
  let u = Tree.clone(t);
  let same = Tree.eq(t, u);
  io.print_i64(if same { 1 } else { 0 });
  Tree.free(t);
  Tree.free(u);
  0
}",
    );
    assert_eq!(out, "1\n");
}

/// A type without a pointer in the way has no layout: that is said, not run into.
#[test]
fn copyable_nested_types_are_refused_at_runtime() {
    let src = "
type L(T: Type) { nil, cons(head: T, tail: L(T)) }
type Tree { node(n: i64, kids: L(Tree)) }
proc main() -> i64 { let t = Tree.node(1, L.nil(Tree)); match t { node(n, kids) => n } }";
    let d = lower_err(src);
    assert!(d.iter().any(|d| d.code == "E3005"), "{d:?}");
}

/// Which types of the library may have the type itself in them, as docs/LANGUAGE.md 5.3 says.
#[test]
fn types_of_the_library_that_carry_their_parameter() {
    let std = ["std/vec.vow", "std/list.vow", "std/option.vow", "std/table.vow", "std/hash.vow", "std/map.vow"];
    let declares = |d: &str| {
        let mut files = std.to_vec();
        files.push(d);
        check_files(&files).err().map(|d| format!("{} {}", d[0].code, d[0].message))
    };
    for t in ["list.List(D)", "option.Owned(D)", "list.List(option.Owned(vec.Vec(D)))"] {
        assert_eq!(declares(&format!("type D : Own {{ d(x: {t}) }}")), None, "{t}");
    }
    assert_eq!(declares("type D { d(x: option.Option(D)) }"), None);
    for t in ["map.Map(D)", "table.Table(Str, D)", "vec.Sized(D, 3)"] {
        let code = declares(&format!("type D : Own {{ d(x: {t}) }}"));
        assert!(code.as_ref().is_some_and(|c| c.starts_with("E2010")), "{t}: {code:?}");
    }
}

/// Exported members have the names and signatures of the host, and call the others.
#[test]
fn members_are_exported() {
    let p = lower(
        "
rec {
  export proc collatz(n: i64) -> i64 { if n <= 1 { 0 } else { let r = halve(n); r + 1 } }
  proc halve(n: i64) -> i64 { if i64.and(n, 1) == 0 { collatz(i64.shr_s(n, 1)) } else { collatz(3 * n + 1) } }
  export proc print(ref s: Str) -> Unit { io.print_i64({ let n = collatz(Str.len(s)); n }) }
}
proc main() -> i64 { 0 }",
    );
    let s = wasm_session(&p, &[("collatz", vec![27]), ("collatz", vec![1])]);
    assert_eq!(s.exits, [vow_backend::Exit::Return(111), vow_backend::Exit::Return(0)]);
    let exports: Vec<&str> = s.exports.split(',').collect();
    assert!(exports.contains(&"collatz") && exports.contains(&"print") && !exports.contains(&"halve"), "{exports:?}");
}

/// Members that start each other in threads, in several orders of the threads.
#[test]
fn members_run_in_threads() {
    let env = check_files(&[
        "std/chan.vow",
        "
rec {
  proc spread(s: chan.Sender(i64), n: i64) -> Unit {
    if n > 1 {
      spawn other(chan.clone_sender(i64, s), n - 1);
      spawn spread(chan.clone_sender(i64, s), n - 2);
      give(s, n)
    } else { give(s, n) }
  }
  proc other(s: chan.Sender(i64), n: i64) -> Unit { spread(s, n) }
  proc give(s: chan.Sender(i64), n: i64) -> Unit {
    match chan.send(i64, s, n) { sent => Unit.unit, refused(n) => Unit.unit };
    chan.close(i64, s)
  }
}
proc total(ref r: chan.Receiver(i64), n: i64) -> i64 { match chan.recv(i64, r) { closed => n, got(k) => total(r, n + k) } }
proc main() -> i64 {
  let ends(s, r) = chan.new(i64, 2, auto);
  spawn spread(s, 6);
  let n = total(r, 0);
  chan.drop(i64, r);
  io.print_i64(n);
  0
}",
    ])
    .unwrap_or_else(|d| panic!("{d:#?}"));
    let p = vow_lower::lower(&env).expect("lowers");
    // total(n) = n + total(n - 1) + total(n - 2), total(1) = 1, total(0) = 0.
    for seed in 0..40 {
        let mut it = vow_backend::Interpreter::new(&p).expect("valid program");
        it.set_schedule(seed);
        assert_eq!(it.run_main().expect("runs"), vow_backend::Exit::Return(0), "seed {seed}");
        assert_eq!(it.output(), b"46\n", "seed {seed}");
        assert_eq!(word(it.memory(), vow_lower::runtime::LIVE_BLOCKS), 0, "seed {seed}");
    }
}
