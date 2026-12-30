//! Exports that take and return strings and linear values (LANGUAGE.md 9.4): what the host
//! sees, that every block has one owner, and what is refused.

mod common;

use common::*;
use vow_backend::{Exit, Interpreter};
use vow_lower::codes::*;
use vow_lower::{check_interface, interface, HostType, HOST_STR_DROP, HOST_STR_NEW};

const PROGRAM: &str = r#"
type Item : Own { item(name: Str, n: i64, x: f64) }
type Kinds : Own { one(a: i64), two(s: Str, on: Bool, i: Item), none }
type Chain : Own { nil, cons(head: i64, tail: Chain) }
type Pair(A: Own, B: Own) : Own { pair(a: A, b: B) }
type Fits(n: i64) { fits(i: i64, ghost ok: Eq(Bool, i < n, true)) }
type Held : Own { held(n: i64, a: Array(i64, n)) }

export fn one(a: i64) -> Kinds { Kinds.one(a) }
export fn nothing() -> Kinds { Kinds.none }
export fn two(k: Kinds, s: Str, on: Bool) -> Kinds {
  let n = match k {
    one(a) => a,
    two(s, on, i) => match i { item(name, n, x) => { let u = Str.drop(s); let v = Str.drop(name); n + 1 } },
    none => -1,
  };
  Kinds.two(Str.clone(s), on, Item.item(s, n, f64.from_i64(n)))
}
export fn number(ref k: Kinds) -> i64 { match k { one(a) => a, two(s, on, i) => (if on { 1000 } else { 0 }) + i.n + Str.len(s), none => -5 } }
export fn name(ref k: Kinds) -> Str { match k { one(a) => "", two(s, on, i) => Str.clone(i.name), none => "none" } }
export fn free(k: Kinds) -> Unit {
  match k {
    one(a) => Unit.unit,
    two(s, on, i) => match i { item(name, n, x) => { let u = Str.drop(s); Str.drop(name) } },
    none => Unit.unit,
  }
}
// Pointers are handles as they are; a recursive type is not.
export fn row(n: i64) -> Array(i64, 3) { Array.new(i64, 3, n, refl(Bool, true)) }
export fn row_sum(ref a: Array(i64, 3)) -> i64 { Array.get(i64, 3, a, 0, auto, auto) + Array.get(i64, 3, a, 2, auto, auto) }
export fn row_free(a: Array(i64, 3)) -> Unit { Array.drop(i64, 3, a) }
export fn chain(c: Chain, x: i64) -> Chain { Chain.cons(x, c) }
export fn chain_end() -> Chain { Chain.nil }
export fn chain_free(c: Chain) -> i64 { match c { nil => 0, cons(h, t) => h + chain_free(t) } }
export fn both(ref s: Str, t: Str, n: i64) -> Str { let r = std.push_i64(Str.concat(t, s), n); r }
export fn paired(p: Pair(Str, Array(i64, 3))) -> Pair(Array(i64, 3), Str) { match p { pair(a, b) => Pair.pair(Array(i64, 3), Str, b, a) } }
export fn holds(h: Held) -> i64 { match h { held(n, a) => { let l = Array.len(i64, n, a); let u = Array.drop(i64, n, a); l } } }
export fn hold(n: i64) -> Held {
  if 0 <= n with ok { Held.held(n, Array.new(i64, n, 7, ok)) } else { Held.held(0, Array.new(i64, 0, 7, auto)) }
}
export fn plain(x: i64, b: Bool, f: f64) -> i64 { if b { x } else { f64.to_i64(f) } }
proc main() -> i64 { 0 }
"#;

/// The interpreter as a host: it makes and reads strings as `web/vow.js` does.
struct Host<'p> {
    it: Interpreter<'p, 'p>,
}

impl Host<'_> {
    fn call(&mut self, name: &str, args: &[i64]) -> i64 {
        match self.it.call_export(name, args).unwrap_or_else(|e| panic!("{name}: {e:?}")) {
            Exit::Return(v) => v,
            other => panic!("{name}: {other:?}"),
        }
    }

    fn string(&mut self, text: &[u8]) -> i64 {
        let s = self.call(HOST_STR_NEW, &[text.len() as i64]);
        let at = s as usize + 16;
        self.it.memory_mut()[at..at + text.len()].copy_from_slice(text);
        s
    }

    fn text(&mut self, s: i64) -> Vec<u8> {
        let len = word(self.it.memory(), s) as usize;
        let out = self.it.memory()[s as usize + 16..s as usize + 16 + len].to_vec();
        self.call(HOST_STR_DROP, &[s]);
        out
    }

    fn live(&self) -> (i64, i64) {
        (word(self.it.memory(), 16), word(self.it.memory(), 24))
    }
}

#[test]
fn strings_and_handles_have_one_owner() {
    let p = lower(PROGRAM);
    let mut h = Host { it: Interpreter::new(&p).unwrap() };
    let mut k = h.call("one", &[41]);
    assert_eq!(h.call("number", &[k]), 41);
    for (i, text) in [&b"abc"[..], b"", b"\xff\x00\xf0\x9f\x98\x80", &[b'x'; 5000]].iter().enumerate() {
        let s = h.string(text);
        k = h.call("two", &[k, s, i as i64 % 2]);
        let want = (if i % 2 == 1 { 1000 } else { 0 }) + 41 + i as i64 + text.len() as i64;
        assert_eq!(h.call("number", &[k]), want);
        let name = h.call("name", &[k]);
        assert_eq!(h.text(name), *text);
        // The state is one block, and it holds two strings; an empty copy takes none.
        assert_eq!(h.live().0, if text.is_empty() { 2 } else { 3 });
    }
    h.call("free", &[k]);
    assert_eq!(h.live(), (0, 0));
    let k = h.call("nothing", &[]);
    assert_eq!((h.call("number", &[k]), h.live().0), (-5, 1));
    h.call("free", &[k]);

    let a = h.call("row", &[21]);
    assert_eq!((h.call("row_sum", &[a]), h.live().0), (42, 1));
    h.call("row_free", &[a]);
    let mut c = h.call("chain_end", &[]);
    for i in 0..100 {
        c = h.call("chain", &[c, i]);
    }
    assert_eq!(h.call("chain_free", &[c]), 4950);
    let (s, t) = (h.string(b"b"), h.string(b"a"));
    let r = h.call("both", &[s, t, -7]);
    assert_eq!(h.text(r), b"ab-7");
    let k = h.call("hold", &[9]);
    assert_eq!(h.call("holds", &[k]), 9);
    assert_eq!(h.live(), (0, 0));

    // A length that no string has ends the program instead of giving a block of that size.
    for n in [-1, i64::MIN, i64::MAX, 1 << 41] {
        assert_eq!(Interpreter::new(&p).unwrap().call_export(HOST_STR_NEW, &[n]).unwrap(), Exit::Abort(134), "{n}");
    }
}

#[test]
fn the_description_tells_types_and_owners() {
    let i = interface(&check(PROGRAM));
    let sig = |name: &str| i.exports.iter().find(|e| e.name == name).unwrap();
    let ty = |t: &HostType| if let HostType::Handle(n) = t { i.types[*n].as_str() } else { "-" };
    let two = sig("two");
    assert_eq!(
        (ty(&two.params[0].0), &two.params[1..], ty(&two.ret)),
        ("Kinds", &[(HostType::Str, false), (HostType::Bool, false)][..], "Kinds")
    );
    assert_eq!(sig("name").params, [(two.ret.clone(), true)]);
    assert_eq!(sig("both").params, [(HostType::Str, true), (HostType::Str, false), (HostType::I64, false)]);
    assert_eq!(ty(&sig("row_free").params[0].0), "Array(i64, 3)");
    // The two sides of a pair are two types.
    let paired = sig("paired");
    assert_ne!(paired.params[0].0, paired.ret);
    assert_eq!(sig("plain").params, [(HostType::I64, false), (HostType::Bool, false), (HostType::F64, false)]);
    // The runtime's exports are there only for a program that needs them.
    let p = lower(&format!("export fn f(x: i64) -> i64 {{ x }}\n{}", "proc main() -> i64 { 0 }"));
    assert_eq!(p.exports.iter().map(|e| e.name.as_str()).collect::<Vec<_>>(), ["f"]);
}

#[test]
fn types_that_look_alike_are_different_handles() {
    let i = interface(&check(
        "type B(n: i64) : Own { b(s: Str) }\n\
         export fn f(b: B(1)) -> B(2) { match b { b(s) => B.b(2, s) } }\n\
         export fn g(b: B(1 + 1)) -> B(3 - 2) { match b { b(s) => B.b(1, s) } }",
    ));
    assert_eq!(i.types.len(), 2);
    assert_eq!((&i.exports[0].params[0].0, &i.exports[0].ret), (&i.exports[1].ret, &i.exports[1].params[0].0));
}

#[test]
fn what_the_host_could_break_is_refused() {
    let main = "proc main() -> i64 { 0 }\n";
    for (code, for_c, decl) in [
        // The host could name a length that is not that of the array.
        (E_EXPORT_OPEN_TYPE, false, "export fn f(n: i64, a: Array(i64, n)) -> Unit { Array.drop(i64, n, a) }"),
        (E_EXPORT_OPEN_TYPE, true, "export fn f(n: i64, ref a: Bytes(n)) -> i64 { Bytes.len(n, a) }"),
        (E_EXPORT_OPEN_TYPE, false, "export proc f(n: i64) -> Bytes(i64.and(n, 7)) { Bytes.new(i64.and(n, 7), 0, auto, auto, auto) }"),
        (E_EXPORT_OPEN_TYPE, false, "type T(n: i64) : Own { t(s: Str) }\nexport fn f(n: i64, s: Str) -> T(n) { T.t(n, s) }"),
        // One handle for two owners. A library for C tells them apart when it is called.
        (E_EXPORT_HANDLES, true, "type T : Own { t(s: Str) }\nexport fn f(a: T, b: T) -> Unit { match a { t(s) => { let u = Str.drop(s); match b { t(s) => Str.drop(s) } } } }"),
        (E_EXPORT_HANDLES, true, "type T : Own { t(s: Str) }\nexport fn f(a: T, ref b: T) -> T { a }"),
        (E_EXPORT_NAME, false, "export fn vow.str_new(n: i64) -> i64 { 16 }"),
        (E_EXPORT_NAME, false, "export fn vow(n: i64) -> i64 { 16 }"),
        // Values that may be copied are not handles.
        (E_EXPORT_SIG, true, "type P { mk(a: i64) }\nexport fn f(x: i64) -> P { P.mk(x) }"),
        (E_EXPORT_SIG, true, "type P { mk(a: i64) }\nexport fn f(p: P) -> i64 { p.a }"),
        // A type parameter has no representation.
        (E_EXPORT_SIG, false, "export fn f(ghost T: Own, x: T) -> T { x }"),
    ] {
        let src = format!("{decl}\n{main}");
        rejects(&src, code);
        let d = check_interface(&check(&src));
        // What a library for C can have is an error only where a module for WebAssembly is made.
        assert!(if for_c { d.is_empty() } else { d.len() == 1 && d[0].code == code }, "{decl}: {d:#?}");
        // For Linux, `export` has no effect.
        assert!(vow_lower::lower_for(&check(&src), vow_backend::Target::X86_64Linux).is_ok(), "{decl}");
    }
}
