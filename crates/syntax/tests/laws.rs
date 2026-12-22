//! The laws of `std/builtins.vow` are assumed, so one false law would make every proof
//! worthless. Here each is evaluated, as written, in the model its comment describes: a
//! `Bytes(n)` or an `Array(T, n)` is a function from `0..n-1` (nothing when `n < 0`), a
//! `Str` a finite sequence of bytes, and `Eq(A, a, b)` has a proof exactly when `a` and `b`
//! are the same. One model in which all hold at once also means they are consistent.
//!
//! Variables range over samples: the integers in [`INTS`] and, for each length, every
//! sequence of up to two elements from a few values, and some of the longer ones, also of
//! the greatest length. Evaluating a read or a write out of range is a failure.

mod common;
use common::STD;
use std::collections::BTreeMap;
use vow_core::{Decl, Term, TermRef};
use vow_syntax::{parse_file, Globals, ParseOptions};

const MAX: i64 = i64::MAX;
const INTS: [i64; 9] = [i64::MIN, -1, 0, 1, 2, 255, 256, MAX - 1, MAX];

/// `len` elements, all `fill` but for those in `at`.
#[derive(Clone, Debug, PartialEq)]
struct Seq {
    len: i64,
    fill: i64,
    at: BTreeMap<i64, i64>,
}

impl Seq {
    fn get(&self, i: i64) -> i64 {
        assert!(0 <= i && i < self.len, "read of {i} in {self:?}");
        *self.at.get(&i).unwrap_or(&self.fill)
    }

    fn set(&self, i: i64, v: i64) -> Seq {
        assert!(0 <= i && i < self.len, "write of {i} in {self:?}");
        let mut s = self.clone();
        s.at.insert(i, v);
        s
    }
}

/// A value; a `Bool` is 0 or 1.
#[derive(Clone, Debug, PartialEq)]
enum V {
    Int(i64),
    Seq(Seq),
    Proof,
    Type(Box<Ty>),
}

#[derive(Clone, Debug, PartialEq)]
enum Ty {
    I64,
    Bool,
    Str,
    Bytes(i64),
    Array(Ty0, i64),
    Eq(V, V),
    Universe,
}

/// The element types that the laws of arrays are tried at.
#[derive(Clone, Copy, Debug, PartialEq)]
enum Ty0 {
    I64,
    Bool,
}

fn int(v: &V) -> i64 {
    match v {
        V::Int(n) => *n,
        v => panic!("not a number: {v:?}"),
    }
}

fn seq(v: &V) -> &Seq {
    match v {
        V::Seq(s) => s,
        v => panic!("not a sequence: {v:?}"),
    }
}

fn byte(v: &V) -> i64 {
    let b = int(v);
    assert!((0..256).contains(&b), "{b} is not a byte");
    b
}

fn eval(t: &TermRef, env: &[V]) -> V {
    let ty = |t: Ty| V::Type(Box::new(t));
    let mut args = Vec::new();
    let mut head = t;
    while let Term::App { fun, arg, .. } = &**head {
        args.push(arg);
        head = fun;
    }
    let a: Vec<V> = args.into_iter().rev().map(|x| eval(x, env)).collect();
    let name = match &**head {
        Term::Var { idx, .. } => return env[env.len() - 1 - *idx as usize].clone(),
        Term::Int { value, .. } => return V::Int(*value),
        Term::Type { .. } => return ty(Ty::Universe),
        Term::Eq { lhs, rhs, .. } => return ty(Ty::Eq(eval(lhs, env), eval(rhs, env))),
        Term::Global { name, .. } => &**name,
        t => panic!("no law should mention {t:?}"),
    };
    let new = |n: &V, fill: i64| {
        assert!(int(n) >= 0, "a negative length");
        V::Seq(Seq { len: int(n), fill, at: BTreeMap::new() })
    };
    match (name, &a[..]) {
        ("i64", []) => ty(Ty::I64),
        ("Bool", []) => ty(Ty::Bool),
        ("Str", []) => ty(Ty::Str),
        ("Bytes", [n]) => ty(Ty::Bytes(int(n))),
        ("Array", [V::Type(t), n]) => {
            let elem = if **t == Ty::Bool { Ty0::Bool } else { Ty0::I64 };
            ty(Ty::Array(elem, int(n)))
        }
        ("Bool.true", []) => V::Int(1),
        ("Bool.false", []) => V::Int(0),
        ("i64.eq", [x, y]) => V::Int(i64::from(int(x) == int(y))),
        ("i64.lt", [x, y]) => V::Int(i64::from(int(x) < int(y))),
        ("i64.le", [x, y]) => V::Int(i64::from(int(x) <= int(y))),
        ("Array.new", [_, n, fill, V::Proof]) => new(n, int(fill)),
        ("Array.len", [_, _, s]) | ("Bytes.len", [_, s]) | ("Str.len", [s]) => V::Int(seq(s).len),
        ("Array.get", [_, n, s, i, V::Proof, V::Proof]) | ("Bytes.get", [n, s, i, V::Proof, V::Proof]) => {
            assert_eq!(int(n), seq(s).len);
            V::Int(seq(s).get(int(i)))
        }
        ("Array.set", [_, n, s, i, v, V::Proof, V::Proof]) => {
            assert_eq!(int(n), seq(s).len);
            V::Seq(seq(s).set(int(i), int(v)))
        }
        ("Bytes.new", [n, fill, V::Proof, V::Proof, V::Proof]) => new(n, byte(fill)),
        ("Bytes.set", [n, s, i, v, V::Proof, V::Proof, V::Proof, V::Proof]) => {
            assert_eq!(int(n), seq(s).len);
            V::Seq(seq(s).set(int(i), byte(v)))
        }
        ("Str.byte", [s, i, V::Proof, V::Proof]) => V::Int(seq(s).get(int(i))),
        ("Bytes.to_str", [_, s]) | ("Str.to_bytes", [s]) => s.clone(),
        (name, a) => panic!("the model has no `{name}` on {} arguments", a.len()),
    }
}

/// Sequences of the length `n` with elements from `vals`.
fn seqs(n: i64, vals: &[i64]) -> Vec<V> {
    let base = |fill: i64| Seq { len: n, fill, at: BTreeMap::new() };
    let all: Vec<Seq> = match n {
        i64::MIN..=-1 => vec![],
        0 => vec![base(0)],
        1 => vals.iter().map(|v| base(0).set(0, *v)).collect(),
        2 => vals.iter().flat_map(|v| vals.iter().map(move |w| base(0).set(0, *v).set(1, *w))).collect(),
        _ => vals.iter().flat_map(|v| [base(*v), base(*v).set(n - 1, vals[0]).set(1, vals[1])]).collect(),
    };
    all.into_iter().map(V::Seq).collect()
}

fn values(t: &V) -> Vec<V> {
    let V::Type(t) = t else { panic!("not a type: {t:?}") };
    let bytes = [255, 0, 1];
    match &**t {
        Ty::I64 => INTS.iter().map(|n| V::Int(*n)).collect(),
        Ty::Bool => vec![V::Int(0), V::Int(1)],
        Ty::Universe => vec![V::Type(Box::new(Ty::I64)), V::Type(Box::new(Ty::Bool))],
        Ty::Str => INTS.iter().flat_map(|n| seqs(*n, &bytes)).collect(),
        Ty::Bytes(n) => seqs(*n, &bytes),
        Ty::Array(Ty0::Bool, n) => seqs(*n, &[1, 0]),
        Ty::Array(Ty0::I64, n) => seqs(*n, &[i64::MIN, 0, 300]),
        Ty::Eq(a, b) if a == b => vec![V::Proof],
        Ty::Eq(..) => vec![],
    }
}

/// Counts the instances of a law whose premises hold; an `Err` is one that fails.
fn check(t: &TermRef, env: &mut Vec<V>, count: &mut u64) -> Result<(), String> {
    if let Term::Pi { dom, cod, .. } = &**t {
        for v in values(&eval(dom, env)) {
            env.push(v);
            let r = check(cod, env, count);
            env.pop();
            r?;
        }
        return Ok(());
    }
    *count += 1;
    match values(&eval(t, env)).first() {
        Some(_) => Ok(()),
        None => Err(format!("false for {env:?}")),
    }
}

/// The verdict on each axiom of `source`, in order.
fn laws(source: &str) -> Vec<(String, Result<u64, String>)> {
    let mut g = Globals::with_builtins();
    let opts = ParseOptions { allow_builtin: true, visible: None };
    let decls = parse_file(&mut g, 0, source, &opts).expect("parses");
    let axioms = decls.iter().filter_map(|d| if let Decl::Axiom(a) = d { Some(a) } else { None });
    axioms
        .map(|a| {
            let mut n = 0;
            (a.name.to_string(), check(&a.ty, &mut Vec::new(), &mut n).map(|()| n))
        })
        .collect()
}

#[test]
fn every_law_of_the_standard_library_holds_in_the_model() {
    let all = laws(STD);
    assert_eq!(all.len(), 20);
    for (name, r) in all {
        let n = r.unwrap_or_else(|e| panic!("`{name}` is {e}"));
        println!("{name}: {n} instances");
        assert!(n >= 30, "`{name}` was tried on {n} instances only");
    }
}

/// The check above fails for laws that are nearly right.
#[test]
fn wrong_laws_are_caught() {
    let wrong = [
        ("Bytes.get_hi", "Eq(Bool, Bytes.get(n, b, i, lo, hi) < 256, true)", "Eq(Bool, Bytes.get(n, b, i, lo, hi) < 255, true)"),
        ("Bytes.get_lo", "Eq(Bool, 0 <= Bytes.get(n, b, i, lo, hi), true)", "Eq(Bool, 0 < Bytes.get(n, b, i, lo, hi), true)"),
        ("Bytes.len_nonneg", "(ghost b: Bytes(n)) -> Eq(Bool, 0 <= n, true)", "(ghost b: Bytes(n)) -> Eq(Bool, 0 < n, true)"),
        ("Bytes.len_nonneg", "(ghost b: Bytes(n)) -> Eq(Bool, 0 <= n, true)", "Eq(Bool, 0 <= n, true)"),
        ("Bytes.to_str_len", "Eq(i64, Str.len(Bytes.to_str(n, b)), n)", "Eq(i64, Str.len(Bytes.to_str(n, b)), 2)"),
        ("Str.byte_hi", "Eq(Bool, Str.byte(s, i, lo, hi) < 256, true)", "Eq(Bool, Str.byte(s, i, lo, hi) < 128, true)"),
        (
            "Bytes.get_set_other",
            "-> (ghost ne: Eq(Bool, i == j, false))\n  -> Eq(i64, Bytes",
            "-> Eq(i64, Bytes",
        ),
        (
            "Bytes.get_new",
            "Bytes.get(n, Bytes.new(n, fill, nonneg, flo, fhi), i, lo, hi), fill)",
            "Bytes.get(n, Bytes.new(n, fill, nonneg, flo, fhi), i, lo, hi), i)",
        ),
    ];
    for (name, right, bad) in wrong {
        assert_eq!(STD.matches(right).count(), 1, "`{right}` is not in the file once");
        let failed: Vec<String> = laws(&STD.replace(right, bad)).into_iter().filter(|(_, r)| r.is_err()).map(|(n, _)| n).collect();
        assert_eq!(failed, [name]);
    }
}
