//! The laws of `std/builtins.vow` and `std/vec.vow` are assumed, so one false law would make
//! every proof worthless. Here each is evaluated, as written, in the model its comment
//! describes: a `Bytes(n)` or an `Array(T, n)` is a function from `0..n-1` (nothing when
//! `n < 0`), an `I32s(n)`, `I16s(n)` or `F32s(n)` one to the numbers that its elements hold, a
//! `Str` a finite sequence of bytes, a `vec.Vec(T)` a finite sequence that is at
//! most `MAX` long, and `Eq(A, a, b)` has a proof exactly when `a` and `b` are the same. One
//! model in which all hold at once also means they are consistent. The functions that the laws use and
//! that `std/` defines (`std.mem.load`, `Str.at`, `vec.slot`) are evaluated as they are written there.
//!
//! Variables range over samples: the integers in [`INTS`] and, for each length, every
//! sequence of up to two elements from a few values, and some of the longer ones, also of
//! the greatest length. Evaluating a read or a write out of range is a failure.

mod common;
use common::{STD, VEC};
use std::collections::{BTreeMap, HashMap};
use std::rc::Rc;
use vow_core::{Decl, FnDecl, Form, Term, TermRef};
use vow_syntax::{parse_file, Globals, ParseOptions};

/// What `std/vec.vow` uses.
const BASE: &str = include_str!("../../../std/std.vow");
const LEMMAS: &str = include_str!("../../../std/eq.vow");

const MAX: i64 = i64::MAX;
const INTS: [i64; 9] = [i64::MIN, -1, 0, 1, 2, 255, 256, MAX - 1, MAX];
/// Tried as numbers for the elements of narrow arrays, besides [`INTS`]: the ends of the ranges.
const ENDS: [i64; 8] = [-(1 << 31) - 1, -(1 << 31), (1 << 31) - 1, 1 << 31, -32769, -32768, 32767, 32768];
/// Zeros, numbers that binary32 has and has not, too large and too small ones, and NaN. All
/// NaNs are one value, so floats are compared by these bits.
const FLOATS: [f64; 11] = [0.0, -0.0, 1.5, 0.1, -16777217.0, 1e300, 3.4028235677973366e38, 1e-46, -1e-45, f64::NEG_INFINITY, f64::NAN];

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

    fn push(&self, v: i64) -> Seq {
        if self.len == MAX {
            return self.clone();
        }
        let mut s = self.clone();
        s.at.insert(s.len, v);
        s.len += 1;
        s
    }

    /// The elements of `self` and then those of `b`, as many as the greatest length has room for.
    fn concat(&self, b: &Seq) -> Seq {
        let fit = b.len.min(MAX - self.len);
        let len = self.len + fit;
        // The elements of the one with fewer are written out.
        let (few, from, count) = if self.len <= fit { (self, 0, self.len) } else { (b, self.len, fit) };
        assert!(count <= 1000, "too many elements to write out");
        let mut s = if self.len <= fit {
            let moved = b.at.range(..fit).map(|(i, v)| (i + self.len, *v)).collect();
            Seq { len, fill: b.fill, at: moved }
        } else {
            Seq { len, ..self.clone() }
        };
        s.at.extend((0..count).map(|i| (from + i, few.get(i))));
        s
    }

    /// The first `n` elements.
    fn prefix(&self, n: i64) -> Seq {
        assert!(0 <= n && n <= self.len, "the first {n} of {self:?}");
        Seq { len: n, fill: self.fill, at: self.at.range(..n).map(|(i, v)| (*i, *v)).collect() }
    }

    /// The same sequence always has the same representation.
    fn canonical(mut self) -> Seq {
        if self.len == 0 {
            self.fill = 0;
        } else if self.len <= 3 {
            self.at = (0..self.len).map(|i| (i, self.get(i))).collect();
            self.fill = 0;
        } else {
            let fill = self.fill;
            self.at.retain(|_, v| *v != fill);
        }
        self
    }
}

/// A value; a `Bool` is 0 or 1.
#[derive(Clone, Debug, PartialEq)]
enum V {
    Int(i64),
    Seq(Seq),
    /// A value of a data type of `std/`: the name of the constructor and the fields.
    Data(Rc<str>, Vec<V>),
    /// A lambda, or a function of `std/` that waits for arguments.
    Fun(Fun),
    Proof,
    Type(Box<Ty>),
    /// An argument that a short form leaves out. The model has no use for one: each is a type or a length that the
    /// others say, and whatever wants to know it fails.
    LeftOut,
}

/// `body` after as many more arguments as `wants`, which come after `env`.
#[derive(Clone, Debug)]
struct Fun {
    wants: usize,
    body: TermRef,
    env: Vec<V>,
}

/// No law says that two functions are equal, and only that is asked.
impl PartialEq for Fun {
    fn eq(&self, _: &Fun) -> bool {
        panic!("the model cannot compare functions")
    }
}

/// What the functions of `std/` do that a law may use.
type Defs = HashMap<String, FnDecl>;

#[derive(Clone, Debug, PartialEq)]
enum Ty {
    I64,
    Bool,
    Str,
    Bytes(i64),
    /// `I32s(n)` or `I16s(n)`: the end of the range, and the length.
    Ints(i64, i64),
    F64,
    F32s(i64),
    Array(Ty0, i64),
    Vec(Ty0),
    /// `std.mem.Kind`.
    Kind,
    Empty,
    Eq(V, V),
    /// A premise that is a function type: whether every instance of it holds.
    All(bool),
    Universe,
}

/// The element types that the laws of arrays and vectors are tried at.
#[derive(Clone, Copy, Debug, PartialEq)]
enum Ty0 {
    I64,
    Bool,
    /// A type without values.
    Empty,
}

fn elem(t: &V) -> Ty0 {
    let V::Type(t) = t else { panic!("not a type: {t:?}") };
    match **t {
        Ty::I64 => Ty0::I64,
        Ty::Bool => Ty0::Bool,
        Ty::Empty => Ty0::Empty,
        _ => panic!("no elements of {t:?}"),
    }
}

fn elems(t: Ty0) -> &'static [i64] {
    match t {
        Ty0::I64 => &[i64::MIN, 0, 300],
        Ty0::Bool => &[1, 0],
        Ty0::Empty => &[],
    }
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

/// A number that fits an element of a narrow array with this end.
fn fits(v: &V, end: i64) -> i64 {
    let x = int(v);
    assert!((-end..end).contains(&x), "{x} does not fit");
    x
}

/// `F32s.round`, on bits.
fn round(v: &V) -> i64 {
    let x = f64::from(f64::from_bits(int(v) as u64) as f32);
    if x.is_nan() {
        f64::NAN.to_bits() as i64
    } else {
        x.to_bits() as i64
    }
}

const I32: i64 = 1 << 31;
const I16: i64 = 1 << 15;

/// `f` applied to `args`.
fn apply(m: &Defs, f: V, args: &[V]) -> V {
    if args.is_empty() {
        return f;
    }
    let V::Fun(mut f) = f else { panic!("not a function: {f:?}") };
    let now = f.wants.min(args.len());
    f.env.extend_from_slice(&args[..now]);
    f.wants -= now;
    if f.wants > 0 {
        return V::Fun(f);
    }
    apply(m, eval(m, &f.body, &f.env), &args[now..])
}

fn eval(m: &Defs, t: &TermRef, env: &[V]) -> V {
    let ty = |t: Ty| V::Type(Box::new(t));
    let mut args = Vec::new();
    let mut head = t;
    while let Term::App { fun, arg, .. } = &**head {
        args.push(arg);
        head = fun;
    }
    let a: Vec<V> = args.into_iter().rev().map(|x| eval(m, x, env)).collect();
    let name = match &**head {
        Term::Var { idx, .. } => return apply(m, env[env.len() - 1 - *idx as usize].clone(), &a),
        Term::Int { value, .. } => return V::Int(*value),
        Term::LeftOut { .. } => return V::LeftOut,
        // Where a law gives an operation a proof that `auto` finds, the operation tests what it demands.
        Term::Auto { .. } => return V::Proof,
        Term::Lam { body, .. } => return apply(m, V::Fun(Fun { wants: 1, body: body.clone(), env: env.to_vec() }), &a),
        Term::Type { .. } | Term::Own { .. } => return ty(Ty::Universe),
        Term::Pi { .. } => return ty(Ty::All(all_hold(m, head, &mut env.to_vec()))),
        Term::Eq { lhs, rhs, .. } => return ty(Ty::Eq(eval(m, lhs, env), eval(m, rhs, env))),
        Term::Global { name, .. } => &**name,
        // In a law only numbers are compared: the kernel makes this `i64.eq`.
        Term::ByType { form: Form::Equal, args: [x, y], .. } => return V::Int(i64::from(int(&eval(m, x, env)) == int(&eval(m, y, env)))),
        Term::Field { scrut, field, .. } => {
            let V::Data(ctor, fields) = eval(m, scrut, env) else { panic!("a field of what has none") };
            let all = match &*ctor {
                "vec.Taken.taken" => ["rest", "value"],
                c => panic!("the fields of `{c}`"),
            };
            return fields[all.iter().position(|f| *f == &**field).expect("a field")].clone();
        }
        Term::Match { scrut, eq_name, arms, .. } => {
            let (ctor, fields) = match eval(m, scrut, env) {
                V::Int(n) => (if n == 1 { "true".into() } else { "false".into() }, vec![]),
                V::Data(ctor, fields) => (ctor, fields),
                v => panic!("a match on {v:?}"),
            };
            let arm = arms.iter().find(|a| Some(&*a.ctor) == ctor.rsplit('.').next()).expect("an arm");
            assert_eq!(arm.binders.len(), fields.len(), "`{ctor}`");
            // The arm may have a name for the proof of its condition.
            let env: Vec<V> = env.iter().cloned().chain(fields).chain(eq_name.as_ref().map(|_| V::Proof)).collect();
            return apply(m, eval(m, &arm.body, &env), &a);
        }
        t => panic!("no law should mention {t:?}"),
    };
    if let Some(f) = m.get(name) {
        assert!(f.decreases.is_none(), "the model does not unfold `{name}`, which is recursive");
        let mut a = a;
        // Proofs at the end may be left out.
        a.extend((a.len()..f.params.len()).map(|_| V::Proof));
        return apply(m, V::Fun(Fun { wants: f.params.len(), body: f.body.clone(), env: vec![] }), &a);
    }
    let new = |n: &V, fill: i64| {
        assert!(int(n) >= 0, "a negative length");
        V::Seq(Seq { len: int(n), fill, at: BTreeMap::new() })
    };
    match (name, &a[..]) {
        ("i64", []) => ty(Ty::I64),
        ("Bool", []) => ty(Ty::Bool),
        ("Str", []) => ty(Ty::Str),
        ("Bytes", [n]) => ty(Ty::Bytes(int(n))),
        ("f64", []) => ty(Ty::F64),
        ("I32s", [n]) => ty(Ty::Ints(I32, int(n))),
        ("I16s", [n]) => ty(Ty::Ints(I16, int(n))),
        ("F32s", [n]) => ty(Ty::F32s(int(n))),
        ("Array", [t, n]) => ty(Ty::Array(elem(t), int(n))),
        ("vec.Vec", [t]) => ty(Ty::Vec(elem(t))),
        ("std.mem.Kind", []) => ty(Ty::Kind),
        ("std.mem.Kind.any", [_]) | ("std.mem.Kind.bytes" | "std.mem.Kind.i16s" | "std.mem.Kind.i32s" | "std.mem.Kind.f32s", []) => {
            V::Data(name.into(), a)
        }
        ("Bool.true", []) => V::Int(1),
        ("Bool.false", []) => V::Int(0),
        ("i64.add", [x, y]) => V::Int(int(x).wrapping_add(int(y))),
        ("i64.sub", [x, y]) => V::Int(int(x).wrapping_sub(int(y))),
        ("i64.eq", [x, y]) => V::Int(i64::from(int(x) == int(y))),
        ("i64.lt", [x, y]) => V::Int(i64::from(int(x) < int(y))),
        ("i64.le", [x, y]) => V::Int(i64::from(int(x) <= int(y))),
        ("i64.and", [x, y]) => V::Int(int(x) & int(y)),
        ("i64.shr_s", [x, y]) => V::Int(int(x).wrapping_shr((int(y) & 63) as u32)),
        ("i64.shl", [x, y]) => V::Int(int(x).wrapping_shl((int(y) & 63) as u32)),
        // By its meaning, not by the instruction: how many of the lowest bits are 0.
        ("i64.ctz", [x]) => V::Int((0..64).take_while(|k| int(x) >> k & 1 == 0).count() as i64),
        ("Array.new", [_, n, fill, V::Proof]) => new(n, int(fill)),
        ("Array.len", [_, _, s]) | ("Bytes.len" | "I32s.len" | "I16s.len" | "F32s.len", [_, s]) | ("Str.len", [s]) => V::Int(seq(s).len),
        ("Array.get", [_, n, s, i, V::Proof, V::Proof])
        | ("Bytes.get" | "I32s.get" | "I16s.get" | "F32s.get", [n, s, i, V::Proof, V::Proof]) => {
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
        ("I32s.new", [n, fill, V::Proof, V::Proof, V::Proof]) => new(n, fits(fill, I32)),
        ("I16s.new", [n, fill, V::Proof, V::Proof, V::Proof]) => new(n, fits(fill, I16)),
        ("F32s.new", [n, fill, V::Proof]) => new(n, round(fill)),
        (f @ ("I32s.set" | "I16s.set"), [n, s, i, v, V::Proof, V::Proof, V::Proof, V::Proof]) => {
            assert_eq!(int(n), seq(s).len);
            V::Seq(seq(s).set(int(i), fits(v, if f == "I32s.set" { I32 } else { I16 })))
        }
        ("F32s.set", [n, s, i, v, V::Proof, V::Proof]) => {
            assert_eq!(int(n), seq(s).len);
            V::Seq(seq(s).set(int(i), round(v)))
        }
        ("F32s.round", [x]) => V::Int(round(x)),
        ("Str.byte", [s, i, V::Proof, V::Proof]) => V::Int(seq(s).get(int(i))),
        ("Str.push", [s, b, V::Proof, V::Proof]) => V::Seq(seq(s).push(byte(b))),
        ("Str.concat", [a, b]) => V::Seq(seq(a).concat(seq(b))),
        ("Str.clone", [s]) => s.clone(),
        ("Str.eq", [a, b]) => V::Int(i64::from(same(a, b))),
        ("Bytes.to_str", [_, s]) | ("Str.to_bytes", [s]) => s.clone(),
        ("vec.new", [_]) | ("vec.with_capacity", [_, _]) => new(&V::Int(0), 0),
        ("vec.len", [_, s]) => V::Int(seq(s).len),
        // Proofs at the end may be left out.
        ("vec.at", [_, s, i] | [_, s, i, V::Proof, V::Proof]) => V::Int(seq(s).get(int(i))),
        ("vec.push", [_, s, x]) => V::Seq(seq(s).push(int(x))),
        ("vec.set", [_, s, i, x, V::Proof, V::Proof]) => V::Seq(seq(s).set(int(i), int(x))),
        ("vec.Slot.none", [_]) => V::Data(name.into(), vec![]),
        ("vec.Slot.some", [_, x]) => V::Data(name.into(), vec![x.clone()]),
        ("vec.Seen.seen", [_, s, x]) => V::Data(name.into(), vec![s.clone(), x.clone()]),
        ("vec.pop", [_, s, V::Proof]) => {
            let s = seq(s);
            taken(s.prefix(s.len - 1), s.get(s.len - 1))
        }
        ("vec.swap", [_, s, i, x, V::Proof, V::Proof]) => taken(seq(s).set(int(i), int(x)), seq(s).get(int(i))),
        ("vec.exchange", [_, s, i, j, V::Proof, V::Proof, V::Proof, V::Proof]) => {
            let (s, i, j) = (seq(s), int(i), int(j));
            let (x, y) = (s.get(i), s.get(j));
            let mut r = s.clone();
            r.at.extend([(i, y), (j, x)]);
            V::Seq(r)
        }
        (name, a) => panic!("the model has no `{name}` on {} arguments", a.len()),
    }
}

fn taken(rest: Seq, value: i64) -> V {
    V::Data("vec.Taken.taken".into(), vec![V::Seq(rest), V::Int(value)])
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

/// Whether two values are the same, however they are represented.
fn same(a: &V, b: &V) -> bool {
    fn c(v: &V) -> V {
        match v {
            V::Seq(s) => V::Seq(s.clone().canonical()),
            V::Data(ctor, fields) => V::Data(ctor.clone(), fields.iter().map(c).collect()),
            v => v.clone(),
        }
    }
    c(a) == c(b)
}

/// Whether every instance of the function type `t` holds. The integers tried include every
/// index at which two sampled sequences of the same length can differ, so when the answer
/// is yes, it is yes for all integers.
fn all_hold(m: &Defs, t: &TermRef, env: &mut Vec<V>) -> bool {
    let Term::Pi { dom, cod, .. } = &**t else { return !values(&eval(m, t, env)).is_empty() };
    let dom = eval(m, dom, env);
    let mut vals = values(&dom);
    if dom == V::Type(Box::new(Ty::I64)) {
        vals.extend(INTS.iter().chain(&ENDS).map(|n| V::Int(n.wrapping_sub(1))));
    }
    vals.into_iter().all(|v| {
        env.push(v);
        let r = all_hold(m, cod, env);
        env.pop();
        r
    })
}

fn values(t: &V) -> Vec<V> {
    let V::Type(t) = t else { panic!("not a type: {t:?}") };
    let bytes = [255, 0, 1];
    match &**t {
        Ty::I64 => INTS.iter().chain(&ENDS).map(|n| V::Int(*n)).collect(),
        Ty::F64 => FLOATS.iter().map(|x| V::Int(x.to_bits() as i64)).collect(),
        Ty::Bool => vec![V::Int(0), V::Int(1)],
        Ty::Universe => [Ty::I64, Ty::Bool, Ty::Empty].map(|t| V::Type(Box::new(t))).to_vec(),
        Ty::Empty => vec![],
        Ty::All(holds) => vec![V::Proof; usize::from(*holds)],
        Ty::Str => INTS.iter().flat_map(|n| seqs(*n, &bytes)).collect(),
        Ty::Bytes(n) => seqs(*n, &bytes),
        Ty::Ints(end, n) => seqs(*n, &[-end, end - 1, 0]),
        Ty::F32s(n) => seqs(*n, &[0.0f64, -1.5, f64::NAN].map(|x| x.to_bits() as i64)),
        Ty::Array(t, n) => seqs(*n, elems(*t)),
        Ty::Vec(t) => INTS.iter().flat_map(|n| seqs(*n, elems(*t))).collect(),
        Ty::Kind => {
            let any = [Ty::I64, Ty::Bool, Ty::Empty].map(|t| ("any", vec![V::Type(Box::new(t))]));
            let kinds = any.into_iter().chain(["bytes", "i16s", "i32s", "f32s"].map(|k| (k, vec![])));
            kinds.map(|(k, of)| V::Data(format!("std.mem.Kind.{k}").into(), of)).collect()
        }
        Ty::Eq(a, b) if same(a, b) => vec![V::Proof],
        Ty::Eq(..) => vec![],
    }
}

/// Counts the instances of a law whose premises hold; an `Err` is one that fails.
fn check(m: &Defs, t: &TermRef, env: &mut Vec<V>, count: &mut u64) -> Result<(), String> {
    if let Term::Pi { dom, cod, .. } = &**t {
        for v in values(&eval(m, dom, env)) {
            env.push(v);
            let r = check(m, cod, env, count);
            env.pop();
            r?;
        }
        return Ok(());
    }
    *count += 1;
    match values(&eval(m, t, env)).first() {
        Some(_) => Ok(()),
        None => Err(format!("false for {env:?}")),
    }
}

/// The verdict on each axiom of the last of `sources`, or on `only` that one, in order.
fn laws(sources: &[&str], only: Option<&str>) -> Vec<(String, Result<u64, String>)> {
    let mut g = Globals::with_builtins();
    let opts = ParseOptions { allow_builtin: true, visible: None };
    let mut decls = Vec::new();
    let mut m = Defs::new();
    for (i, s) in sources.iter().enumerate() {
        decls = parse_file(&mut g, i as u32, s, &opts).expect("parses");
        m.extend(decls.iter().filter_map(|d| if let Decl::Fn(f) = d { Some((f.name.to_string(), f.clone())) } else { None }));
    }
    let axioms =
        decls.iter().filter_map(|d| if let Decl::Axiom(a) = d { Some(a) } else { None }).filter(|a| only.is_none_or(|n| *a.name == *n));
    axioms
        .map(|a| {
            let mut n = 0;
            (a.name.to_string(), check(&m, &a.ty, &mut Vec::new(), &mut n).map(|()| n))
        })
        .collect()
}

#[test]
fn every_law_of_the_standard_library_holds_in_the_model() {
    let (all, vec) = (laws(&[STD], None), laws(&[STD, BASE, LEMMAS, VEC], None));
    assert_eq!((all.len(), vec.len()), (16, 9));
    for (name, r) in all.into_iter().chain(vec) {
        let n = r.unwrap_or_else(|e| panic!("`{name}` is {e}"));
        println!("{name}: {n} instances");
        let least = match &*name {
            // One number, and in the second law any but 0.
            "i64.ctz_range" | "i64.ctz_bit" => (INTS.len() + ENDS.len() - 1) as u64,
            _ => 30,
        };
        assert!(n >= least, "`{name}` was tried on {n} instances only");
    }
}

/// The types in `HANDLES` are read as one set that does not depend on their arguments, and a data
/// type may mention itself there. That is right as long as the logic knows nothing about their
/// values: every builtin that mentions one is a `proc`, and no axiom does.
#[test]
fn the_library_says_nothing_about_handles() {
    let dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../std");
    let mut files = vec![dir];
    let (mut types, mut procs) = (0, 0);
    while let Some(path) = files.pop() {
        if path.is_dir() {
            files.extend(std::fs::read_dir(&path).expect("a directory").map(|e| e.expect("an entry").path()));
            continue;
        }
        let text = std::fs::read_to_string(&path).expect("a module");
        // The declarations that are trusted: from the word to the end of the declaration.
        let code: String = text.lines().map(|l| l.split("//").next().unwrap_or("")).collect::<Vec<_>>().join("\n");
        for (word, trusted) in [("builtin fn ", true), ("axiom ", true), ("builtin proc ", false), ("builtin type ", false)] {
            for (at, _) in code.match_indices(word) {
                if at > 0 && !code[..at].ends_with('\n') {
                    continue;
                }
                let decl = code[at..].split(';').next().unwrap_or("");
                for name in vow_core::builtins::HANDLES {
                    if decl.contains(name) {
                        assert!(!trusted, "{}: {decl}", path.display());
                        *(if word == "builtin type " { &mut types } else { &mut procs }) += 1;
                    }
                }
            }
        }
    }
    // All of them were seen, so the search finds what it looks for.
    assert_eq!(types, vow_core::builtins::HANDLES.len());
    assert!(procs >= 10, "{procs}");
}

/// `file` with `bad` for `right` in the axiom `name`.
fn with_wrong_law(file: &str, name: &str, right: &str, bad: &str) -> String {
    let at = file.find(&format!("axiom {name}:")).expect("the law is there");
    let (law, rest) = file[at..].split_once(';').expect("a `;`");
    // On one line, however the file has it.
    let law = law.split_whitespace().collect::<Vec<_>>().join(" ").replace("( ", "(").replace(", )", ")").replace(" )", ")");
    assert_eq!(law.matches(right).count(), 1, "`{right}` is not in `{law}` once");
    format!("{}{};{rest}", &file[..at], law.replace(right, bad))
}

/// The check above fails for laws that are nearly right.
#[test]
fn wrong_laws_are_caught() {
    let wrong = [
        ("std.mem.nonneg", "(ghost a: std.mem.Of(k, n)) -> 0 <= n", "(ghost a: std.mem.Of(k, n)) -> 0 < n"),
        // Without an array nothing is known about the length in its type.
        ("std.mem.nonneg", "(ghost a: std.mem.Of(k, n)) -> 0 <= n", "0 <= n"),
        ("std.mem.len_is", "Eq(i64, std.mem.len(k, n)(a), n)", "Eq(i64, std.mem.len(k, n)(a), 2)"),
        // What is stored is cut to the size of an element.
        ("std.mem.load_new", "(std.mem.new(k, n, nonneg)(x)), std.mem.kept(k)(x))", "(std.mem.new(k, n, nonneg)(x)), x)"),
        ("std.mem.load_store", "if i == j { std.mem.kept(k)(x) }", "if i == j { x }"),
        ("std.mem.load_store", "if i == j {", "if true {"),
        ("std.mem.load_store", "if i == j {", "if false {"),
        // The end of the array does not say what is in it.
        ("std.mem.ext", "std.mem.load(k, n, i, lo, hi)(b))", "std.mem.load(k, n, i, lo, hi)(a))"),
        (
            "Str.ext",
            "Eq(i64, Str.at(a, i), Str.at(b, i))) -> Eq(Str, a, b)",
            "Eq(Bool, 0 <= Str.at(a, i), 0 <= Str.at(b, i))) -> Eq(Str, a, b)",
        ),
        ("Str.at_to_str", "Eq(i64, Str.at(Bytes.to_str(n, b), i), Bytes.at(n, b, i))", "Eq(i64, Str.at(Bytes.to_str(n, b), i), 0)"),
        ("Bytes.at_to_bytes", "Str.to_bytes(s), i), Str.at(s, i))", "Str.to_bytes(s), i), -1)"),
        // The longest string has no room for one more, and two strings may be too long together.
        ("Str.at_push", "if i == Str.len(s) && i < 9223372036854775807 {", "if i == Str.len(s) {"),
        ("Str.at_push", "{ b } else { Str.at(s, i) }", "{ b } else { -1 }"),
        (
            "Str.at_concat",
            "else if i < 9223372036854775807 { Str.at(b, i - Str.len(a)) } else { -1 }",
            "else { Str.at(b, i - Str.len(a)) }",
        ),
        ("Str.at_concat", "Str.at(b, i - Str.len(a))", "Str.at(b, i)"),
        ("Str.clone_is", "Eq(Str, Str.clone(s), s)", "Eq(Str, Str.clone(s), Str.concat(s, s))"),
        ("Str.eq_is", "Str.Answer(a, b, Str.eq(a, b))", "Str.Answer(a, b, true)"),
        ("Str.eq_is", "Str.Answer(a, b, Str.eq(a, b))", "Str.Answer(a, b, false)"),
        ("i64.ctz_range", "i64.ctz(a) <= 64 &&", "i64.ctz(a) <= 63 &&"),
        ("i64.ctz_range", "(a == 0 || i64.ctz(a) < 64)", "i64.ctz(a) < 64"),
        ("i64.ctz_range", "i64.ctz(a) < 64)", "i64.ctz(a) < 63)"),
        ("i64.ctz_is", "if j < i64.ctz(a) {", "if j <= i64.ctz(a) {"),
        ("i64.ctz_is", "j != i64.ctz(a) || ", ""),
        ("i64.ctz_is", "i64.shl(1, j)) != 0", "i64.shl(1, j)) == 1"),
        ("i64.ctz_range", "0 <= i64.ctz(a) &&", "0 < i64.ctz(a) &&"),
        // 1 shifted by 64 is 1, and 0 has no lowest bit.
        ("i64.ctz_bit", "(a: i64) -> (ghost nz: Eq(Bool, a == 0, false)) -> Eq(i64, i64.shl(1", "(a: i64) -> Eq(i64, i64.shl(1"),
        ("i64.ctz_bit", "i64.and(a, -a)", "i64.and(a, a)"),
        ("i64.ctz_bit", "i64.shl(1, i64.ctz(a))", "i64.shl(2, i64.ctz(a))"),
    ];
    for (name, right, bad) in wrong {
        let changed = with_wrong_law(STD, name, right, bad);
        assert!(laws(&[&changed], Some(name))[0].1.is_err(), "`{name}` with `{bad}` holds");
    }
}

#[test]
fn wrong_laws_of_vectors_are_caught() {
    let wrong = [
        ("vec.len_nonneg", "0 <= vec.len(v)", "0 < vec.len(v)"),
        ("vec.same", "vec.slot(w, i, fn(ghost y) => Eq(vec.Slot(T), x, y))", "vec.slot(w, i, fn(ghost y) => Eq(vec.Slot(T), x, x))"),
        (
            "vec.new_is",
            "Eq(vec.Slot(T), x, vec.Slot.none())",
            "Eq(vec.Slot(T), vec.Slot.none(), vec.Slot.none()) -> Eq(Bool, 0 <= i, true)",
        ),
        ("vec.with_capacity_new", "vec.new()", "vec.with_capacity(n)) -> Eq(i64, n, 0"),
        // A push at the greatest length does not make the vector longer.
        ("vec.push_is", "i == vec.len(v) && i < 9223372036854775807", "i == vec.len(v)"),
        ("vec.push_is", "i == vec.len(v) &&", "i == 0 &&"),
        ("vec.pop_is", "i < vec.len(v) - 1 {", "i < vec.len(v) {"),
        ("vec.pop_is", "vec.at(v, vec.len(v) - 1)", "vec.at(v, 0)"),
        ("vec.swap_is", "if i == j {", "if true {"),
        ("vec.swap_is", "vec.at(T, v, i, lo, hi)", "x"),
        ("vec.set_is", "vec.swap(T, v, i, x, lo, hi).rest", "v"),
        ("vec.exchange_is", "j, vec.at(T, v, i, ilo, ihi), jlo, jhi2", "j, vec.at(T, v, j, jlo, jhi), jlo, jhi2"),
    ];
    for (name, right, bad) in wrong {
        let changed = with_wrong_law(VEC, name, right, bad);
        assert!(laws(&[STD, BASE, LEMMAS, &changed], Some(name))[0].1.is_err(), "`{name}` with `{bad}` holds");
    }
}
