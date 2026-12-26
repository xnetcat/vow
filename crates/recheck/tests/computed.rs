//! Closed terms that the two checkers compute (LANGUAGE.md 5.2): random ones, whose value this test computes on its own. The right value
//! is proved by `refl` in both, and any other one in neither. The second checker gets the wrong claim without the kernel before it.

mod common;

use std::rc::Rc;

use common::std_sources;
use vow_core::{Decl, Span, Term, TermRef};
use vow_kernel::Env;
use vow_recheck::Rechecker;
use vow_syntax::{parse_file, Globals, ParseOptions};

const FUNCTIONS: &str = "type L { nil, cons(n: i64, l: L) }
type T { leaf, two(a: T, b: T) }
type P { p(x: i64, l: L, b: Bool) }
fn len(l: L) -> i64 { match l { nil => 0, cons(n, r) => len(r) + 1 } }
fn sum(l: L) -> i64 { match l { nil => 0, cons(n, r) => n + sum(r) } }
fn onto(l: L, on: L) -> L { match l { nil => on, cons(n, r) => onto(r, L.cons(n, on)) } }
fn each(l: L, f: (x: i64) -> i64) -> L { match l { nil => L.nil, cons(n, r) => L.cons(f(n), each(r, f)) } }
fn byte(ref s: Str, i: i64) -> i64 { if 0 <= i && i < Str.len(s) { s[i] } else { -1 } }
fn turned(p: P) -> P { let p(x, l, b) = p; P.p(sum(l) - x, onto(l, L.nil), !b) }
fn twice(t: T) -> T { T.two(t, t) }
fn rounds() -> T { twice(twice(twice(twice(T.leaf)))) }
fn table() -> L { L.cons(5, L.cons(-7, L.cons(5000000000, onto(L.cons(1, L.cons(2, L.nil)), L.nil)))) }
fn go(t: T, x: i64) -> i64 { match t { leaf => x * 3 + 1, two(a, b) => go(b, go(a, x)) } }
fn first(ghost A: Type, x: A, y: A) -> A { x }
fn added(a: i64, b: i64) -> i64 { if i64.add_fits(a, b) { i64.add_exact(a, b, auto) } else { -5 } }
fn less(a: i64, b: i64) -> i64 { if i64.sub_fits(a, b) { i64.sub_exact(a, b, auto) } else { -5 } }
fn times(a: i64, b: i64) -> i64 { if i64.mul_fits(a, b) { i64.mul_exact(a, b, auto) } else { -5 } }
fn both(f: (a: i64, b: i64) -> i64, a: i64, b: i64) -> i64 { f(a, b) }
";

type E = Rc<Ex>;

enum Ex {
    Int(i64),
    /// A variable by its name, with the number of variables of its type that were bound before it.
    Var(Ty, usize),
    Op(&'static str, E, E),
    Ctz(E),
    If(E, E, E),
    Not(E),
    Truth(bool),
    /// `let` of any type.
    Let(Ty, E, E),
    Len(E),
    Sum(E),
    Go(E),
    Byte(&'static str, E),
    StrLen(&'static str),
    /// `match l { nil => a, cons(h, t) => b }`
    Take(E, E, E),
    Nil,
    Cons(E, E),
    Onto(E, E),
    /// Each element plus the number.
    Each(E, E),
    Table,
    /// `turned(P.p(x, l, b)).x` and the other two fields.
    Turned(&'static str, E, E, E),
    /// The first one; the second is never asked for.
    First(E, E),
}

#[derive(Clone, Copy, PartialEq, Debug)]
enum Ty {
    I,
    B,
    L,
}

#[derive(Clone, Debug, PartialEq)]
enum Value {
    I(i64),
    B(bool),
    /// The first element first.
    L(Vec<i64>),
}

fn i(v: Value) -> i64 {
    match v {
        Value::I(n) => n,
        v => panic!("{v:?}"),
    }
}

fn b(v: Value) -> bool {
    match v {
        Value::B(x) => x,
        v => panic!("{v:?}"),
    }
}

fn l(v: Value) -> Vec<i64> {
    match v {
        Value::L(x) => x,
        v => panic!("{v:?}"),
    }
}

/// The variables of each type.
#[derive(Clone, Default)]
struct Vars([Vec<Value>; 3]);

impl Vars {
    fn with(&self, ty: Ty, v: Value) -> Vars {
        let mut all = self.clone();
        all.0[ty as usize].push(v);
        all
    }
}

fn eval(e: &Ex, env: &Vars) -> Value {
    let get = |e: &E| eval(e, env);
    let sum = |v: &[i64]| v.iter().fold(0i64, |s, x| s.wrapping_add(*x));
    match e {
        Ex::Int(n) => Value::I(*n),
        Ex::Truth(x) => Value::B(*x),
        Ex::Var(ty, k) => env.0[*ty as usize][*k].clone(),
        Ex::Not(x) => Value::B(!b(get(x))),
        Ex::Op(op @ ("&&" | "||"), x, y) => Value::B(if *op == "&&" { b(get(x)) && b(get(y)) } else { b(get(x)) || b(get(y)) }),
        Ex::Op(op, x, y) => {
            let (x, y) = (i(get(x)), i(get(y)));
            match *op {
                "add_or_stop" => Value::I(x.wrapping_add(y)),
                "sub_or_stop" | "given" => Value::I(x.wrapping_sub(y)),
                "mul_or_stop" => Value::I(x.wrapping_mul(y)),
                "add_fits" => Value::B(x.checked_add(y).is_some()),
                "sub_fits" => Value::B(x.checked_sub(y).is_some()),
                "mul_fits" => Value::B(x.checked_mul(y).is_some()),
                "added" => Value::I(x.checked_add(y).unwrap_or(-5)),
                "less" => Value::I(x.checked_sub(y).unwrap_or(-5)),
                "times" => Value::I(x.checked_mul(y).unwrap_or(-5)),
                "+" => Value::I(x.wrapping_add(y)),
                "-" => Value::I(x.wrapping_sub(y)),
                "*" => Value::I(x.wrapping_mul(y)),
                "div" => Value::I(x.wrapping_div(y)),
                "rem" => Value::I(x.wrapping_rem(y)),
                "and" => Value::I(x & y),
                "or" => Value::I(x | y),
                "xor" => Value::I(x ^ y),
                "shl" => Value::I(x.wrapping_shl((y & 63) as u32)),
                "shr_s" => Value::I(x.wrapping_shr((y & 63) as u32)),
                "shr_u" => Value::I(((x as u64) >> (y & 63)) as i64),
                "==" => Value::B(x == y),
                "<" => Value::B(x < y),
                "<=" => Value::B(x <= y),
                op => panic!("{op}"),
            }
        }
        Ex::Ctz(x) => Value::I(i64::from(i(get(x)).trailing_zeros())),
        Ex::If(c, x, y) => get(if b(get(c)) { x } else { y }),
        Ex::Let(ty, v, body) => eval(body, &env.with(*ty, get(v))),
        Ex::Len(x) => Value::I(l(get(x)).len() as i64),
        Ex::Sum(x) => Value::I(sum(&l(get(x)))),
        Ex::Go(x) => Value::I((0..16).fold(i(get(x)), |x, _| x.wrapping_mul(3).wrapping_add(1))),
        Ex::Byte(s, at) => Value::I(usize::try_from(i(get(at))).ok().and_then(|k| s.as_bytes().get(k)).map_or(-1, |b| i64::from(*b))),
        Ex::StrLen(s) => Value::I(s.len() as i64),
        Ex::Take(x, none, some) => match &l(get(x))[..] {
            [] => get(none),
            [h, t @ ..] => eval(some, &env.with(Ty::I, Value::I(*h)).with(Ty::L, Value::L(t.to_vec()))),
        },
        Ex::Nil => Value::L(Vec::new()),
        Ex::Cons(h, t) => Value::L([&[i(get(h))][..], &l(get(t))].concat()),
        Ex::Onto(x, on) => Value::L(l(get(x)).into_iter().rev().chain(l(get(on))).collect()),
        Ex::Each(x, by) => {
            let by = i(get(by));
            Value::L(l(get(x)).into_iter().map(|n| n.wrapping_add(by)).collect())
        }
        Ex::Table => Value::L(vec![5, -7, 5_000_000_000, 2, 1]),
        Ex::Turned(field, x, of, c) => match *field {
            "x" => Value::I(sum(&l(get(of))).wrapping_sub(i(get(x)))),
            "l" => Value::L(l(get(of)).into_iter().rev().collect()),
            _ => Value::B(!b(get(c))),
        },
        Ex::First(x, _) => get(x),
    }
}

fn number(n: i64) -> String {
    if n < 0 {
        format!("({n})")
    } else {
        n.to_string()
    }
}

fn name(ty: Ty, k: usize) -> String {
    format!("{}{k}", ["i", "b", "l"][ty as usize])
}

/// The term as source; `bound`: how many variables of each type there are.
fn show(e: &Ex, bound: [usize; 3]) -> String {
    let s = |e: &E| show(e, bound);
    let more = |ty: Ty, bound: [usize; 3]| {
        let mut n = bound;
        n[ty as usize] += 1;
        n
    };
    match e {
        Ex::Int(n) => number(*n),
        Ex::Truth(x) => x.to_string(),
        Ex::Var(ty, k) => name(*ty, *k),
        Ex::Not(x) => format!("!({})", s(x)),
        Ex::Op(op @ ("div" | "rem" | "and" | "or" | "xor" | "shl" | "shr_s" | "shr_u"), x, y) => format!("i64.{op}({}, {})", s(x), s(y)),
        Ex::Op("given", x, y) => format!("both(i64.sub_or_stop, {}, {})", s(x), s(y)),
        Ex::Op(op @ ("added" | "less" | "times"), x, y) => format!("{op}({}, {})", s(x), s(y)),
        Ex::Op(op, x, y) if op.contains('_') => format!("i64.{op}({}, {})", s(x), s(y)),
        Ex::Op(op, x, y) => format!("(({}) {op} ({}))", s(x), s(y)),
        Ex::Ctz(x) => format!("i64.ctz({})", s(x)),
        Ex::If(c, x, y) => format!("(if {} {{ {} }} else {{ {} }})", s(c), s(x), s(y)),
        Ex::Let(ty, v, body) => format!("{{ let {} = {}; {} }}", name(*ty, bound[*ty as usize]), s(v), show(body, more(*ty, bound))),
        Ex::Len(x) => format!("len({})", s(x)),
        Ex::Sum(x) => format!("sum({})", s(x)),
        Ex::Go(x) => format!("go(rounds(), {})", s(x)),
        Ex::Byte(t, at) => format!("byte({t:?}, {})", s(at)),
        Ex::StrLen(t) => format!("Str.len({t:?})"),
        Ex::Take(x, none, some) => format!(
            "(match {} {{ nil => {}, cons({}, {}) => {} }})",
            s(x),
            s(none),
            name(Ty::I, bound[0]),
            name(Ty::L, bound[2]),
            show(some, more(Ty::L, more(Ty::I, bound)))
        ),
        Ex::Nil => "L.nil".into(),
        Ex::Cons(h, t) => format!("L.cons({}, {})", s(h), s(t)),
        Ex::Onto(x, on) => format!("onto({}, {})", s(x), s(on)),
        Ex::Each(x, by) => format!("each({}, fn(q: i64) => q + {})", s(x), s(by)),
        Ex::Table => "table()".into(),
        Ex::Turned(field, x, of, c) => format!("turned(P.p({}, {}, {})).{field}", s(x), s(of), s(c)),
        Ex::First(x, y) => format!("first({}, {})", s(x), s(y)),
    }
}

struct Random(u64);

impl Random {
    fn below(&mut self, n: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        ((self.0 >> 11) % n as u64) as usize
    }

    fn term(&mut self, ty: Ty, deep: usize, bound: [usize; 3]) -> E {
        const TEXTS: [&str; 3] = ["", "abcdef", "z\u{e9} \0"];
        let known = bound[ty as usize];
        if known > 0 && self.below(4) == 0 {
            return Rc::new(Ex::Var(ty, self.below(known)));
        }
        let with = |ty: Ty, bound: [usize; 3]| {
            let mut n = bound;
            n[ty as usize] += 1;
            n
        };
        if deep == 0 {
            return Rc::new(match ty {
                Ty::I => Ex::Int([0, 1, 2, -1, 7, 63, 64, 1000, i64::MAX, i64::MIN][self.below(10)]),
                Ty::B => Ex::Truth(self.below(2) == 0),
                Ty::L => [Ex::Nil, Ex::Table].into_iter().nth(self.below(2)).expect("a list"),
            });
        }
        let mut t = |ty| self.term(ty, deep - 1, bound);
        let any = [Ty::I, Ty::B, Ty::L];
        let (x, y) = (t(ty), t(ty));
        Rc::new(match (self.below(9), ty) {
            (0, _) => Ex::If(self.term(Ty::B, deep - 1, bound), x, y),
            (1, _) => {
                let of = any[self.below(3)];
                Ex::Let(of, self.term(of, deep - 1, bound), self.term(ty, deep - 1, with(of, bound)))
            }
            (2, _) => Ex::Take(self.term(Ty::L, deep - 1, bound), x, self.term(ty, deep - 1, with(Ty::L, with(Ty::I, bound)))),
            (3, _) => Ex::First(x, y),
            (4, _) => {
                let field = ["x", "b", "l"][ty as usize];
                Ex::Turned(field, self.term(Ty::I, deep - 1, bound), self.term(Ty::L, deep - 1, bound), self.term(Ty::B, deep - 1, bound))
            }
            (5, Ty::I) => match self.below(6) {
                0 => Ex::Len(self.term(Ty::L, deep - 1, bound)),
                1 => Ex::Sum(self.term(Ty::L, deep - 1, bound)),
                2 => Ex::Go(x),
                3 => Ex::Byte(TEXTS[self.below(3)], if self.below(3) == 0 { x } else { Rc::new(Ex::Int(self.below(8) as i64 - 1)) }),
                4 => Ex::StrLen(TEXTS[self.below(3)]),
                _ => Ex::Ctz(x),
            },
            (6, Ty::I) => {
                let by = [2, -1, 7, i64::MIN][self.below(4)];
                Ex::Op(["div", "rem"][self.below(2)], x, Rc::new(Ex::Int(by)))
            }
            (7, Ty::I) => Ex::Op(["add_or_stop", "sub_or_stop", "mul_or_stop", "added", "less", "times", "given"][self.below(7)], x, y),
            (_, Ty::I) => Ex::Op(["+", "-", "*", "and", "or", "xor", "shl", "shr_s", "shr_u"][self.below(9)], x, y),
            (5, Ty::B) => Ex::Not(x),
            (6, Ty::B) => Ex::Op(["&&", "||"][self.below(2)], x, y),
            (_, Ty::B) => {
                let (x, y) = (self.term(Ty::I, deep - 1, bound), self.term(Ty::I, deep - 1, bound));
                Ex::Op(["==", "<", "<=", "==", "add_fits", "sub_fits", "mul_fits"][self.below(7)], x, y)
            }
            (5, Ty::L) => Ex::Onto(x, y),
            (6, Ty::L) => Ex::Each(x, self.term(Ty::I, 1, bound)),
            (_, Ty::L) => Ex::Cons(self.term(Ty::I, deep - 1, bound), y),
        })
    }
}

struct Both {
    globals: Globals,
    kernel: Env,
    second: Rechecker,
    files: u32,
}

impl Both {
    fn new(src: &str) -> Both {
        let mut both = Both { globals: Globals::with_builtins(), kernel: Env::new(), second: Rechecker::new(), files: 0 };
        let sources = std_sources();
        for (s, builtin) in sources.iter().map(|(s, b)| (&**s, *b)).chain([(src, false)]) {
            for d in both.parse(s, builtin) {
                let d = both.kernel.check_decl(&d).unwrap_or_else(|e| panic!("{e:?}"));
                both.second.add(&d).unwrap_or_else(|e| panic!("{e:?}"));
            }
        }
        both
    }

    fn parse(&mut self, s: &str, builtin: bool) -> Vec<Decl> {
        self.files += 1;
        let opts = ParseOptions { allow_builtin: builtin, visible: None };
        parse_file(&mut self.globals, self.files, s, &opts).unwrap_or_else(|e| panic!("{e:?}\n{s}"))
    }

    /// `x` is `value`, which has the type `ty`: by both. And it is not `other`, for each of them.
    fn is(&mut self, ty: &str, x: &str, value: &str, other: &TermRef) {
        self.files += 1;
        let n = self.files;
        let claim = |name: &str, value: &str| format!("fn {name}{n}() -> Eq({ty}, {x}, {value}) {{ refl({ty}, {value}) }}\n");
        let right = self.parse(&claim("right", value), false);
        let right = self.kernel.check_decl(&right[0]).unwrap_or_else(|e| panic!("the kernel does not find that\n{x}\nis {value}: {e:?}"));
        self.second.add(&right).unwrap_or_else(|e| panic!("the second checker does not find that\n{x}\nis {value}: {e:?}"));
        let Decl::Fn(f) = &right else { panic!("a function") };
        let (Term::Eq { ty, lhs, span, .. }, Term::Refl { .. }) = (&*f.ret, &*f.body) else { panic!("{:?}", f.body) };
        let mut wrong = f.clone();
        wrong.name = format!("wrong{n}").into();
        wrong.ret = mk(Term::Eq { ty: ty.clone(), lhs: lhs.clone(), rhs: other.clone(), span: *span });
        wrong.body = mk(Term::Refl { ty: ty.clone(), val: other.clone(), span: *span });
        let wrong = Decl::Fn(wrong);
        assert!(self.kernel.check_decl(&wrong).is_err(), "the kernel accepts a wrong value for\n{x}\nwhich is {value}");
        assert!(self.second.add(&wrong).is_err(), "the second checker accepts a wrong value for\n{x}\nwhich is {value}");
    }
}

fn mk(t: Term) -> TermRef {
    Rc::new(t)
}

fn int(value: i64) -> TermRef {
    mk(Term::Int { value, span: Span::NONE })
}

fn global(name: &str) -> TermRef {
    mk(Term::Global { name: name.into(), span: Span::NONE })
}

fn random(seed: u64, count: usize) {
    vow_kernel::with_big_stack(move || {
        let (mut r, mut both) = (Random(seed), Both::new(FUNCTIONS));
        for k in 0..count {
            if k % 3000 == 2999 {
                // Each claim that is refused is looked for among all declarations, for the hint.
                both = Both::new(FUNCTIONS);
            }
            let deep = 1 + k % 5;
            if k % 3 == 0 {
                let e = r.term(Ty::B, deep, [0; 3]);
                let v = b(eval(&e, &Vars::default()));
                both.is("Bool", &show(&e, [0; 3]), &v.to_string(), &global(if v { "Bool.false" } else { "Bool.true" }));
            } else {
                let e = r.term(Ty::I, deep, [0; 3]);
                let v = i(eval(&e, &Vars::default()));
                let other = [v.wrapping_add(1), !v, v ^ (1 << 32)][r.below(3)];
                both.is("i64", &show(&e, [0; 3]), &number(v), &int(other));
            }
        }
    });
}

#[test]
fn random_terms_have_their_value_1() {
    random(0xC0DE_0001, 3000);
}

#[test]
fn random_terms_have_their_value_2() {
    random(0xC0DE_0002, 3000);
}

/// Constants are computed once and kept, but not those that are too large or that hold a function: they are computed each time.
#[test]
fn constants_that_are_kept_and_others() {
    vow_kernel::with_big_stack(|| {
        let more = format!(
            "{FUNCTIONS}
            fn grown(t: T) -> T {{ twice(twice(twice(twice(t)))) }}
            fn large() -> T {{ twice(twice(grown(grown(grown(grown(T.leaf)))))) }}
            fn many(t: T, l: L) -> L {{ match t {{ leaf => L.cons(1, l), two(a, b) => many(b, many(a, l)) }} }}
            fn thousands() -> L {{ many(grown(grown(grown(T.leaf))), L.nil) }}
            type F {{ f(g: (x: i64) -> i64, n: i64) }}
            fn held() -> F {{ F.f(fn(x: i64) => x + 41, 1) }}
            fn left(t: T) -> i64 {{ match t {{ leaf => 0, two(a, b) => left(a) + 1 }} }}
            fn around() -> i64 {{ sum(thousands()) + left(large()) }}
            "
        );
        let mut both = Both::new(&more);
        for _ in 0..3 {
            both.is("i64", "left(large())", "18", &int(17));
            both.is("i64", "sum(thousands())", "4096", &int(4095));
            both.is("i64", "held().g(held().n)", "42", &int(41));
            both.is("i64", "around() + around()", "8228", &int(4114));
            both.is("Bool", "len(thousands()) == sum(thousands())", "true", &global("Bool.false"));
        }
    });
}

/// What depends on a parameter has no value, also behind many others that have none, and what does not has one.
#[test]
fn what_is_not_known_has_no_value() {
    vow_kernel::with_big_stack(|| {
        let mut both = Both::new(FUNCTIONS);
        let mut check = |src: &str| -> bool {
            let d = both.parse(src, false);
            let Ok(d) = both.kernel.check_decl(&d[0]) else { return false };
            both.second.add(&d).unwrap_or_else(|e| panic!("only the second checker refuses {src}: {e:?}"));
            true
        };
        assert!(check("fn a(x: i64) -> Eq(i64, first(3, x), 3) { refl(i64, 3) }"));
        assert!(!check("fn b(x: i64) -> Eq(i64, first(x, 3), 3) { refl(i64, 3) }"));
        assert!(check("fn c(x: i64) -> Eq(i64, len(L.cons(x, table())), 6) { refl(i64, 6) }"));
        assert!(!check("fn d(x: i64) -> Eq(i64, sum(L.cons(x, table())), 6) { refl(i64, 6) }"));
        assert!(!check("fn e(s: Str) -> Eq(i64, first(Str.len(s), 0), 0) { refl(i64, 0) }"));
        // More terms without a value than the second checker tries to compute in one declaration.
        let stuck: String = (0..30).map(|k| format!("byte(\"abc\", x + {k}) + ")).collect();
        assert!(check(&format!("fn f(x: i64) -> Eq(i64, {stuck}sum(table()), {stuck}5000000001) {{ refl(i64, {stuck}5000000001) }}")));
        assert!(!check(&format!("fn g(x: i64) -> Eq(i64, {stuck}sum(table()), {stuck}5000000002) {{ refl(i64, {stuck}5000000002) }}")));
        // The value of a `let` is the one that it has where it stands.
        assert!(check("fn h(x: i64) -> Eq(i64, { let y = x; let z = first(4, y); z + z }, 8) { refl(i64, 8) }"));
    });
}

/// `COUNT=100000 cargo test -p vow-recheck --test computed -- --ignored`
#[test]
#[ignore = "long"]
fn random_terms_at_length() {
    let count = std::env::var("COUNT").ok().and_then(|c| c.parse().ok()).unwrap_or(20_000);
    random(std::process::id().into(), count);
}
