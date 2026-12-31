//! `DataDecl::ends` (docs/LANGUAGE.md 9.3): between which numbers a refinement is, where its condition computes something. A field of the type
//! takes no more bytes than these numbers need, so one that is outside of them would be cut off in memory.

mod common;

use common::std_sources;
use vow_core::{Between, DataDecl, Decl};
use vow_kernel::Env;
use vow_recheck::Rechecker;
use vow_syntax::{parse_file, Globals, ParseOptions};

struct Checkers(Globals, Env, Rechecker);

impl Checkers {
    fn new() -> Checkers {
        let mut c = Checkers(Globals::with_builtins(), Env::new(), Rechecker::new());
        for (i, (s, b)) in std_sources().iter().enumerate() {
            for d in parse_file(&mut c.0, i as u32, s, &ParseOptions { allow_builtin: *b, visible: None }).expect("std parses") {
                let e = c.1.check_decl(&d).unwrap_or_else(|e| panic!("std: {e:?}"));
                c.2.add(&e).unwrap_or_else(|e| panic!("std: {e:?}"));
            }
        }
        c
    }

    /// The types of `src` as the kernel makes them.
    fn elaborated(&mut self, src: &str) -> Vec<DataDecl> {
        let decls = parse_file(&mut self.0, 9, src, &ParseOptions { allow_builtin: false, visible: None });
        let of = |d: &Decl| match self.1.check_decl(d).unwrap_or_else(|e| panic!("{src}\n{e:?}")) {
            Decl::Data(d) => d,
            d => panic!("{} is no type", d.name()),
        };
        decls.unwrap_or_else(|e| panic!("{src}\n{e:?}")).iter().map(of).collect()
    }

    /// The ends of the last type, which both checkers accept.
    fn ends(&mut self, src: &str) -> Option<(i64, i64)> {
        let types = self.elaborated(src);
        for d in &types {
            self.2.add(&Decl::Data(d.clone())).unwrap_or_else(|e| panic!("{src}\n{e:?}"));
        }
        types.last().and_then(|d| d.between(0, 0))
    }
}

const BYTE: Option<(i64, i64)> = Some((0, 255));

#[test]
fn what_follows_from_a_condition() {
    let mut wrong = Vec::new();
    let mut compare = |src: String, ends| {
        let found = Checkers::new().ends(&src);
        if found != ends {
            wrong.push(format!("{src}\n  has {found:?}, expected {ends:?}"));
        }
    };
    let nat = "type Nat = i64 where 0 <= self\n";
    for (src, ends) in [
        ("type T = i64 where 0 <= self && self * 2 in 0..256", BYTE),
        ("type T = i64 where 0 <= self && self * 2 in 0..512", BYTE),
        ("type T = i64 where 0 <= self && self * 2 in 0..514", Some((0, 65535))),
        ("type T = i64 where self - 48 in 0..10", BYTE),
        ("type T = i64 where self + 100 in 0..200", Some((-128, 127))),
        ("type T = i64 where self + 100 in 0..229", Some((-32768, 32767))),
        ("type T = i64 where i64.and(self, 127) == self", BYTE),
        ("type T = i64 where i64.shr_u(self, 32) == 0", Some((0, 4294967295))),
        ("type T = i64 where 0 <= self && self <= 1000000 && self * 2 < 256", BYTE),
        ("type T = i64 where self in 0..65536 && i64.rem(self, 2) == 0", Some((0, 65535))),
        // Of any `n`.
        ("type T(n: i64) = i64 where 0 <= self && self <= n - 1 && 0 <= n && n <= 200", BYTE),
        // -2^63 - 1 is the largest number.
        ("type T(n: i64) = i64 where 0 <= self && self <= n - 1 && n <= 200", None),
        ("type T(n: i64) = i64 where 0 <= self && self + 1 <= n", None),
        ("type T(n: i64) = i64 where self * 2 in 0..n", None),
        // `*` goes around: 2^62 is such a number for the first ones, -2^63 for the next, 6148914691236517206 for `self * 3` and 2^63 - 1 for `self + 1`.
        ("type T = i64 where self * 2 < 256", None),
        ("type T = i64 where self * 2 in 0..256", None),
        ("type T = i64 where 0 <= self && self * 3 in 0..256", None),
        ("type T = i64 where 0 <= self && self * 2 < 256", None),
        ("type T = i64 where 0 <= self && self + 1 <= 255", None),
        ("type T = i64 where i64.div(self, 4) in 0..10 || self == 1 + 100000000000", None),
        ("type T = i64 where i64.rem(self, 256) in 0..256", None),
        // What only one side is known of.
        ("type T = i64 where self + 0 <= 255", None),
        ("type T = i64 where 0 <= self + 0", None),
        // Comparisons alone are read off elsewhere.
        ("type T = i64 where self in 0..256", None),
        ("type T { of(self: i64, on: Bool) where self * 2 in 0..256 }", None),
    ] {
        compare(src.into(), ends);
    }
    // A type inside of the type says something, too: 2 * 2^63 is out of reach of a `Nat`.
    for (src, ends) in [
        ("type T = Nat where self * 3 in 0..700", None),
        ("type T = Nat where self <= 100 + 100", BYTE),
        ("type Low = Nat where self <= 1000000\ntype T = Low where self * 3 <= 700", BYTE),
        ("type Low(n: i64) = Nat where self <= n\ntype T = Low(1000000) where self * 3 <= 700", BYTE),
        ("type Low(n: i64) = Nat where self <= n\ntype T(n: i64) = Low(n) where self * 3 <= 700", None),
    ] {
        compare(format!("{nat}{src}"), ends);
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// A field whose type is a refinement with arguments has an answer for these.
#[test]
fn a_field_has_the_ends_for_its_arguments() {
    let half = "type Half(n: i64) = i64 where 0 <= self && self * 2 in 0..n\n";
    let ends = |src: &str| {
        let mut c = Checkers::new();
        let types = c.elaborated(&format!("{half}{src}"));
        for d in &types {
            c.2.add(&Decl::Data(d.clone())).unwrap_or_else(|e| panic!("{src}\n{e:?}"));
        }
        types.last().expect("a type").ends.iter().map(|b| (b.ctor, b.field, b.from, b.to)).collect::<Vec<_>>()
    };
    assert_eq!(ends("type P { p(x: Half(100)) }"), [(0, 0, 0, 255)]);
    assert_eq!(ends("type P { none, p(a: i64, x: Half(1000), y: Half(100)) }"), [(1, 1, 0, 65535), (1, 2, 0, 255)]);
    assert_eq!(ends("type P(n: i64) { p(x: Half(n), y: Half(100)) }"), [(0, 1, 0, 255)]);
    assert_eq!(ends("type P { p(n: i64, x: Half(n)) }"), []);
    assert_eq!(ends("type P { p(x: Half(9000000000)) }"), []);
    assert_eq!(ends("type P { p(x: i64, ghost y: Half(100)) }"), []);
    assert_eq!(ends("type P = Half(100) where 3 < self"), [(0, 0, 0, 255)]);
    assert_eq!(ends("type P(n: i64) = Half(n) where 3 < self"), []);
}

/// Whatever is said of a field is proved again, and nothing can be said of one that is not there.
#[test]
fn wrong_ends_of_a_field_are_refused() {
    let half = "type Half(n: i64) = i64 where 0 <= self && self * 2 in 0..n\n";
    let refused = |src: &str, of: &[(u32, u32, i64, i64)]| {
        let mut c = Checkers::new();
        let types = c.elaborated(&format!("{half}{src}"));
        let (last, before) = types.split_last().expect("a type");
        for d in before {
            c.2.add(&Decl::Data(d.clone())).expect("the second checker takes it");
        }
        let ends = of.iter().map(|&(ctor, field, from, to)| Between { ctor, field, from, to }).collect();
        let d = c.2.add(&Decl::Data(DataDecl { ends, ..last.clone() })).expect_err(src);
        assert_eq!(d[0].code, "E2631", "{src}: {d:?}");
    };
    let p = "type P { none, p(a: i64, x: Half(1000), y: Half(100)) }";
    refused(p, &[(1, 1, 0, 255)]);
    refused(p, &[(1, 2, 0, 48)]);
    refused(p, &[(1, 2, 1, 49)]);
    refused(p, &[(1, 0, 0, 255)]);
    refused(p, &[(1, 2, 0, 255), (1, 1, 0, 255)]);
    // The first of two answers would be the one that counts.
    refused(p, &[(1, 2, 0, 255), (1, 2, 0, 3)]);
    for (ctor, field) in [(0, 0), (1, 3), (2, 0), (u32::MAX, u32::MAX)] {
        refused(p, &[(ctor, field, i64::MIN, i64::MAX)]);
    }
    refused("type P(n: i64) { p(x: Half(n)) }", &[(0, 0, 0, 255)]);
    refused("type P { p(n: i64, x: Half(n)) }", &[(0, 1, 0, 255)]);
    // The proof in a refinement has no numbers, and its value is known behind it.
    refused("type P = Half(100) where 3 < self", &[(0, 1, 0, 255)]);
    refused("type P = Half(1000) where 3 < self", &[(0, 0, 0, 255)]);
    refused("type P { p(x: Bool) }", &[(0, 0, 0, 1)]);
}

/// The second checker does not take the word of the first one.
#[test]
fn wrong_ends_are_refused() {
    let refused = |src: &str, ends: (i64, i64)| {
        let mut c = Checkers::new();
        let types = c.elaborated(src);
        let (last, before) = types.split_last().expect("a type");
        for d in before {
            c.2.add(&Decl::Data(d.clone())).expect("the second checker takes it");
        }
        let wrong = Decl::Data(DataDecl { ends: vec![Between { ctor: 0, field: 0, from: ends.0, to: ends.1 }], ..last.clone() });
        let d = c.2.add(&wrong).expect_err(src);
        assert_eq!(d[0].code, "E2631", "{src}: {d:?}");
    };
    refused("type T = i64 where 0 <= self && self * 2 in 0..514", (0, 255));
    refused("type T = i64 where 0 <= self && self * 2 in 0..256", (0, 126));
    refused("type T = i64 where 0 <= self && self * 2 in 0..256", (1, 127));
    refused("type T = i64 where self * 2 < 256", (i64::MIN, 127));
    refused("type T = i64 where 0 <= self && self * 2 < 256", (0, 255));
    refused("type T(n: i64) = i64 where self + 1 in 1..n", (0, 255));
    refused("type Nat = i64 where 0 <= self\ntype T = Nat where self + 1 <= 255", (0, 255));
    refused("type T { t(a: i64, b: i64) }", (0, 255));
    refused("type T { of(self: i64, on: Bool) where self in 0..256 }", (0, 255));
    refused("type T = Bool where self", (0, 1));
    refused("type T = f64 where 0.0 <=. self", (0, 255));
    refused("type T { none }", (0, 0));
}

struct Rng(u64);

impl Rng {
    fn below(&mut self, n: usize) -> usize {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let z = (self.0 ^ (self.0 >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        let z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        ((z ^ (z >> 31)) % n as u64) as usize
    }
}

enum Number {
    It,
    Is(i64),
    Op(&'static str, Box<Number>, i64),
}

enum Condition {
    Less(Number, Number),
    AtMost(Number, Number),
    Equal(Number, i64),
    Both(Box<Condition>, Box<Condition>),
    Either(Box<Condition>, Box<Condition>),
    Not(Box<Condition>),
}

const CONSTANTS: [i64; 16] = [0, 1, 2, 3, 7, 10, 100, 127, 128, 255, 256, 32768, 65535, 65536, 1 << 31, 1 << 33];

impl Number {
    fn random(r: &mut Rng, deep: usize) -> Number {
        match r.below(4) {
            0 => Number::It,
            _ if deep == 0 => Number::It,
            _ => {
                let op = ["+", "-", "*", "*", "i64.and", "i64.shr_u", "i64.shr_s", "i64.shl", "i64.div", "i64.rem"][r.below(10)];
                let c = match op {
                    "*" => [2, 3, -1, 4, 5, 256, i64::MAX, 1 << 62][r.below(8)],
                    "i64.div" | "i64.rem" => [2, 3, 10, 256, 65536][r.below(5)],
                    "i64.shr_u" | "i64.shr_s" | "i64.shl" => [1, 2, 8, 33, 63][r.below(5)],
                    _ => CONSTANTS[r.below(16)],
                };
                Number::Op(op, Box::new(Number::random(r, deep - 1)), c)
            }
        }
    }

    fn text(&self) -> String {
        match self {
            Number::It => "self".into(),
            Number::Is(n) => n.to_string(),
            Number::Op(op, a, c) if op.len() == 1 => format!("({} {op} {c})", a.text()),
            Number::Op(op, a, c) => format!("{op}({}, {c})", a.text()),
        }
    }

    fn of(&self, x: i64) -> i64 {
        match self {
            Number::It => x,
            Number::Is(n) => *n,
            Number::Op(op, a, c) => {
                let a = a.of(x);
                match *op {
                    "+" => a.wrapping_add(*c),
                    "-" => a.wrapping_sub(*c),
                    "*" => a.wrapping_mul(*c),
                    "i64.and" => a & c,
                    "i64.shr_u" => (a as u64 >> c) as i64,
                    "i64.shr_s" => a >> c,
                    "i64.shl" => a << c,
                    "i64.div" => a / c,
                    _ => a % c,
                }
            }
        }
    }
}

impl Condition {
    fn random(r: &mut Rng, deep: usize) -> Condition {
        if deep > 0 && r.below(3) > 0 {
            let [a, b] = [0, 1].map(|_| Box::new(Condition::random(r, deep - 1)));
            return match r.below(6) {
                0 => Condition::Either(a, b),
                1 => Condition::Not(a),
                _ => Condition::Both(a, b),
            };
        }
        let c = CONSTANTS[r.below(16)] * [1, 1, 1, -1][r.below(4)];
        let n = Number::random(r, 2);
        match r.below(6) {
            0 | 1 => Condition::Less(n, Number::Is(c)),
            2 => Condition::AtMost(n, Number::Is(c)),
            3 | 4 => Condition::AtMost(Number::Is(c), n),
            _ => Condition::Equal(n, c),
        }
    }

    fn text(&self) -> String {
        match self {
            Condition::Less(a, b) => format!("{} < {}", a.text(), b.text()),
            Condition::AtMost(a, b) => format!("{} <= {}", a.text(), b.text()),
            Condition::Equal(a, b) => format!("{} == {b}", a.text()),
            Condition::Both(a, b) => format!("({}) && ({})", a.text(), b.text()),
            Condition::Either(a, b) => format!("({}) || ({})", a.text(), b.text()),
            Condition::Not(a) => format!("!({})", a.text()),
        }
    }

    fn holds(&self, x: i64) -> bool {
        match self {
            Condition::Less(a, b) => a.of(x) < b.of(x),
            Condition::AtMost(a, b) => a.of(x) <= b.of(x),
            Condition::Equal(a, b) => a.of(x) == *b,
            Condition::Both(a, b) => a.holds(x) && b.holds(x),
            Condition::Either(a, b) => a.holds(x) || b.holds(x),
            Condition::Not(a) => !a.holds(x),
        }
    }
}

/// Every number for which a condition holds is between the ends. `FROM..TO` in `VOW_NARROW` tries others.
#[test]
fn random_conditions() {
    let range = std::env::var("VOW_NARROW").ok();
    let range = range.as_deref().and_then(|r| r.split_once("..")).map(|(a, b)| (a.parse().expect("FROM"), b.parse().expect("TO")));
    let (from, to): (u64, u64) = range.unwrap_or((0, 1200));
    // Where a number goes around, or the types of memory end, and around these.
    let mut tried: Vec<i64> = Vec::new();
    for bit in 0..64 {
        for by in -3..=3 {
            let x = (1i64 << bit).wrapping_add(by);
            tried.extend([x, x.wrapping_neg(), x.wrapping_mul(3), (i64::MAX / 3).wrapping_sub(x), (i64::MAX >> 1).wrapping_add(x)]);
        }
    }
    let (mut c, mut found) = (Checkers::new(), 0);
    for seed in from..to {
        let mut r = Rng(seed);
        let cond = Condition::random(&mut r, 2);
        let src = format!("type T{seed} = i64 where {}", cond.text());
        let Some((least, most)) = c.ends(&src) else { continue };
        found += 1;
        let other = (0..400).map(|_| (r.below(usize::MAX) as i64) >> r.below(64)).collect::<Vec<_>>();
        for x in tried.iter().chain(&other) {
            assert!(!cond.holds(*x) || (least..=most).contains(x), "seed {seed}: {src} holds for {x}, ends {least}..={most}");
        }
    }
    println!("{found} of {} have ends", to - from);
    assert!(found * 20 >= to - from, "{found}");
}
