//! The kernel proves a fact written in a short form, with the calls that it cannot decide left
//! as they are, or in normal form. The second checker has forms of its own, and has to find a
//! proof whenever the kernel does. Random programs in which the facts and goals mention values
//! of many cases, and mention the same value in different ways.

mod common;

use common::std_sources;
use vow_kernel::Env;
use vow_recheck::Rechecker;
use vow_syntax::{parse_file, Globals, ParseOptions};

/// Functions with a value of many cases, in which nothing decides between them, functions that
/// compute to a sum, and others that hide one of the two.
fn prelude() -> String {
    let steps = |n: usize, seed: i64| {
        let mut out = String::from("0");
        for k in (1..=n as i64).rev() {
            out = format!("if i < {} {{ {} }} else {{ {out} }}", 3 * k + seed, (k * 7 + seed) % 11 - 2);
        }
        out
    };
    format!(
        "type Pair {{ pair(x: i64, y: i64) }}
fn step(i: i64) -> i64 {{ {} }}
fn leap(i: i64) -> i64 {{ {} }}
fn huge(i: i64) -> i64 {{ {} }}
fn small(i: i64) -> Bool {{ if i < 1 {{ true }} else {{ if i < 5 {{ false }} else {{ if i < 7 {{ i == 6 }} else {{ if i < 9 {{ true }} else {{ i < 20 }} }} }} }} }}
fn twice(i: i64) -> i64 {{ i + i }}
fn next(i: i64) -> i64 {{ step(i + 1) }}
fn after(i: i64) -> i64 {{ step(i) + 1 }}
fn least(a: i64, b: i64) -> i64 {{ if a < b {{ a }} else {{ b }} }}
fn pick(b: Bool, x: i64, y: i64) -> i64 {{ if b {{ x }} else {{ y }} }}
fn same(p: Pair) -> Pair {{ Pair.pair(p.x, p.y) }}
fn swap(p: Pair) -> Pair {{ match p {{ pair(x, y) => Pair.pair(y, x) }} }}
fn stepped(i: i64) -> Pair {{ Pair.pair(step(i), i) }}
",
        steps(6, 0),
        steps(12, 1),
        steps(40, 2),
    )
}

struct Rng(u64);

impl Rng {
    fn below(&mut self, n: u64) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 >> 11) % n
    }

    fn pick<'a, T>(&mut self, xs: &'a [T]) -> &'a T {
        &xs[self.below(xs.len() as u64) as usize]
    }

    /// One value written in two ways.
    fn value(&mut self, depth: u32, vars: &[(String, String)]) -> (String, String) {
        if depth == 0 || self.below(5) == 0 {
            return if self.below(6) == 0 {
                let n = self.below(9).to_string();
                (n.clone(), n)
            } else {
                let v = self.pick(vars).clone();
                if self.below(2) == 0 {
                    v
                } else {
                    (v.1, v.0)
                }
            };
        }
        let (a, b) = self.value(depth - 1, vars);
        let other = |r: &mut Rng| r.value(depth - 1, vars);
        match self.below(14) {
            0..=2 => (format!("step({a})"), format!("step({b})")),
            3 => (format!("leap({a})"), format!("leap({b})")),
            4 => (format!("huge({a})"), format!("huge({b})")),
            5 => (format!("twice({a})"), format!("({b} + {b})")),
            6 => (format!("next({a})"), format!("step({b} + 1)")),
            7 => (format!("after({a})"), format!("(step({b}) + 1)")),
            8 => {
                let (c, d) = other(self);
                (format!("least({a}, {c})"), format!("least({b}, {d})"))
            }
            9 => {
                let (c, d) = other(self);
                (format!("pick(small({a}), {c}, {a})"), format!("pick(small({b}), {d}, {b})"))
            }
            10 => (format!("same(Pair.pair({a}, 0)).x"), b),
            11 => (format!("swap(stepped({a})).y"), format!("step({b})")),
            12 => {
                let (c, d) = other(self);
                (format!("({a} + {c})"), format!("({b} + {d})"))
            }
            _ => {
                let (c, d) = other(self);
                (format!("({a} - {c})"), format!("({b} - {d})"))
            }
        }
    }

    fn vars(&mut self) -> Vec<(String, String)> {
        ["a", "b", "c"].map(|v| (v.to_string(), v.to_string())).to_vec()
    }

    /// `let`s of values, which are then two ways to write them.
    fn lets(&mut self, vars: &mut Vec<(String, String)>, n: u64) -> String {
        let mut out = String::new();
        for k in 0..self.below(n + 1) {
            let (x, y) = self.value(2, vars);
            out += &format!("  let v{k} = {x};\n");
            vars.push((format!("v{k}"), y));
        }
        out
    }

    /// A goal that follows from facts by a few steps, among others that do not matter.
    fn chain(&mut self, name: &str) -> String {
        let mut vars = self.vars();
        let lets = self.lets(&mut vars, 3);
        let ts: Vec<_> = (0..2 + self.below(3)).map(|_| self.value(2, &vars)).collect();
        let mut facts: Vec<String> = ts.windows(2).map(|w| format!("{} <= {}", w[0].1, w[1].0)).collect();
        for _ in 0..self.below(3) {
            let (x, y) = (self.value(2, &vars), self.value(2, &vars));
            facts.push(format!("{} < {}", x.0, y.0));
        }
        if self.below(2) == 0 {
            facts.push(format!("small({})", self.value(1, &vars).0));
        }
        for i in (1..facts.len()).rev() {
            facts.swap(i, self.below(i as u64 + 1) as usize);
        }
        let (first, last) = (&ts[0], &ts[ts.len() - 1]);
        let goal = match self.below(3) {
            0 => format!("{} <= {}", first.0, last.1),
            1 => format!("{} < {} + 1 || {} == 9223372036854775807", first.0, last.1, last.1),
            _ => format!("!({} < {})", last.1, first.0),
        };
        format!(
            "fn {name}(a: i64, b: i64, c: i64) -> Unit {{\n{lets}  if {} {{\n    ghost let goal: Eq(Bool, {goal}, true) = auto;\n    Unit.unit\n  }} else {{ Unit.unit }}\n}}",
            facts.join(" && ")
        )
    }

    /// A function whose measure is a difference with a computed step.
    fn walk(&mut self, name: &str) -> String {
        let mut vars = self.vars();
        let lets = self.lets(&mut vars, 2);
        let (step, again) = self.value(2, &vars);
        let measure = ["b - a", "twice(b - a)", "pick(true, b - a, step(c))", "same(Pair.pair(b - a, c)).x", "b - a + step(0)"];
        let measure = *self.pick(&measure);
        let test = match self.below(3) {
            0 => format!("0 < {step} && {again} <= b - a"),
            1 => format!("a < a + {step} && a + {again} <= b"),
            _ => format!("!({step} <= 0) && {step} < b - a"),
        };
        format!(
            "fn {name}(a: i64, b: i64, c: i64, ghost lo: Eq(Bool, 0 <= a, true), ghost hi: Eq(Bool, b < 1000000, true)) -> i64 decreases {measure} {{\n  if a < b {{\n{lets}    if {test} {{ {name}(a + {again}, b, c, auto, hi) }} else {{ a }}\n  }} else {{ b }}\n}}"
        )
    }
}

/// How many of the programs the kernel accepted, after checking that the second checker accepts
/// these too.
fn agree(count: usize, seed: u64, program: fn(&mut Rng, &str) -> String) -> usize {
    let mut g = Globals::with_builtins();
    let mut env = Env::new();
    let mut rc = Rechecker::new();
    let mut files = std_sources();
    files.push((prelude(), false));
    for (i, (s, builtin)) in files.iter().enumerate() {
        let opts = ParseOptions { allow_builtin: *builtin, visible: None };
        for d in parse_file(&mut g, i as u32, s, &opts).unwrap_or_else(|e| panic!("{e:?}")) {
            let e = env.check_decl(&d).unwrap_or_else(|e| panic!("{e:?}"));
            rc.add(&e).unwrap_or_else(|e| panic!("{e:?}"));
        }
    }
    let mut rng = Rng(seed);
    let (mut accepted, mut missed) = (0, Vec::new());
    for k in 0..count {
        let src = program(&mut rng, &format!("p{k}"));
        let opts = ParseOptions { allow_builtin: false, visible: None };
        let decls = parse_file(&mut g, 90, &src, &opts).unwrap_or_else(|e| panic!("{e:?}\n{src}"));
        for d in &decls {
            let Ok(e) = env.check_decl(d) else { continue };
            accepted += 1;
            if let Err(why) = rc.add(&e) {
                missed.push(format!("{}: {}\n{src}", why[0].code, why[0].message));
            }
        }
    }
    missed.sort_by_key(String::len);
    let shown = missed.iter().take(5).cloned().collect::<Vec<_>>().join("\n\n");
    assert!(missed.is_empty(), "of {accepted} accepted programs the second checker rejects {}:\n{shown}", missed.len());
    accepted
}

fn count(default: usize) -> usize {
    std::env::var("VOW_FORMS").ok().and_then(|v| v.parse().ok()).unwrap_or(default)
}

#[test]
fn facts_about_values_of_many_cases() {
    let n = count(150);
    let accepted = agree(n, 11, Rng::chain);
    println!("{accepted} of {n} accepted by both");
    assert!(accepted * 2 > n, "{accepted}");
}

#[test]
fn measures_with_values_of_many_cases() {
    let n = count(150);
    let accepted = agree(n, 12, Rng::walk);
    println!("{accepted} of {n} accepted by both");
    assert!(accepted * 4 > n, "{accepted}");
}
