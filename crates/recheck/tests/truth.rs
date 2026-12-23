//! `auto` on truth values: goals and facts made of `&&`, `||`, `!`, comparisons and `if` in
//! any nesting are given to each checker on its own, and compared with their value on many
//! assignments. A goal that some assignment falsifies must be refused by both, and what the
//! kernel proves the second checker must prove.
//!
//! The longer campaign: `VOW_TRUTH_CASES=20000 cargo test -p vow-recheck --test truth`.

mod common;

use common::terms::*;
use common::*;
use vow_core::{Decl, Span, Term};
use vow_kernel::Env;
use vow_recheck::Rechecker;
use vow_syntax::{parse_file, Globals, ParseOptions};

struct Rng(u64);

impl Rng {
    fn below(&mut self, n: u64) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0 % n
    }
}

/// A truth value; `If` and `Both` show it to the checkers in other ways: with the equation
/// in scope, and behind a definition.
#[derive(Clone)]
enum B {
    Var(usize),
    Lit(bool),
    Cmp(&'static str, I, I),
    And(Box<B>, Box<B>),
    Or(Box<B>, Box<B>),
    Not(Box<B>),
    Both(Box<B>, Box<B>),
    If(Box<B>, bool, Box<B>, Box<B>),
}

#[derive(Clone)]
enum I {
    Var(usize),
    Lit(i64),
    Op(char, Box<I>, Box<I>),
    If(Box<B>, bool, Box<I>, Box<I>),
}

struct Values {
    p: [bool; 3],
    x: [i64; 3],
}

fn with(named: bool) -> &'static str {
    if named {
        " with e"
    } else {
        ""
    }
}

impl B {
    fn random(r: &mut Rng, depth: u32) -> B {
        let sub = |r: &mut Rng| Box::new(B::random(r, depth - 1));
        match if depth == 0 { r.below(5) } else { r.below(12) } {
            0 => B::Var(r.below(3) as usize),
            1 if depth == 0 || r.below(3) == 0 => B::Lit(r.below(2) == 0),
            1..=4 => {
                let op = ["<", "<=", "==", "!=", ">", ">="][r.below(6) as usize];
                B::Cmp(op, I::random(r, depth.min(2)), I::random(r, depth.min(2)))
            }
            5 | 6 => B::And(sub(r), sub(r)),
            7 | 8 => B::Or(sub(r), sub(r)),
            9 => B::Not(sub(r)),
            10 => B::Both(sub(r), sub(r)),
            _ => B::If(sub(r), r.below(2) == 0, sub(r), sub(r)),
        }
    }

    fn text(&self) -> String {
        match self {
            B::Var(i) => ["p", "q", "r"][*i].into(),
            B::Lit(b) => b.to_string(),
            B::Cmp(op, a, b) => format!("({} {op} {})", a.text(), b.text()),
            B::And(a, b) => format!("({} && {})", a.text(), b.text()),
            B::Or(a, b) => format!("({} || {})", a.text(), b.text()),
            B::Not(a) => format!("!{}", a.text()),
            B::Both(a, b) => format!("both({}, {})", a.text(), b.text()),
            B::If(c, h, a, b) => format!("(if {}{} {{ {} }} else {{ {} }})", c.text(), with(*h), a.text(), b.text()),
        }
    }

    fn eval(&self, v: &Values) -> bool {
        match self {
            B::Var(i) => v.p[*i],
            B::Lit(b) => *b,
            B::Cmp(op, a, b) => {
                let (a, b) = (a.eval(v), b.eval(v));
                match *op {
                    "<" => a < b,
                    "<=" => a <= b,
                    "==" => a == b,
                    "!=" => a != b,
                    ">" => a > b,
                    _ => a >= b,
                }
            }
            B::And(a, b) | B::Both(a, b) => a.eval(v) & b.eval(v),
            B::Or(a, b) => a.eval(v) | b.eval(v),
            B::Not(a) => !a.eval(v),
            B::If(c, _, a, b) => (if c.eval(v) { a } else { b }).eval(v),
        }
    }
}

impl I {
    fn random(r: &mut Rng, depth: u32) -> I {
        let sub = |r: &mut Rng| Box::new(I::random(r, depth - 1));
        match if depth == 0 { r.below(6) } else { r.below(10) } {
            0..=3 => I::Var(r.below(3) as usize),
            4 | 5 => I::Lit([0, 1, 2, -1, 7, i64::MAX, i64::MIN][r.below(7) as usize]),
            6..=8 => I::Op(['+', '-', '*'][r.below(3) as usize], sub(r), sub(r)),
            _ => I::If(Box::new(B::random(r, 1)), r.below(2) == 0, sub(r), sub(r)),
        }
    }

    fn text(&self) -> String {
        match self {
            I::Var(i) => ["x", "y", "z"][*i].into(),
            I::Lit(n) => n.to_string(),
            I::Op(op, a, b) => format!("({} {op} {})", a.text(), b.text()),
            I::If(c, h, a, b) => format!("(if {}{} {{ {} }} else {{ {} }})", c.text(), with(*h), a.text(), b.text()),
        }
    }

    fn eval(&self, v: &Values) -> i64 {
        match self {
            I::Var(i) => v.x[*i],
            I::Lit(n) => *n,
            I::Op('+', a, b) => a.eval(v).wrapping_add(b.eval(v)),
            I::Op('-', a, b) => a.eval(v).wrapping_sub(b.eval(v)),
            I::Op(_, a, b) => a.eval(v).wrapping_mul(b.eval(v)),
            I::If(c, _, a, b) => (if c.eval(v) { a } else { b }).eval(v),
        }
    }
}

/// Every assignment tried: all truth values and all triples of some numbers.
fn assignments() -> Vec<Values> {
    let xs = [i64::MIN, i64::MIN + 1, -2, -1, 0, 1, 2, 3, 7, i64::MAX - 1, i64::MAX];
    let mut out = Vec::new();
    for p in 0..8 {
        for x in xs {
            for y in xs {
                out.extend(xs.map(|z| Values { p: [p & 1 > 0, p & 2 > 0, p & 4 > 0], x: [x, y, z] }));
            }
        }
    }
    out
}

const PRELUDE: &str = "axiom todo: (A: Type) -> A;\nfn both(a: Bool, b: Bool) -> Bool { a && b }";
const PARAMS: &str = "p: Bool, q: Bool, r: Bool, x: i64, y: i64, z: i64";

struct Checkers {
    globals: Globals,
    /// Elaborates the functions with their proofs still assumed.
    assumed: Env,
    env: Env,
    rc: Rechecker,
}

impl Checkers {
    fn new() -> Checkers {
        let mut c =
            Checkers { globals: Globals::with_builtins(), assumed: Env::new(), env: Env::new(), rc: Rechecker::new() };
        for (src, builtin) in std_sources().into_iter().chain([(PRELUDE.to_string(), false)]) {
            for d in c.parse(&src, builtin) {
                let e = c.env.check_decl(&d).expect("the prelude checks");
                c.assumed.check_decl(&d).expect("the prelude checks");
                c.rc.add(&e).expect("the prelude re-checks");
            }
        }
        c
    }

    fn parse(&mut self, src: &str, builtin: bool) -> Vec<Decl> {
        let options = ParseOptions { allow_builtin: builtin, visible: None };
        parse_file(&mut self.globals, 0, src, &options).unwrap_or_else(|e| panic!("{src}: {e:?}"))
    }

    /// The verdicts of the kernel and of the second checker on `src`, one function, with
    /// its proofs `todo(GOAL)` replaced by `auto`. The function is first elaborated with the
    /// axiom, so that the second checker is asked even when the kernel refuses.
    fn verdicts(&mut self, src: &str) -> (bool, bool) {
        let d = &self.parse(src, false)[0];
        let e = self.assumed.check_decl(d).unwrap_or_else(|e| panic!("{src}: {e:?}"));
        let auto = with_body(
            &e,
            rewrite(&body(&e), &mut |t| match &**t {
                Term::App { fun, .. } if matches!(&**fun, Term::Global { name, .. } if &**name == "todo") => {
                    Some(mk(Term::Auto { span: Span::NONE }))
                }
                _ => None,
            }),
        );
        (self.env.check_decl(&auto).is_ok(), self.rc.add(&auto).is_ok())
    }
}

#[test]
fn verdicts_agree_with_values() {
    let cases: u64 = std::env::var("VOW_TRUTH_CASES").ok().and_then(|n| n.parse().ok()).unwrap_or(400);
    let all = assignments();
    let mut r = Rng(0x9e37_79b9_7f4a_7c15);
    let mut c = Checkers::new();
    let (mut proved, mut refused, mut open) = (0, 0, 0);
    for i in 0..cases {
        let depth = 1 + (i % 3) as u32;
        let facts: Vec<(B, bool)> = (0..r.below(3)).map(|_| (B::random(&mut r, depth), r.below(3) > 0)).collect();
        let (mut goal, mut want) = (B::random(&mut r, depth), r.below(3) > 0);
        // Half of the goals are made to follow from the facts; the others seldom do.
        if let (0, Some((f, holds))) = (i % 2, facts.first()) {
            goal = B::Or(Box::new(goal), Box::new(if *holds { f.clone() } else { B::Not(Box::new(f.clone())) }));
            want = true;
        }
        let statement = format!("Eq(Bool, {}, {want})", goal.text());
        // The first fact is that of a branch, the others are parameters.
        let ghosts: String = facts
            .iter()
            .skip(1)
            .enumerate()
            .map(|(j, (f, holds))| format!(", ghost h{j}: Eq(Bool, {}, {holds})", f.text()))
            .collect();
        let goal_here = format!("ghost let g: {statement} = todo({statement}); 1");
        let body = match facts.first() {
            None => goal_here,
            Some((f, true)) => format!("if {} with h {{ {goal_here} }} else {{ 0 }}", f.text()),
            Some((f, false)) => format!("if {} with h {{ 0 }} else {{ {goal_here} }}", f.text()),
        };
        let src = format!("fn g{i}({PARAMS}{ghosts}) -> i64 {{ {body} }}");
        let (kernel, second) = c.verdicts(&src);
        let false_goal = all.iter().any(|v| facts.iter().all(|(f, holds)| f.eval(v) == *holds) && goal.eval(v) != want);
        assert!(!(false_goal && kernel), "the kernel proved a false goal: {src}");
        assert!(!(false_goal && second), "the second checker proved a false goal: {src}");
        assert!(second || !kernel, "only the kernel proved {src}");
        if !false_goal && !kernel && std::env::var("VOW_TRUTH_CASES").is_ok() {
            println!("unproved: {src}");
        }
        match (false_goal, kernel) {
            (true, _) => refused += 1,
            (false, true) => proved += 1,
            (false, false) => open += 1,
        }
    }
    println!("{proved} proved, {refused} refused, {open} without counterexample and unproved");
    assert!(proved > cases / 5 && refused > cases / 5 && open < cases / 20, "{proved} {refused} {open}");
}
