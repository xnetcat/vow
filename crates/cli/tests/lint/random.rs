//! Procs with few names, which hide each other, and with what the rules look for. The same seed gives the same text.

use std::fmt::Write;

/// Several of them can be parameters, variables, start values and copies at once, and begin with `_` as what a fix makes does.
const NAMES: [&str; 6] = ["a", "_a", "__a", "b", "_b", "s"];

#[derive(Clone, Copy, PartialEq)]
enum Kind {
    Number,
    Text,
    /// Of a text that was freed: until the block ends, the name is of no use.
    Gone,
}

pub struct Maker {
    seed: u64,
    out: String,
    /// What the names in scope are, the last one first. An owned text keeps its name for itself until it is freed.
    scope: Vec<(&'static str, Kind, bool)>,
    /// Where the innermost block begins in `scope`.
    block: usize,
    indent: usize,
}

impl Maker {
    pub fn new(seed: u64) -> Maker {
        Maker { seed, out: String::new(), scope: Vec::new(), block: 0, indent: 0 }
    }

    /// SplitMix64.
    pub fn below(&mut self, n: usize) -> usize {
        self.seed = self.seed.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.seed;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        ((z ^ (z >> 31)) % n as u64) as usize
    }

    fn line(&mut self, text: &str) {
        let _ = writeln!(self.out, "{:1$}{text}", "", self.indent * 2);
    }

    /// The names of this kind, as they mean something here.
    fn visible(&self, kind: Kind) -> Vec<&'static str> {
        let all = NAMES.iter().copied();
        all.filter(|n| self.scope.iter().rev().find(|s| s.0 == *n).is_some_and(|s| s.1 == kind)).collect()
    }

    fn pick(&mut self, kind: Kind) -> Option<&'static str> {
        let all = self.visible(kind);
        (!all.is_empty()).then(|| all[self.below(all.len())])
    }

    /// A name for a new variable, which may hide any but a text of this block that is still to be freed.
    fn fresh(&mut self) -> Option<&'static str> {
        let held = |n: &&str| self.scope[self.block..].iter().any(|s| s.0 == *n && s.2);
        let free: Vec<_> = NAMES.iter().copied().filter(|n| !held(n)).collect();
        (!free.is_empty()).then(|| free[self.below(free.len())])
    }

    fn number(&mut self, depth: usize) -> String {
        match self.below(if depth == 0 { 3 } else { 7 }) {
            0 => self.below(9).to_string(),
            1 | 2 => self.pick(Kind::Number).map_or("4".into(), String::from),
            3 => format!("{} - ({})", self.number(0), self.number(depth - 1)),
            4 => self.pick(Kind::Text).map_or("5".into(), |s| format!("Str.len({s})")),
            5 => {
                let (x, y) = (self.number(0), self.number(0));
                let (condition, n) = (["1 < 2", "2 < 1"][self.below(2)], self.number(0));
                format!("({n} - if {condition} {{ {x} - {y} }} else {{ {y} - {x} }})")
            }
            _ => format!("twice({})", self.number(depth - 1)),
        }
    }

    /// Statements in braces, after `head`.
    fn braces(&mut self, head: &str, depth: usize, bound: Option<&'static str>, end: &str) {
        self.line(&format!("{head} {{"));
        let (scope, block) = (self.scope.len(), self.block);
        self.scope.extend(bound.map(|b| (b, Kind::Number, false)));
        self.block = self.scope.len();
        self.indent += 1;
        self.statements(depth);
        self.indent -= 1;
        self.scope.truncate(scope);
        self.block = block;
        self.line(end);
    }

    fn statements(&mut self, depth: usize) {
        for _ in 0..2 + self.below(3) {
            self.statement(depth);
        }
    }

    fn statement(&mut self, depth: usize) {
        match self.below(if depth == 0 { 8 } else { 14 }) {
            0 | 1 => {
                let n = self.number(1);
                self.line(&format!("print({n});"));
            }
            2 | 3 => {
                let name = self.pick(Kind::Text).unwrap_or("\"none\"");
                self.line(&format!("print({name});"));
            }
            4 => {
                let (n, Some(name)) = (self.number(1), self.fresh()) else { return };
                self.line(&format!("let {name} = {n};"));
                self.scope.push((name, Kind::Number, false));
            }
            5 => {
                let n = self.number(1);
                self.line(&format!("twice({n});"));
            }
            6 => {
                let Some(name) = self.fresh() else { return };
                let n = self.below(9);
                self.line(&format!("let {name} = told({n});"));
                self.scope.push((name, Kind::Number, false));
            }
            7 => self.line("ghost let _: 1 <= 2 = auto;"),
            8 | 9 => {
                let made = match self.pick(Kind::Text) {
                    Some(of) if self.below(2) == 0 => format!("Str.clone({of})"),
                    _ => format!("Str.concat(\"x{}\", \"y\")", self.below(9)),
                };
                let Some(name) = self.fresh() else { return };
                self.line(&format!("let {name} = {made};"));
                let at = self.scope.len();
                self.scope.push((name, Kind::Text, true));
                self.statements(depth - 1);
                self.line(&format!("Str.drop({name});"));
                self.scope[at] = (name, Kind::Gone, false);
            }
            10 => {
                let condition = ["1 < 2", "2 < 1", "told(1) < 2"][self.below(3)];
                self.braces(&format!("if {condition}"), depth - 1, None, "} else {");
                self.indent += 1;
                self.line("print(\"else\");");
                self.indent -= 1;
                self.line("};");
            }
            11 | 12 => {
                let (n, i) = (self.number(1), ["i", "a", "_b"][self.below(3)]);
                // The end is a small number: the rest of one.
                self.braces(&format!("for {i} in 0..i64.and({n}, 3)"), depth - 1, Some(i), "};");
            }
            _ => {
                let n = self.number(1);
                self.line(&format!("loop (a: i64 = i64.and({n}, 3)) -> Unit {{"));
                self.indent += 1;
                // `a` can be another one at the end of the round.
                self.braces(
                    "if 0 < a { let rest = a - 1; if 1 < 2",
                    depth - 1,
                    Some("a"),
                    "} else { }; continue(rest) } else { break(Unit.unit) }",
                );
                self.indent -= 1;
                self.line("};");
            }
        }
    }

    /// Procs that `main` can call, and the calls.
    pub fn procs(mut self, count: usize) -> (String, String) {
        self.out.push_str("\nfn twice(n: i64) -> i64 { n + n }\n\nproc told(n: i64) -> i64 {\n  print(n);\n  n\n}\n");
        let mut calls = String::new();
        for i in 0..count {
            let (first, second) = (self.below(3), 3 + self.below(3));
            let (x, s) = (NAMES[first], NAMES[second]);
            let more = NAMES[(first + 1) % 3];
            let _ = writeln!(self.out, "\nproc damaged{i}({x}: i64, ref {s}: Str, {more}: i64) {{");
            self.scope = vec![(x, Kind::Number, false), (s, Kind::Text, false), (more, Kind::Number, false)];
            (self.block, self.indent) = (3, 1);
            self.statements(2);
            self.statements(2);
            self.out.push_str("}\n");
            let _ = writeln!(calls, "  damaged{i}({}, \"text{i}\", {});", self.below(5), 10 + self.below(5));
        }
        (self.out, calls)
    }
}
