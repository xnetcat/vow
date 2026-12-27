//! Procs with sums, differences and products near the ends of `i64`, in all places that a rule looks at: whether such a one fits decides
//! whether the program goes on. The same seed gives the same text.

use super::random::Maker;

/// What the parameters `n` and `m` are, one pair after the other.
pub const VALUES: [(i64, i64); 9] =
    [(3, 5), (0, -1), (1, 0), (9, -2), (2, 2), (i64::MAX, 1), (i64::MIN, 2), (1 << 62, 1 << 62), (3_037_000_500, 3_037_000_500)];

const HELPERS: &str = "\
fn up(n: i64) -> i64 { n + 9223372036854775800 }
fn over(n: i64) -> i64 { up(n) - 9223372036854775800 }
fn calm(n: i64) -> i64 { n +% 1 }
fn sum(n: i64) -> i64 decreases n { if n <= 0 { 0 } else { std.min(n, 9) + sum(n - 1) } }
fn app(f: i64 -> i64, n: i64) -> i64 { f(n) }
fn through(f: i64 -> i64, n: i64) -> i64 { app(fn(i) => f(i), n) }
fn held(n: i64) -> i64 { let unused = n * n; let other = calm(n); other }
proc twice(n: i64) -> i64 { n + n }
proc quiet(n: i64) -> i64 { n -% 1 }
proc give(f: i64 -> i64, n: i64) -> i64 { let thrown = f(n); n }
";

/// A value: some always fit, some never do for one of [`VALUES`], and for some `auto` finds a proof.
fn value(r: &mut Maker, deep: usize) -> String {
    let leaf = |r: &mut Maker| ["n", "m", "7", "9223372036854775800", "0 - 9223372036854775800", "2"][r.below(6)].to_string();
    if deep == 0 {
        // Two numbers whose sum never fits are an error, so the first is a parameter.
        return ["n", "m"][r.below(2)].into();
    }
    let (a, b) = (value(r, deep - 1), if r.below(2) == 0 { leaf(r) } else { value(r, deep - 1) });
    match r.below(16) {
        0..=2 => format!("(({a}) + ({b}))"),
        3 | 4 => format!("(({a}) - ({b}))"),
        5 | 6 => format!("(({a}) * ({b}))"),
        7 => format!("(({a}) +% ({b}))"),
        8 => format!("up({a})"),
        9 => format!("over({a})"),
        10 => format!("calm({a})"),
        11 => format!("held({a})"),
        12 => format!("app(fn(i) => i {} ({b}), {a})", ["+", "*%", "-"][r.below(3)]),
        13 => format!("{}({}, {a})", ["app", "through"][r.below(2)], ["up", "calm", "over"][r.below(3)]),
        14 => format!("(if {a} < {b} {{ {b} }} else {{ {a} - m }})"),
        _ => format!("sum(std.min(std.max({a}, 0), 20) + 1)"),
    }
}

/// A condition, which may be the same for all values.
fn condition(r: &mut Maker) -> String {
    let a = value(r, 1);
    match r.below(5) {
        0 => format!("{a} == {a}"),
        1 => format!("{a} == {a} || {} < 3", value(r, 1)),
        2 => "0 < 1".into(),
        3 => format!("2 < 1 && {} < 3", value(r, 1)),
        _ => format!("{a} < {}", value(r, 1)),
    }
}

fn statements(r: &mut Maker, count: usize, deep: usize, out: &mut String) {
    for _ in 0..count {
        let v = value(r, 2);
        let k = r.below(1000);
        let line = match r.below(if deep == 0 { 10 } else { 15 }) {
            0 | 1 => format!("let v{k} = {v};"),
            2 => format!("let _ = {v};"),
            3 | 4 => format!("{v};"),
            5 => format!("print_line({v});"),
            6 => format!("print_line({k});"),
            7 => format!("{}({v});", ["twice", "quiet"][r.below(2)]),
            8 => format!("let v{k} = {v}; print_line(v{k});"),
            9 => format!("let v{k} = give({}, {v});", ["up", "calm", "fn(i) => i + 1"][r.below(3)]),
            10 => format!("for i in 0..{} {{ let s = std.push_i64(Str.clone(\"s\"), {v}); print_line(s); Str.drop(s); }}", r.below(3)),
            11 => format!("if n in 0..100 && m in 0..100 {{ let v{k} = n + m; n * m; m - n; print_line({k}); }}"),
            _ => {
                let (mut then, mut other) = (String::new(), String::new());
                let (a, b) = (1 + r.below(2), 1 + r.below(2));
                statements(r, a, deep - 1, &mut then);
                statements(r, b, deep - 1, &mut other);
                format!("if {} {{\n{then}}} else {{\n{other}}}", condition(r))
            }
        };
        out.push_str(&format!("  {line}\n"));
    }
}

/// The numbered procs for [`program`].
pub fn procs(seed: u64, count: usize) -> Vec<(usize, String)> {
    let mut r = Maker::new(seed);
    let mut all = Vec::new();
    for p in 0..count {
        let mut out = format!("proc p{p}(n: i64, m: i64) {{\n");
        let lines = 3 + r.below(4);
        statements(&mut r, lines, 2, &mut out);
        out.push_str("  print_line(\"end\");\n}\n");
        all.push((p, out));
    }
    all
}

/// A program that runs one of `procs`: the arguments say which, and which of [`VALUES`] it gets.
pub fn program(procs: &[(usize, String)]) -> String {
    let mut out = format!("import \"std/env.vow\";\nimport \"std/text.vow\";\n\n{HELPERS}");
    out.extend(procs.iter().map(|p| p.1.as_str()));
    out.push_str("proc number(ref v: text.List, i: i64) -> i64 {\n  let s = text.nth(v, i, \"0\");\n  let n = match text.parse_i64(s) { some(n) => n, none => 0 };\n  Str.drop(s);\n  n\n}\n");
    out.push_str("proc main() -> i64 {\n  let ok(args) = env.args() else { error(code) => code };\n  let which = number(args, 0);\n  let given = number(args, 1);\n  text.drop_list(args);\n");
    for (i, (n, m)) in VALUES.iter().enumerate() {
        let n = if *n == i64::MIN { "0 - 9223372036854775807 - 1".to_string() } else { n.to_string() };
        out.push_str(&format!("  let n{i} = {n};\n  let m{i} = {m};\n"));
    }
    for (p, _) in procs {
        let arms: String = (0..VALUES.len()).map(|i| format!("    if given == {i} {{ p{p}(n{i}, m{i}) }};\n")).collect();
        out.push_str(&format!("  if which == {p} {{\n{arms}  }};\n"));
    }
    out.push_str("  0\n}\n");
    out
}
