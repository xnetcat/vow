//! The axioms of `std/laws/simd.vow` say what the vector operations do. Here each of them is taken for every type,
//! operation and lane, the kernel computes both sides of the equation, and a program compares them on numbers at the
//! edges and on random ones, natively and as WebAssembly, also with `--no-simd` and with `--no-opt`. (That the operations do the same on every target: `crates/backend/tests/simd.rs`.)
//!
//! `simd.ext` and `simd.float_ext` are not equations of numbers. They hold because a lane has all bits of its part of
//! the vector, but for which NaN a NaN is, and no function of a program can tell two NaNs apart.

mod common;
use common::*;

use std::collections::BTreeSet;
use std::fmt::Write;
use std::process::Command;
use std::time::Duration;

use vow_core::{Decl, Param, Term, TermRef};
use vow_kernel::pretty;

const TABLE: &str = include_str!("../../../std/laws/simd.vow");
const INTS: [&str; 8] = ["u8x16", "i16x8", "i32x4", "i64x2", "u8x32", "i16x16", "i32x8", "i64x4"];
const FLOATS: [&str; 4] = ["f32x4", "f64x2", "f32x8", "f64x4"];

/// The bits of a lane and how many there are.
fn shape(k: &str) -> (usize, usize) {
    let (size, lanes) = k[1..].split_once('x').expect("a vector");
    (size.parse().expect("a number"), lanes.parse().expect("a number"))
}

fn wide(k: &str) -> bool {
    let (size, lanes) = shape(k);
    size * lanes == 256
}

/// The type of the vectors `k` in a program.
fn vector(k: &str) -> String {
    format!("simd{}.{k}", if wide(k) { "32" } else { "" })
}

/// The vector with lanes of this letter and size, and with as many bytes as `k` or as is asked for.
fn like(k: &str, letters: &str, size: usize, wide_one: bool) -> String {
    let all = INTS.iter().chain(&FLOATS);
    let mut fits = all.filter(|o| letters.contains(&o[..1]) && shape(o).0 == size && wide(o) == wide_one);
    // Where there is none, the table has a type that no operation uses.
    fits.next().map_or_else(|| vector(k), |o| vector(o))
}

/// An axiom with its arguments, and the variables in them with their types.
struct Case {
    of: String,
    vars: Vec<(&'static str, String)>,
    law: String,
}

/// The axioms `run_is` and `float_run_is` for each operation of the type `k`.
fn operations(k: &str) -> Vec<Case> {
    let (size, lanes) = shape(k);
    let v = vector(k);
    let float = k.starts_with('f');
    let same = |letters, size| like(k, letters, size, wide(k));
    let num = if float { "f64" } else { "i64" };
    let mut ops: Vec<(String, Vec<(&'static str, String)>)> = vec![("splat(x)".into(), vec![("x", num.into())])];
    for at in BTreeSet::from([0, 1, lanes / 2, lanes - 1]) {
        ops.push((format!("with_lane(v, {at}, x)"), vec![("v", v.clone()), ("x", num.into())]));
    }
    let two = || vec![("a", v.clone()), ("b", v.clone())];
    let one = || vec![("v", v.clone())];
    let part = |hi: bool, half: String| (format!("part({hi}, v)"), vec![("v", half)]);
    if float {
        ops.extend(["neg", "abs", "sqrt"].map(|f| (format!("one(simd.FloatOne.{f}, v)"), one())));
        ops.extend(["add", "sub", "mul", "div", "min", "max"].map(|f| (format!("two(simd.FloatTwo.{f}, a, b)"), two())));
        let mask = vec![("m", same("ui", size)), ("a", v.clone()), ("b", v.clone())];
        ops.push(("select(m, a, b)".into(), mask));
        let other = same("f", 96 - size);
        ops.push(("narrow(a, b)".into(), vec![("a", other.clone()), ("b", other.clone())]));
        ops.extend([false, true].map(|hi| (format!("widen({hi}, v)"), vec![("v", other.clone())])));
        ops.extend([false, true].map(|hi| part(hi, like(k, "f", size, true))));
        let half = like(k, "f", size, false);
        ops.push(("join(a, b)".into(), vec![("a", half.clone()), ("b", half)]));
        ops.push(("of_ints(v)".into(), vec![("v", same("ui", size))]));
    } else {
        ops.push(("one(simd.One.not, v)".into(), one()));
        for f in ["shl", "shr_u", "shr_s"] {
            ops.push((format!("one(simd.One.{f}(x), v)"), vec![("v", v.clone()), ("x", "i64".into())]));
        }
        let all = ["add", "sub", "mul", "add_sat", "sub_sat", "min", "max", "eq", "lt", "and", "or", "xor"];
        ops.extend(all.map(|f| (format!("two(simd.Two.{f}, a, b)"), two())));
        if size >= 32 {
            let f = same("f", size);
            ops.extend(["eq", "lt", "le"].map(|c| (format!("compare(simd.Compare.{c}, a, b)"), vec![("a", f.clone()), ("b", f.clone())])));
        }
        ops.push(("select(m, a, b)".into(), vec![("m", v.clone()), ("a", v.clone()), ("b", v.clone())]));
        ops.push(("shuffle(a, b)".into(), two()));
        let double = same("ui", size * 2);
        ops.push(("narrow(a, b)".into(), vec![("a", double.clone()), ("b", double)]));
        ops.extend([false, true].map(|hi| (format!("widen({hi}, v)"), vec![("v", same("ui", size / 2))])));
        ops.push(("of_bytes(v)".into(), vec![("v", same("u", 8))]));
        for from in INTS.iter().filter(|o| wide(o) == wide(k)) {
            ops.push((format!("bytes_of(simd.Ints.{from}, v)"), vec![("v", vector(from))]));
        }
        ops.extend([false, true].map(|hi| part(hi, like(k, "ui", size, true))));
        let half = like(k, "ui", size, false);
        ops.push(("join(a, b)".into(), vec![("a", half.clone()), ("b", half)]));
        ops.push(("make(x, y)".into(), vec![("x", "i64".into()), ("y", "i64".into())]));
    }
    let (kind, op, law) = if float { ("Floats", "FloatOp", "float_run_is") } else { ("Ints", "Op", "run_is") };
    let mut out = Vec::new();
    for (text, vars) in ops {
        for i in 0..lanes {
            out.push(Case {
                of: format!("{k}.{text}, lane {i}"),
                vars: vars.clone(),
                law: format!("simd.{law}(simd.{kind}.{k}, simd.{op}.{text}, auto, {i}, auto, auto)"),
            });
        }
    }
    out
}

/// The other axioms for the type `k`, with arrays that have three elements more than the vector.
fn memory(k: &str) -> Vec<Case> {
    let (_, lanes) = shape(k);
    let float = k.starts_with('f');
    let (kind, f, array) = if float { ("Floats", "float_", "FloatArray") } else { ("Ints", "", "Array") };
    let k_term = format!("simd.{kind}.{k}");
    let n = lanes + 3;
    let v = || ("v", vector(k));
    let a = || ("a", format!("simd.{array}({k_term}, {n})"));
    let mut out = Vec::new();
    for j in 0..lanes {
        let law =
            if float { format!("simd.float_at_rounded({k_term}, v, {j}, auto, auto)") } else { format!("simd.at_low({k_term}, v, {j})") };
        out.push(Case { of: format!("{k}: number {j} fits"), vars: vec![v()], law });
    }
    for i in [0, 1, 3] {
        for j in 0..lanes {
            let law = format!("simd.{f}load_is({k_term}, {n}, a, {i}, auto, auto, {j}, auto, auto, auto, auto)");
            out.push(Case { of: format!("{k}.load at {i}, lane {j}"), vars: vec![a()], law });
            if k.starts_with('u') {
                let law = format!("simd.load_str_{lanes}(s, {i}, auto, long, {j}, auto, auto)");
                out.push(Case { of: format!("{k}.load_str at {i}, lane {j}"), vars: vec![("s", format!("Str {}", lanes + i))], law });
            }
        }
        for j in 0..n {
            let law = format!("simd.{f}store_is({k_term}, {n}, a, v, {i}, auto, auto, {j}, auto, auto)");
            out.push(Case { of: format!("{k}.store at {i}, element {j}"), vars: vec![a(), v()], law });
        }
    }
    if !float {
        for j in (0..lanes).chain([lanes, 40, 63]) {
            out.push(Case {
                of: format!("{k}.bits, bit {j}"),
                vars: vec![v()],
                law: format!("simd.bits_is({k_term}, v, {j}, auto, auto)"),
            });
        }
    }
    out
}

fn head_and_args(t: &Term) -> (&Term, Vec<&TermRef>) {
    let (mut t, mut args) = (t, Vec::new());
    while let Term::App { fun, arg, .. } = t {
        args.push(arg);
        t = fun;
    }
    args.reverse();
    (t, args)
}

/// A term under the parameters of a function, as a function: the kernel computes closed terms.
fn closed(params: &[Param], t: &TermRef) -> TermRef {
    params
        .iter()
        .rev()
        .fold(t.clone(), |body, p| TermRef::new(Term::Lam { mult: p.mult, name: p.name.clone(), dom: p.ty.clone(), body, span: p.span }))
}

fn opened(mut t: &TermRef) -> &TermRef {
    while let Term::Lam { body, .. } = &**t {
        t = body;
    }
    t
}

const VALUES: &str = r#"
fn mix(n: i64) -> i64 {
  let a = i64.xor(n, i64.shr_u(n, 30)) *% -4658895280553007687;
  let b = i64.xor(a, i64.shr_u(a, 27)) *% -7723592293110705685;
  i64.xor(b, i64.shr_u(b, 31))
}

// Numbers that are likely to be treated wrongly somewhere, and random ones.
fn edge(n: i64) -> i64 {
  let h = mix(n);
  let one = i64.shl(1, i64.and(i64.shr_u(h, 8), 63));
  let k = i64.and(h, 7);
  if k == 0 { one } else if k == 1 { one -% 1 } else if k == 2 { 0 -% one } else if k == 3 { one +% 1 }
  else if k == 4 { i64.and(i64.shr_u(h, 8), 31) } else if k == 5 { -i64.and(i64.shr_u(h, 8), 1) } else { mix(h) }
}

fn float(n: i64) -> f64 {
  let h = mix(n);
  let k = i64.and(h, 15);
  if k == 0 { 0.0 } else if k == 1 { -0.0 } else if k == 2 { 1.0 /. 0.0 } else if k == 3 { -1.0 /. 0.0 }
  else if k == 4 { 0.0 /. 0.0 } else if k == 5 { 5.0e-324 } else if k == 6 { 1.4e-45 } else if k == 7 { 3.5e38 }
  else if k == 8 { 16777217.0 } else if k == 9 { 1.0e-40 } else if k == 10 { f64.from_bits(mix(h)) }
  else if k == 11 { f64.from_i64(edge(h)) } else { f64.from_i64(i64.shr_s(h, 56)) /. 4.0 }
}

fn same(a: f64, b: f64) -> Bool { f64.to_bits(a) == f64.to_bits(b) }

proc string(n: i64, r: i64) -> Str where 0 <= n {
  loop (i: i64 = 0, b: Bytes(n) = Bytes.new(n, 0)) -> Str where 0 <= i {
    if i < n { continue(i + 1, Bytes.set(n, b, i, i64.and(edge(r + i), 255))) } else { break(Bytes.to_str(n, b)) }
  }
}
"#;

/// Functions that make a vector and an array for `k` from a number.
fn makers(k: &str) -> String {
    let (size, lanes) = shape(k);
    let v = vector(k);
    let (num, zero) = if k.starts_with('f') { ("float", "0.0") } else { ("edge", "0") };
    let lane = (0..lanes).fold(format!("{v}.splat({zero})"), |t, i| format!("{v}.with_lane({t}, {i}, {num}(r + {i}))"));
    let n = lanes + 3;
    let (array, of, set, kept) = match (&k[..1], size) {
        ("u", _) => (format!("Bytes({n})"), "Bytes", "", "i64.and(edge(r + i), 255)"),
        ("i", 16) => (format!("I16s({n})"), "I16s", "", "i64.shr_s(edge(r + i), 48)"),
        ("i", 32) => (format!("I32s({n})"), "I32s", "", "i64.shr_s(edge(r + i), 32)"),
        ("i", _) => (format!("Array(i64, {n})"), "Array", "i64, ", "edge(r + i)"),
        ("f", 32) => (format!("F32s({n})"), "F32s", "", "float(r + i)"),
        _ => (format!("Array(f64, {n})"), "Array", "f64, ", "float(r + i)"),
    };
    format!(
        "fn vector.{k}(r: i64) -> {v} {{ {lane} }}
proc array.{k}(r: i64) -> {array} {{
  loop (i: i64 = 0, a: {array} = {of}.new({set}{n}, {zero})) -> {array} where 0 <= i {{
    if i < {n} {{ continue(i + 1, {of}.set({set}{n}, a, i, {kept})) }} else {{ break(a) }}
  }}
}}
fn drop.{k}(a: {array}) -> Unit {{ {of}.drop({set}{n}, a) }}
"
    )
}

/// A target and the options of `vow build`.
type Mode = (&'static str, &'static [&'static str]);

/// What `table`, as the text of `std/laws/simd.vow`, gets wrong, and the program that found it. `None` for a case that
/// its `simd.has` rules out.
fn wrong(table: &str, kinds: &[&str], only: &str, modes: &[Mode]) -> (Vec<String>, String) {
    let dir = TempDir::new("simd-laws");
    // Another table is one of a program, which has names of its own.
    let own = |text: &str| if table == TABLE { text.to_string() } else { with_own_names(text) };
    std::fs::write(dir.path("table.vow"), own(table)).expect("write");
    let cases: Vec<Case> = kinds.iter().flat_map(|k| operations(k).into_iter().chain(memory(k))).filter(|c| c.of.contains(only)).collect();

    // An operation that a type does not have cannot be used in the axiom: `simd.has` computes to `false`.
    let mut has = String::from("import \"./table.vow\";\n");
    let ghosts = |c: &Case| -> String {
        let one = |(x, t): &(&str, String)| match t.strip_prefix("Str ") {
            Some(most) => format!(
                "ghost {x}: Str, ghost long: {} <= Str.len(s) - {}",
                most.parse::<i64>().unwrap() % 16,
                most.parse::<i64>().unwrap() / 16 * 16
            ),
            None => format!("ghost {x}: {t}"),
        };
        c.vars.iter().map(one).collect::<Vec<_>>().join(", ")
    };
    let runs: Vec<Option<String>> = cases
        .iter()
        .map(|c| {
            let (f, rest) = c.law.split_once("run_is(")?;
            let (k, op) = rest.split_once(", ")?;
            Some(format!("{f}has({k})({})", op.rsplit_once(", auto, ")?.0.rsplit_once(", auto, ")?.0))
        })
        .collect();
    for (i, run) in runs.iter().enumerate() {
        if let Some(run) = run {
            writeln!(has, "fn has.n{i}({}) -> Bool {{ {run} }}", ghosts(&cases[i]).replace("ghost ", "")).unwrap();
        }
    }
    let check = |name: &str, text: &str| {
        let file = dir.path(name);
        std::fs::write(&file, own(text)).expect("write");
        let loaded = vow_cli::load::load(s(&file), None, vow_cli::FIRST_USER_FILE).expect("read");
        let checked = vow_cli::check_loaded(vow_cli::new_checker(true, false), &loaded);
        let first: Vec<String> = checked.diags.iter().take(3).map(|d| format!("{d:?}")).collect();
        assert!(checked.diags.is_empty(), "{}", first.join("\n"));
        checked
    };
    let checked = check("has.vow", &has);
    let function = |d: &Decl, prefix: &str| match d {
        Decl::Fn(f) => f.name.strip_prefix(prefix).and_then(|n| n.parse::<usize>().ok()).map(|n| (n, f.clone())),
        _ => None,
    };
    let env = checked.checker.env();
    let absent: BTreeSet<usize> = checked
        .user_decls
        .iter()
        .filter_map(|d| function(d, "has.n"))
        .filter(|(_, f)| pretty(opened(&env.normalize(&closed(&f.params, &f.body))), &[]) != "true")
        .map(|(n, _)| n)
        .collect();

    let mut laws = String::from("import \"./table.vow\";\n");
    for (i, c) in cases.iter().enumerate().filter(|(i, _)| !absent.contains(i)) {
        writeln!(laws, "fn law.n{i}({}) -> Eq(i64, 0, 0) {{ ghost let is = {}; auto }}", ghosts(c), c.law).unwrap();
    }
    let checked = check("laws.vow", &laws);
    let env = checked.checker.env();
    let mut program = format!("import \"std/simd.vow\";\nimport \"std/simd32.vow\";\n{VALUES}");
    INTS.iter().chain(&FLOATS).for_each(|k| program += &makers(k));
    let mut main = String::new();
    let mut tried = 0;
    for (i, f) in checked.user_decls.iter().filter_map(|d| function(d, "law.n")) {
        let Term::Let { ty: Some(ty), .. } = &*f.body else { panic!("law.{i} is {:?}", f.body) };
        let both = env.normalize(&closed(&f.params, ty));
        let Term::Eq { ty, lhs, rhs, .. } = &**opened(&both) else { panic!("law.{i} says {both:?}") };
        let names: Vec<_> = f.params.iter().map(|p| p.name.clone()).collect();
        let show = |t: &Term| pretty(t, &names);
        let mut vars = String::new();
        let mut array = None;
        let kind = cases[i].of.split(['.', ':']).next().unwrap();
        for (at, (x, t)) in cases[i].vars.iter().enumerate() {
            // Some operands are equal.
            let from = format!("r + {}", if at == 0 { 0 } else { 100 * at });
            let from = if at == 0 { from } else { format!("(if i64.and(r, 7168) == 0 {{ r }} else {{ {from} }})") };
            let value = match &**t {
                "i64" => format!("edge({from})"),
                "f64" => format!("float({from})"),
                t if t.starts_with("Str ") => format!("string({}, {from})", &t[4..]),
                t if t.contains("Array(") => {
                    array = Some(x);
                    format!("array.{kind}({from})")
                }
                t => format!("vector.{}({from})", t.rsplit('.').next().unwrap()),
            };
            writeln!(vars, "      let {x} = {value};").unwrap();
        }
        let equal = |a: &str, b: &str| match &*show(ty) {
            "f64" => format!("same({a}, {b})"),
            "Bool" => format!("(if {a} {{ {b} }} else {{ !({b}) }})"),
            _ => format!("{a} == {b}"),
        };
        let (head, args) = head_and_args(lhs);
        let stored = args.iter().position(|a| matches!(head_and_args(a).0, Term::Global { name, .. } if name.ends_with(".store")));
        let body = match (stored, array) {
            // The array that is stored to is used up, so what is expected comes first.
            (Some(at), _) => {
                let shown: Vec<String> = args.iter().enumerate().map(|(k, a)| if k == at { "got".into() } else { show(a) }).collect();
                let got = format!("{}({})", show(head), shown.join(", "));
                format!(
                    "      let want = {};\n      let got = {};\n      let ok = {};\n      drop.{kind}(got);\n",
                    show(rhs),
                    show(args[at]),
                    equal(&got, "want")
                )
            }
            (None, Some(a)) => format!("      let ok = {};\n      drop.{kind}({a});\n", equal(&show(lhs), &show(rhs))),
            _ if vars.contains("string(") => {
                let ghosts = ghosts(&cases[i]);
                let long = ghosts.split_once("long: ").unwrap().1;
                format!(
                    "      let ok = if {long} with long {{ {} }} else {{ false }};\n      Str.drop(s);\n",
                    equal(&show(lhs), &show(rhs))
                )
            }
            _ => format!("      let ok = {};\n", equal(&show(lhs), &show(rhs))),
        };
        write!(program, "proc case.n{i}() -> Unit {{\n  loop (n: i64 = 0) -> Unit {{\n    if n < 150 {{\n      let r = n * 1024 + {i} * 1048576;\n{vars}{body}      if ok {{ continue(n + 1) }} else {{ print_line({i}); break(Unit.unit) }}\n    }} else {{ break(Unit.unit) }}\n  }}\n}}\n").unwrap();
        writeln!(main, "  case.n{i}();").unwrap();
        tried += 1;
    }
    write!(program, "proc main() {{\n{main}  print_line({tried})\n}}\n").unwrap();
    let program = own(&program);
    // In a law `+` wraps around, and here it is computed.
    std::fs::write(dir.path("vow.pkg"), "package laws\nversion 0.1.0\noverflow wrap\n").expect("write");
    let file = dir.path("program.vow");
    std::fs::write(&file, &program).expect("write");
    if let Some(keep) = std::env::var_os("KEEP_SIMD_LAWS") {
        std::fs::copy(&file, keep).expect("copy");
    }
    // Each way to build it is another implementation: with and without the instructions, with and without the optimiser.
    let run = |mode: &Mode| -> Vec<String> {
        let (target, more) = mode;
        let exe = dir.path(&format!("program-{target}{}", more.concat()));
        let built = vow(&[&["build", s(&file), "--target", target, "-o", s(&exe)][..], more].concat());
        let most: String = built.stderr.chars().take(3000).collect();
        assert_eq!(built.status, Some(0), "{mode:?}: {most}");
        let mut command = if *target == "wasm" { in_engine(engines()[0], &exe) } else { Command::new(&exe) };
        let out = run_cmd(&mut command, Duration::from_secs(300));
        assert_eq!(out.status, Some(0), "{mode:?}: {}", out.stderr);
        let mut lines: Vec<&str> = out.stdout.lines().collect();
        assert_eq!(lines.pop(), Some(&*tried.to_string()), "{mode:?}: {}", out.stdout);
        lines.iter().map(|l| format!("{}{}", cases[l.parse::<usize>().expect("a number")].of, more.concat())).collect()
    };
    let found = std::thread::scope(|scope| {
        // One thread for each target.
        let threads: Vec<_> = modes.chunks(3).map(|part| scope.spawn(|| part.iter().flat_map(&run).collect::<Vec<_>>())).collect();
        threads.into_iter().flat_map(|t| t.join().expect("a mode")).collect()
    });
    (found, program)
}

/// The type under which the function `name` is tried: that of its result, or its own.
fn result_of(name: &str) -> String {
    let mut parts = name.split('.').skip(1);
    let (k, f) = (parts.next().expect("a type"), parts.next().expect("a function"));
    let (size, lanes) = shape(k);
    let known = match f {
        "lo" | "hi" => return format!("{}{size}x{}", &k[..1], lanes / 2),
        "eq" | "lt" | "le" if k.starts_with('f') => like(k, "i", size, wide(k)),
        _ => return k.to_string(),
    };
    known.rsplit('.').next().expect("a type").to_string()
}

/// Nothing is wrong for `kinds`, and every function of theirs was run.
fn holds(kinds: &[&str]) {
    let modes: Vec<Mode> = [native(), "wasm"].into_iter().flat_map(|t| [(t, &[][..]), (t, &["--no-simd"]), (t, &["--no-opt"])]).collect();
    let (found, program) = wrong(TABLE, kinds, "", &modes);
    assert!(found.is_empty(), "{}", found.join("\n"));
    let cases = &program[program.find("proc case.").expect("cases")..];
    let mut functions = 0;
    for file in [include_str!("../../../std/simd.vow"), include_str!("../../../std/simd32.vow")] {
        for name in file.lines().filter_map(|l| l.strip_prefix("builtin fn ")?.split('(').next()) {
            if kinds.contains(&&*result_of(name)) {
                assert!(cases.contains(&format!("{name}(")), "`{name}` was not run");
                functions += 1;
            }
        }
    }
    assert!(functions >= 18 * kinds.len(), "{functions} functions");
}

#[test]
fn the_axioms_hold_for_16_bytes_of_integers() {
    holds(&INTS[..4]);
}

#[test]
fn the_axioms_hold_for_32_bytes_of_integers() {
    holds(&INTS[4..]);
}

#[test]
fn the_axioms_hold_for_floats() {
    holds(&FLOATS);
}

/// `text` with other names for all that `std/laws/simd.vow` declares.
fn with_own_names(text: &str) -> String {
    let of_name = |c: char| c.is_ascii_alphanumeric() || c == '_' || c == '.';
    let own = |word: &str| match vow_cli::library_names::module_of(word) {
        Some("laws/simd.vow") => format!("own_{word}"),
        _ => word.to_string(),
    };
    let (mut out, mut rest) = (String::new(), text);
    while !rest.is_empty() {
        let (word, after) = rest.split_at(rest.find(|c| !of_name(c)).unwrap_or(rest.len()));
        out += &own(word);
        let (other, after) = after.split_at(after.find(of_name).unwrap_or(after.len()));
        out += other;
        rest = after;
    }
    out
}

/// The text of the declaration `name` of the table with `bad` for `right`, however the lines are broken.
fn with_wrong(name: &str, right: &str, bad: &str) -> String {
    let at = TABLE.find(&format!("\n{name}")).unwrap_or_else(|| panic!("no `{name}`"));
    let end = at + 1 + TABLE[at + 1..].find("\n\n").expect("an end");
    let text = TABLE[at..end].split_whitespace().collect::<Vec<_>>().join(" ").replace("( ", "(").replace(" )", ")");
    assert_eq!(text.matches(right).count(), 1, "`{right}` is not in `{text}` once");
    // The theorems are proved from the right one.
    let theorems = TABLE.find("// ----- Masks -----").expect("the theorems");
    format!("{}\n{}{}", &TABLE[..at], text.replace(right, bad), &TABLE[end..theorems])
}

/// The comparison above finds axioms and entries of the table that are nearly right.
#[test]
fn wrong_axioms_are_found() {
    let wrongs = [
        ("fn simd.low(", "i64.and(x, 255)", "i64.and(x, 127)", "u8x16", "splat"),
        ("fn simd.nearest(", "{ -32768 }", "{ -32767 }", "i16x8", "sat"),
        ("fn simd.top(", "127 < x", "128 < x", "u8x16", "bits"),
        ("fn simd.one(", "i64.shr_s(x,", "i64.shr_u(x,", "i32x4", "shr_s"),
        ("fn simd.two(", "min => if x < y { x } else { y }", "min => if x < y { y } else { x }", "i16x8", "min"),
        ("fn simd.float_two(", "min => f64.min(x, y)", "min => if x <. y { x } else { y }", "f64x2", "min"),
        ("fn simd.float_two(", "mul => simd.rounded(k, x *. y)", "mul => x *. y", "f32x4", "mul"),
        ("fn simd.says(", "< 16 {", "< 17 {", "u8x32", "shuffle"),
        // Each 16 bytes are for themselves.
        ("fn simd.says(", "i64.and(i, -16) + simd.at(k)(at, i)", "simd.at(k)(at, i)", "u8x32", "shuffle"),
        ("fn simd.from_lane(", "i64.shl(i64.shr_u(i, b), b - 1)", "0", "u8x32", "narrow"),
        ("fn simd.widen_from(", "if hi {", "if !hi {", "i16x8", "widen"),
        ("axiom simd.load_is:", "simd.element(k, n, i + j, lo3, hi3)", "simd.element(k, n, j, lo2, auto)", "i32x4", "load"),
        ("axiom simd.store_is:", "j < i + simd.lanes(k)", "j <= i + simd.lanes(k)", "i64x2", "store"),
        ("axiom simd.bits_is:", "!simd.top(", "simd.top(", "i32x4", "bits"),
    ];
    std::thread::scope(|scope| {
        for part in wrongs.chunks(wrongs.len().div_ceil(2)) {
            scope.spawn(move || {
                for (name, right, bad, kind, only) in part {
                    let (found, _) = wrong(&with_wrong(name, right, bad), &[kind], only, &[(native(), &[])]);
                    assert!(!found.is_empty(), "`{name}` with `{bad}` was not found");
                }
            });
        }
    });
}
