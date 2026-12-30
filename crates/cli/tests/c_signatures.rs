//! Functions of C with random parameters and results, called from Vow, and procs of the same kinds called from C. The C compiler of the
//! system makes the C side, so each value has to be where its convention says. On Linux the programs for Windows run too (`common/c.rs`).

mod common;
use common::*;

use std::time::Duration;

/// Numbers that look random, the same in every run.
struct Random(u64);

impl Random {
    fn below(&mut self, n: u64) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 >> 11) % n
    }
}

/// The type of C, that of a declaration in Vow, and its size in bits.
const NUMBERS: [(&str, &str, u32); 11] = [
    ("signed char", "c.schar", 8),
    ("unsigned char", "c.uchar", 8),
    ("short", "c.short", 16),
    ("unsigned short", "c.ushort", 16),
    ("int", "c.int", 32),
    ("unsigned", "c.uint", 32),
    ("long", "c.long", 32),
    ("unsigned long", "c.ulong", 32),
    ("long long", "i64", 64),
    ("float", "c.float", 0),
    ("double", "c.double", 0),
];

enum Type {
    Number(usize),
    /// Its number, and its fields.
    Struct(usize, Vec<Type>),
}

/// A value: whole numbers, also for the floats, and the fields of a struct in order.
enum Value {
    Number(i64),
    Struct(Vec<Value>),
}

impl Type {
    fn c(&self) -> String {
        match self {
            Type::Number(k) => NUMBERS[*k].0.to_string(),
            Type::Struct(k, _) => format!("S{k}"),
        }
    }

    fn vow(&self) -> String {
        match self {
            Type::Number(k) => NUMBERS[*k].1.to_string(),
            Type::Struct(k, _) => format!("t.S{k}"),
        }
    }

    /// The type inside of the program.
    fn inside(&self) -> String {
        match self {
            Type::Number(k) if NUMBERS[*k].2 == 0 => "f64".to_string(),
            Type::Number(_) => "i64".to_string(),
            Type::Struct(..) => self.vow(),
        }
    }

    fn value(&self, r: &mut Random) -> Value {
        match self {
            Type::Number(k) => {
                let (c, _, bits) = NUMBERS[*k];
                let unsigned = c.starts_with("unsigned");
                Value::Number(match bits {
                    // Exact in a `float`.
                    0 => r.below(1 << 20) as i64 - (1 << 19),
                    _ => {
                        let n = r.below(1 << 52) as i64 & ((1i64 << (bits - 1).min(50)) - 1);
                        if unsigned {
                            n * 2 + 1
                        } else {
                            n - r.below(2) as i64 * (1i64 << (bits - 1).min(50))
                        }
                    }
                })
            }
            Type::Struct(_, fields) => Value::Struct(fields.iter().map(|f| f.value(r)).collect()),
        }
    }

    fn literal(&self, v: &Value, vow: bool) -> String {
        match (self, v) {
            (Type::Number(k), Value::Number(n)) if NUMBERS[*k].2 == 0 => format!("{n}.0"),
            (Type::Number(k), Value::Number(n)) if !vow && NUMBERS[*k].2 == 64 => format!("{n}LL"),
            (Type::Number(_), Value::Number(n)) => n.to_string(),
            (Type::Struct(k, fields), Value::Struct(all)) => {
                let inner: Vec<_> = fields.iter().zip(all).map(|(f, v)| f.literal(v, vow)).collect();
                if vow {
                    format!("t.S{k}.s{k}({})", inner.join(", "))
                } else {
                    format!("(S{k}){{{}}}", inner.join(", "))
                }
            }
            _ => unreachable!("a value of its type"),
        }
    }

    /// The expressions of all numbers in `at`.
    fn leaves(&self, at: &str, out: &mut Vec<(String, bool)>) {
        match self {
            Type::Number(k) => out.push((at.to_string(), NUMBERS[*k].2 == 0)),
            Type::Struct(_, fields) => fields.iter().enumerate().for_each(|(i, f)| f.leaves(&format!("{at}.f{i}"), out)),
        }
    }
}

fn numbers(v: &Value, out: &mut Vec<i64>) {
    match v {
        Value::Number(n) => out.push(*n),
        Value::Struct(all) => all.iter().for_each(|v| numbers(v, out)),
    }
}

/// `seen` of C and of Vow: every number that arrives changes it, by its place, too.
fn seen(values: &[Value]) -> i64 {
    let mut all = Vec::new();
    values.iter().for_each(|v| numbers(v, &mut all));
    all.iter().fold(7, |h, n| (h * 31 + n.rem_euclid(1_000_003)) % 1_000_003)
}

fn mixed(types: &[Type]) -> Vec<(String, bool)> {
    let mut out = Vec::new();
    types.iter().enumerate().for_each(|(i, t)| t.leaves(&format!("a{i}"), &mut out));
    out
}

/// One library and one program with `count` signatures, and what the program prints.
fn case(seed: u64, count: usize) -> (String, String, String) {
    let r = &mut Random(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15).wrapping_add(1));
    let mut c = String::from("static long long seen;\nstatic void see(long long n) { n %= 1000003; if (n < 0) n += 1000003; seen = (seen * 31 + n) % 1000003; }\nlong long told(void) { return seen; }\n");
    let mut vow = String::from("import \"std/float.vow\";\nextern \"C\" proc t.told() -> i64 = \"test\" \"told\";\nfn see(h: i64, n: i64) -> i64 {\n  let n = i64.rem(n, 1000003);\n  i64.rem(i64.add(i64.mul(h, 31), if n < 0 { i64.add(n, 1000003) } else { n }), 1000003)\n}\n");
    let (mut main, mut expected) = (String::new(), String::new());
    let mut structs = 0;
    for k in 0..count {
        let mut any = |r: &mut Random, c: &mut String, vow: &mut String| {
            if r.below(5) < 3 {
                return Type::Number(r.below(11) as usize);
            }
            let mut make = |r: &mut Random, inner: Option<Type>| {
                // Few kinds of fields in most: then structs of 3, 4 or 8 bytes and of floats alone come up often.
                let (kinds, first) = (1 + r.below(3), r.below(11));
                let mut fields: Vec<Type> =
                    (0..1 + r.below(4)).map(|_| Type::Number(((first + r.below(kinds) * 4) % 11) as usize)).collect();
                if let Some(t) = inner {
                    fields.insert(r.below(fields.len() as u64 + 1) as usize, t);
                }
                let n = structs;
                structs += 1;
                let list = |sep: &str, f: &dyn Fn(usize, &Type) -> String| {
                    fields.iter().enumerate().map(|(i, t)| f(i, t)).collect::<Vec<_>>().join(sep)
                };
                *c += &format!("typedef struct {{ {}; }} S{n};\n", list("; ", &|i, t| format!("{} f{i}", t.c())));
                *vow += &format!("extern \"C\" type t.S{n} {{ s{n}({}) }}\n", list(", ", &|i, t| format!("f{i}: {}", t.vow())));
                Type::Struct(n, fields)
            };
            let inner = if r.below(3) == 0 { Some(make(r, None)) } else { None };
            make(r, inner)
        };
        let types: Vec<Type> = (0..1 + r.below(9)).map(|_| any(r, &mut c, &mut vow)).collect();
        let result = any(r, &mut c, &mut vow);
        let names = |f: &dyn Fn(usize, &Type) -> String| types.iter().enumerate().map(|(i, t)| f(i, t)).collect::<Vec<_>>().join(", ");
        let mut leaves = Vec::new();
        result.leaves("r", &mut leaves);
        let show = leaves
            .iter()
            .map(|(at, float)| if *float { format!("{{f64.to_i64({at})}}") } else { format!("{{{at}}}") })
            .collect::<Vec<_>>()
            .join(" ");

        // From Vow to C.
        let (given, back) = (types.iter().map(|t| t.value(r)).collect::<Vec<_>>(), result.value(r));
        let (params, args) = (names(&|i, t| format!("{} a{i}", t.c())), names(&|i, t| t.literal(&given[i], true)));
        let sees: String = mixed(&types).iter().map(|(at, _)| format!("see((long long){at}); ")).collect();
        let back_in_c = if let Type::Struct(n, _) = &result {
            format!("S{n} r = {}; return r;", &result.literal(&back, false)[format!("(S{n})").len()..])
        } else {
            format!("return {};", result.literal(&back, false))
        };
        c += &format!("{} f{k}({params}) {{ seen = 7; {sees}{back_in_c} }}\n", result.c());
        vow += &format!(
            "extern \"C\" proc t.f{k}({}) -> {} = \"test\" \"f{k}\";\n",
            names(&|i, t| format!("a{i}: {}", t.vow())),
            result.vow()
        );
        vow += &format!("proc go{k}() {{\n  let r = t.f{k}({args});\n  print_line($\"{k} {{t.told()}} {show}\");\n}}\n");
        let mut all = Vec::new();
        numbers(&back, &mut all);
        let line = |all: &[i64]| all.iter().map(i64::to_string).collect::<Vec<_>>().join(" ");
        expected += &format!("{k} {} {}\n", seen(&given), line(&all));

        // From C to Vow, and back: a number, since a proc for C gives no struct.
        let result = Type::Number(r.below(11) as usize);
        let show = if matches!(&result, Type::Number(k) if NUMBERS[*k].2 == 0) { "{f64.to_i64(r)}" } else { "{r}" };
        let (given, back) = (types.iter().map(|t| t.value(r)).collect::<Vec<_>>(), result.value(r));
        let args = names(&|i, t| t.literal(&given[i], false));
        c += &format!("{} g{k}({} (*f)({params})) {{ return f({args}); }}\n", result.c(), result.c());
        vow += &format!(
            "extern \"C\" proc t.g{k}(f: proc({}) -> {}) -> {} = \"test\" \"g{k}\";\n",
            names(&|i, t| format!("a{i}: {}", t.vow())),
            result.vow(),
            result.vow()
        );
        let hash = mixed(&types).iter().fold("7".to_string(), |h, (at, float)| {
            if *float {
                format!("see({h}, f64.to_i64({at}))")
            } else {
                format!("see({h}, {at})")
            }
        });
        vow += &format!(
            "proc hear{k}({}) -> {} {{\n  print_line({hash});\n  {}\n}}\nproc back{k}() {{\n  let r = t.g{k}(hear{k});\n  print_line($\"{show}\");\n}}\n",
            names(&|i, t| format!("a{i}: {}", t.inside())),
            result.inside(),
            result.literal(&back, true)
        );
        main += &format!("  go{k}();\n  back{k}();\n");
        let mut all = Vec::new();
        numbers(&back, &mut all);
        expected += &format!("{}\n{}\n", seen(&given), line(&all));
    }
    (c, format!("{vow}proc main() {{\n{main}}}\n"), expected)
}

fn check(seed: u64) {
    let dir = TempDir::new("signatures");
    let (source, src, expected) = case(seed, 60);
    std::fs::write(dir.path("test.c"), source).expect("write");
    std::fs::write(dir.path("p.vow"), src).expect("write");
    // Without optimisation C keeps all in memory, and with it in registers.
    let line = c::library(&dir.0, "test", &dir.path("test.c"), &[if seed.is_multiple_of(2) { "-O0" } else { "-O2" }, "-w"]);
    std::fs::write(dir.path("vow.pkg"), format!("package t\nversion 0.1.0\nffi\n{line}")).expect("write");
    for target in c::targets() {
        let exe = dir.path(&format!("p-{target}"));
        let options: &[&str] = if seed.is_multiple_of(3) { &["--no-opt"] } else { &[] };
        let out = vow(&[&["build", "--target", target, "-o", s(&exe), s(&dir.path("p.vow"))], options].concat());
        assert_eq!(out.status, Some(0), "{target} {seed}: {}{}", out.stdout, out.stderr);
        let out = run_cmd(&mut c::command(target, &exe), Duration::from_secs(60));
        let wrong = out.stdout.lines().zip(expected.lines()).enumerate().find(|(_, (a, b))| a != b);
        assert!((out.status, &out.stdout) == (Some(0), &expected), "{target} {seed}: {:?} {wrong:?} {}", out.status, out.stderr);
    }
}

#[test]
fn random_signatures() {
    (1..=4).for_each(check);
}

#[test]
fn more_random_signatures() {
    (5..=8).for_each(check);
}
