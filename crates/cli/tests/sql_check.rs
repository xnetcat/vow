//! The check of queries, std/query.vow: what it says of lists of queries, and random queries that it accepts, which then have to run and
//! to give what it says, with the SQLite of the library and with the C library's.
//!
//! The check is evaluated here by the kernel, as it is when a program is compiled. A program cannot run it: its values are recursive and
//! not linear.

use std::path::PathBuf;
use std::rc::Rc;

use vow_core::{Span, Term, TermRef};

/// `good`, with the types of the columns, or what the message says.
const ASK: &str = r#"import "std/query.vow";

fn kinds(outs: query.Outs, rest: said.Text) -> said.Text {
  match outs {
    nil => rest,
    out(name, sums, kind, table, bit, main, more) => kinds(more, said.Text.text(" ", said.Text.number(kind, rest))),
  }
}

fn answer(post: Bool, told: query.Told, ref q: Str, given: query.Kinds, ref columns: Str) -> said.Text {
  let v = query.verdict(post, told, q, given, columns);
  if !query.is_good(v) {
    query.told(v)
  } else {
    match told {
      bad(word, from, why) => said.Text.end,
      told(tables) => {
        let e = query.Env.env(post, tables, given);
        match query.steps(e, query.million(), query.begin(e, query.pieces(q, post).all)) {
          st(i, kind, seen, outs, sc, todo) => said.Text.end,
          over(v, outs) => said.Text.text("good", kinds(outs, said.Text.end)),
        }
      },
    }
  }
}
"#;

fn global(name: &str) -> TermRef {
    Rc::new(Term::Global { name: name.into(), span: Span::NONE })
}

fn call(f: &str, args: &[TermRef]) -> TermRef {
    args.iter().fold(global(f), |f, a| Rc::new(Term::App { fun: f, arg: a.clone(), span: Span::NONE }))
}

fn int(value: i64) -> TermRef {
    Rc::new(Term::Int { value, span: Span::NONE })
}

fn text(s: &str) -> TermRef {
    Rc::new(Term::Str { bytes: s.as_bytes().into(), span: Span::NONE })
}

/// A constructor with its fields.
fn parts(mut t: &TermRef) -> (String, Vec<&TermRef>) {
    let mut args = Vec::new();
    while let Term::App { fun, arg, .. } = &**t {
        args.push(arg);
        t = fun;
    }
    args.reverse();
    match &**t {
        Term::Global { name, .. } => (name.to_string(), args),
        other => panic!("no constructor: {other:?}"),
    }
}

fn number(t: &TermRef) -> i64 {
    match &**t {
        Term::Int { value, .. } => *value,
        other => panic!("no number: {other:?}"),
    }
}

struct Check {
    checked: vow_cli::Checked,
    post: bool,
    told: TermRef,
}

impl Check {
    fn new() -> Check {
        let checked = vow_cli::check_program(vow_cli::new_checker(true, false), "ask.vow", ASK);
        assert!(checked.ok(), "{:?}", checked.diags);
        Check { checked, post: false, told: call("query.Told.told", &[global("query.Tables.nil")]) }
    }

    fn truth(b: bool) -> TermRef {
        global(if b { "Bool.true" } else { "Bool.false" })
    }

    /// Reads a schema, which the questions after this are about.
    fn schema(&mut self, s: &str, post: bool) {
        self.post = post;
        self.told = self.checked.checker.env().normalize(&call("query.read", &[text(s), Check::truth(post)]));
        assert!(["query.Told.told", "query.Told.bad"].contains(&&*parts(&self.told).0), "{s}");
    }

    /// What the check says of `q`, whose parameters have the types `given`.
    fn ask(&self, q: &str, given: &[i64], columns: &str) -> Result<Vec<i64>, String> {
        let kinds = given.iter().fold(global("query.Kinds.nil"), |k, n| call("query.Kinds.and", &[int(*n), k]));
        let term = call("answer", &[Check::truth(self.post), self.told.clone(), text(q), kinds, text(columns)]);
        let answer = self.checked.checker.env().normalize(&term);
        let (mut left, mut out) = (&answer, String::new());
        loop {
            let (piece, fields) = parts(left);
            left = match (&*piece, &fields[..]) {
                ("said.Text.end", []) => break,
                ("said.Text.text", [s, rest]) => {
                    let Term::Str { bytes, .. } = &***s else { panic!("{q}: no text") };
                    out.push_str(std::str::from_utf8(bytes).expect("text"));
                    rest
                }
                ("said.Text.number", [n, rest]) => {
                    out.push_str(&number(n).to_string());
                    rest
                }
                ("said.Text.letters", [n, rest]) => {
                    out.extend(number(n).to_be_bytes().iter().filter(|b| **b != 0).map(|b| *b as char));
                    rest
                }
                ("said.Text.quote", [which, from, to, rest]) => {
                    let of = if number(which) == 1 { q } else { columns };
                    out.push_str(of[number(from) as usize..number(to) as usize].trim_end());
                    rest
                }
                ("said.Text.at", [_, _, _, rest]) => rest,
                _ => panic!("{q}: {piece}"),
            };
        }
        match out.strip_prefix("good") {
            Some(kinds) => Ok(kinds.split_whitespace().map(|n| n.parse().expect("a type")).collect()),
            None => Err(out),
        }
    }
}

/// The name of a type for the lists.
fn kind(k: i64) -> String {
    let name = ["any", "int", "real", "text", "blob", "null", "bool", "exact", "big", "time", "uuid", "json", "other"]
        .get((k & 15) as usize)
        .unwrap_or(&"?");
    format!("{name}{}{}", if k & 16 != 0 { "?" } else { "" }, if k & 96 != 0 { "~" } else { "" })
}

/// `i5`, `r2.5`, `tabc`, `b1`, `xff`: with a capital letter it may be null.
fn given(v: &str) -> i64 {
    let c = v.chars().next().unwrap_or('i');
    let base = match c.to_ascii_lowercase() {
        'i' => 1,
        'r' => 2,
        't' => 3,
        'x' => 4,
        _ => 6,
    };
    base + if c.is_ascii_uppercase() { 16 } else { 0 }
}

fn file(name: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/db/check").join(name)
}

/// Each query of `NAME.txt` with what the check says of it is in `NAME.out`. With `VOW_BLESS=1` the test writes that file.
fn answers_of(name: &str) {
    let list = std::fs::read_to_string(file(&format!("{name}.txt"))).expect("the list");
    let mut check = Check::new();
    let mut out = String::new();
    for line in list.lines().filter(|l| !l.is_empty()) {
        let (what, rest) = line.split_once('\t').expect("a tab");
        let mut fields = rest.split('\t');
        let q = fields.next().unwrap_or("");
        match what {
            "L" | "P" => {
                check.schema(q, what == "P");
                let (told, fields) = parts(&check.told);
                if told == "query.Told.bad" {
                    out.push_str(&format!("{q}\n    schema: {} {}\n", number(fields[1]), number(fields[2])));
                }
            }
            "X" => {}
            _ => {
                let given: Vec<i64> = fields.map(given).collect();
                let says = match check.ask(q, &given, "") {
                    Ok(kinds) => format!("good{}", kinds.into_iter().map(|k| format!(" {}", kind(k))).collect::<String>()),
                    Err(why) => why,
                };
                out.push_str(&format!("{q}\n    {says}\n"));
            }
        }
    }
    let path = file(&format!("{name}.out"));
    if std::env::var_os("VOW_BLESS").is_some() {
        std::fs::write(&path, &out).expect("write");
    }
    let want = std::fs::read_to_string(&path).unwrap_or_default();
    for (got, want) in out.split("\n    ").zip(want.split("\n    ")) {
        assert_eq!(got, want, "{}", path.display());
    }
    assert_eq!(out, want, "{}", path.display());
}

#[test]
fn queries_for_sqlite() {
    answers_of("sqlite");
}

#[test]
fn queries_for_postgres() {
    answers_of("postgres");
}
