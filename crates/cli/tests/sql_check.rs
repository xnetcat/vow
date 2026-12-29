//! The check of queries, std/query.vow: what it says of lists of queries, and random queries that it accepts, which then have to run and
//! to give what it says, with the SQLite of the library and with the C library's.
//!
//! The check is evaluated here by the kernel, as it is when a program is compiled. A program cannot run it: its values are recursive and
//! not linear.

mod outside;
#[path = "db/random.rs"]
mod random;

use outside::{program, run, Dir, Target};
use random::{Rng, Writer};
use std::collections::HashMap;
use std::path::PathBuf;
use std::process::Command;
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
        match query.steps(e, query.rounds(), query.begin(e, query.pieces(q, post).all)) {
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
    let name = ["any", "int", "real", "text", "blob", "null", "bool", "exact", "big", "time", "uuid", "json", "other", "span", "list"]
        .get((k & 15) as usize)
        .unwrap_or(&"?");
    format!("{name}{}{}", if k & 16 != 0 { "?" } else { "" }, if k & 96 != 0 { "~" } else { "" })
}

/// `i5`, `r2.5`, `tabc`, `b1`, `xff`: with a capital letter it may be null. `[i{1,2}`: a list of whole numbers.
fn given(v: &str) -> i64 {
    if let Some(one) = v.strip_prefix('[') {
        return 256 + given(one);
    }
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
                // The types of the values, and behind `=` a row type.
                let (columns, values): (Vec<&str>, Vec<&str>) = fields.partition(|f| f.starts_with('='));
                let columns = columns.first().map_or("", |c| &c[1..]);
                let given: Vec<i64> = values.into_iter().map(given).collect();
                let says = match check.ask(q, &given, columns) {
                    Ok(kinds) => format!("good{}", kinds.into_iter().map(|k| format!(" {}", kind(k))).collect::<String>()),
                    Err(why) => why,
                };
                let row = if columns.is_empty() { String::new() } else { format!(" => {columns}") };
                out.push_str(&format!("{q}{row}\n    {says}\n"));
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

/// The queries of a shop, with those that are wrong on purpose.
#[test]
fn queries_of_a_shop() {
    answers_of("shop_sqlite");
    answers_of("shop_postgres");
}

/// `vow check` of a file whose calls are wrong says what its list `.out` has.
fn says_of_calls(name: &str) {
    let vow = env!("CARGO_BIN_EXE_vow");
    let (source, list) = (format!("{name}.vow"), file(&format!("{name}.out")));
    let ran = run(Command::new(vow).args(["check", "--no-cache", &source]).current_dir(file("")), b"");
    assert_eq!(ran.status, Some(1), "{}", ran.lossy());
    let out = format!("{}{}", ran.lossy(), String::from_utf8_lossy(&ran.stderr));
    if std::env::var_os("VOW_BLESS").is_some() {
        std::fs::write(&list, &out).expect("write");
    }
    assert_eq!(out, std::fs::read_to_string(list).unwrap_or_default());
    // With a cache a program is checked file by file, and what was checked is known the next time. The places are the same.
    let dir = Dir::new(name);
    std::fs::copy(file(&source), dir.0.join(&source)).expect("copied");
    for time in 1..=2 {
        let cache = dir.0.join("cache");
        let ran = run(Command::new(vow).args(["check", &source]).env("VOW_CACHE_DIR", cache).current_dir(&dir.0), b"");
        assert_eq!(format!("{}{}", ran.lossy(), String::from_utf8_lossy(&ran.stderr)), out, "run {time} with a cache");
    }
}

#[test]
fn wrong_calls_say_what_is_wrong() {
    says_of_calls("calls");
}

/// And where: in the literal of the argument, however it is written, and never in the same text elsewhere.
#[test]
fn wrong_calls_say_where() {
    says_of_calls("places");
}

/// A name that is known and computed has no literal, also when another file has a name like it for the same text.
#[test]
fn a_name_of_another_file_is_not_pointed_at() {
    let dir = Dir::new("names");
    let query = "select id, nme from t";
    std::fs::write(dir.0.join("other.vow"), format!("const q: Str = \"{query}\";\nconst far: Str = \"{query}\";\n")).expect("written");
    let main = format!(
        "import \"std/query.vow\";\nimport \"other.vow\";
fn shop() -> query.Schema {{ query.sqlite(\"create table t(id integer primary key, nm text)\") }}
fn own(n: i64) -> Str {{ if n == 0 {{ \"{query}\" }} else {{ \"\" }} }}
proc a(ref c: sql.Conn) -> sql.Answer {{ let q = own(0); let r = query.run(c, shop(), q, query.none()); Str.drop(q); r }}
proc b(ref c: sql.Conn) -> sql.Answer {{ query.run(c, shop(), far, query.none()) }}
proc main() -> i64 {{ 0 }}\n"
    );
    std::fs::write(dir.0.join("main.vow"), &main).expect("written");
    let ran = run(Command::new(env!("CARGO_BIN_EXE_vow")).args(["check", "--no-cache", "main.vow"]).current_dir(&dir.0), b"");
    let out = format!("{}{}", ran.lossy(), String::from_utf8_lossy(&ran.stderr));
    let places: Vec<&str> = out.lines().filter(|l| l.contains("error[E2035]")).filter_map(|l| l.split(": error").next()).collect();
    assert_eq!(places, ["main.vow:5:86", "other.vow:2:30"], "{out}");
}

/// The words that std/query/words.vow knows have numbers, which stand in its texts and once more as constants. A word has one number, and
/// each constant is that of its word.
#[test]
fn the_words_of_the_query_check() {
    let source = std::fs::read_to_string(concat!(env!("CARGO_MANIFEST_DIR"), "/../../std/query/words.vow")).expect("the words");
    let (mut words, mut lists, mut constants) = (HashMap::new(), 0, 0);
    for list in source.lines().filter_map(|l| l.strip_prefix("const query.")?.split_once(": Str = \"")?.1.strip_suffix("\";")) {
        let Some(list) = list.strip_suffix(' ') else { continue };
        lists += 1;
        let all: Vec<&str> = list.split(' ').collect();
        for pair in all.chunks(2) {
            let [word, code] = pair else { panic!("{pair:?}") };
            let code: i64 = code.parse().unwrap_or_else(|_| panic!("{pair:?}"));
            // 0: a word that is only no name.
            let before = words.insert(*word, code).unwrap_or(code);
            assert_eq!(before, code, "{word}");
        }
    }
    assert_eq!((lists, words.len() > 190), (4, true), "{}", words.len());
    let (_, grammar) = source.split_once("// The codes of the words that the grammar is made of.").expect("the constants");
    let (grammar, _) = grammar.split_once("\nfn ").expect("a function behind them");
    for (name, code) in grammar.lines().filter_map(|l| l.strip_prefix("const query.")?.strip_suffix(';')?.split_once(": i64 = ")) {
        let word = match name {
            "IS_NULL" => "null".into(),
            "NULLS_WORD" => "nulls".into(),
            "ANY_OF" => "any".into(),
            "SKIP_WORD" => "skip".into(),
            _ => name.to_lowercase(),
        };
        assert_eq!(words.get(&*word), code.parse().ok().as_ref(), "query.{name}");
        constants += 1;
    }
    assert!(constants > 75, "{constants}");
    // The classes of the bytes.
    let class = source.split_once("const query.CLASS: Str = \"").and_then(|(_, s)| s.split_once('"')).expect("the classes").0;
    let class_of = |b: u8| match b {
        b'\t' | b'\n' | 12 | b'\r' | b' ' => 'w',
        b'0'..=b'9' => 'd',
        b'a'..=b'z' | b'A'..=b'Z' | b'_' => 'a',
        b'"' | b'\'' | b'[' | b'`' | b'?' => 'q',
        _ if class.as_bytes()[usize::from(b)] == b's' => 's',
        _ => 'x',
    };
    assert_eq!(class, (0..128).map(class_of).collect::<String>());
}

/// A schema of 100 tables and queries of 2,000 bytes stay far below the limit of both checkers, and a fault at the end of such a query is
/// found where it stands.
#[test]
fn a_large_schema_and_long_queries() {
    let mut text = String::from("import \"std/query.vow\";\nconst SHOP: Str = \"\"\"\n");
    for t in 0..100 {
        text += &format!(
            "create table customers{t}(id integer primary key, email text not null unique, name text, balance real not null default 0,\n  \
             created_at integer not null, country_code text not null default 'pl', parent_id integer references customers{}(id));\n",
            t.max(1) - 1
        );
    }
    text += "\"\"\";\nfn shop() -> query.Schema { query.sqlite(SHOP) }\n";
    let last = ["c.name", "c.name", "c.nam"];
    for (q, last) in last.iter().enumerate() {
        let mut ask = format!(
            "select c.id, sum(o.balance) as total from customers{} c join customers99 o on o.parent_id = c.id where c.id > ?",
            q * 30
        );
        for n in 0..23 {
            ask += &format!(" and (c.country_code = 'x{n}' or lower(o.email) like 'abc%' and o.balance * 2 > 1.5)");
        }
        text += &format!(
            "proc q{q}(ref c: sql.Conn) -> sql.Answer {{ query.run(c, shop(), \"{ask} group by {last}\", query.int(query.none(), 1)) }}\n"
        );
    }
    let checked = vow_cli::check_program(vow_cli::new_checker(true, true), "large.vow", &text);
    let [d] = &checked.diags[..] else { panic!("{:?}", checked.diags) };
    assert_eq!((d.code, &text[d.span.start as usize..d.span.end as usize]), ("E2035", "nam"), "{}", d.message);
    assert_eq!(d.message, "`nam`: the table `c` has no such column; it has id, email, name, balance, created_at, country_code, parent_id");
}

/// What a row type can say of a column, with the kinds of values that `sql.read_int` and so on take. Without a type it is a `sql.Value`.
const READ: [(&str, &str); 5] = [("integer", "i"), ("real", "ir"), ("text", "t"), ("blob", "x"), ("", "irtx")];

struct Asked {
    /// The number of the schema, whose values can have other types than their columns.
    schema: String,
    odd: bool,
    post: bool,
    query: String,
    kinds: Vec<i64>,
    /// What a row type may say of the first column with a name that is alone.
    says: Option<(usize, &'static str, bool)>,
}

/// The kinds of the values that a column of this type can have. In PostgreSQL a truth value is 1 or 0, and what std/postgres.vow has no
/// type for is a text.
fn letters(kind: i64, post: bool) -> &'static str {
    match kind & 15 {
        6 | 8 if post => "i",
        2 if post => "r",
        7 | 9.. if post => "t",
        0 => "irtx",
        1 => "i",
        2 => "ir",
        3 => "t",
        4 => "x",
        _ => "",
    }
}

/// An answer that the data gave and not the query: a key that is there already, or a sum that is too large.
fn of_the_data(e: &str) -> bool {
    let e = e.to_lowercase();
    ["unique constraint failed", "unique:", "integer overflow", "out of range"].iter().any(|w| e.contains(w))
}

/// The same for PostgreSQL, for the query `q`. A cast of a text can fail, and so can a text beside a date.
fn of_the_data_there(e: &str, q: &str) -> bool {
    let known = [
        "duplicate key value",
        "out of range",
        "division by zero",
        "square root of a negative number",
        "negative substring length",
        "value too long for type",
        "field overflow",
        "more than one row returned by a subquery",
        "must not be negative",
        "cannot affect row a second time",
        "LIKE pattern must not end with escape character",
    ];
    let of = |types: &[&str]| types.iter().any(|t| e.contains(&format!("invalid input syntax for type {t}")));
    // A text that goes into a column whose type is not known here.
    let into = q.starts_with("insert") || q.starts_with("update") || q.starts_with("Q insert") || q.starts_with("Q update");
    known.iter().any(|w| e.contains(w))
        || into && (e.contains("malformed array literal") || of(&["inet"]))
        || of(&["date", "timestamp", "uuid", "json", "interval"])
        || (q.contains("cast(") || q.contains("::")) && e.contains("invalid input syntax for type")
}

/// Random queries that the check accepts, on std/sqlite.vow and the C library, or on the PostgreSQL server at `there`.
fn random_queries(seeds: std::ops::Range<u64>, each: usize, there: Option<&str>) -> (usize, usize) {
    let post = there.is_some();
    let start = std::time::Instant::now();
    let mut check = Check::new();
    let ready = start.elapsed();
    let (mut input, mut asked, mut all) = (String::new(), Vec::new(), 0);
    for seed in seeds {
        let mut r = Rng(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1);
        let odd = !post && r.one_in(4);
        let schema = random::schema(&mut r, odd, post);
        check.schema(&schema.text, post);
        assert_eq!(parts(&check.told).0, "query.Told.told", "{}", schema.text);
        input.push_str(&format!("S {}{}\n", schema.text, schema.rows));
        for _ in 0..each {
            all += 1;
            let mut w = Writer::new(&mut r, &schema.tables, post);
            let q = w.statement();
            let params = w.params;
            let given: Vec<i64> = params.iter().map(|p| given(p)).collect();
            let Ok(kinds) = check.ask(&q, &given, "") else { continue };
            // The row type of a program: a name that the first column gets, with a type that the check accepts.
            let mut says = None;
            if let (Some(_), Some(at)) = (kinds.first(), q.find(" as z0")) {
                let _ = at;
                let (ty, _) = READ[r.below(READ.len())];
                let strict = !ty.is_empty() && r.one_in(2);
                let columns = format!("z0 {ty}{}", if strict { " not null" } else { "" });
                if check.ask(&q, &given, &columns).is_ok() {
                    says = Some((0, ty, strict));
                }
            }
            let mut line = format!("Q {q}");
            for p in &params {
                let small = p[..1].to_lowercase();
                line.push_str(&if p.len() == 1 { format!("\tN{small}") } else { format!("\t{small}{}", &p[1..]) });
            }
            input.push_str(&line);
            input.push('\n');
            asked.push(Asked { schema: format!("{seed}: {}{}", schema.text, schema.rows), odd, post, query: line, kinds, says });
        }
    }
    let asking = start.elapsed();
    let dir = Dir::new("sql-check");
    let ours = program("crates/cli/tests/db/queries.vow").run(Target::Native, there.as_slice(), input.as_bytes(), &dir.0);
    assert_eq!(ours.status, Some(0), "{}{}", ours.lossy(), String::from_utf8_lossy(&ours.stderr));
    let mut both =
        vec![(if post { "PostgreSQL" } else { "std/sqlite.vow" }.to_string(), String::from_utf8_lossy(&ours.stdout).into_owned())];
    let script = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/db/queries.py");
    match Command::new("python3").arg("-c").arg("import sqlite3").output() {
        _ if post => {}
        Ok(o) if o.status.success() => {
            let real = run(Command::new("python3").arg("-W").arg("ignore").arg(script).env("PYTHONUTF8", "1"), input.as_bytes());
            assert_eq!(real.status, Some(0), "{}", String::from_utf8_lossy(&real.stderr));
            let text = String::from_utf8_lossy(&real.stdout).into_owned();
            let (version, answers) = text.split_once('\n').expect("a version");
            both.push((version.to_string(), answers.to_string()));
        }
        _ => eprintln!("python3 with sqlite3 is not installed: the queries run on std/sqlite.vow alone"),
    }
    // Each form is among what was accepted, or the run says nothing about it.
    let forms: &[&str] = if post {
        &["as w0", "filter (", "distinct from", "is true", " escape ", ")::", "interval '", " ->> ", " for update", " using ", " u0 "]
    } else {
        &["as w0", "filter (", "distinct from", "is true", " escape ", " glob ", " collate ", " ->> ", "or ignore", "replace into", " u0 "]
    };
    let count = |f: &str| asked.iter().filter(|a| a.query.contains(f)).count();
    println!("{}", forms.iter().map(|f| format!("{} with `{f}`", count(f))).collect::<Vec<_>>().join(", "));
    assert!(all < if post { 5000 } else { 1000 } || forms.iter().all(|f| count(f) > 0), "a form is missing");
    println!("{ready:?} until the check was read, {asking:?} with all questions, {:?} with all answers", start.elapsed());
    let mut faults = Vec::new();
    for (by, text) in &both {
        let lines: Vec<&str> = text.lines().filter(|l| !l.starts_with("schema: ")).collect();
        for l in text.lines().filter(|l| l.starts_with("schema: ")) {
            faults.push(format!("{by}: {l}"));
        }
        assert_eq!(lines.len(), asked.len(), "{by}");
        for (a, answer) in asked.iter().zip(&lines) {
            if let Some(why) = fault(a, answer) {
                faults.push(format!("{by}: {why}\n  {}\n  {:?}\n  {answer}\n  in {}", a.query, a.kinds, a.schema));
            }
        }
    }
    faults.sort_by_key(String::len);
    let many = faults.len();
    faults.truncate(12);
    assert!(many == 0, "{many} faults in {} queries of {all}:\n{}", asked.len(), faults.join("\n"));
    (asked.len(), all)
}

/// What is wrong with `answer`, a line of queries.vow or queries.py.
fn fault(a: &Asked, answer: &str) -> Option<String> {
    if let Some(e) = answer.strip_prefix("E ") {
        // A column for whole numbers that is not strict can hold 1.5, which no row can have for its number, and a text, whose `sign` is null.
        let odd = a.odd
            && ["datatype mismatch", "the number of a row is a whole number", "cannot be null", "NOT NULL constraint failed"]
                .iter()
                .any(|w| e.contains(w));
        let data = if a.post { of_the_data_there(e, &a.query) } else { of_the_data(e) };
        return (!odd && !data).then(|| "it does not run".to_string());
    }
    for row in answer.trim_start_matches('R').split(" ;").filter(|r| !r.is_empty()) {
        let cells: Vec<&str> = row.split_whitespace().collect();
        if cells.len() != a.kinds.len() {
            return Some(format!("a row has {} columns", cells.len()));
        }
        // Where a column holds what is not of its type, nobody knows the type of a result.
        if a.odd {
            continue;
        }
        for (k, (cell, kind)) in cells.iter().zip(&a.kinds).enumerate() {
            let c = &cell[..1];
            if !(if c == "n" { kind & 16 != 0 || kind & 15 == 5 } else { letters(*kind, a.post).contains(c) }) {
                return Some(format!("column {k} is {cell}"));
            }
        }
        if let Some((k, ty, strict)) = a.says {
            let takes = READ.iter().find(|r| r.0 == ty).expect("a type").1;
            let c = &cells[k][..1];
            if !(if c == "n" { !strict } else { takes.contains(c) }) {
                return Some(format!("the row type says {ty} and gets {}", cells[k]));
            }
        }
    }
    None
}

/// `VOW_QUERY_SEEDS=FROM..TO`, for a longer run.
fn seeds() -> std::ops::Range<u64> {
    let range = std::env::var("VOW_QUERY_SEEDS").unwrap_or_else(|_| "0..12".into());
    let (from, to) = range.split_once("..").expect("FROM..TO");
    from.parse().expect("FROM")..to.parse().expect("TO")
}

#[test]
fn what_is_accepted_runs() {
    let (good, all) = random_queries(seeds(), 100, None);
    println!("{good} of {all} queries were accepted, and ran");
    assert!(good * 5 > all, "only {good} of {all} random queries are accepted");
}

/// The same on a real server, when `VOW_TEST_POSTGRES` names one as in `db.rs`. It uses a schema `vow_check` there.
#[test]
fn what_is_accepted_runs_on_postgres() {
    let Some((address, _alone)) = real_server() else {
        eprintln!("VOW_TEST_POSTGRES is not set: no real Postgres server was asked");
        return;
    };
    let (good, all) = random_queries(seeds(), 100, Some(&address));
    println!("{good} of {all} queries were accepted by the check for PostgreSQL, and ran");
    assert!(good * 8 > all, "only {good} of {all} random queries are accepted");
}

/// Columns of PostgreSQL of nearly every type, with those that the check has no name for.
const TYPES_OF_POSTGRES: [&str; 32] = [
    "integer",
    "smallint",
    "bigint",
    "real",
    "double precision",
    "numeric",
    "text",
    "varchar(5)",
    "char(3)",
    "boolean",
    "bytea",
    "date",
    "timestamp",
    "timestamptz",
    "time",
    "interval",
    "uuid",
    "json",
    "jsonb",
    "integer[]",
    "text[]",
    "inet",
    "macaddr",
    "bit(3)",
    "bit varying(5)",
    "tsvector",
    "tsquery",
    "point",
    "money",
    "xml",
    "int4range",
    "date array",
];

/// Each operator and each function between values of each two types: what the check accepts, a server takes, `VOW_TEST_POSTGRES` as above.
#[test]
fn every_two_types_on_postgres() {
    let Some((address, _alone)) = real_server() else {
        eprintln!("VOW_TEST_POSTGRES is not set: no real Postgres server was asked");
        return;
    };
    let cols: Vec<String> = TYPES_OF_POSTGRES.iter().enumerate().map(|(i, t)| format!("c{i} {t}")).collect();
    let schema = format!("create table t({}); ", cols.join(", "));
    let mut check = Check::new();
    check.schema(&schema, true);
    assert_eq!(parts(&check.told).0, "query.Told.told");
    let mut values: Vec<String> = (0..cols.len()).map(|i| format!("c{i}")).collect();
    let one = [
        "min(A)",
        "count(A)",
        "count(distinct A)",
        "sum(A)",
        "avg(A)",
        "length(A)",
        "lower(A)",
        "abs(A)",
        "round(A)",
        "-A",
        "not A",
        "A is null",
        "trim(A)",
        "substr(A, 1)",
        "sqrt(A)",
        "floor(A)",
        "cast(A as integer)",
        "cast(A as smallint)",
        "cast(A as bigint)",
        "cast(A as numeric)",
        "cast(A as double precision)",
        "cast(A as boolean)",
        "cast(A as bytea)",
        "cast(A as date)",
        "cast(A as timestamp)",
        "cast(A as uuid)",
        "cast(A as jsonb)",
        "cast(A as interval)",
        "A::text",
        "A is true",
        "A in (select A from t)",
    ];
    let two = [
        "A || B",
        "(A || B) || 'x'",
        "lower(A || B)",
        "A || B || A",
        "A = B",
        "A < B",
        "A + B",
        "A - B",
        "A * B",
        "A / B",
        "A % B",
        "A like B",
        "A is distinct from B",
        "A between B and A",
        "A in (B, A)",
        "A in (select B from t)",
        "coalesce(A, B)",
        "coalesce(A, B) || 'x'",
        "nullif(A, B)",
        "case when c9 then A else B end",
        "A ->> B",
        "A -> B",
        "replace(A, B, 'x')",
        "round(A, B)",
    ];
    let mut queries = Vec::new();
    for v in &values {
        queries.extend(one.iter().map(|q| (format!("select {} as x from t", q.replace('A', v)), Vec::new())));
        queries.extend(
            ["select distinct A from t", "select 1 from t group by A", "select 1 from t order by A"]
                .map(|q| (q.replace('A', v), Vec::new())),
        );
    }
    values.extend(["'1'", "1", "1.5", "null", "current_date", "?i1", "?t1"].map(String::from));
    for a in &values {
        for b in &values {
            for q in two {
                // Parameters stand in the order of the text.
                let (mut out, mut given) = (String::new(), Vec::new());
                for c in q.chars() {
                    let v = if c == 'A' { a } else { b };
                    match v.strip_prefix('?') {
                        _ if c != 'A' && c != 'B' => out.push(c),
                        Some(p) => {
                            out.push('?');
                            given.push(p.to_string());
                        }
                        None => out.push_str(v),
                    }
                }
                queries.push((format!("select {out} as x from t"), given));
            }
            if a.starts_with('c') && !a.starts_with("cu") && !b.starts_with('?') {
                queries.push((format!("update t set {a} = {b}"), Vec::new()));
                queries.push((format!("insert into t({a}) select {b} from t"), Vec::new()));
            }
        }
    }
    for v in values.iter().filter(|v| !v.starts_with('?')) {
        for how in ["= any", "<> all", "< some", ">= all"] {
            queries.push((format!("select {v} {how} (select {v} from t) as x from t"), Vec::new()));
            queries.extend(
                ["[i{1,2}", "[r{0.5,Infinity}", "[t{}"].map(|l| (format!("select {v} {how} (?) as x from t"), vec![l.to_string()])),
            );
        }
    }
    let (mut input, mut asked) = (format!("S {schema}\n"), Vec::new());
    for (q, values) in &queries {
        if check.ask(q, &values.iter().map(|v| given(v)).collect::<Vec<_>>(), "").is_ok() {
            // A list goes to the server as a text, and one of whole numbers with its type.
            let list = |l: &str| format!("\t{}{}", if l.starts_with('i') { "l" } else { "t" }, &l[1..]);
            let said = values.iter().map(|v| v.strip_prefix('[').map_or(format!("\t{v}"), list));
            input.push_str(&format!("Q {q}{}\n", said.collect::<String>()));
            asked.push(q);
        }
    }
    let dir = Dir::new("sql-types");
    let ran = program("crates/cli/tests/db/queries.vow").run(Target::Native, &[&address], input.as_bytes(), &dir.0);
    assert_eq!(ran.status, Some(0), "{}{}", ran.lossy(), String::from_utf8_lossy(&ran.stderr));
    let out = String::from_utf8_lossy(&ran.stdout).into_owned();
    let lines: Vec<&str> = out.lines().collect();
    assert!(!lines.iter().any(|l| l.starts_with("schema: ")), "{lines:?}");
    assert_eq!(lines.len(), asked.len());
    println!("{} of {} queries were accepted, and asked", asked.len(), queries.len());
    // The text '1' is no value of many types. A parameter beside a `char` and then beside a text has two types, which the documents say.
    let of_the_text = |q: &str| q.starts_with("update") && q.ends_with("= '1'") || q.contains("? in (c8, ?)");
    let faults: Vec<_> = asked
        .iter()
        .zip(&lines)
        .filter(|(q, l)| !of_the_text(q) && l.strip_prefix("E ").is_some_and(|e| !of_the_data_there(e, q)))
        .collect();
    let first: Vec<String> = faults.iter().take(400).map(|(q, l)| format!("{q}: {l}")).collect();
    assert!(faults.is_empty(), "{} do not run:\n{}", faults.len(), first.join("\n"));
}

/// The address in `VOW_TEST_POSTGRES`. Each of these tests makes the schema `vow_check` anew, so they run one after the other.
fn real_server() -> Option<(String, std::sync::MutexGuard<'static, ()>)> {
    static ONE: std::sync::Mutex<()> = std::sync::Mutex::new(());
    let address = std::env::var("VOW_TEST_POSTGRES").ok()?;
    Some((address, ONE.lock().unwrap_or_else(|failed| failed.into_inner())))
}

/// Whether a parameter of `q` is in an argument of `substr`, `substring` or `round` behind the first one.
fn in_a_later_argument(q: &str) -> bool {
    let mut open: Vec<(bool, usize)> = Vec::new();
    for (i, c) in q.char_indices() {
        match c {
            '(' => open.push((
                ["substr", "substring", "round"].contains(&q[..i].trim_end().rsplit(|c: char| !c.is_alphanumeric()).next().unwrap_or("")),
                0,
            )),
            ')' => drop(open.pop()),
            ',' => open.iter_mut().rev().take(1).for_each(|(_, n)| *n += 1),
            '?' if open.iter().any(|&(this, n)| this && n > 0) => return true,
            _ => {}
        }
    }
    false
}

/// A whole number as a parameter gives what it gives when it is written into the query: for each function and operator that the check accepts, a
/// small one and one of more than 32 bits. `VOW_TEST_POSTGRES` as above.
#[test]
fn numbers_as_parameters_and_written_out_on_postgres() {
    let Some((address, _alone)) = real_server() else {
        eprintln!("VOW_TEST_POSTGRES is not set: no real Postgres server was asked");
        return;
    };
    let columns = [
        ("n", "integer", "7"),
        ("s", "smallint", "3"),
        ("b", "bigint", "9"),
        ("m", "numeric", "12.3456"),
        ("r", "real", "0.1"),
        ("d", "double precision", "0.1"),
        ("t", "text", "'abc2def'"),
        ("v", "varchar(9)", "'2'"),
        ("c", "char(3)", "'2'"),
        ("f", "boolean", "true"),
        ("x", "bytea", "'2'"),
        ("day", "date", "'2024-01-02'"),
        ("ts", "timestamp", "'2024-01-02 03:04:05'"),
        ("i", "interval", "'1 day'"),
        ("j", "jsonb", "'[1, 2, 3]'"),
        ("a", "integer[]", "'{1,2,3}'"),
    ];
    let list = |f: fn(&(&str, &str, &str)) -> String| columns.iter().map(f).collect::<Vec<_>>().join(", ");
    let schema = format!("create table w({}); ", list(|c| format!("{} {} not null", c.0, c.1)));
    let mut check = Check::new();
    check.schema(&schema, true);
    assert_eq!(parts(&check.told).0, "query.Told.told");
    let mut all: Vec<String> = Vec::new();
    let known =
        "count sum avg min max abs round length lower upper trim ltrim rtrim substr substring replace floor ceil sqrt coalesce nullif";
    for f in known.split(' ') {
        all.extend([format!("{f}(?)"), format!("{f}(?, ?)"), format!("{f}(?, ?, ?)")]);
        for (c, ..) in columns {
            let with = ["C, ?", "?, C", "C, ?, ?", "C, 1, ?", "C, ?, 1", "C, C, ?", "C, ?, C", "C + ?", "?, C, C"];
            all.extend(with.map(|q| format!("{f}({})", q.replace('C', c))));
        }
    }
    // Those that the check does not know are here for the day when it does.
    let others = "btrim ceiling greatest least left right overlay position strpos repeat lpad rpad chr ascii mod power sign trunc concat split_part \
        to_char to_hex to_timestamp date_trunc date_part make_date extract age md5 translate reverse format array_length array_append \
        generate_series jsonb_build_array to_jsonb random now";
    for f in others.split_whitespace() {
        all.extend(["?", "n, ?", "t, ?", "?, t", "t, ?, ?", "t, t, ?"].map(|q| format!("{f}({q})")));
    }
    for (c, ..) in columns {
        let with = [
            "C + ?",
            "? + C",
            "C - ?",
            "? - C",
            "C * ?",
            "? * C",
            "C / ?",
            "? / C",
            "C % ?",
            "? % C",
            "C ^ ?",
            "C & ?",
            "C | ?",
            "C # ?",
            "C << ?",
            "C >> ?",
            "C || ?",
            "? || C",
            "C || ? || C",
            "C -> ?",
            "C ->> ?",
            "C #> ?",
            "C @> ?",
            "C - ? - ?",
            "C = ?",
            "? = C",
            "C < ?",
            "C <> ?",
            "? >= C",
            "C like ?",
            "? like C",
            "C ilike ?",
            "C in (?, ?)",
            "? in (C, C)",
            "C between ? and ?",
            "? between C and C",
            "C is distinct from ?",
            "? is distinct from C",
            "C = any (?)",
            "case when f then ? else C end",
            "case C when ? then 1 else 2 end",
            "case ? when C then 1 else 2 end",
            "case when C > ? then ? else 0 end",
            "coalesce(nullif(C, ?), ?)",
            "sum(C * ?)",
            "sum(C + ?)",
            "max(C) + ?",
            "(select C union all select ? limit 1)",
            "(select ? union all select C limit 1)",
            "C + ? * ?",
            "(C + ?) || 'x'",
            "'x' || (C * ?)",
            "-(C + ?)",
            "C::text || ?",
            "C + ?::integer",
            "C[?]",
        ];
        all.extend(with.map(|q| q.replace('C', c)));
    }
    for of in "text integer bigint smallint numeric numeric(20,2) real varchar(20) char(12) boolean date interval jsonb bytea".split(' ') {
        all.extend([format!("cast(? as {of})"), format!("?::{of}"), format!("cast(n + ? as {of})")]);
    }
    // Deeper in an argument that has to be an `integer`.
    let deep = [
        "?",
        "(?)",
        "((?))",
        "+?",
        "-?",
        "-(?)",
        "? + 1",
        "1 + ?",
        "? + ?",
        "? + n",
        "n + ?",
        "s + ?",
        "? * s",
        "n - ? + 1",
        "? % 3",
        "coalesce(?, 1)",
        "coalesce(n, ?)",
        "coalesce(?, ?)",
        "nullif(?, 1)",
        "nullif(n, ?)",
        "abs(?)",
        "abs(n - ?)",
        "abs(? - n)",
        "cast(? as integer)",
        "?::integer",
        "cast(? as bigint)",
        "cast(r * ? as integer)",
        "cast(b + ? as integer)",
        "cast(cast(? as text) as integer)",
        "length(cast(? as text))",
        "length(t || ?)",
        "length(substring(t, ?))",
        "length(substring(t || ?, 2))",
        "length(substring(t || ?, ?))",
        "length(replace(t, 'a', cast(? as text)))",
        "case when f then ? else ? end",
        "case when f then ? else 1 end",
        "case when b > ? then 2 else ? end",
        "case when n in (?, 7) then 2 else 1 end",
        "case ? when 2 then 2 else 1 end",
        "case when m > ? then 2 else 1 end",
        "(select ?)",
        "(select ? + 1)",
        "(select max(?))",
        "(select n from w where b <> ?)",
        "(select ? union select ?)",
        "(select 1 union select ?)",
        "(select ? union select 1 limit 1)",
        "(select coalesce(?, n) from w)",
    ];
    for q in deep {
        for f in [
            "substr(t, D)",
            "substring(t, D)",
            "substring(t, 2, D)",
            "substring(t, D, D)",
            "SUBSTRING (v, D)",
            "substring(x, D)",
            "round(m, D)",
            "round(m * ?, D)",
        ] {
            all.push(f.replace('D', q));
        }
    }
    let mut queries: Vec<(String, String)> = all.iter().map(|q| (format!("select cast({q} as text) as x from w"), q.clone())).collect();
    for (c, ..) in columns {
        for q in
            ["insert into w(C) values (?)", "insert into w(C) select ? from w", "update w set C = ?", "update w set C = coalesce(?, C)"]
        {
            queries.push((q.replace('C', c), c.to_string()));
        }
    }
    queries.extend(
        [
            "limit ?",
            "offset ?",
            "limit ? offset ?",
            "group by n + ?",
            "order by substring(t, ?)",
            "where substring(t, ?) = 'bc2def'",
            "where substring(t, ?) like ? || '%'",
        ]
        .map(|q| (format!("select 1 as x from w {q}"), q.to_string())),
    );
    let nulls = schema.replace(" not null", "");
    let mut input = format!("S {nulls}insert into w values ({})\n", list(|c| c.2.to_string()));
    let mut asked = Vec::new();
    for (q, what) in &queries {
        let n = q.matches('?').count();
        if check.ask(q, &vec![1; n], "").is_err() {
            continue;
        }
        for number in ["2", "40000", "5000000000"] {
            // Beside a `real` a parameter is one, too, and a number that is written there makes a `double precision` of both.
            let real = what.split(|c: char| !c.is_alphanumeric()).any(|w| w == "r") && !what.contains("::text");
            let as_real = format!("cast({number} as real)");
            let written = if what.contains("(r * ?") {
                q.replace("(r * ?", &format!("(r * {as_real}")).replace('?', number)
            } else {
                q.replace('?', if real { &as_real } else { number })
            };
            let back = if q.starts_with("select") { "" } else { " returning *" };
            input.push_str(&format!("Q {q}{back}{}\nQ {}{back}\n", format!("\ti{number}").repeat(n), written));
            asked.push((q, number));
        }
    }
    let dir = Dir::new("sql-numbers");
    let ran = program("crates/cli/tests/db/queries.vow").run(Target::Native, &[&address], input.as_bytes(), &dir.0);
    assert_eq!(ran.status, Some(0), "{}{}", ran.lossy(), String::from_utf8_lossy(&ran.stderr));
    let out = String::from_utf8_lossy(&ran.stdout).into_owned();
    let lines: Vec<&str> = out.lines().collect();
    assert!(!lines.iter().any(|l| l.starts_with("schema: ")), "{}", lines[..3].join("\n"));
    assert_eq!(lines.len(), 2 * asked.len(), "{}", lines[..3].join("\n"));
    println!("{} of {} queries were accepted, and asked with three numbers", asked.len() / 3, queries.len());
    assert!(asked.iter().any(|(q, _)| q.contains("(substring(t, ?) as text)")), "the one that the server takes for another function");
    let mut faults = Vec::new();
    for ((q, number), two) in asked.iter().zip(lines.chunks(2)) {
        let of_the_size = two[0].starts_with("E ") && two[0].contains("out of range for type");
        let good = two[0] == two[1]
            || two[0].strip_prefix("E ").is_some_and(|e| two[1].starts_with("E ") && of_the_data_there(e, q))
            // A number that is written is an `integer` when it fits, and what is computed with it may not.
            || two[0].starts_with("R ") && two[1].contains("out of range")
            // In an argument that has to be an `integer`, a parameter is an `integer`, or as small as what it stands beside.
            || of_the_size && in_a_later_argument(&q.to_lowercase());
        if !good {
            faults.push(format!("{q} with {number}:\n    {}\n    {}", two[0], two[1]));
        }
    }
    assert!(faults.is_empty(), "{} are not the same:\n{}", faults.len(), faults.join("\n"));
}
