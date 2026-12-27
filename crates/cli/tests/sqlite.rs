//! SQLite in Vow against the C library: what once was damage or another answer. The answers are those of SQLite 3.45.1.
//! Where the program `sqlite3` is installed it looks at the files, too.

mod outside;

use outside::*;
use std::process::Command;

fn shell(dir: &Dir, file: &str, text: &str) -> String {
    let ran = program("crates/cli/tests/db/sh.vow").run(Target::Native, &[file], text.as_bytes(), &dir.0);
    assert_eq!(ran.status, Some(0), "{text}: {}", ran.lossy());
    String::from_utf8_lossy(&ran.stdout).into_owned()
}

/// What the shell of the C library answers, None where it is not installed.
fn in_c(dir: &Dir, file: &str, text: &str) -> Option<String> {
    let out = Command::new("sqlite3").args(["-list", "-nullvalue", "NULL"]).arg(dir.path(file)).arg(text).output().ok()?;
    Some(String::from_utf8_lossy(&out.stdout).into_owned() + &String::from_utf8_lossy(&out.stderr))
}

/// The same from the standard input: it goes on in the next line behind an error, and the text can be long.
fn in_c_lines(dir: &Dir, text: &str) -> Option<String> {
    std::fs::write(dir.path("lines.sql"), text).unwrap();
    let input = std::fs::File::open(dir.path("lines.sql")).unwrap();
    let out = Command::new("sqlite3").args(["-batch", ":memory:"]).stdin(input).output().ok()?;
    Some(String::from_utf8_lossy(&out.stdout).into_owned())
}

/// Whether the C library is there in the version that the answers are from. An older one does not know all functions.
fn same_version(dir: &Dir) -> bool {
    in_c(dir, "version.db", "select sqlite_version()").as_deref() == Some("3.45.1\n")
}

/// Both find nothing wrong with the file.
fn is_whole(dir: &Dir, file: &str, what: &str) {
    assert_eq!(shell(dir, file, "pragma integrity_check;"), "ok\n", "{what}");
    if let Some(c) = in_c(dir, file, "pragma integrity_check") {
        assert_eq!(c, "ok\n", "the C library after {what}");
    }
}

// ----- Damage ---------------------------------------------------------------------------

/// xorshift64*.
struct Rng(u64);

impl Rng {
    fn below(&mut self, n: usize) -> usize {
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        (self.0.wrapping_mul(0x2545_F491_4F6C_DD1D) >> 33) as usize % n
    }

    /// A text that needs no page of its own, or one, or several.
    fn long(&mut self) -> String {
        "x".repeat([0, 5, 60, 600, 1100, 4200, 9000][self.below(7)])
    }

    /// A statement. Whether it fits the tables that are there is left to chance.
    fn statement(&mut self) -> String {
        let (t, other, c, long) = (self.below(3), self.below(3), self.below(3), self.long());
        match self.below(13) {
            0 | 1 => format!("create table t{t}(id integer primary key, a, b text default '{long}', c)"),
            2 => format!("alter table t{t} add column d{c} text default '{long}'"),
            3 => format!("alter table t{t} rename column b to b{}", &long[..long.len().min(600)]),
            4 => format!("alter table t{t} rename to t{other}"),
            5 => format!("alter table t{t} drop column d{c}"),
            6 | 7 => format!("drop table t{t}"),
            8 => format!("create index i{c} on t{t}(a, c || '{long}')"),
            9 => format!("drop index i{c}"),
            10 => format!("insert into t{t}(a, c) values (1, '{long}'), ('{long}', 2), (3, 'short')"),
            11 => format!("delete from t{t} where id % 3 <> {c}"),
            _ => format!("update t{t} set a = '{long}' where id % 3 = {c}"),
        }
    }
}

/// Statements that change the schema, among others, with texts that fit into a page and texts that do not. A copy of page 1, which has
/// the list of unused pages, was written back after a page had been taken or given back; and the only row of the schema that was not
/// on page 1 left an empty page when it was deleted. Both are damage.
#[test]
fn a_schema_that_changes_does_no_damage() {
    let churn = |size: usize| {
        let dir = Dir::new("churn");
        shell(
            &dir,
            "a.db",
            &format!("pragma page_size={size}; create table old(b); insert into old values(zeroblob(9000)); drop table old;"),
        );
        let mut r = Rng(size as u64);
        for i in 0..50 {
            let text = r.statement();
            let got = shell(&dir, "a.db", &format!("{text};\npragma integrity_check;"));
            let what = format!("{size}, statement {i}: {}..", &text[..text.len().min(80)]);
            assert!(got.ends_with("ok\n") && !got.contains("damaged"), "{what}: {got}");
            if let Some(c) = in_c(&dir, "a.db", "pragma integrity_check") {
                assert_eq!(c, "ok\n", "the C library after {what}");
            }
        }
    };
    std::thread::scope(|s| {
        for size in [512, 1024, 4096] {
            s.spawn(move || churn(size));
        }
    });
}

/// Each statement on the text of a table that is longer than a page, with and without unused pages.
#[test]
fn a_long_definition_can_change() {
    let dir = Dir::new("definitions");
    for (size, long) in [(512, "x".repeat(700)), (4096, "x".repeat(4200)), (4096, "x".repeat(13000))] {
        for old in ["", "create table old(b); insert into old values(zeroblob(9000)); drop table old;"] {
            for change in [
                "alter table t add column d",
                "alter table t drop column c",
                "alter table t rename column b to e",
                "alter table t rename to u",
                "drop table t",
                "create index i on t(c); drop table t",
            ] {
                let _ = std::fs::remove_file(dir.path("a.db"));
                let text = format!(
                    "pragma page_size={size}; {old} create table t(a default '{long}', b, c); {change}; create table n(b); \
                     insert into n values(zeroblob(1500)), (zeroblob(1500)), (zeroblob(1500)); select count(*) from n;"
                );
                assert_eq!(shell(&dir, "a.db", &text), "3\n", "{size}, {change}");
                is_whole(&dir, "a.db", &format!("{size}, {change}"));
            }
        }
    }
}

/// `integrity_check` sees an empty page below another one, which the C library takes for damage.
#[test]
fn an_empty_page_in_a_tree_is_damage() {
    let dir = Dir::new("empty");
    // The text does not fit beside the head of the file, so its row is on a page below page 1.
    let made = format!("pragma page_size=512; create table t(a, b default '{}');", "x".repeat(360));
    assert_eq!(shell(&dir, "a.db", &made), "");
    let mut bytes = std::fs::read(dir.path("a.db")).expect("read");
    assert_eq!((bytes[100], &bytes[103..105]), (5, &[0, 0][..]), "page 1 has one page below it");
    let leaf = 512 * (u32::from_be_bytes(bytes[108..112].try_into().expect("four bytes")) as usize - 1);
    // No cells, and nothing where they were.
    bytes[leaf + 1..leaf + 8].copy_from_slice(&[0, 0, 0, 0, 2, 0, 0]);
    std::fs::write(dir.path("a.db"), bytes).expect("write");
    let got = shell(&dir, "a.db", "pragma integrity_check;");
    assert!(got.contains("is empty"), "{got}");
}

/// A file whose pages have a map (`auto_vacuum`) is read and never written, also by the first statement on a connection, which has not
/// read page 1 yet.
#[test]
fn a_file_with_auto_vacuum_is_not_written() {
    let dir = Dir::new("vacuum");
    assert_eq!(shell(&dir, "a.db", "create table t(a); insert into t values(7);"), "");
    let mut bytes = std::fs::read(dir.path("a.db")).expect("read");
    bytes[52..56].copy_from_slice(&[0, 0, 0, 3]);
    std::fs::write(dir.path("a.db"), &bytes).expect("write");
    for write in
        ["insert into t values(8);", "drop table t;", "create table u(a);", "pragma user_version = 3;", "pragma journal_mode = wal;"]
    {
        for text in [write.to_string(), format!("select a from t; {write}"), format!("begin; {write} commit;")] {
            let got = shell(&dir, "a.db", &text);
            assert!(got.contains("can only be read") || got.contains("the journal cannot change in a transaction"), "{text}: {got}");
            assert_eq!(shell(&dir, "a.db", "select a from t;"), "7\n");
            assert!(std::fs::read(dir.path("a.db")).expect("read") == bytes, "{text}");
        }
    }
}

// ----- Answers --------------------------------------------------------------------------

/// The shell on a new database in memory answers this, and so does the C library where it is installed in the version that the
/// answers are from. An error is the word `Error`; the C library is not asked about a script with one.
fn answers(text: &str, want: &str) {
    let dir = Dir::new("answers");
    let got: String = shell(&dir, "", text).split_inclusive('\n').map(|l| if l.starts_with("Error: ") { "Error\n" } else { l }).collect();
    assert_eq!(got, want, "{text}");
    if !want.contains("Error") && same_version(&dir) {
        assert_eq!(in_c(&dir, "c.db", text).as_deref(), Some(want), "the C library: {text}");
    }
}

/// The new values of a row come from the row as it is when its turn comes: `or replace` or a foreign key can have changed it, or put
/// another row in its place. They were worked out for all rows first, and a row got values of two others.
#[test]
fn an_update_never_mixes_two_rows() {
    let rows = "create table t(id integer primary key, name text, n int); insert into t values (1,'ann',10),(2,'bob',20),(3,'cat',30);";
    for (change, want) in [
        ("update or replace t set id = id + 1, n = n + 1;", "4|ann|13\n"),
        ("update or replace t set id = id + 1, n = n + 1 where n < 25;", "3|ann|12\n"),
        ("update or replace t set id = id - 1, n = n + 1;", "0|ann|11\n1|bob|21\n2|cat|31\n"),
        ("update or replace t set id = 4 - id, n = n + 1;", "1|ann|12\n2|bob|21\n"),
        ("update or replace t as x set id = x.id + 1, n = (select sum(n) from t y where y.id <= x.id);", "4|ann|10\n"),
        ("update t set n = (select sum(n) from t);", "1|ann|60\n2|bob|60\n3|cat|60\n"),
        ("update t set n = n + (select sum(n) from t y where y.id <= t.id);", "1|ann|20\n2|bob|60\n3|cat|140\n"),
        ("create unique index i on t(n); update or replace t set id = id + 1, n = n + 10;", "4|ann|40\n"),
    ] {
        answers(&format!("{rows} {change} select * from t order by id; pragma integrity_check;"), &format!("{want}ok\n"));
    }
    answers(
        "create table z(a, b); insert into z values(1,2),(3,4),(5,6); update or replace z set rowid = rowid + 1, a = a * 10; select rowid, * from z;",
        "4|1000|2\n",
    );
    // A key that others follow, and a column that is set and follows it.
    let tree = "pragma foreign_keys=on; create table p(id integer primary key, k int unique, up int references p(id) on update cascade on delete cascade);";
    answers(
        &format!("{tree} insert into p values(1,1,null),(2,2,1),(3,3,2); update p set id = id + 10, up = up; select * from p; pragma integrity_check;"),
        "11|1|NULL\n12|2|11\n13|3|12\nok\n",
    );
    // The row that is in the way takes the one with it that is being changed.
    answers(
        &format!("{tree} insert into p values(1,1,null),(2,2,1); update or replace p set k = 1 where id = 2; select count(*) from p; pragma integrity_check;"),
        "0\nok\n",
    );
}

/// An index may name a column twice. One condition was taken for both and the second key was null: no row was found.
#[test]
fn an_index_that_names_a_column_twice() {
    for terms in ["b, b", "b desc, b", "b, b desc", "b, b collate binary desc", "b, b collate nocase", "b, a, b", "b, b, a", "a, a, b, b"] {
        let text = format!(
            "create table t(a int, b text); create index i on t({terms}); insert into t values (5,'a'),(1,'B'),(7,null),(5,'c'); \
             select * from t where b = 'a'; select x.a, y.a from t x join t y on x.b = y.b order by 1; select a from t where b is null; \
             select b from t where a = 5 and b > 'a'; select a from t where b = 'a' and b = 'c'; select a from t where b = 'a' and b in ('a', 'c'); \
             delete from t where b = 'a'; update t set a = 2 where b = 'B'; select * from t order by a; pragma integrity_check;"
        );
        answers(&text, "5|a\n1|1\n5|5\n5|5\n7\nc\n5\n2|B\n5|c\n7|NULL\nok\n");
    }
}

/// The number after the greatest one, also when that is below 0; with `autoincrement` it is above 0.
#[test]
fn the_number_after_negative_ones() {
    let ask = "insert into t(v) values ('b'),('c'); select * from t order by id;";
    answers(&format!("create table t(id integer primary key, v); insert into t values(-5,'a'); {ask}"), "-5|a\n-4|b\n-3|c\n");
    answers(&format!("create table t(id integer primary key, v); insert into t values(-1,'a'); {ask}"), "-1|a\n0|b\n1|c\n");
    answers(&format!("create table t(id integer primary key, v); {ask}"), "1|b\n2|c\n");
    answers(
        &format!(
            "create table t(id integer primary key autoincrement, v); insert into t values(-5,'a'); {ask} select * from sqlite_sequence;"
        ),
        "-5|a\n1|b\n2|c\nt|2\n",
    );
    answers(
        "create table t(v); insert into t(rowid, v) values(-9,'a'); insert into t values('b'); select rowid, * from t;",
        "-9|a\n-8|b\n",
    );
}

/// What the C library cannot read in a schema makes the whole file useless for it. `create` refuses that. A text in quotes that stands
/// alone in an index or a key is the name of a column.
#[test]
fn a_schema_is_one_that_the_c_library_reads() {
    let table = "create table t(id integer primary key, a, b text); insert into t values(1,1,'x'),(2,2,'y');";
    let many = |n: usize| (0..n).map(|i| format!("c{i}")).collect::<Vec<_>>().join(", ");
    for refused in [
        "create index i on t('abc')",
        "create index i on t(a, 'abc' collate nocase desc)",
        "create index i on t(('abc'))",
        "create index i on t(t.a)",
        "create index i on t(rowid)",
        "create index i on t('rowid')",
        "create index i on t(a + rowid)",
        "create table u(a, unique('abc'))",
        "create table u(a, primary key('abc'))",
        "create table u(a, unique(lower(a)))",
        "create table u(a, unique(1))",
        "create table u(a, primary key(a + 1))",
        "create table u(a, unique(rowid))",
        "create table u(a decimal(x))",
        "create table u(a decimal(1, 2, 3))",
        "create table u(a decimal(1 2))",
        "create table u(a decimal(-))",
        "create table u(a decimal(1,))",
        "create table u(a decimal(+-1))",
        "create table u(a 'x' (y))",
        "alter table t add column c decimal(x)",
        &format!("create table u({})", many(2001)),
        &format!("create index i on t({})", vec!["a"; 2001].join(", ")),
        &format!("create table u({}); insert into t(a) values(3); alter table u add column c", many(2000)),
    ] {
        let dir = Dir::new("refused");
        let got = shell(&dir, "a.db", &format!("{table} {refused};"));
        assert!(got.starts_with("Error: ") && got.lines().count() == 1, "{}: {got}", &refused[..refused.len().min(80)]);
        is_whole(&dir, "a.db", &refused[..refused.len().min(80)]);
    }
    for (taken, ask, want) in [
        ("create index i on t('b')", "select id from t where b = 'y'", "2\n"),
        ("create index i on t('b' collate nocase desc, 'a')", "select id from t where b = 'Y' collate nocase and a = 2", "2\n"),
        ("create index i on t('id', b)", "select a from t where id = 2", "2\n"),
        ("create index i on t('a' || 'b')", "select count(*) from t where 'a' || 'b' = 'ab'", "2\n"),
        ("create unique index i on t('b'); insert or ignore into t values(3, 3, 'y')", "select count(*) from t", "2\n"),
        (
            "create table u(a, b, unique('a')); insert into u values(1, 2); insert or replace into u values(1, 3)",
            "select * from u",
            "1|3\n",
        ),
        ("create table u(a integer, b, primary key('a')); insert into u values(7, 'z')", "select rowid from u", "7\n"),
        ("create table u(a decimal(10, -5), b varchar( 7 ), c real(+1.5)); insert into u values(1, 2, 3)", "select * from u", "1|2|3.0\n"),
        // Any number, and in quotes any name.
        ("create table u(a decimal(.5, -1.), b decimal(0x10), c int(1e3)); insert into u values(1, 2, 3)", "select * from u", "1|2|3\n"),
        (
            "create table u(a \"decimal(x)\", b [x](3), c 'big int', d 'char(' (2)); insert into u values('1', 2, '3', 4)",
            "select a + 1, typeof(c), typeof(d) from u",
            "2|integer|text\n",
        ),
        ("alter table t add column c \"decimal(x)\"", "select count(*) from t", "2\n"),
        (&format!("create table u({}); insert into u(c1999) values(4)", many(2000)), "select c1999 from u", "4\n"),
    ] {
        let dir = Dir::new("taken");
        let what = &taken[..taken.len().min(80)];
        assert_eq!(shell(&dir, "a.db", &format!("{table} {taken}; {ask};")), want, "{what}");
        is_whole(&dir, "a.db", what);
        if let Some(c) = in_c(&dir, "a.db", ask) {
            assert_eq!(c, want, "the C library: {what}");
        }
    }
}

/// `create` and `alter` take nothing that the C library cannot open afterwards.
#[test]
fn a_new_schema_is_one_that_the_c_library_takes() {
    let columns = |n: usize| (0..n).map(|i| format!("c{i}")).collect::<Vec<_>>().join(", ");
    let selects = |n: usize| vec!["select 1"; n].join(" union all ");
    let (all, more) = (columns(2000), columns(2000) + ", c0");
    for (script, good) in [
        ("create table t(a int) strict; alter table t add column b varchar(10);", false),
        ("create table t(a int) strict; alter table t add column b;", false),
        ("create table t(a int) strict; alter table t add column b text;", true),
        ("create table t(a int) strict strict;", false),
        ("create table t(a int) strict, strict;", true),
        ("create table t(a int) strict,;", false),
        ("create table if(a);", false),
        ("create table \"if\"(a);", true),
        ("create table t(a left);", false),
        ("create table left(left, a int);", true),
        ("create table t(nothing);", false),
        ("create table t(\"cast\"); create index i on t(cast);", false),
        ("create table t(\"cast\"); create index i on t(\"cast\");", true),
        ("create view v as select 1 left;", false),
        ("create view v as select 1 as left;", true),
        ("create table t(a); alter table t add column b references c(x, y);", false),
        ("create table t(a, b references c(x, y));", false),
        ("create table t(a, b references c(x));", true),
        ("create table t(a default abs(1));", false),
        ("create table t(a default (abs(1)), b default abc, c default -1.5, d default current_date);", true),
        ("create table t(\"rowid\" int, u, primary key(\"rowid\", u)); alter table t drop column \"rowid\";", false),
        ("create table t(a int(0x10), b decimal(.5));", true),
        ("create table t(a, constraint c);", true),
        ("create table t(a, unique(a), b);", false),
        ("create table t(a, foreign key(a) references c(x) deferrable deferrable);", false),
        ("create table t(a, foreign key(a) references c(x) deferrable on delete cascade);", false),
        ("create table t(a references c(x) initially deferred);", false),
        ("create table t(a references c(x) on delete cascade on update set null not deferrable initially deferred);", true),
        ("create table t(a foreign key(a) references c(x));", false),
        ("create table t(a constraint c, b constraint d not null constraint e);", true),
        ("create table t(a, b, unique(a) check(b > 1), foreign key(a) references c(x));", true),
        ("create view v as select where(1);", false),
        ("create view v as select nothing(1);", false),
        ("create table t(a); create view v as select raise(a) from t;", false),
        ("create table t(a); create view v as select a from t where raise(a, 1);", false),
        ("create table t(a); create view v as select \"raise\"(a) from t;", true),
        ("create table t(a check(cast(a as decimal(x)) > 0));", false),
        ("create table t(a check(cast(a as 'decimal'(x)) > 0));", false),
        ("create table t(a default (cast(1 as int(x))));", false),
        ("create table t(a); create index i on t(cast(a as int(x)));", false),
        ("create table t(a); create index i on t(a) where cast(a as int(x)) > 0;", false),
        ("create view v as select cast(1 as decimal(x));", false),
        ("create view v as select cast(1 as decimal(10, -2)), cast(2 as 'x'(3)), cast(3 as \"int(x)\"), cast(4 as ) as d;", true),
        (&format!("create table t({all}, primary key({all}));"), true),
        (&format!("create table t({all}, primary key({more}));"), false),
        (&format!("create table t({all}, unique({more}));"), false),
        (&format!("create table t({all}); create index i on t({more});"), false),
        (&format!("create view v as {};", selects(500)), true),
        (&format!("create view v as {};", selects(501)), false),
        (&format!("{};", selects(501)), false),
    ] {
        let (dir, short) = (Dir::new("new-schema"), &script[..script.len().min(120)]);
        assert_eq!(!shell(&dir, "a.db", script).contains("Error: wrong: "), good, "{short}");
        is_whole(&dir, "a.db", short);
        if same_version(&dir) {
            assert_eq!(!in_c(&dir, "c.db", script).expect("an answer").contains("rror"), good, "the C library: {short}");
        }
    }
    answers(
        "create table t(a, b default abc); insert into t(a) values (1); select b, typeof(b) from t window; select a from t 'x';",
        "abc|text\n1\n",
    );
    // The smallest whole number is one with its sign only.
    answers(
        "create table t(a default -9223372036854775808, b text default -9223372036854775808, c default ( 1 + 2 ), d default (-9223372036854775808), e default - 5, f default +5, g default (3), x);
         insert into t(x) values(1); select typeof(a), a, b, c, typeof(d), e, f from t; pragma table_info(t);",
        "integer|-9223372036854775808|-9223372036854775808|3|integer|-5|5\n\
         0|a||0|-9223372036854775808|0\n1|b|TEXT|0|-9223372036854775808|0\n2|c||0|1 + 2|0\n3|d||0|-9223372036854775808|0\n\
         4|e||0|- 5|0\n5|f||0|+5|0\n6|g||0|3|0\n7|x||0|NULL|0\n",
    );
}

/// A file that has such a text already, as older versions wrote them, can be read, and its rows can go to another table.
#[test]
fn a_schema_that_the_c_library_refuses_is_still_read() {
    let dir = Dir::new("old-schema");
    let made =
        "create table t(a int) strict, strict; insert into t values(1), (2); create table u(x \"left\", y); insert into u values(3, 4); \
                create view v as select cast('5x' as int(8)) as z;";
    assert_eq!(shell(&dir, "a.db", made), "");
    let mut bytes = std::fs::read(dir.path("a.db")).unwrap();
    for (from, to) in [(&b"strict, strict"[..], &b"strict  strict"[..]), (b"x \"left\"", b"x  left "), (b"int(8)", b"int(x)")] {
        let at = bytes.windows(from.len()).position(|w| w == from).expect("the text is in the file");
        bytes[at..at + to.len()].copy_from_slice(to);
    }
    std::fs::write(dir.path("a.db"), bytes).unwrap();
    if let Some(c) = in_c(&dir, "a.db", "select * from t") {
        assert!(c.contains("malformed"), "{c}");
    }
    let columns = shell(&dir, "a.db", "pragma table_info(u); select z from v; drop view v;");
    assert_eq!(columns, "0|x|left|0|NULL|0\n1|y||0|NULL|0\n5\n");
    let moved = "select sum(a) from t; select x from u; insert into t values(4); create table w as select a from t; drop table t; drop table u; select sum(a) from w;";
    assert_eq!(shell(&dir, "a.db", moved), "3\n3\n7\n");
    is_whole(&dir, "a.db", moved);
}

/// Every word of SQL in the places where a name can be: both say the same.
#[test]
fn words_that_are_names() {
    let words = "abort action add after all alter always analyze and as asc attach autoincrement before begin between by cascade case cast check collate column commit conflict constraint create cross current current_date current_time current_timestamp database default deferrable deferred delete desc detach distinct do drop each else end escape except exclude exclusive exists explain fail filter first following for foreign from full generated glob group groups having if ignore immediate in index indexed initially inner insert instead intersect into is isnull join key last left like limit match materialized natural no not nothing notnull null nulls of offset on or order others outer over partition plan pragma preceding primary query raise range recursive references regexp reindex release rename replace restrict returning right rollback row rows savepoint select set table temp temporary then ties to transaction trigger unbounded union unique update using vacuum values view virtual when where window with without strict rowid";
    let places = [
        "create table W(a)",
        "create table if not exists W(a)",
        "create table u(W)",
        "create table u(a, W text)",
        "create table u(a W)",
        "create table u(a int W, b)",
        "create table u(a W(3))",
        "create index W on t(a)",
        "create table u(\"W\"); create index i on u(W)",
        "create table u(\"W\", a); create index i on u(a) where W > 1",
        "create table u(\"W\" check(W > 1))",
        "create table u(a references W(a))",
        "create table u(a constraint W not null)",
        "create table u(a default W)",
        "create view W as select 1 as x",
        "create view v(W) as select 1",
        "create view v as select a as W from t",
        "create view v as select a W from t",
        "create view v as select a from t as W",
        "create view v as select a from t W where a = 1",
        "create view v as with W as (select 1) select * from W",
        "alter table t rename to W",
        "alter table t rename column a to W",
        "alter table t add column W int",
    ];
    // C takes these: a rule for a foreign key where none is.
    let known = ["create table u(a deferrable)", "create table u(a int deferrable, b)"];
    let mut script = String::from("create table t(a, b);\n");
    let mut cases = Vec::new();
    for place in places {
        for word in words.split(' ') {
            let case = place.replace('W', word);
            if !known.contains(&case.as_str()) {
                script.push_str(&format!("begin;\n{case};\nselect 'made ' || count(*) from sqlite_master;\nrollback;\n"));
                cases.push(case);
            }
        }
    }
    let dir = Dir::new("words");
    let made = |out: &str| out.lines().filter(|l| l.starts_with("made ")).map(String::from).collect::<Vec<_>>();
    let ours = made(&shell(&dir, "", &script));
    assert_eq!(ours.len(), cases.len());
    if same_version(&dir) {
        let c = made(&in_c_lines(&dir, &script).expect("an answer"));
        assert_eq!(c.len(), cases.len());
        let other: Vec<_> = cases.iter().zip(ours.iter().zip(&c)).filter(|(_, (a, b))| a != b).collect();
        assert!(other.is_empty(), "{other:?}");
    }
}

/// `indexed by` and `not indexed` stand behind the table of `update` and `delete`, too.
#[test]
fn update_and_delete_may_name_an_index() {
    answers(
        "create table t(a, b); create index i on t(a); insert into t values(1, 1), (2, 2), (3, 3), (4, 4);
         update t indexed by i set b = b + 10 where a = 1 returning *;
         update or ignore t as x not indexed set b = x.b + 20 where x.a = 2;
         delete from t indexed by i where a = 3 returning a;
         delete from main.t as y not indexed where y.a = 4;
         select * from t indexed by i order by a;",
        "1|11\n3\n1|11\n2|22\n",
    );
}

/// `returning` gives a row as the statement wrote or deleted it, also when a foreign key of the row changes it once more. Subqueries see the
/// table after the change, and one that is not about the row is asked once.
#[test]
fn returning_is_the_row_that_the_statement_wrote() {
    answers(
        "pragma foreign_keys = on; create table n(id integer primary key, up references n(id) on delete cascade on update cascade, v real);
         insert into n values(1, 1, 1), (2, 1, 2), (3, 2, 3), (4, 4, 4), (5, null, 5);
         update n set id = id + 10 where id in (1, 4) returning id, up, v, (select x.up from n x where x.id = n.id);
         delete from n where id in (14, 5) returning id, up, (select count(*) from n x where x.id = n.id), (select count(*) from n);
         select * from n;",
        "11|1|1.0|11\n14|4|4.0|14\n5|NULL|0|4\n14|14|0|4\n2|11|2.0\n3|2|3.0\n11|11|1.0\n",
    );
    answers(
        "pragma foreign_keys = on; create table p(id integer primary key); create table c(id integer primary key, pid references p(id) on delete set null);
         insert into p values(1), (2); insert into c values(1, 1), (2, 1), (3, 2);
         delete from p returning id, (select count(*) from c where pid is null), (select count(*) from p where id > 0);",
        "1|2|1\n2|2|1\n",
    );
}

/// `in (..)` goes through its values in the order of the index, as the C library does, whatever the list or the select has. An `update` sees it.
#[test]
fn values_of_in_come_in_their_order() {
    answers(
        "create table t(id integer primary key, u unique, v, p); create index i on t(v, u); insert into t values(1, 1, 14, 1), (2, 2, 6, 1);
         update t set p = (select sum(x.v) from t x where x.p = t.id) where u in (select u from t where v > 3); select id, p from t order by id;",
        "1|20\n2|NULL\n",
    );
    let table = "create table t(id integer primary key, u unique, v, p); create index j on t(v desc); create index k on t(p, v desc);
         insert into t values(1,1,14,1),(2,2,6,1),(3,9,7,2),(4,5,8,2),(5,'a',1,1),(6,null,9,9);";
    for (query, want) in [
        ("select id from t where u in (9, 1, 5)", "1 4 3"),
        ("select id from t where u in (select u from t where v > 3 order by v desc)", "1 2 4 3"),
        ("select id from t where id in (4, 2, 1)", "1 2 4"),
        ("select id from t where u in ('a', 9, 1.0, 1)", "1 3 5"),
        ("select id from t where v in (6, 14, 8)", "1 4 2"),
        ("select id from t where p = 1 and v in (1, 14, 6)", "1 2 5"),
    ] {
        answers(&format!("{table} {query};"), &want.split(' ').map(|w| format!("{w}\n")).collect::<String>());
    }
}

/// A text in single quotes is the name of a column where no text can be: alone in an index, `unique` and `primary key`, in a foreign key,
/// and where a column begins. `alter table` finds it there, and leaves what is a text.
#[test]
fn a_name_in_single_quotes_changes_with_the_others() {
    for (made, want) in [
        ("create table t(a, b); create index i on t('a')", "t(\"c\", b)|i on t(\"c\")"),
        ("create table t(a, b, unique('A'))", "t(\"c\", b, unique(\"c\"))|NULL"),
        ("create table t(a, b, primary key(b, 'a' collate nocase desc))", "t(\"c\", b, primary key(b, \"c\" collate nocase desc))|NULL"),
        ("create table t('a' 'a', b 'a')", "t(\"c\" 'a', b 'a')"),
        (
            "create table t(a, b default 'a' check (b in ('a') or b > ('a') or (b, 'a') = ('a', b)), constraint 'a' unique(b))",
            "t(\"c\", b default 'a' check (b in ('a') or b > ('a') or (b, 'a') = ('a', b)), constraint 'a' unique(b))|NULL",
        ),
        (
            "create table t(a, b); create index i on t(('a' collate nocase), lower('a'), (('a')), 'a' || 'a', ('a') || b, b || ('a')) where 'a' < b",
            "t(\"c\", b)|i on t((\"c\" collate nocase), lower('a'), ((\"c\")), 'a' || 'a', ('a') || b, b || ('a')) where 'a' < b",
        ),
        ("create table t(a, b); create index i on t(('a' collate nocase) collate binary)", "t(\"c\", b)|i on t(('a' collate nocase) collate binary)"),
        (
            "create table t(a unique, b); create table u(a references 't'('a'), b, foreign key('a') references t('a'))",
            "t(\"c\" unique, b)|NULL|u(a references 't'(\"c\"), b, foreign key('a') references t(\"c\"))",
        ),
    ] {
        let dir = Dir::new("quoted");
        let ask = "select replace(replace(sql, 'CREATE TABLE ', ''), 'CREATE INDEX ', '') from sqlite_schema";
        let got = shell(&dir, "a.db", &format!("{made}; alter table t rename column a to c; {ask};"));
        assert_eq!(got.trim_end().replace('\n', "|"), want, "{made}");
        is_whole(&dir, "a.db", made);
    }
    // The name of the table, too.
    let made = "create table 't'(a primary key); create index i on 't'(a); create table u(a references 't'); insert into t values ('t');";
    let dir = Dir::new("quoted-table");
    let ask = "alter table t rename to v; select sql from sqlite_schema where sql > ''; select a from v where a = 't'";
    let want = "CREATE TABLE \"v\"(a primary key)\nCREATE INDEX i on \"v\"(a)\nCREATE TABLE u(a references \"v\")\nt\n";
    assert_eq!(shell(&dir, "a.db", &format!("{made} {ask};")), want);
    is_whole(&dir, "a.db", made);
}

/// An index whose words nobody can read stops every write of its table. Older versions could make one, and `drop index` is the way out.
#[test]
fn an_index_that_cannot_be_read_can_be_dropped() {
    let dir = Dir::new("unread");
    let made = "create table t(a, abc); insert into t values(1, 2),(3, 4); create index i on t(abc); create index k on t(a);";
    assert_eq!(shell(&dir, "a.db", made), "");
    let path = dir.0.join("a.db");
    let mut bytes = std::fs::read(&path).unwrap();
    let words = b"INDEX i on t(abc)";
    let at = bytes.windows(words.len()).position(|w| w == words).unwrap();
    bytes[at + words.len() - 4..at + words.len() - 1].copy_from_slice(b"xyz");
    std::fs::write(&path, bytes).unwrap();
    let why = "Error: wrong: its index `i` cannot be read: there is no column `xyz`\n";
    assert_eq!(shell(&dir, "a.db", "insert into t values(5, 6);"), why);
    assert_eq!(
        shell(
            &dir,
            "a.db",
            "select count(*) from t; drop index I; drop index if exists i; insert into t values(5, 6); select * from t where a = 5;"
        ),
        "2\n5|6\n"
    );
    is_whole(&dir, "a.db", "after the drop");
}

/// The functions of dates give what they give in the C library, also for a day that the month does not have, for a year before 0 and for
/// `localtime` and `utc`. They were null, or another time, without an error.
#[test]
#[cfg_attr(windows, ignore = "Windows has no files of time zones")]
fn dates_are_those_of_the_c_library() {
    let cases = [
        ("date('2023-02-30')", "2023-03-02"),
        ("date('2023-02-30', 'subsec')", "2023-02-30"),
        ("date('2024-04-31', '+1 month')", "2024-05-31"),
        ("datetime('2023-02-30 24:00')", "2023-03-03 24:00:00"),
        ("julianday('2023-02-30')", "2460005.5"),
        ("datetime('2024-02-30', 'weekday 0')", "2024-03-03 00:00:00"),
        ("date('0000-01-01')", "0000-01-01"),
        ("date('-4713-11-24')", "NULL"),
        ("date(0)", "-4713-11-24"),
        ("date('-4713-11-23')", "NULL"),
        ("date('9999-12-31', '+1 day')", "NULL"),
        ("date('-0044-03-15', '+45 years')", "0001-03-15"),
        ("strftime('%F %Y', '-0044-03-15')", "-044-03-15 -044"),
        ("datetime('2024-06-01 12:00', 'localtime')", "2024-06-01 14:00:00"),
        ("datetime('2024-06-01 12:00', 'utc')", "2024-06-01 10:00:00"),
        ("datetime('2024-06-01 12:00Z', 'utc')", "2024-06-01 12:00:00"),
        ("datetime('2024-03-31 02:30', 'utc')", "2024-03-31 00:30:00"),
        ("datetime('2024-10-27 02:30', 'utc')", "2024-10-27 01:30:00"),
        ("datetime('2024-10-27 00:30', 'localtime')", "2024-10-27 02:30:00"),
        ("datetime('2024-10-27 01:30', 'localtime')", "2024-10-27 02:30:00"),
        ("datetime('1900-07-01', 'localtime')", "1900-07-01 02:00:00"),
        ("datetime('2100-07-01', 'localtime')", "2100-07-01 02:00:00"),
        ("strftime('%k|%l|%I|%P', '2024-01-01 14:05')", "14| 2|02|pm"),
        ("strftime('%k|%l|%e', '2024-01-01 02:05')", " 2| 2| 1"),
        ("strftime('%J', '2023-12-31 23:59:59.999')", "2460310.499999988"),
        ("strftime('%f|%s', '10:20:59.9999', 'subsec')", "59.999|946722060.000"),
        ("strftime('%j|%W|%u|%w', '2023-12-31')", "365|52|7|0"),
        ("strftime('%G', '2023-12-31')", "NULL"),
        ("datetime('12:30', 'subsec')", "2000-01-01 12:30:00.000"),
        ("unixepoch('2024-01-01 00:00:00.25', 'subsec')", "1704067200.25"),
        ("date('2024-01-01', 'unixepoch')", "NULL"),
        ("date('2024-01-01', 'auto')", "2024-01-01"),
        ("date('1700000000', 'unixepoch')", "2023-11-14"),
        ("datetime(1700000000, 'auto')", "2023-11-14 22:13:20"),
        ("datetime(2460000.5, 'auto')", "2023-02-25 00:00:00"),
        ("datetime(1700000000.5, 'unixepoch', 'subsec')", "2023-11-14 22:13:20.500"),
        ("date(2460000.5, 'julianday')", "2023-02-25"),
        ("date('2024-01-01', '+1 day', 'unixepoch')", "NULL"),
        ("datetime('2024-01-31', '+0001-01-01 01:30')", "2025-03-04 01:30:00"),
        ("datetime('2024-01-31', '-0001-01-01')", "2022-12-30 00:00:00"),
        ("datetime('2024-01-31', '-01:30:15')", "2024-01-30 22:29:45"),
        ("datetime('2024-01-31', '+1.5 months')", "2024-03-17 00:00:00"),
        ("datetime('2024-01-31', '-1.5 years')", "2022-08-01 12:00:00"),
        ("date('2024-01-31', '1 day')", "2024-02-01"),
        ("date('2024-01-31', '+1day')", "NULL"),
        ("date('2024-01-31', '+1 fortnight')", "NULL"),
        ("date('2024-01-31', 'floor')", "NULL"),
        ("datetime('2024-01-01 10:00 +05:30')", "2024-01-01 04:30:00"),
        ("datetime('2024-01-01 10:00 +15:00')", "NULL"),
        ("time('24:00')", "24:00:00"),
        ("date('2024-01-01', 'weekday 7')", "NULL"),
        ("date('2024-01-01', null)", "NULL"),
        ("quote(julianday('10:28'))", "2.45154493611111119e+06"),
        // The functions read a text up to its first zero byte.
        ("datetime('now' || char(0)) > '2020'", "1"),
        ("unixepoch('NOW' || char(0) || 'x') > 1e9", "1"),
        ("unixepoch('subsec' || char(0)) > 1e9", "1"),
        ("date('now ')", "NULL"),
        ("datetime('2024-06-01 12:00', 'utc' || char(0) || 'x')", "2024-06-01 10:00:00"),
        ("datetime('2024-06-01 12:00', 'LocalTime' || char(0))", "2024-06-01 14:00:00"),
    ];
    let dir = Dir::new("dates");
    let ask: String = cases.iter().map(|(call, _)| format!("select {call};\n")).collect();
    let mut vow = program("crates/cli/tests/db/sh.vow").command(Target::Native);
    let ran = run(vow.arg("a.db").current_dir(&dir.0).env("TZ", "Europe/Berlin"), ask.as_bytes());
    let got = ran.lossy();
    for ((call, want), got) in cases.iter().zip(got.lines()) {
        assert_eq!(got, *want, "{call}");
    }
    assert_eq!(got.lines().count(), cases.len(), "{got}");
    // One that names no zone: the C library takes UTC then, without a word.
    let mut vow = program("crates/cli/tests/db/sh.vow").command(Target::Native);
    let ran = run(vow.arg("a.db").current_dir(&dir.0).env("TZ", "/no/such/zone"), b"select date('2024-01-01', 'utc');");
    assert_eq!(ran.lossy(), "Error: unsupported: the time zone of this machine cannot be read, which `localtime` and `utc` need\n");
    // The same for `/etc/localtime`, when it is there and cannot be read.
    let ran = program("crates/cli/tests/db/zone_at.vow").run::<&str>(Target::Native, &[], b"", &dir.0);
    assert_eq!(ran.lossy(), "1 0\n");
    // What is another value tomorrow, or on another machine, is not for an index or a check.
    let table = "create table t(a); insert into t values('2024-01-01');";
    for (made, on) in [
        ("create index i on t(date(a, 'localtime'));", "the time zone"),
        ("create index i on t(date(a, 'UTC'));", "the time zone"),
        ("create index i on t(strftime('%d', a, 'utc' || char(0)));", "the time zone"),
        ("create index i on t(date('now' || char(0)));", "the time"),
        ("create index i on t(a) where date('now') > a;", "the time"),
        ("create index i on t(a, unixepoch('subsec'));", "the time"),
        ("create table u(a check (a < datetime(a, 'localtime'))); insert into u values('2024-01-01');", "the time zone"),
    ] {
        let dir = Dir::new("pure");
        let why = format!("Error: wrong: an index or a check of a table cannot depend on {on}\n");
        assert_eq!(shell(&dir, "a.db", &format!("{table} {made}")), why, "{made}");
        is_whole(&dir, "a.db", made);
    }
    let dir = Dir::new("lasting");
    let made = "create index i on t(date(a), strftime('%k %l %J', a)); insert into t values('2023-02-30'),('-4713-11-24 12:00'),(0),('x');";
    assert_eq!(shell(&dir, "a.db", &format!("{table} {made} select count(*) from t where date(a) = '2023-03-02';")), "1\n");
    if same_version(&dir) {
        is_whole(&dir, "a.db", made);
    }
    // These words are a format and a time here, and name no zone.
    let made = "create index j on t(strftime('utc', a), strftime('localtime %d', a), date('utc'), strftime('now', a));";
    assert_eq!(shell(&dir, "b.db", &format!("{table} {made}")), "");
    is_whole(&dir, "b.db", made);
}

/// The limits of the C library for what is deep or wide. A long chain of operators ended the program, and so did a join of 64 tables.
#[test]
fn a_deep_expression_and_a_wide_join_have_limits() {
    let table = "create table t(a, b); insert into t values(1, 'x'),(2, 'y');";
    let too_deep = "Error: wrong: Expression tree is too large (maximum depth 1000)";
    let chain = |op: &str, n: usize| vec!["a"; n].join(&format!(" {op} "));
    let ask = |text: &str| shell(&Dir::new("deep"), "a.db", &format!("{table} {text};"));
    for op in ["or", "and", "||", "+", "=", "is", "like"] {
        let got = ask(&format!("select count(*) from t where ({}) is not null", chain(op, 999)));
        assert_eq!(got, "2\n", "{op}");
        for n in [1001, 20_000] {
            let got = ask(&format!("select {} from t", chain(op, n)));
            assert!(got.starts_with(too_deep), "{n} {op}: {got}");
        }
    }
    for deep in [
        format!("select 1{}", " collate nocase".repeat(20_000)),
        format!("select 1{}", " isnull".repeat(20_000)),
        // Each chain is short enough for itself.
        format!("select {}1{}", "(".repeat(40), format!(" + {})", vec!["1"; 900].join(" + ")).repeat(40)),
        format!("select {}1{}", "abs(".repeat(15), format!(" + {})", vec!["1"; 900].join(" + ")).repeat(15)),
        format!("create index i on t({})", chain("or", 1001)),
        format!("create view v as select {} from t", chain("||", 1001)),
        format!("update t set b = 0 where {}", chain("or", 1001)),
    ] {
        let got = ask(&deep);
        assert!(got.starts_with(too_deep), "{}: {got}", &deep[..60]);
    }
    let joined = |n: usize, by: &str| {
        let from: Vec<String> = (0..n).map(|i| format!("t t{i}")).collect();
        let rule: Vec<String> = (0..n).map(|i| format!("t{i}.a = 2")).collect();
        ask(&format!("select max(t{}.b), count(*) from {} where {}", n - 1, from.join(by), rule.join(" and ")))
    };
    let left = |n: usize| {
        let more: String = (1..n).map(|i| format!(" left join t t{i} on t{i}.a = t{}.a + 1", i - 1)).collect();
        ask(&format!("select count(t1.a), count(t{}.a), count(*) from t t0{more}", n - 1))
    };
    for n in [61, 63, 64] {
        assert_eq!(joined(n, ", "), "y|1\n", "{n}");
        assert_eq!(left(n), "1|0|2\n", "{n}");
    }
    for n in [65, 66, 128, 300] {
        assert!(joined(n, ", ").starts_with("Error: wrong: at most 64 tables in a join"), "{n}");
        assert!(left(n).starts_with("Error: wrong: at most 64 tables in a join"), "{n}");
    }
}

/// A value has at most 1,000,000,000 bytes. What would be longer is an error before it is made: `replace` took 40 GB for one of these,
/// and `zeroblob` gave a shorter one.
#[test]
fn a_value_that_is_too_long_is_not_made() {
    let ask = |text: &str| shell(&Dir::new("long"), "a.db", text);
    for (long, more) in [
        ("length(replace(hex(zeroblob(100000)), '0', hex(zeroblob(100000))))", ""),
        ("length(replace(zeroblob(100000), x'00', zeroblob(10001)))", ""),
        ("length(zeroblob(1000000001))", ""),
        ("length(zeroblob(9223372036854775807))", ""),
        ("length(randomblob(2000000000))", ""),
        ("count(s)", " from (with recursive c(n, s) as (select 1, 'abcdefgh' union all select n + 1, replace(s, 'a', s || s || s || s) from c where n < 9) select s from c)"),
    ] {
        assert_eq!(ask(&format!("select {long}{more};")), "Error: full: string or blob too big\n", "{long}");
    }
    let mixed = "select replace('aXbXc', 'X', 'yy'), replace('aaa', 'a', ''), replace('abc', '', 'z'), quote('it''s'), quote(x'0102'), \
                 hex('ab'), length(randomblob(-5)), length(zeroblob(-1)), 'a' || 1 || x'41', group_concat(a, '; ') from (select 1 a union all select 'z');";
    assert_eq!(ask(mixed), "ayybyyc||abc|'it''s'|X'0102'|6162|1|0|a1A|1; z\n");
    // Null, as in the C library, for `printf`.
    assert_eq!(
        ask("select printf('%2000000000d', 1) is null, printf('%*d', 1000000000, 1) is null, length(printf('%5000d', 1));"),
        "1|1|5000\n"
    );
}

/// The same for values that have to be there first.
#[test]
#[ignore = "needs 4 GB of memory"]
fn a_value_that_is_a_little_too_long_is_not_made() {
    let ask = |text: &str| shell(&Dir::new("huge"), "a.db", text);
    let too_big = "Error: full: string or blob too big\n";
    let two = "from (select zeroblob(500000000) x union all select zeroblob(500000000))";
    for (long, want) in [
        ("select length(zeroblob(1000000000));", "1000000000\n"),
        ("select length(zeroblob(1000000000) || 'a');", too_big),
        ("select length(hex(zeroblob(499999999)));", "999999998\n"),
        ("select length(hex(zeroblob(500000000)));", too_big),
        ("select length(quote(zeroblob(499999998)));", too_big),
        // What stands between the values is not there when there is one value.
        ("select length(concat_ws(zeroblob(1000000000), 'x', null)), concat_ws(null, zeroblob(1000000000), 'x') is null;", "1|1\n"),
        ("select length(concat_ws(zeroblob(1000000000), 'x', ''));", too_big),
        (&format!("select length(group_concat(x, '')) {two};"), too_big),
    ] {
        assert_eq!(ask(long), want, "{long}");
    }
}

/// `sql.quoted` left a zero byte out, so one name became another, and SQLite took a text with one: no other program could open the file.
#[test]
fn a_zero_in_a_name_is_refused() {
    let dir = Dir::new("zero");
    let ran = program("crates/cli/tests/db/zero.vow").run(Target::Native, &["a.db"], b"", &dir.0);
    assert_eq!(ran.lossy(), "0 changed\n1 changed\n\"a\0\"\"b\"\nrefused\nab|1\n");
    for made in [
        "create table \"x\0y\"(a);",
        "create table u(a default 'x\0y');",
        "create view v as select 1 /* \0 */;",
        "alter table ab rename to \"c\0\";",
    ] {
        let got = shell(&dir, "a.db", made);
        assert!(got.starts_with("Error: wrong: the text of a query has a zero in it (line 1, column "), "{got}");
    }
    is_whole(&dir, "a.db", "names with a zero");
}

// ----- reindex --------------------------------------------------------------------------

/// Writes `to` over place number `n` of `from` in the file, as another program or a fault might.
fn spoil(dir: &Dir, file: &str, from: &str, n: usize, to: &str) {
    let mut bytes = std::fs::read(dir.path(file)).expect("read");
    let places: Vec<usize> = (0..bytes.len() - from.len()).filter(|&i| bytes[i..].starts_with(from.as_bytes())).collect();
    assert!(n < places.len(), "{from} stands at {places:?}");
    bytes[places[n]..places[n] + to.len()].copy_from_slice(to.as_bytes());
    std::fs::write(dir.path(file), bytes).expect("write");
}

/// `reindex` fills indexes again from the rows: all, those of a table, one, or those with a collation. Nothing else changes.
#[test]
fn reindex_fills_an_index_again() {
    let dir = Dir::new("reindex");
    let made = "create table t(a unique, b); create index i on t(b collate nocase) where b > ''; create table u(a);
                insert into t values ('first', 'second'), ('third', 'fourth'); insert into u values ('fifth');
                with recursive c(n) as (select 1 union all select n + 1 from c where n < 3000) insert into u select n from c;
                create index j on u(a desc);";
    // The name that is given, and the indexes that it means: of `t.a`, `t.b` and `u.a`.
    for (name, repaired) in [
        ("", [true, true, true]),
        ("t", [true, true, false]),
        ("main.\"T\"", [true, true, false]),
        ("I", [false, true, false]),
        ("sqlite_autoindex_t_1", [true, false, false]),
        ("nocase", [false, true, false]),
        ("binary", [true, false, true]),
        ("rtrim", [false, false, false]),
        ("u", [false, false, true]),
        ("sqlite_schema", [false, false, false]),
    ] {
        let _ = std::fs::remove_file(dir.path("a.db"));
        assert_eq!(shell(&dir, "a.db", made), "");
        let words = ["first", "second", "fifth"];
        for (word, wrong) in words.iter().zip(["fir5t", "sec0nd", "f1fth"]) {
            // The row of a table stands before the entries of its indexes, which came later into the file.
            spoil(&dir, "a.db", word, 1, wrong);
        }
        assert_ne!(shell(&dir, "a.db", "pragma integrity_check;"), "ok\n", "{name}");
        let of = "select count(*) from t where a = 'first'; select count(*) from t where b = 'second' collate nocase and b > '';
                  select count(*) from u where a = 'fifth';";
        assert_eq!(shell(&dir, "a.db", of), "0\n0\n0\n", "{name}: before");
        let want = repaired.map(|r| if r { "1\n" } else { "0\n" }).concat();
        assert_eq!(shell(&dir, "a.db", &format!("reindex {name};{of}")), want, "{name}");
        if repaired.iter().all(|r| *r) {
            is_whole(&dir, "a.db", "reindex");
            assert_eq!(shell(&dir, "a.db", "begin; reindex; delete from u; rollback; select count(*) from u;"), "3001\n");
            is_whole(&dir, "a.db", "reindex that is taken back");
        }
    }
    // An empty name is one, and not all of them.
    for name in ["nobody", "main.nocase", "\"\"", "main.\"\""] {
        let wrong = shell(&dir, "a.db", &format!("reindex {name};"));
        assert!(wrong.contains("there is no table, index or collation `"), "{name}: {wrong}");
    }
}

/// Two rows that are the same for a unique index are an error, and the file is as it was.
#[test]
fn reindex_finds_two_rows_with_one_key() {
    let dir = Dir::new("reindex-unique");
    let made = "create table t(a unique, b); create index i on t(b); insert into t values ('first', 1), ('other', 2);";
    assert_eq!(shell(&dir, "a.db", made), "");
    spoil(&dir, "a.db", "other", 0, "first");
    let before = std::fs::read(dir.path("a.db")).expect("read");
    let got = shell(&dir, "a.db", "reindex;");
    assert!(got.contains("unique: two rows of `t` have the same values"), "{got}");
    assert!(before == std::fs::read(dir.path("a.db")).expect("read"), "the file changed");
}

/// `->` and `->>` on texts that are JSON, with the paths of the C library.
#[test]
fn values_out_of_json() {
    let doc = r#"'{"a":[1,{"b":2.50},"x\u0041\n"],"a b":null,"n":{"n":true},"7":7,"":0,"a":9}'"#;
    let cases = [
        ("->", "'a'", r#"[1,{"b":2.50},"x\u0041\n"]"#),
        ("->>", "'$.a[1]'", r#"{"b":2.50}"#),
        ("->", "'$.a[1].b'", "2.50"),
        ("->>", "'$.a[1].b'", "2.5"),
        ("->", "'$.a[2]'", r#""x\u0041\n""#),
        ("->>", "'$.a[#-1]'", "xA\n"),
        ("->", "'$.a[#-4]'", "NULL"),
        ("->", "'a b'", "null"),
        ("->>", "'$.\"a b\"'", "NULL"),
        ("->>", "'$.n.n'", "1"),
        ("->", "'$.n.n'", "true"),
        ("->>", "7", "NULL"),
        ("->>", "'$.7'", "7"),
        ("->>", "'$.\"\"'", "0"),
        ("->", "'none'", "NULL"),
        ("->", "null", "NULL"),
    ];
    let ask: String = cases.iter().map(|(sign, path, _)| format!("select {doc} {sign} {path};\n")).collect();
    let want: String = cases.iter().map(|(.., want)| format!("{want}\n")).collect();
    answers(&ask, &want);
    answers(
        "select '[1,[2,3]]' ->> 0, '[1,[2,3]]' ->> '[1]', '[1,[2,3]]' -> 1 ->> 1, '[1,[2,3]]' -> -1, ' [ 1 , { } ] ' -> '$', 5 ->> '$', null -> 'a';",
        "1|[2,3]|3|NULL|[1,{}]|5|NULL\n",
    );
    answers(
        r#"select typeof('[1]' ->> 0), typeof('[1.0]' ->> 0), typeof('["1"]' ->> 0), typeof('[1]' -> 0), typeof('[9223372036854775808]' ->> 0), '["\ud83d\ude00\u00e9"]' ->> 0;"#,
        "integer|real|text|text|real|\u{1F600}\u{e9}\n",
    );
    // They are as strong as `||`, and hold in an index.
    answers(
        r#"create table t(j); insert into t values('{"a":2,"b":"x"}'),('{"a":10}'),('{}'); create index i on t(j ->> 'a');
           select j ->> 'a' + 1 from t where j ->> 'a' > 2; select '{"a":1}' ->> 'a' || 'b', j ->> 'b' from t where j ->> 'a' = 2; pragma integrity_check;"#,
        "11\n1b|x\nok\n",
    );
    let deep = |n: usize| format!("select length('{}{}' -> '$');", "[".repeat(n), "]".repeat(n));
    answers(&deep(1000), "2000\n");
    let (one_more, many) = (deep(1001), deep(400_000));
    for (text, why) in [
        (&one_more[..], "malformed JSON"),
        (&many, "malformed JSON"),
        ("select '{a:1}' -> 'a';", "malformed JSON"),
        ("select '[1,]' -> 5;", "malformed JSON"),
        ("select '[01]' -> null;", "malformed JSON"),
        ("select '[1]]' -> 0;", "malformed JSON"),
        ("select '' -> 'a';", "malformed JSON"),
        ("select '[\"\t\"]' -> 0;", "malformed JSON"),
        ("select '{}' -> '$a';", "bad JSON path: '$a'"),
        ("select '[1]' -> '$[1';", "bad JSON path: '$[1'"),
        ("select '[1]' -> '';", "bad JSON path: ''"),
    ] {
        assert_eq!(shell(&Dir::new("json"), "", text), format!("Error: wrong: {why}\n"), "{}", &text[..text.len().min(60)]);
    }
}

/// A cursor has a copy of the page it is at, and looks at the pages above again when it comes back to them. A walk over an index of several
/// levels, in which some entries go over their page, is the same as a sorted list without the index, in both directions.
#[test]
fn a_walk_over_an_index_is_a_sorted_list() {
    let dir = Dir::new("walk");
    let rows = "with recursive c(n) as (select 1 union all select n + 1 from c where n < 4000)
        insert into t select n, case when n % 40 = 0 then printf('%0900d', n) when n % 7 = 0 then null else n * 7919 % 1000 end from c;";
    assert_eq!(shell(&dir, "a.db", &format!("create table t(id integer primary key, a); create index i on t(a); {rows}")), "");
    for sign in ["", " desc"] {
        for rule in ["a >= 0", "a between 100 and 900", "a > 990", "a is null", "a > '0'", "a = 500", "a < 0"] {
            let list = |a: &str| {
                let from = format!("select id, a from t where {} order by {a}{sign}, id{sign}", rule.replacen('a', a, 1));
                shell(&dir, "a.db", &format!("select id, length(a) from ({from});"))
            };
            assert_eq!(list("a"), list("+a"), "{rule}{sign}");
        }
    }
    // The same after half of the rows are gone, and the entries above the leaves with them.
    let gone = "delete from t where id % 2 = 0; delete from t where a between 300 and 700;";
    assert_eq!(shell(&dir, "a.db", &format!("{gone} select count(*) from t where a >= 0;")), "1029\n");
    assert_eq!(
        shell(&dir, "a.db", "select count(*) from t; select count(*), count(a) from (select a from t order by a desc);"),
        "1315\n1315|1029\n"
    );
    is_whole(&dir, "a.db", "half of the rows are gone");
}
