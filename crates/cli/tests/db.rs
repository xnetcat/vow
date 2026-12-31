//! The databases of the library: SQL with the answers that the C library of SQLite 3.45.1 gave, files that it
//! wrote, damage, a crash after each change of a file, several processes on one file, a Postgres and a Redis
//! server that are scripted here, and queries that do not compile.
//!
//! With `VOW_TEST_POSTGRES=postgres://USER:PASSWORD@HOST:PORT/DATABASE` the same program also talks to a real
//! server, in a schema of its own. No Redis server was at hand when this was written.

mod outside;

use outside::*;
use std::io::{BufRead, BufReader, Read, Write};
use std::net::{TcpListener, TcpStream};
use std::path::Path;
use std::process::{Command, Stdio};
use std::sync::Mutex;
use std::thread::JoinHandle;
use std::time::{Duration, Instant};
use vow_core::sha256::sha256;

fn db(name: &str) -> &'static Program {
    program(&format!("crates/cli/tests/db/{name}.vow"))
}

fn data(name: &str) -> Vec<u8> {
    let path = root().join("crates/cli/tests/db").join(name);
    std::fs::read(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()))
}

/// The program as a WebAssembly module in Node. Connections are shared values, so it needs the memory of threads.
fn in_node(name: &str, args: &[&str], stdin: &[u8], dir: &Dir) -> Ran {
    // What this process built. A file that is there already may come from an older one with the same number.
    static BUILT: Mutex<Vec<String>> = Mutex::new(Vec::new());
    let module = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("db-{name}-{}.wasm", std::process::id()));
    {
        let mut built = BUILT.lock().unwrap_or_else(|e| e.into_inner());
        if !built.iter().any(|b| b == name) {
            let file = root().join(format!("crates/cli/tests/db/{name}.vow"));
            let mut build = Command::new(env!("CARGO_BIN_EXE_vow"));
            let ran = run(build.arg("build").arg(file).args(["--target", "wasm", "--threads", "-o"]).arg(&module), b"");
            assert_eq!(ran.status, Some(0), "{}", String::from_utf8_lossy(&ran.stderr));
            built.push(name.to_string());
        }
    }
    let host = root().join("crates/cli/tests/program.mjs");
    run(Command::new("node").arg(host).arg(&module).args(args).current_dir(&dir.0), stdin)
}

/// What the shell answers, where an error is only the word: its text is not that of SQLite.
fn answers(ran: &Ran) -> String {
    String::from_utf8_lossy(&ran.stdout)
        .split_inclusive('\n')
        .map(|l| if l.starts_with("Error: ") { "Error\n".to_string() } else { l.to_string() })
        .collect()
}

fn sql(target: Target, dir: &Dir, file: &str, text: &str) -> String {
    let ran = db("sh").run(target, &[file], text.as_bytes(), &dir.0);
    assert_eq!(ran.status, Some(0), "{text}: {}", String::from_utf8_lossy(&ran.stdout));
    answers(&ran)
}

/// The shell on `a.db`, which may use a processor for so many seconds. Without a status it used more.
fn working(seconds: u32, dir: &Dir, text: &str) -> Ran {
    run_for(seconds, &db("sh").build(Target::Native), &["a.db"], &dir.0, text.as_bytes())
}

// ----- SQLite ---------------------------------------------------------------------------

/// Random scripts, each statement of which had the same answer from the C library. Where a query does not
/// order its rows, that library may give them in another order.
#[test]
fn scripts_answer_as_sqlite_does() {
    let dir = Dir::new("sql");
    let mut n = 0;
    for i in 1.. {
        let name = format!("sql/{i:02}");
        if !root().join("crates/cli/tests/db").join(format!("{name}.sql")).exists() {
            break;
        }
        n += 1;
        let (script, want) = (data(&format!("{name}.sql")), data(&format!("{name}.out")));
        // In memory; one in four also on a disk, and built without the optimiser and as WebAssembly.
        let more: &[(Target, &str)] = if i % 4 == 1 { &[(Target::Native, "a.db"), (Target::Plain, ""), (Target::Wasm, "")] } else { &[] };
        for (target, file) in [(Target::Native, "")].iter().chain(more) {
            let ran = match target {
                Target::Wasm => in_node("sh", &[file], &script, &dir),
                _ => db("sh").run(*target, &[file], &script, &dir.0),
            };
            assert_eq!(ran.status, Some(0), "{name}, {target:?}: {}", String::from_utf8_lossy(&ran.stderr));
            let got = answers(&ran);
            let want = String::from_utf8_lossy(&want);
            let line = got.lines().zip(want.lines()).position(|(a, b)| a != b);
            assert!(got == want, "{name}, {target:?}: line {line:?}: {:?}", line.map(|l| (got.lines().nth(l), want.lines().nth(l))));
        }
        let _ = std::fs::remove_file(dir.path("a.db"));
    }
    assert!(n >= 12, "{n} scripts");
}

const READ: &str = "pragma integrity_check; select count(*), sum(length(pad)), min(k), max(k) from t; \
     select id, k, length(pad) from t where k = 'key 17' or id in (1, 40, 59) order by id; select * from kinds;";
const ROWS: &str = "ok\n60|36600|key 1|key 9\n1|key 1|20\n17|key 17|340\n40|key 40|800\n59|key 59|1180\n\
     1|NULL|1.5|x'00FF'|\u{e9}\n-9223372036854775808|9223372036854775807|-0.1|x''|\n";

/// `log.db` was written by the C library with pages of 512 bytes, long rows, an index, and a log that was never
/// copied back; `old.db` has pages of 1024 bytes and a journal of a transaction that did not end.
#[test]
fn files_of_the_c_library_are_read_and_written() {
    for name in ["log", "old"] {
        let dir = Dir::new("files");
        for end in ["", "-wal", "-journal"] {
            let from = root().join(format!("crates/cli/tests/db/{name}.db{end}"));
            if from.exists() {
                std::fs::copy(from, dir.path(&format!("a.db{end}"))).expect("copy");
            }
        }
        assert_eq!(sql(Target::Native, &dir, "a.db", READ), ROWS, "{name}");
        let change = "begin; update t set pad = pad || 'more' where id % 2 = 0; delete from t where id > 50; commit;";
        assert_eq!(sql(Target::Native, &dir, "a.db", change), "");
        let sums = "pragma integrity_check; select count(*), sum(length(pad)) from t; select count(*) from t where k > 'key 5';";
        let want = "ok\n50|25600\n5\n";
        assert_eq!(sql(Target::Native, &dir, "a.db", sums), want, "{name}");
        // The other way round, where that program is installed.
        let c = Command::new("sqlite3").arg("-list").arg(dir.path("a.db")).arg(sums).output();
        match c {
            Ok(out) => assert_eq!(String::from_utf8_lossy(&out.stdout), want, "sqlite3, {name}"),
            Err(_) => eprintln!("sqlite3 is not installed: it does not read what we wrote"),
        }
    }
}

/// Bytes changed anywhere in a file: an answer or an error, never a crash and no end.
#[test]
fn damaged_files_end_with_an_answer() {
    let dir = Dir::new("damage");
    let whole = data("old.db");
    let mut seed = 7u64;
    let mut next = |n: usize| {
        seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        (seed >> 33) as usize % n
    };
    for i in 0..120 {
        let mut bytes = whole.clone();
        for _ in 0..[1, 1, 3, 20][next(4)] {
            // Most of what steers the reader stands at the beginning of a page.
            let page = next(whole.len() / 1024) * 1024;
            let at = page + if next(3) == 0 { next(1024) } else { next(120) };
            bytes[at] = [0, 255, next(256) as u8, bytes[at] ^ (1 << next(8))][next(4)];
        }
        if next(8) == 0 {
            bytes.truncate(next(whole.len()));
        }
        std::fs::write(dir.path("a.db"), &bytes).expect("write");
        let text =
            format!("{READ} insert into t values(999, 'new', 'x'); update t set k = k || 'y'; delete from t; pragma integrity_check;");
        let ran = db("sh").run(Target::Native, &["a.db"], text.as_bytes(), &dir.0);
        assert!(matches!(ran.status, Some(0 | 1)), "damage {i}: {:?} {}", ran.status, String::from_utf8_lossy(&ran.stderr));
        for end in ["-wal", "-journal", "-shm"] {
            let _ = std::fs::remove_file(dir.path(&format!("a.db{end}")));
        }
    }
}

/// Transfers between accounts on the disk of `std/disk.vow`, which stops after each change in turn and keeps
/// some of what was not synced: every transfer that was reported is there, whole, and the indexes agree. The same when only
/// the program ends there, and the power fails while the next one is at the files.
#[test]
fn a_crash_after_any_write_loses_nothing() {
    let dir = Dir::new("crash");
    for (program, kind, seeds, turns, dies, old) in [
        ("crash", "0", "4", "3", "0", "0"),
        ("crash", "1", "8", "3", "0", "0"),
        ("crash_kv", "0", "10", "9", "0", ""),
        ("crash_kv", "1", "10", "9", "0", ""),
        ("crash", "0", "20", "3", "1", "0"),
        ("crash", "1", "40", "3", "1", "0"),
        ("crash_kv", "0", "10", "9", "1", ""),
        ("crash_kv", "1", "10", "9", "1", ""),
        // With the journal of an earlier transaction, which is over.
        ("crash", "0", "12", "1", "0", "1"),
    ] {
        let ran = db(program).run(Target::Native, &[kind, seeds, turns, dies, old], b"", &dir.0);
        assert!(ran.status == Some(0) && ran.text().ends_with("\n0 wrong\n"), "{program} {kind} {dies} {old}: {}", ran.text());
    }
}

/// Four processes write one file at once, with a journal and with a log.
#[test]
fn several_processes_write_one_file() {
    for mode in ["delete", "wal"] {
        let dir = Dir::new("together");
        let make = format!(
            "pragma journal_mode={mode}; create table acc(id integer primary key, n int); \
             insert into acc values(1, 100), (2, 100); create table log(who int, i int); create index w on log(who, i);"
        );
        assert_eq!(sql(Target::Native, &dir, "a.db", &make), format!("{mode}\n"));
        let one = |who: usize| {
            let mut text = "pragma busy_timeout=60000;".to_string();
            for i in 0..25 {
                text += &format!(
                    "begin immediate; update acc set n = n - 1 where id = 1; update acc set n = n + 1 where id = 2; \
                     insert into log values({who}, {i}); commit; select sum(n) from acc;"
                );
            }
            text
        };
        std::thread::scope(|scope| {
            let all: Vec<_> = (0..4)
                .map(|who| {
                    (
                        who,
                        scope.spawn({
                            let dir = &dir;
                            let text = one(who);
                            move || sql(Target::Native, dir, "a.db", &text)
                        }),
                    )
                })
                .collect();
            for (who, t) in all {
                assert_eq!(t.join().expect("a process"), format!("60000\n{}", "200\n".repeat(25)), "{mode}, {who}");
            }
        });
        let ask = "pragma integrity_check; select n from acc; select count(*), count(distinct who * 100 + i) from log;";
        assert_eq!(sql(Target::Native, &dir, "a.db", ask), "ok\n0\n200\n100|100\n", "{mode}");
    }
}

fn case(name: &str, path: &str, dir: &Dir) -> Ran {
    db("cases").run(Target::Native, &[name, path], b"", &dir.0)
}

fn copy_data(from: &str, to: &Path) {
    std::fs::copy(root().join("crates/cli/tests/db").join(from), to).unwrap_or_else(|e| panic!("{from}: {e}"));
}

/// A link. Windows makes another one for a directory, and has only `\` in it.
fn symlink(to: impl AsRef<str>, at: std::path::PathBuf) -> std::io::Result<()> {
    let to = to.as_ref();
    #[cfg(unix)]
    return std::os::unix::fs::symlink(to, at);
    #[cfg(windows)]
    {
        let to = to.replace('/', "\\");
        let is_dir = at.parent().expect("a directory").join(&to).is_dir();
        if is_dir {
            std::os::windows::fs::symlink_dir(to, at)
        } else {
            std::os::windows::fs::symlink_file(to, at)
        }
    }
}

/// The files beside a database belong to the file, by whatever name it was opened: a log that was looked for beside the link would
/// not be found, and its rows would be gone.
#[test]
fn a_link_leads_to_the_files_beside_the_database() {
    for (name, end) in [("log", "-wal"), ("old", "-journal")] {
        let dir = Dir::new("link");
        std::fs::create_dir(dir.path("real")).expect("directory");
        copy_data(&format!("{name}.db"), &dir.path("real/a.db"));
        copy_data(&format!("{name}.db{end}"), &dir.path(&format!("real/a.db{end}")));
        // A link to a link by way of a directory that is one too, each relative to where it stands.
        symlink("real", dir.path("other")).expect("link");
        symlink("a.db", dir.path("real/b.db")).expect("link");
        symlink("other/b.db", dir.path("c.db")).expect("link");
        // And one that begins at the root.
        symlink(dir.path("real/a.db").to_str().expect("UTF-8"), dir.path("far.db")).expect("link");
        for link in ["c.db", "far.db"] {
            assert_eq!(sql(Target::Native, &dir, link, READ), ROWS, "{name} {link}");
        }
    }
    let dir = Dir::new("link");
    std::fs::create_dir(dir.path("real")).expect("directory");
    // The file is not there yet.
    symlink("real/new.db", dir.path("new.db")).expect("link");
    assert_eq!(sql(Target::Native, &dir, "new.db", "create table t(x); insert into t values(7);"), "");
    assert_eq!(sql(Target::Native, &dir, "real/new.db", "select x from t;"), "7\n");
    assert!(dir.path("new.db").symlink_metadata().expect("the link").is_symlink());
    // A link that leads to itself.
    symlink("round.db", dir.path("round.db")).expect("link");
    assert_eq!(db("sh").run(Target::Native, &["round.db"], b"select 1;", &dir.0).status, Some(1));
    // A store by two names is one store: the second program cannot have it.
    symlink("real/s", dir.path("s")).expect("link");
    let mut first =
        db("kv").command(Target::Native).arg(dir.path("s")).stdin(Stdio::piped()).stdout(Stdio::piped()).spawn().expect("start");
    first.stdin.take().expect("stdin").write_all(b"s a 1\nh 60000\n").expect("write");
    let mut line = String::new();
    BufReader::new(first.stdout.take().expect("stdout")).read_line(&mut line).expect("read");
    let second = db("kv").run(Target::Native, &["real/s"], b"g a\n", &dir.0);
    first.kill().expect("kill");
    first.wait().expect("wait");
    assert!(line == "open\n" && second.status == Some(1) && second.text().contains("another program"), "{line} {second:?}");
}

/// Linux follows 40 links, and Windows 63. A name from the middle of a longer chain would open, but its log would not be where others look for it.
#[test]
fn a_chain_of_too_many_links_is_an_error() {
    let dir = Dir::new("chain");
    let most = if cfg!(windows) { 70 } else { 44 };
    assert_eq!(sql(Target::Native, &dir, "a.db", "pragma journal_mode=wal; create table t(x); insert into t values(7);"), "wal\n");
    assert_eq!(db("kv").run(Target::Native, &["store"], b"s a 1\n", &dir.0).status, Some(0));
    for (name, end) in [("k", "a.db"), ("s", "store")] {
        for i in 1..=most {
            let to = if i == 1 { end.to_string() } else { format!("{name}{}", i - 1) };
            symlink(to, dir.path(&format!("{name}{i}"))).expect("link");
        }
    }
    let files = || {
        let mut v: Vec<_> = std::fs::read_dir(&dir.0).expect("directory").map(|e| e.expect("entry").file_name()).collect();
        v.sort();
        v
    };
    let before = files();
    let ran = db("sh").run(Target::Native, &[&format!("k{most}")], b"insert into t values(8);", &dir.0);
    assert!(ran.status == Some(1) && ran.text().contains("too many symbolic links"), "{ran:?}");
    let ran = db("kv").run(Target::Native, &[&format!("s{most}")], b"g a\n", &dir.0);
    assert!(ran.status == Some(1) && ran.text().contains("too many symbolic links"), "{ran:?}");
    assert_eq!(files(), before, "a file was made beside a link");
    assert_eq!(sql(Target::Native, &dir, "k30", "select x from t;"), "7\n");
    assert_eq!(db("kv").run(Target::Native, &["s30"], b"g a\n", &dir.0).text(), "1\n");
}

/// The head of a store says how many copies came before. A file that says a number to which nothing can be added is no store, and one with the last
/// number is not copied: it goes on as it is.
#[test]
fn a_store_that_was_copied_too_often() {
    let dir = Dir::new("turns");
    let store = |turn: i64, sum: u64| {
        let mut head = b"vowkv 1\n".to_vec();
        head.extend(turn.to_le_bytes());
        head.extend(sum.to_le_bytes());
        head.resize(64, 0);
        std::fs::write(dir.path("s"), head).expect("write");
    };
    for (turn, sum) in [(i64::MAX, 3863486624), (1 << 62, 961208933)] {
        store(turn, sum);
        let ran = db("kv").run(Target::Native, &["s"], b"s a 1\nc\ng a\n", &dir.0);
        assert!(ran.status == Some(1) && ran.text().starts_with("error: "), "{turn}: {ran:?}");
        std::fs::remove_file(dir.path("s")).expect("remove");
    }
    store((1 << 62) - 1, 2425643312);
    let ran = db("kv").run(Target::Native, &["s"], b"s a 1\nc\ng a\n", &dir.0);
    assert!(ran.status == Some(0) && ran.text().starts_with("error: ") && ran.text().ends_with("\n1\n"), "{ran:?}");
    assert_eq!(db("kv").run(Target::Native, &["s"], b"g a\n", &dir.0).text(), "1\n");
}

/// Where nothing may be made, the message is about the rights and not about a file that is missing.
#[cfg(unix)]
#[test]
fn a_directory_that_cannot_be_written() {
    use std::os::unix::fs::PermissionsExt;
    let dir = Dir::new("rights");
    std::fs::create_dir(dir.path("d")).expect("directory");
    assert_eq!(sql(Target::Native, &dir, "d/there.db", "create table t(x); insert into t values(7);"), "");
    std::fs::set_permissions(dir.path("d"), std::fs::Permissions::from_mode(0o555)).expect("mode");
    if std::fs::write(dir.path("d/try"), b"").is_ok() {
        eprintln!("this user may write everything: nothing to see here");
        return;
    }
    let new = db("sh").run(Target::Native, &["d/new.db"], b"select 1;", &dir.0);
    let store = case("empty", "d/s", &dir);
    let there = sql(Target::Native, &dir, "d/there.db", "select x from t; insert into t values(8); select x from t;");
    std::fs::set_permissions(dir.path("d"), std::fs::Permissions::from_mode(0o755)).expect("mode");
    assert!(new.status == Some(1) && new.text().contains("permission denied"), "{new:?}");
    assert!(store.status == Some(1) && store.text().contains("permission denied"), "{store:?}");
    assert_eq!(there, "7\nError\n7\n");
}

/// `commit` with a deferred key that has no partner is refused, also when the schema was forgotten just before: after a `rollback to`,
/// and after a change of a table that was refused. "I do not know" was once taken for "in order".
#[test]
fn a_commit_asks_the_keys_that_wait() {
    let made = "create table p(id integer primary key, k text unique); create index ci on p(k); \
                create table c(id integer primary key, p int references p deferrable initially deferred);";
    let broken = "insert into c values(1, 77);";
    let changes = [
        "create table n(x);",
        "create index pz on p(k);",
        "drop table if exists absent;",
        "alter table p add column z;",
        "create table if not exists p(x);",
        "create view vv as select 1;",
        "drop index ci;",
    ];
    let mut ways: Vec<(String, &str)> = Vec::new();
    for change in changes {
        // The change is refused while the key waits.
        ways.push((format!("begin; {broken} {change}"), "Error\n"));
        ways.push((format!("savepoint a; {broken} {change}"), "Error\n"));
        // It is made before, and going back to a later point forgets the schema.
        ways.push((format!("begin; {change} {broken} savepoint b; rollback to b;"), ""));
        ways.push((format!("savepoint a; {change} {broken} savepoint b; rollback to b;"), ""));
    }
    for (way, said) in ways {
        let end = if way.starts_with("begin") { "commit;" } else { "release a;" };
        for (more, last, rows) in [("", "Error\n", "0\n"), ("insert into p(id, k) values(77, 'x');", "", "1\n")] {
            let dir = Dir::new("waiting");
            assert_eq!(sql(Target::Native, &dir, "a.db", made), "");
            // Without a partner the transaction stays open, and is gone with the program.
            assert_eq!(sql(Target::Native, &dir, "a.db", &format!("{way} {more} {end}")), format!("{said}{last}"), "{way} {more} {end}");
            assert_eq!(sql(Target::Native, &dir, "a.db", "select count(*) from c;"), rows, "{way} {more} {end}");
        }
    }
}

/// Tables that the C library made and that this module cannot read or change whole. What refers to a row, or would change with it, is
/// not known then, so the row stays. `odd.db` has four such tables, each with its parent, and `unread.db` one whose words
/// cannot be read at all.
#[test]
fn rows_stay_when_a_table_that_refers_to_them_cannot_be_used() {
    let dir = Dir::new("odd");
    for (file, parent, why) in [
        ("odd.db", "p_trigger", "it has the trigger `tr`"),
        ("odd.db", "p_index", "its index `ix` cannot be read"),
        ("odd.db", "p_rowid", "without rowid"),
        ("odd.db", "p_check", "there is no function `json_valid`"),
        ("unread.db", "p", "the table `c` cannot be read"),
    ] {
        copy_data(file, &dir.path("a.db"));
        let before = std::fs::read(dir.path("a.db")).expect("read");
        for change in [
            format!("delete from {parent} where id = 1;"),
            format!("delete from {parent};"),
            format!("insert or replace into {parent} values(1, 5);"),
            format!("drop table {parent};"),
        ] {
            let ran = db("sh").run(Target::Native, &["a.db"], change.as_bytes(), &dir.0);
            assert!(ran.text().starts_with("Error: unsupported") && ran.text().contains(why), "{change} {}", ran.text());
        }
        assert!(std::fs::read(dir.path("a.db")).expect("read") == before, "{parent}: the file is another one");
        // A new row is about nothing, and without the keys nobody asks.
        let ask = format!("insert into {parent} values(3, 3); update {parent} set x = 4 where id = 3; select count(*) from {parent};");
        let update = if file == "odd.db" { "" } else { "Error\n" };
        assert_eq!(sql(Target::Native, &dir, "a.db", &ask), format!("{update}3\n"), "{parent}");
        let ask = format!("pragma foreign_keys = off; delete from {parent}; select count(*) from {parent};");
        assert_eq!(sql(Target::Native, &dir, "a.db", &ask), "0\n", "{parent}");
    }
    // And the check of the whole file does not say that all is well.
    for file in ["odd.db", "unread.db"] {
        copy_data(file, &dir.path("a.db"));
        assert!(!sql(Target::Native, &dir, "a.db", "pragma integrity_check;").starts_with("ok"), "{file}");
    }
    assert_eq!(sql(Target::Native, &dir, "a.db", "pragma table_info(c); pragma foreign_key_list(c);"), "Error\nError\n");
}

/// A schema that could not be read whole is not kept for the next statement.
#[test]
fn a_file_of_a_newer_format_is_refused_each_time() {
    let dir = Dir::new("newer");
    assert_eq!(sql(Target::Native, &dir, "a.db", "create table t(x); insert into t values(7);"), "");
    let mut bytes = std::fs::read(dir.path("a.db")).expect("read");
    bytes[47] = 5;
    std::fs::write(dir.path("a.db"), bytes).expect("write");
    assert_eq!(sql(Target::Native, &dir, "a.db", "select x from t; select x from t; insert into t values(8);"), "Error\nError\nError\n");
}

/// A transaction over several files of the C library names a file at the end of each journal. It was committed when that file is
/// gone: then the journal must not undo it.
#[test]
fn a_journal_of_a_transaction_that_was_committed_elsewhere() {
    let with = |other: Option<&str>| {
        let dir = Dir::new("several");
        copy_data("old.db", &dir.path("a.db"));
        std::fs::write(dir.path("there"), b"some journals").expect("write");
        if let Some(name) = other {
            let name = if name.is_empty() { String::new() } else { dir.path(name).to_str().expect("path").to_string() };
            let mut journal = data("old.db-journal");
            if !name.is_empty() {
                // The number of a page that is never in a journal, the name, its length, the sum of its bytes, and the magic number.
                journal.extend((0x4000_0000u32 / 1024 + 1).to_be_bytes());
                journal.extend(name.as_bytes());
                journal.extend((name.len() as u32).to_be_bytes());
                journal.extend(name.bytes().map(u32::from).sum::<u32>().to_be_bytes());
                journal.extend([0xd9, 0xd5, 0x05, 0xf9, 0x20, 0xa1, 0x63, 0xd7]);
            }
            std::fs::write(dir.path("a.db-journal"), journal).expect("write");
        }
        let got = sql(Target::Native, &dir, "a.db", READ);
        assert!(!dir.path("a.db-journal").exists(), "{other:?}: the journal is still there");
        got
    };
    let (kept, undone) = (with(None), with(Some("")));
    assert!(kept != undone && undone == ROWS);
    assert_eq!(with(Some("there")), ROWS);
    assert!(with(Some("gone")) == kept, "a journal whose other file is gone was played back");
}

/// Below format 4 a file has all its indexes from the least to the greatest, also where their text says `desc`.
#[test]
fn an_index_of_an_old_format_goes_up() {
    let made = "create table t(id integer primary key, a, b); create index i on t(a, b     ); \
                with recursive n(i) as (select 1 union all select i + 1 from n where i < 300) insert into t select i, i % 7, i * 37 % 101 from n;";
    let dir = Dir::new("formats");
    assert_eq!(sql(Target::Native, &dir, "a.db", made), "");
    let whole = std::fs::read(dir.path("a.db")).expect("read");
    let at = whole.windows(7).position(|w| w == b"b     )").expect("the text of the index");
    assert_eq!(whole[44..48], [0, 0, 0, 4]);
    let write = |format: u8, text: &[u8; 7]| {
        let mut bytes = std::fs::read(dir.path("a.db")).expect("read");
        bytes[at..at + 7].copy_from_slice(text);
        bytes[47] = format;
        std::fs::write(dir.path("a.db"), bytes).expect("write");
    };
    for format in 1..=3 {
        std::fs::write(dir.path("a.db"), &whole).expect("write");
        write(format, b"b desc)");
        let ask = "pragma integrity_check; select a, b from t where a = 3 order by b desc limit 3; insert into t values(1000, 3, 50.5); \
                   update t set b = b + 1000 where id % 10 = 0; delete from t where id % 11 = 0; pragma integrity_check; \
                   select count(*) from t where a = 3 and b > 1000;";
        let got = sql(Target::Native, &dir, "a.db", ask);
        assert_eq!(got, "ok\n3|99\n3|96\n3|93\nok\n5\n", "format {format}");
        // What was written is in this order too.
        write(4, b"b     )");
        assert_eq!(sql(Target::Native, &dir, "a.db", "pragma integrity_check;"), "ok\n", "format {format}");
        write(4, b"b desc)");
        assert_ne!(sql(Target::Native, &dir, "a.db", "pragma integrity_check;"), "ok\n", "format {format}");
    }
}

/// A transaction that changes many more pages than the cache is to hold takes time in proportion to them. It copied all changed pages
/// for each new one before: minutes for these.
#[test]
fn a_large_transaction_ends_soon() {
    let dir = Dir::new("large");
    let text = "pragma page_size=512; pragma cache_size=10; create table t(id integer primary key, b); \
                with recursive n(i) as (select 1 union all select i + 1 from n where i < 60000) insert into t select i, zeroblob(450) from n; \
                update t set b = zeroblob(451); select count(*), sum(length(b)) from t; pragma integrity_check;";
    let ran = working(60, &dir, text);
    assert_eq!((ran.text(), ran.status), ("60000|27060000\nok\n", Some(0)));
}

/// Pages that say of themselves what cannot be, and chains of pages that lead back: `damaged` at once, whatever is asked.
#[test]
fn a_chain_that_leads_back_is_damage() {
    let dir = Dir::new("chains");
    let made = "pragma page_size=512; create table t(id integer primary key, b); create table old(b); insert into old values(zeroblob(9000)); \
                with recursive n(i) as (select 1 union all select i + 1 from n where i < 60) insert into t select i, 'row ' || i || printf('%.*c', 90, 'x') from n; \
                insert into t values(99, printf('%.*c', 5000, 'Z')); drop table old;";
    assert_eq!(sql(Target::Native, &dir, "a.db", made), "");
    let whole = std::fs::read(dir.path("a.db")).expect("read");
    let u32_at = |at: usize| u32::from_be_bytes(whole[at..at + 4].try_into().expect("four bytes"));
    // Where each page begins, from the second on.
    let pages: Vec<usize> = (512..whole.len()).step_by(512).collect();
    let page =
        |what: &str, is: &dyn Fn(&[u8]) -> bool| *pages.iter().find(|p| is(&whole[**p..**p + 512])).unwrap_or_else(|| panic!("no {what}"));
    let leaf = page("leaf", &|p| p[0] == 13 && p.windows(4).any(|w| w == b"row "));
    let inner = page("inner page", &|p| p[0] == 5);
    let chain = page("page of a long row", &|p| p[4..512].iter().all(|b| *b == b'Z'));
    let free = (u32_at(32) as usize - 1) * 512;
    let number = |at: usize| (at as u32 / 512 + 1).to_be_bytes();
    let first_cell = leaf + usize::from(u16::from_be_bytes([whole[leaf + 8], whole[leaf + 9]]));
    let cases: [(&str, usize, Vec<u8>); 14] = [
        ("more cells than fit", leaf + 3, vec![0xff, 0xff]),
        ("a cell outside of the page", leaf + 8, vec![0xff, 0xff]),
        ("a cell in the head", leaf + 8, vec![0, 1]),
        ("content that begins behind the page", leaf + 5, vec![0x7f, 0xff]),
        ("content that begins behind its first cell", leaf + 5, vec![1, 0xff]),
        ("a hole behind the page", leaf + 1, vec![0x7f, 0xff]),
        ("a hole where a cell is", leaf + 1, whole[leaf + 8..leaf + 10].to_vec()),
        ("bytes lost that are not", leaf + 7, vec![whole[leaf + 7] + 3]),
        ("a record with a long head", first_cell + 2, vec![120]),
        // The pages of the row are there in reverse: this is its last one, and the next one leads to it.
        ("a long row that goes on behind its end", chain, number(chain).to_vec()),
        ("a long row that leads back", chain + 512, number(chain + 512).to_vec()),
        ("free pages that lead back", free, number(free).to_vec()),
        ("a tree that contains itself", inner + 8, number(inner).to_vec()),
        ("a page of no kind", leaf, vec![77]),
    ];
    for (name, at, bytes) in cases {
        let mut damaged = whole.clone();
        damaged[at..at + bytes.len()].copy_from_slice(&bytes);
        for text in [
            "pragma integrity_check;",
            "select count(*), sum(length(b)) from t;",
            "insert into t values(500, zeroblob(3000)), (501, zeroblob(30000)); update t set b = b || 'y'; delete from t; pragma integrity_check;",
        ] {
            std::fs::write(dir.path("a.db"), &damaged).expect("write");
            let ran = working(20, &dir, text);
            assert!(matches!(ran.status, Some(0 | 1)), "{name}: {text} {ran:?}");
            if text.starts_with("pragma") {
                assert_ne!(ran.text(), "ok\n", "`integrity_check` does not see: {name}");
            }
            let _ = std::fs::remove_file(dir.path("a.db-journal"));
        }
    }
}

/// A parameter that is not a number is null, so that an index never has one.
#[test]
fn what_is_not_a_number_is_null() {
    let dir = Dir::new("nan");
    let ran = case("nan", "", &dir);
    let puts: String = (0..9).map(|i| format!("put {i}: 1\n")).collect();
    let want = "select count(*) from t where x is null: 2\nselect count(*) from t where x < 100: 7\nnot null: constraint: n.x cannot be null\ntext(\"ok\")\n";
    assert_eq!(ran.text(), format!("{puts}{want}"));
}

/// The log has the rows of the database: it is for the same people.
#[cfg(unix)]
#[test]
fn files_beside_a_database_have_its_mode() {
    use std::os::unix::fs::PermissionsExt;
    for (mode, want) in [(0o600, "600"), (0o640, "640")] {
        for (kind, beside) in [("wal", format!("-wal {want}\n")), ("delete", String::new())] {
            let dir = Dir::new("modes");
            assert_eq!(
                sql(Target::Native, &dir, "a.db", &format!("pragma journal_mode={kind}; create table t(x); insert into t values(1);")),
                format!("{kind}\n")
            );
            std::fs::set_permissions(dir.path("a.db"), std::fs::Permissions::from_mode(mode)).expect("mode");
            assert_eq!(case("modes", "a.db", &dir).text(), format!(" {want}\n{beside}"), "{kind}");
        }
    }
    // Two users of one group share a database, and one of them has a umask of 077.
    let strict = |dir: &Dir, program: &str, args: &[&str], input: &[u8]| {
        let mut shell = Command::new("sh");
        shell.args(["-c", "umask 077; exec \"$0\" \"$@\""]).arg(db(program).command(Target::Native).get_program()).args(args);
        run(shell.current_dir(&dir.0), input)
    };
    let of = |dir: &Dir, name: &str| dir.path(name).metadata().expect(name).permissions().mode() & 0o777;
    let dir = Dir::new("umask");
    assert_eq!(strict(&dir, "sh", &["a.db"], b"pragma journal_mode=wal; create table t(x); insert into t values(1);").text(), "wal\n");
    assert_eq!(of(&dir, "a.db"), 0o600, "a new database is as the umask says");
    std::fs::set_permissions(dir.path("a.db"), std::fs::Permissions::from_mode(0o664)).expect("mode");
    assert_eq!(strict(&dir, "cases", &["modes", "a.db"], b"").text(), " 664\n-wal 664\n");
    // The other file of a store, and the one for its lock.
    std::fs::write(dir.path("s"), b"").expect("write");
    std::fs::set_permissions(dir.path("s"), std::fs::Permissions::from_mode(0o664)).expect("mode");
    assert_eq!(strict(&dir, "kv", &["s"], b"s a 1\nc\ng a\n").text(), "1\n");
    assert_eq!([of(&dir, "s-b"), of(&dir, "s-lock")], [0o664; 2]);
    // The next copy goes back to the first name, which is gone by then, and so may the lock be.
    for mode in [0o600, 0o664] {
        std::fs::set_permissions(dir.path("s-b"), std::fs::Permissions::from_mode(mode)).expect("mode");
        std::fs::remove_file(dir.path("s-lock")).expect("remove");
        assert_eq!(db("kv").run(Target::Native, &["s"], b"s a 2\nc\ng a\n", &dir.0).text(), "2\n");
        assert!(!dir.path("s-b").exists());
        assert_eq!([of(&dir, "s"), of(&dir, "s-lock")], [mode; 2]);
        assert_eq!(db("kv").run(Target::Native, &["s"], b"c\ng a\n", &dir.0).text(), "2\n");
        assert_eq!(of(&dir, "s-b"), mode);
    }
}

/// A link beside a database is not followed, wherever it leads: whoever may write in the directory could lead the files of root anywhere.
#[cfg(unix)]
#[test]
fn a_link_beside_a_database_is_an_error() {
    for (program, base, side, args, input) in [
        ("kv", "s", "s-lock", &["s"][..], &b"s a 1\n"[..]),
        ("kv", "s", "s-b", &["s"], b"s a 1\nc\n"),
        ("sh", "a.db", "a.db-journal", &["a.db"], b"create table t(x);"),
        ("sh", "w.db", "w.db-wal", &["w.db"], b"pragma journal_mode=wal; create table t(x);"),
    ] {
        for there in [false, true] {
            let dir = Dir::new("side-link");
            std::fs::write(dir.path(base), "").expect("write");
            if there {
                std::fs::write(dir.path("else"), "").expect("write");
            }
            std::os::unix::fs::symlink("else", dir.path(side)).expect("a link");
            let ran = db(program).run(Target::Native, args, input, &dir.0);
            let said = format!("{side} {there}: {:?} {}{}", ran.status, ran.text(), String::from_utf8_lossy(&ran.stderr));
            if side == "s-b" && !there {
                // At the free name of a store a link that leads nowhere goes away, as anything else there does before the next copy is made.
                assert!(ran.status == Some(0) && dir.path(side).symlink_metadata().is_ok_and(|m| m.is_file()), "{said}");
            } else {
                assert!(said.contains("too many symbolic links"), "{said}");
            }
            assert_eq!(std::fs::read(dir.path("else")).ok(), there.then(Vec::new), "{said}");
        }
    }
}

/// Whoever reads a database looks for a journal beside it. That does not wait for a pipe behind a link.
#[cfg(unix)]
#[test]
fn a_journal_that_leads_to_a_pipe_holds_nobody_up() {
    let dir = Dir::new("journal-pipe");
    assert_eq!(db("sh").run(Target::Native, &["a.db"], b"create table t(x); insert into t values(1);", &dir.0).text(), "");
    assert!(Command::new("mkfifo").arg(dir.path("pipe")).status().expect("mkfifo").success());
    std::os::unix::fs::symlink("pipe", dir.path("a.db-journal")).expect("a link");
    let ran = db("sh").run(Target::Native, &["a.db"], b"select x from t;", &dir.0);
    let said = format!("{} {}", ran.text(), String::from_utf8_lossy(&ran.stderr));
    assert!(said.contains("too many symbolic links"), "{said}");
}

/// A store goes from one of its two files to the other and back. What somebody else puts at the name that is free is not written into, by whatever name it
/// is known elsewhere.
#[cfg(unix)]
#[test]
fn a_store_writes_into_no_file_that_it_did_not_make() {
    for hard in [false, true] {
        let dir = Dir::new("store-link");
        std::fs::write(dir.path("else"), "mine").expect("write");
        let mut child =
            db("kv").command(Target::Native).arg(dir.path("s")).stdin(Stdio::piped()).stdout(Stdio::piped()).spawn().expect("start");
        let ready = dir.path("ready");
        let lines = format!("s a 1\nc\nf {}\nc\ng a\n", ready.display());
        child.stdin.take().expect("stdin").write_all(lines.as_bytes()).expect("write");
        let mut out = BufReader::new(child.stdout.take().expect("stdout"));
        let mut said = String::new();
        out.read_line(&mut said).expect("read");
        assert!(!dir.path("s").exists() && dir.path("s-b").exists());
        if hard {
            std::fs::hard_link(dir.path("else"), dir.path("s")).expect("a link");
        } else {
            std::os::unix::fs::symlink("else", dir.path("s")).expect("a link");
        }
        std::fs::write(ready, "").expect("write");
        out.read_to_string(&mut said).expect("read");
        assert!(child.wait().expect("wait").success(), "{said}");
        assert_eq!((said.as_str(), &*std::fs::read(dir.path("else")).expect("read")), ("open\n1\n", &b"mine"[..]), "{hard}");
        // The store is whole, and in a file of its own.
        assert_eq!(db("kv").run(Target::Native, &["s"], b"g a\nk\n", &dir.0).text(), "1\n");
        assert!(dir.path("s").symlink_metadata().expect("the store").is_file() && !dir.path("s-b").exists());
    }
}

/// Whoever may write in the directory of a store can put a file of their own at its name while it is open. The copy is for the people of the file that is open.
#[cfg(unix)]
#[test]
fn a_copy_of_a_store_is_for_the_people_of_the_open_one() {
    use std::os::unix::fs::PermissionsExt;
    let dir = Dir::new("store-swap");
    for (name, mode) in [("s", 0o600), ("theirs", 0o666)] {
        std::fs::write(dir.path(name), "").expect("write");
        std::fs::set_permissions(dir.path(name), std::fs::Permissions::from_mode(mode)).expect("mode");
    }
    assert_eq!(db("kv").run(Target::Native, &["s"], b"s a 1\nm s old\nm theirs s\nc\ng a\n", &dir.0).text(), "1\n");
    assert_eq!(dir.path("s-b").metadata().expect("the copy").permissions().mode() & 0o777, 0o600);
    // As root the owner counts, too.
    let run = |fails: Option<u64>| {
        let (it, _) = db("kv").interpret_raw(|w| {
            w.add_file("/s", "");
            w.set_owner("/s", 1000, 100);
            w.add_file("/theirs", "mine");
            w.set_owner("/theirs", 2000, 200);
            w.add_file("/again", "mine");
            w.set_owner("/again", 2000, 200);
            w.set_args(&["kv", "/s"]);
            w.set_stdin("s a 1\nm /s /old\nm /theirs /s\nc\nm /again /s\nc\ng a\n");
            if let Some(n) = fails {
                w.fail_at(n, 1);
            }
        });
        it
    };
    let it = run(None);
    assert_eq!((it.output(), it.world().owner_of("/s"), it.world().owner_of("/s-b")), (&b"1\n"[..], Some((1000, 100)), None));
    // Whichever operation is not allowed, also the one that takes their file away: nothing of the store is in it.
    let mut kept = 0;
    for n in 0..it.world().operations() {
        let it = run(Some(n));
        for name in ["/s", "/s-b", "/theirs", "/again"] {
            if it.world().owner_of(name) == Some((2000, 200)) {
                assert_eq!(it.world().file(name), Some(&b"mine"[..]), "{n}: {name}");
                kept += usize::from(name == "/s");
            }
        }
    }
    assert!(kept > 0, "no failure left their file at the name");
}

/// What root makes beside a file of another user belongs to that user, as with the C library. A file that was there already is given to nobody: whoever may
/// write in the directory could have put any other there. The program runs in the interpreter, where it is root.
#[test]
fn files_beside_a_database_belong_to_its_owner() {
    let owners = |ready: &dyn Fn(&mut vow_backend::World)| {
        let (it, status) = db("kv").interpret(|w| {
            w.add_file("/s", "");
            ready(w);
            w.set_args(&["kv", "/s"]);
            w.set_stdin("s a 1\nc\ng a\n");
        });
        assert_eq!((status, &*String::from_utf8_lossy(it.output())), (0, "1\n"));
        // A copy goes to the other file, and the first one is gone.
        assert_eq!(it.world().owner_of("/s"), None);
        ["/s-b", "/s-lock"].map(|name| it.world().owner_of(name).expect(name))
    };
    assert_eq!(owners(&|w| w.set_owner("/s", 1000, 100)), [(1000, 100); 2]);
    // Only the group is another one.
    assert_eq!(owners(&|w| w.set_owner("/s", 0, 100)), [(0, 100); 2]);
    let there = owners(&|w| {
        w.set_owner("/s", 1000, 100);
        w.add_file("/s-lock", "");
    });
    assert_eq!(there, [(1000, 100), (0, 0)]);
    // Whoever is not root gives nothing away.
    assert_eq!(owners(&|_| {}), [(0, 0); 2]);
}

/// A step that breaks a rule of the schema is an error, and not one that another process ran.
#[test]
fn a_migration_that_fails_is_not_one_that_was_done() {
    let dir = Dir::new("steps");
    let ran = case("steps", "", &dir);
    let text = ran.text();
    assert!(
        text.starts_with("migrate: unique: migration `one email`: ") && text.ends_with("select count(*) from vow_migrations: 1\n"),
        "{text}"
    );
    // Eight processes at once: each step is run by one of them.
    std::thread::scope(|scope| {
        let all: Vec<_> = (0..8).map(|_| scope.spawn(|| case("together", "a.db", &dir))).collect();
        for t in all {
            assert_eq!(t.join().expect("a process").text(), "migrated\n");
        }
    });
    assert_eq!(sql(Target::Native, &dir, "a.db", "select n from h; select count(*) from vow_migrations;"), "11\n3\n");
}

/// SQLite itself, which every Python has, and this library keep out of each other's way: they lock the same bytes in the same order.
#[test]
fn sqlite_and_this_library_wait_for_each_other() {
    let dir = Dir::new("both");
    let python = |script: &str| {
        let mut c = Command::new(if cfg!(windows) { "python" } else { "python3" });
        c.arg("-c").arg(format!("import sqlite3, sys\nc = sqlite3.connect('a.db', timeout=0, isolation_level=None)\n{script}"));
        c.current_dir(&dir.0).stdin(Stdio::piped()).stdout(Stdio::piped());
        c
    };
    let ask = |text: &str| sql(Target::Native, &dir, "a.db", &format!("pragma busy_timeout=0; {text}"));
    let made = run(&mut python("c.execute('create table t(x)')\nc.execute('insert into t values(1)')"), b"");
    assert_eq!(made.status, Some(0), "{made:?}");
    for (begin, read, written) in
        [("begin", "1", ""), ("begin immediate", "1", "Error\nError\n"), ("begin exclusive", "Error", "Error\nError\n")]
    {
        let hold = format!("c.execute('{begin}')\nif '{begin}' == 'begin': c.execute('select * from t').fetchall()\nprint('ready', flush=True)\nsys.stdin.read()\nc.execute('commit')");
        let mut theirs = python(&hold).spawn().expect("python");
        let mut ready = [0; 5];
        theirs.stdout.as_mut().expect("stdout").read_exact(&mut ready).expect("ready");
        assert_eq!(ask("select count(*) from t;"), format!("0\n{read}\n"), "{begin}");
        assert_eq!(ask("begin immediate; rollback;"), format!("0\n{written}"), "{begin}");
        drop(theirs.stdin.take());
        assert!(theirs.wait().expect("wait").success(), "{begin}");
    }
    // And the other way round, while a statement runs that takes long.
    let long = "with recursive n(i) as (select 1 union all select i + 1 from n where i < 100000) select count(*) from n a, n b;";
    let mut ours = db("sh").command(Target::Native);
    let mut ours = ours.arg("a.db").current_dir(&dir.0).stdin(Stdio::piped()).stdout(Stdio::null()).spawn().expect("start");
    ours.stdin.take().expect("stdin").write_all(format!("begin exclusive; insert into t values(2); {long}").as_bytes()).expect("write");
    // `begin exclusive` is `begin immediate` here (docs/DATABASES.md): others may read, and not write.
    let count = "print(c.execute('select count(*) from t').fetchone()[0])\ntry: c.execute('begin immediate')\nexcept sqlite3.OperationalError as e: print(e)";
    let mut said = String::new();
    for _ in 0..200 {
        said = run(&mut python(count), b"").lossy();
        if said.trim() != "1" {
            break;
        }
    }
    ours.kill().expect("kill");
    ours.wait().expect("wait");
    assert_eq!(said.lines().collect::<Vec<_>>(), ["1", "database is locked"]);
    // What was not committed is gone, whoever looks first.
    assert_eq!(ask("insert into t values(3); select count(*) from t;"), "0\n2\n");
    let whole =
        run(&mut python("print(c.execute('pragma integrity_check').fetchone()[0], c.execute('select sum(x) from t').fetchone()[0])"), b"");
    assert_eq!(whole.lossy().trim(), "ok 4");
}

/// A program with the C library that has `a.db` open and does one statement after the other.
struct Theirs {
    child: std::process::Child,
    input: std::process::ChildStdin,
    output: BufReader<std::process::ChildStdout>,
}

impl Theirs {
    fn open(dir: &Dir) -> Theirs {
        let script = "import sqlite3, sys\nc = sqlite3.connect('a.db', timeout=0, isolation_level=None)\nfor q in sys.stdin:\n  try: print(c.execute(q).fetchall(), flush=True)\n  except Exception as e: print(e, flush=True)";
        let mut c = Command::new(if cfg!(windows) { "python" } else { "python3" });
        let mut child = c.args(["-c", script]).current_dir(&dir.0).stdin(Stdio::piped()).stdout(Stdio::piped()).spawn().expect("python");
        let (input, output) = (child.stdin.take().expect("stdin"), child.stdout.take().expect("stdout"));
        Theirs { child, input, output: BufReader::new(output) }
    }

    fn ask(&mut self, statement: &str) -> String {
        writeln!(self.input, "{statement}").expect("write");
        let mut line = String::new();
        self.output.read_line(&mut line).expect("read");
        line.trim_end().to_string()
    }

    /// It ends without a chance to put anything in order.
    fn kill(mut self) {
        self.child.kill().expect("kill");
        self.child.wait().expect("wait");
    }
}

impl Drop for Theirs {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

/// In two of its modes the C library leaves the journal of a transaction that is over, and on Windows has it open. Both go on reading and writing.
#[test]
fn a_journal_that_is_over_stops_nobody() {
    for mode in ["truncate", "persist", "delete"] {
        let dir = Dir::new("over");
        let ask = |text: &str| sql(Target::Native, &dir, "a.db", &format!("pragma busy_timeout=0; {text}"));
        let mut theirs = Theirs::open(&dir);
        assert_eq!(theirs.ask(&format!("pragma journal_mode={mode}")), format!("[('{mode}',)]"));
        assert_eq!(theirs.ask("create table t(x)"), "[]");
        assert_eq!(theirs.ask("insert into t values(1)"), "[]");
        assert_eq!(dir.path("a.db-journal").exists(), mode != "delete", "{mode}");
        assert_eq!(ask("select count(*) from t;"), "0\n1\n", "{mode}");
        // Beside somebody who reads there is no exclusive lock, with which a journal could be taken away.
        assert_eq!(theirs.ask("begin"), "[]");
        assert_eq!(theirs.ask("select x from t"), "[(1,)]");
        assert_eq!(ask("select count(*) from t;"), "0\n1\n", "{mode}, beside a reader");
        assert_eq!(theirs.ask("commit"), "[]");
        assert_eq!(dir.path("a.db-journal").exists(), mode != "delete", "{mode}");
        // Somebody who writes and has not touched the file yet does not stop who reads.
        assert_eq!(theirs.ask("begin immediate"), "[]");
        assert_eq!(theirs.ask("insert into t values(2)"), "[]");
        assert_eq!(ask("select count(*) from t; insert into t values(100);"), "0\n1\nError\n", "{mode}");
        assert_eq!(theirs.ask("commit"), "[]", "{mode}");
        assert_eq!(ask("insert into t values(3); insert into t values(4); select count(*) from t;"), "0\n4\n", "{mode}");
        assert_eq!(theirs.ask("insert into t values(5)"), "[]", "{mode}");
        assert_eq!(theirs.ask("select sum(x) from t"), "[(15,)]", "{mode}");
        assert_eq!(ask("select sum(x) from t;"), "0\n15\n", "{mode}");
        assert_eq!(theirs.ask("pragma integrity_check"), "[('ok',)]", "{mode}");
    }
}

/// A program with the C library is killed in a transaction, with pages of it in the file and before that. In each mode whoever comes next
/// finds the file as it was, byte for byte.
#[test]
fn a_transaction_of_the_c_library_that_was_killed_is_undone() {
    for mode in ["truncate", "persist", "delete"] {
        for touched in [true, false] {
            let dir = Dir::new("killed");
            let mut theirs = Theirs::open(&dir);
            assert_eq!(theirs.ask(&format!("pragma journal_mode={mode}")), format!("[('{mode}',)]"));
            theirs.ask("create table t(id integer primary key, b)");
            theirs.ask("with recursive n(i) as (select 1 union all select i + 1 from n where i < 600) insert into t select i, printf('old %0400d', i) from n");
            // So `persist` has the journal of a transaction with many pages.
            theirs.ask("update t set b = replace(b, 'old', 'OLD')");
            let before = std::fs::read(dir.path("a.db")).expect("read");
            if touched {
                theirs.ask("pragma cache_size=5");
            }
            theirs.ask("begin");
            assert_eq!(theirs.ask("update t set b = replace(b, 'OLD', 'new')"), "[]");
            let journal = std::fs::read(dir.path("a.db-journal")).expect("a journal");
            assert_eq!(std::fs::read(dir.path("a.db")).map_or(true, |now| now != before), touched, "{mode}: the pages went to the file");
            assert!(!touched || journal[0] != 0, "{mode}: a journal that is needed");
            theirs.kill();
            assert_eq!(sql(Target::Native, &dir, "a.db", "select count(*) from t where b like 'OLD%';"), "600\n", "{mode} {touched}");
            assert!(std::fs::read(dir.path("a.db")).expect("read") == before, "{mode} {touched}: the file differs");
            assert_eq!(
                sql(Target::Native, &dir, "a.db", "insert into t values(0, 'x'); select count(*) from t;"),
                "601\n",
                "{mode} {touched}"
            );
            assert_eq!(Theirs::open(&dir).ask("pragma integrity_check"), "[('ok',)]", "{mode} {touched}");
        }
    }
}

/// A journal beside an empty file is from another database that had its name. The C library puts nothing back from it, either.
#[test]
fn a_journal_beside_an_empty_file_is_not_its_own() {
    for ours in [true, false] {
        let dir = Dir::new("empty");
        copy_data("old.db-journal", &dir.path("a.db-journal"));
        std::fs::write(dir.path("a.db"), b"").expect("write");
        let count = "select count(*) from sqlite_master";
        if ours {
            assert_eq!(sql(Target::Native, &dir, "a.db", &format!("{count};")), "0\n");
        } else {
            assert_eq!(Theirs::open(&dir).ask(count), "[(0,)]");
        }
        assert_eq!(std::fs::read(dir.path("a.db")).expect("read"), b"", "{ours}");
    }
}

/// Opening a file that somebody else has does not wait: how long a query waits is only said afterwards.
#[test]
fn a_file_in_use_is_opened_at_once() {
    let dir = Dir::new("in-use");
    assert_eq!(sql(Target::Native, &dir, "a.db", "pragma journal_mode=wal; create table t(x); insert into t values(1);"), "wal\n");
    let long = "with recursive n(i) as (select 1 union all select i + 1 from n where i < 100000) select count(*) from n a, n b;";
    let mut first =
        db("sh").command(Target::Native).arg(dir.path("a.db")).stdin(Stdio::piped()).stdout(Stdio::null()).spawn().expect("start");
    first.stdin.take().expect("stdin").write_all(format!("begin immediate; {long}").as_bytes()).expect("write");
    // The first call checks the program.
    db("sh").build(Target::Native);
    let start = Instant::now();
    let mut said = String::new();
    // Before the other one has it there is an answer, and one that waits takes at least five seconds each time.
    let at_once = loop {
        let quick = within(Duration::from_secs(4), || {
            said = answers(&db("sh").run(Target::Native, &["a.db"], b"pragma busy_timeout=0; select x from t;", &dir.0))
        });
        if !quick || said == "0\nError\n" || start.elapsed() > PATIENCE {
            break quick;
        }
    };
    first.kill().expect("kill");
    first.wait().expect("wait");
    assert!(said == "0\nError\n" && at_once, "{said} {at_once}");
    assert_eq!(sql(Target::Native, &dir, "a.db", "select x from t;"), "1\n");
}

/// The C library trusts the index of the log, `-shm`, as long as another process has it open. We do not write to it, so nobody may have
/// it when we write to the log: what we committed would be written over. The lock on the database alone does not say so when a process was killed,
/// because the system takes its locks away one after the other.
#[test]
fn nobody_has_the_index_of_the_log_when_we_use_it() {
    let busy = "busy: somebody else uses the database";
    let want = format!(
        "insert into t values(1) returning x: {busy}\nselect count(*) from t: {busy}\ninsert into t values(2) returning x: 2\nselect count(*) from t: 1\n"
    );
    // The second time it can only be read.
    for only_read in [false, true] {
        let dir = Dir::new("index");
        let index = dir.path("a.db-shm");
        std::fs::write(&index, b"").expect("write");
        let mut may = std::fs::metadata(&index).expect("the index").permissions();
        may.set_readonly(only_read);
        std::fs::set_permissions(&index, may).expect("permissions");
        assert_eq!(case("index", "a.db", &dir).text(), want, "{only_read}");
    }
}

/// A lock to read is in the way of one to write and of no other, in files and on the disk in memory.
#[test]
fn a_disk_says_which_locks_are_in_the_way() {
    let ran = case("kinds", "", &Dir::new("kinds"));
    assert_eq!(ran.text(), "none: 0 0\nread: 0 1\nwrite: 1 1\n".repeat(2));
}

// ----- std/kv.vow -----------------------------------------------------------------------

/// `kv.write_later` and then a write of nothing, a handle from before the power failed, a value of 5 MiB, and reads that ask for more
/// than one call of the system gives.
#[test]
fn single_cases_of_a_store() {
    let dir = Dir::new("kv-cases");
    let later: String = (0..5).map(|i| format!("later {i}: ok\n")).collect();
    assert_eq!(case("later", "", &dir).text(), format!("{later}nothing: ok\nthe old handle: bad handle\n5 keys\n"));
    let reads = "3: bcd\n1073741825: bcdef\n4294967299: bcdef\n9223372036854775807: bcdef\n";
    assert_eq!(case("big", "s", &dir).text(), format!("put: ok\n5242880 bytes, the same: true\n{reads}"));
}

/// What cannot be made certain is an error: a directory that may be written and not read cannot be synced.
#[cfg(unix)]
#[test]
fn a_directory_that_cannot_be_synced_is_an_error() {
    use std::os::unix::fs::PermissionsExt;
    let dir = Dir::new("closed");
    std::fs::create_dir(dir.path("d")).expect("directory");
    std::fs::set_permissions(dir.path("d"), std::fs::Permissions::from_mode(0o300)).expect("mode");
    if std::fs::read_dir(dir.path("d")).is_ok() {
        eprintln!("this user may read everything: nothing to see here");
        return;
    }
    let ran = case("empty", "d/s", &dir);
    std::fs::set_permissions(dir.path("d"), std::fs::Permissions::from_mode(0o700)).expect("mode");
    assert_eq!((ran.status, ran.text()), (Some(1), "open: permission denied\n"));
}

#[test]
fn a_store_keeps_its_keys() {
    for target in [Target::Native, Target::Plain] {
        let dir = Dir::new("kv");
        let run = |text: &str| db("kv").run(target, &["s"], text.as_bytes(), &dir.0);
        let ran = run("s b 1\ns a 2\nb c 3\nb a 9\nu b\ng a\nw\ng a\ng b\np\nn\no\nr a c 9\nc\nk\ng c\nd c\nd c\nn\n");
        assert_eq!(ran.text(), "2\n9\nnone\na=9\nc=3\n.\n2\na=9\n.\n3\n1\n", "{target:?}");
        // What follows the last whole record is dropped: a write that a crash cut off.
        // `c` has moved the store to its second file.
        let path = dir.path("s-b");
        let mut bytes = std::fs::read(&path).expect("read");
        bytes.extend([7; 30]);
        std::fs::write(&path, &bytes).expect("write");
        assert_eq!(run("g a\ns z 1\no\ng z\nn\n").text(), "9\n1\n2\n", "{target:?}");
    }
}

/// A second process cannot open a store that is open, and can when the first one is killed.
#[test]
fn a_store_has_one_process() {
    let dir = Dir::new("kv-two");
    let mut first =
        db("kv").command(Target::Native).arg(dir.path("s")).stdin(Stdio::piped()).stdout(Stdio::piped()).spawn().expect("start");
    first.stdin.take().expect("stdin").write_all(b"s a 1\nh 60000\n").expect("write");
    let mut line = String::new();
    BufReader::new(first.stdout.take().expect("stdout")).read_line(&mut line).expect("read");
    assert_eq!(line, "open\n");
    let second = db("kv").run(Target::Native, &["s"], b"g a\n", &dir.0);
    assert!(second.status == Some(1) && second.text().starts_with("error: "), "{second:?}");
    first.kill().expect("kill");
    first.wait().expect("wait");
    assert_eq!(db("kv").run(Target::Native, &["s"], b"g a\n", &dir.0).text(), "1\n");
}

// ----- Postgres -------------------------------------------------------------------------

/// The next client, which has to come in time.
fn accept(listener: &TcpListener) -> TcpStream {
    listener.set_nonblocking(true).expect("a listener that does not wait");
    let start = Instant::now();
    loop {
        match listener.accept() {
            Ok((client, _)) => {
                client.set_nonblocking(false).expect("a client that waits");
                client.set_read_timeout(Some(PATIENCE)).expect("timeout");
                return client;
            }
            Err(e) if e.kind() == std::io::ErrorKind::WouldBlock && start.elapsed() < PATIENCE => {
                std::thread::sleep(Duration::from_millis(5))
            }
            Err(e) => panic!("nobody came: {e}"),
        }
    }
}

/// A server for one client on a port of its own.
fn serve(f: impl FnOnce(TcpStream) + Send + 'static) -> (u16, JoinHandle<()>) {
    let listener = TcpListener::bind("127.0.0.1:0").expect("bind");
    let port = listener.local_addr().expect("address").port();
    let thread = std::thread::spawn(move || f(accept(&listener)));
    (port, thread)
}

fn msg(kind: u8, body: &[u8]) -> Vec<u8> {
    let mut out = vec![kind];
    out.extend((body.len() as u32 + 4).to_be_bytes());
    out.extend(body);
    out
}

/// The length and the rest of a message, whose first byte was read.
fn body(c: &mut TcpStream) -> Option<Vec<u8>> {
    let mut n = [0; 4];
    c.read_exact(&mut n).ok()?;
    let mut out = vec![0; (u32::from_be_bytes(n) as usize).checked_sub(4)?];
    c.read_exact(&mut out).ok()?;
    Some(out)
}

fn message(c: &mut TcpStream) -> Option<(u8, Vec<u8>)> {
    let mut kind = [0; 1];
    c.read_exact(&mut kind).ok()?;
    Some((kind[0], body(c)?))
}

fn hmac(key: &[u8], text: &[u8]) -> [u8; 32] {
    let mut block = [0u8; 64];
    block[..key.len()].copy_from_slice(key);
    let with = |x: u8, rest: &[u8]| sha256(&[&block.map(|b| b ^ x)[..], rest].concat());
    with(0x5c, &with(0x36, text))
}

const LETTERS: &[u8] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";

fn base64(b: &[u8]) -> String {
    let mut out = String::new();
    for c in b.chunks(3) {
        let n = c.iter().fold(0u32, |n, b| n << 8 | u32::from(*b)) << (8 * (3 - c.len()));
        (0..4).for_each(|i| out.push(if i <= c.len() { LETTERS[(n >> (18 - 6 * i) & 63) as usize] as char } else { '=' }));
    }
    out
}

const READY: &[u8] = b"Z\0\0\0\x05I";

/// The part of the server in RFC 5802 with SHA-256, for the password `secret`. `twist` changes what it says last.
fn scram(c: &mut TcpStream, twist: fn(String) -> String) -> bool {
    scram_for(c, b"secret", twist)
}

fn scram_for(c: &mut TcpStream, password: &[u8], twist: fn(String) -> String) -> bool {
    body(c).expect("startup");
    c.write_all(&msg(b'R', b"\0\0\0\x0aSCRAM-SHA-256\0\0")).expect("write");
    let (_, first) = message(c).expect("first");
    let first = String::from_utf8(first).expect("text");
    let bare = first[first.find("n=").expect("a user")..].to_string();
    let nonce = bare.split("r=").nth(1).expect("a nonce").to_string();
    let salt = b"some salt";
    let challenge = format!("r={nonce}server,s={},i=4096", base64(salt));
    c.write_all(&msg(b'R', &[b"\0\0\0\x0b", challenge.as_bytes()].concat())).expect("write");
    let Some((_, last)) = message(c) else { return false };
    let last = String::from_utf8(last).expect("text");
    let (without, proof) = last.split_once(",p=").expect("a proof");
    let mut u = hmac(password, &[&salt[..], b"\0\0\0\x01"].concat());
    let mut salted = u;
    for _ in 1..4096 {
        u = hmac(password, &u);
        (0..32).for_each(|i| salted[i] ^= u[i]);
    }
    let client = hmac(&salted, b"Client Key");
    let text = format!("{bare},{challenge},{without}");
    let signature = hmac(&sha256(&client), text.as_bytes());
    let want: Vec<u8> = client.iter().zip(signature).map(|(a, b)| a ^ b).collect();
    let good = proof == base64(&want) && without == format!("c=biws,r={nonce}server");
    let answer = twist(format!("v={}", base64(&hmac(&hmac(&salted, b"Server Key"), text.as_bytes()))));
    if good {
        c.write_all(&[msg(b'R', &[b"\0\0\0\x0c", answer.as_bytes()].concat()), msg(b'R', b"\0\0\0\0"), READY.to_vec()].concat())
            .expect("write");
    } else {
        c.write_all(&msg(b'E', b"SFATAL\0C28P01\0Mwrong password\0\0")).expect("write");
    }
    good
}

fn ask(port: u16, password: &str, more: &str, text: &str) -> Ran {
    let dir = Dir::new("postgres");
    let address = format!("postgres://ada:{password}@127.0.0.1:{port}/shop?connect_timeout=5{more}");
    db("postgres").run(Target::Native, &[&address], text.as_bytes(), &dir.0)
}

#[test]
fn a_password_is_proved_and_not_sent() {
    let (port, server) = serve(|mut c| {
        assert!(scram(&mut c, |s| s));
        assert_eq!(message(&mut c).expect("the end").0, b'X');
    });
    let ran = ask(port, "secret", "", "");
    assert_eq!((ran.status, ran.text()), (Some(0), ""));
    server.join().expect("server");
    let (port, server) = serve(|mut c| assert!(!scram(&mut c, |s| s)));
    let ran = ask(port, "wrong", "", "");
    assert!(ran.status == Some(1) && ran.text().contains("wrong password"), "{ran:?}");
    server.join().expect("server");
    // A server that does not know the password cannot say this.
    let (port, server) = serve(|mut c| assert!(scram(&mut c, |s| s.replace("v=", "v=A").chars().take(46).collect())));
    let ran = ask(port, "secret", "", "select 1\n");
    assert!(ran.status == Some(1) && ran.text().starts_with("error: "), "{ran:?}");
    server.join().expect("server");
}

/// Servers that ask for the password itself, that say it is good without a proof, that have no TLS where it
/// was asked for, and that send nonsense: all of them are an error, and the password was not sent.
#[test]
fn a_server_that_lies_gets_nothing() {
    let cases: [(&str, &[u8], &str); 14] = [
        ("the password in clear", b"R\0\0\0\x08\0\0\0\x03", ""),
        ("md5", b"R\0\0\0\x0c\0\0\0\x05abcd", ""),
        ("kerberos", b"R\0\0\0\x08\0\0\0\x07", ""),
        ("only channel binding", b"R\0\0\0\x1c\0\0\0\x0aSCRAM-SHA-256-PLUS\0\0", ""),
        ("many rounds", b"R\0\0\0\x17\0\0\0\x0aSCRAM-SHA-256\0\0R\0\0\0\x20\0\0\0\x0br=x,s=c2FsdA==,i=2147483647", ""),
        ("another protocol", b"HTTP/1.1 400 Bad Request\r\n\r\n", ""),
        ("a long message", b"R\x7f\xff\xff\xff", ""),
        ("a negative length", b"R\xff\xff\xff\xff", ""),
        ("a length of nothing", b"R\0\0\0\0", ""),
        ("no login", b"Z\0\0\0\x05I", ""),
        ("nothing", b"", ""),
        ("no TLS", b"N", "&sslmode=require"),
        ("an error for TLS", b"E", "&sslmode=require"),
        ("text behind the answer for TLS", b"SR\0\0\0\x08\0\0\0\0Z\0\0\0\x05I", "&sslmode=require"),
    ];
    for (name, says, more) in cases {
        let (port, server) = serve(move |mut c| {
            body(&mut c).expect("startup");
            let _ = c.write_all(says);
            let _ = c.shutdown(std::net::Shutdown::Write);
            let mut heard = Vec::new();
            let _ = c.read_to_end(&mut heard);
            assert!(!heard.windows(6).any(|w| w == b"secret"), "{name}: the password was sent");
        });
        let ran = ask(port, "secret", more, "select 1\n");
        assert!(ran.status == Some(1) && ran.text().starts_with("error: "), "{name}: {ran:?}");
        server.join().unwrap_or_else(|_| panic!("{name}"));
    }
}

/// A parameter goes beside the text of the query. Rows of all types, an error that leaves the connection as it
/// was, and a server that goes away.
#[test]
fn a_query_and_its_parameters() {
    let (port, server) = serve(|mut c| {
        body(&mut c).expect("startup");
        c.write_all(&[&msg(b'R', b"\0\0\0\0")[..], READY].concat()).expect("write");
        let mut heard = Vec::new();
        let mut round = |answer: &[u8]| {
            loop {
                let (kind, text) = message(&mut c).expect("a message");
                heard.push((kind, text));
                if kind == b'S' {
                    break;
                }
            }
            c.write_all(answer).expect("write");
        };
        let column =
            |name: &str, oid: u32| [name.as_bytes(), b"\0\0\0\0\0\0\0", &oid.to_be_bytes(), b"\0\x08\xff\xff\xff\xff\0\0"].concat();
        let row = |cells: &[Option<&[u8]>]| {
            let mut out = (cells.len() as u16).to_be_bytes().to_vec();
            for c in cells {
                match c {
                    Some(c) => out.extend([&(c.len() as u32).to_be_bytes()[..], c].concat()),
                    None => out.extend(u32::MAX.to_be_bytes()),
                }
            }
            msg(b'D', &out)
        };
        let columns = [("a", 20), ("b", 701), ("c", 25), ("d", 17), ("e", 16), ("f", 25)].map(|(n, o)| column(n, o)).concat();
        round(
            &[
                msg(b'1', b""),
                msg(b't', b"\0\x01\0\0\0\x19"),
                msg(b'T', &[b"\0\x06", &columns[..]].concat()),
                msg(b'2', b""),
                row(&[Some(b"-7"), Some(b"1.5"), Some(b"x|y"), Some(b"\\x00ff"), Some(b"t"), None]),
                msg(b'C', b"SELECT 1\0"),
                READY.to_vec(),
            ]
            .concat(),
        );
        round(&[msg(b'E', b"SERROR\0C23505\0Mtwice\0\0"), READY.to_vec()].concat());
        let all: Vec<u8> = heard.iter().flat_map(|(_, b)| b.clone()).collect();
        let has = |x: &[u8]| all.windows(x.len()).any(|w| w == x);
        assert!(has(b"select $1") && has(b"it's; drop") && !has(b"select it's"), "{}", String::from_utf8_lossy(&all));
    });
    let ran = ask(port, "secret", "&sslmode=disable", "select ?\tt:it's; drop\ninsert into t values (1)\nselect 2\n");
    server.join().expect("server");
    let text = String::from_utf8_lossy(&ran.stdout);
    let lines: Vec<&str> = text.lines().collect();
    assert!(lines.len() == 4 && lines[0].starts_with("int(-7) | real(1.5) | ") && lines[0].ends_with(" | int(1) | null"), "{text}");
    assert!(lines[1] == "1 rows, 0 changed" && lines[2].contains("twice") && lines[3].starts_with("error: "), "{text}");
}

/// Answers the messages of one round after another, as Postgres does: `says` gives for the text of a statement the rows, of one or
/// two columns, or the code and the text of an error.
fn postgres(c: &mut TcpStream, mut says: impl FnMut(&str) -> Result<Vec<String>, [&'static str; 2]>) {
    body(c).expect("startup");
    c.write_all(&[&msg(b'R', b"\0\0\0\0")[..], READY].concat()).expect("write");
    let words = |b: &[u8]| b.split(|b| *b == 0).map(|w| String::from_utf8_lossy(w).into_owned()).collect::<Vec<_>>();
    let mut known: Vec<(String, String)> = Vec::new();
    let (mut now, mut failed, mut tx, mut out) = (String::new(), false, b'I', Vec::new());
    while let Some((kind, text)) = message(c) {
        let mut w = words(&text);
        if kind == b'S' || kind == b'Q' {
            failed &= kind == b'Q';
        }
        if failed {
            continue;
        }
        match kind {
            b'P' => {
                known.insert(0, (w.remove(0), w.remove(0)));
                out.extend(msg(b'1', b""));
            }
            b'B' => {
                now = known.iter().find(|k| k.0 == w[1]).expect("a statement").1.clone();
                out.extend(msg(b'2', b""));
            }
            b'D' => {
                // It asks about what was bound, and not about a statement.
                assert_eq!(w[0], "P");
                let q = &now;
                out.extend(if q.starts_with("select") {
                    let names: &[&str] = if q.contains("name, body") { &["name", "body"] } else { &["n"] };
                    let columns = names.iter().map(|n| [n.as_bytes(), b"\0\0\0\0\0\0\0\0\0\0\x19\xff\xff\xff\xff\xff\xff\0\0"].concat());
                    msg(b'T', &[&(names.len() as u16).to_be_bytes()[..], &columns.collect::<Vec<_>>().concat()].concat())
                } else {
                    msg(b'n', b"")
                });
            }
            b'E' | b'Q' => {
                let q = if kind == b'Q' { w.remove(0) } else { now.clone() };
                match says(&q) {
                    Ok(rows) => {
                        for r in &rows {
                            out.extend(msg(b'D', &[&b"\0\x01"[..], &(r.len() as u32).to_be_bytes(), r.as_bytes()].concat()));
                        }
                        out.extend(msg(b'C', if rows.is_empty() { b"INSERT 0 1\0" } else { b"SELECT 1\0" }));
                        tx = if q.starts_with("begin") {
                            b'T'
                        } else if q.starts_with("commit") || q.starts_with("rollback") {
                            b'I'
                        } else {
                            tx
                        };
                    }
                    Err([code, why]) => {
                        out.extend(msg(b'E', format!("SERROR\0C{code}\0M{why}\0\0").as_bytes()));
                        failed = kind == b'E';
                        tx = if tx == b'I' { b'I' } else { b'E' };
                    }
                }
                if kind == b'Q' {
                    out.extend(msg(b'Z', &[tx]));
                }
            }
            b'S' => out.extend(msg(b'Z', &[tx])),
            _ => {}
        }
        if c.write_all(&std::mem::take(&mut out)).is_err() {
            break;
        }
    }
}

/// Of two processes that make the table of the migrations at once, Postgres refuses one with a `unique` error: it tries again. A step
/// with such an error, whose row is not there, has failed.
#[test]
fn migrations_on_postgres() {
    let (port, server) = serve(|mut c| {
        let (mut tries, mut heard) = (0, Vec::new());
        postgres(&mut c, |q| {
            heard.push(q.to_string());
            if q.starts_with("create table if not exists vow_migrations") {
                tries += 1;
                if tries == 1 {
                    return Err(["23505", "duplicate key value violates unique constraint \"pg_type_typname_nsp_index\""]);
                }
            }
            match q {
                _ if q.starts_with("create unique index") => Err(["23505", "could not create unique index \"email\""]),
                _ if q.starts_with("select count") => Ok(vec!["1".into()]),
                _ => Ok(Vec::new()),
            }
        });
        assert_eq!(tries, 2);
        assert!(!heard.iter().any(|q| q.contains("table orders")) && heard.iter().any(|q| q.starts_with("rollback")), "{heard:?}");
    });
    let ran = case("steps", &format!("postgres://ada@127.0.0.1:{port}/shop"), &Dir::new("steps-pg"));
    server.join().expect("server");
    let text = ran.text();
    assert!(text.starts_with("migrate: unique: migration `one email`: could not create unique index"), "{text}");
}

/// The time to connect ends with the connection: a query may take longer. A server that says nothing, or a byte now and then, is
/// given up.
#[test]
fn time_to_connect() {
    let (port, server) = serve(|mut c| {
        postgres(&mut c, |_| {
            std::thread::sleep(Duration::from_millis(1800));
            Ok(vec!["1".into()])
        })
    });
    let dir = Dir::new("time");
    let program = db("postgres");
    program.build(Target::Native);
    let ask = |port: u16| {
        let address = format!("postgres://ada:secret@127.0.0.1:{port}/shop?connect_timeout=1");
        program.run(Target::Native, &[&address], b"select 1\n", &dir.0)
    };
    let ran = ask(port);
    assert_eq!(ran.text(), "text(\"1\")\n1 rows, 0 changed\n");
    server.join().expect("server");
    for drips in [false, true] {
        let (port, server) = serve(move |mut c| {
            body(&mut c).expect("startup");
            // The head of a message of 100 bytes, and then one after the other.
            let _ = c.write_all(b"R\0\0\0\x68");
            // Until the client goes, which it does not while each byte gives it new time.
            let start = Instant::now();
            loop {
                assert!(start.elapsed() < PATIENCE, "the client stays");
                std::thread::sleep(Duration::from_millis(150));
                if drips && c.write_all(b"x").is_err() {
                    break;
                }
                let mut one = [0];
                // macOS refuses a limit (EINVAL) once the client is gone.
                if c.set_read_timeout(Some(Duration::from_millis(1))).is_err() || matches!(c.read(&mut one), Ok(0)) {
                    break;
                }
            }
        });
        let ran = ask(port);
        assert!(ran.status == Some(1) && ran.text().contains("timed out"), "{drips}: {ran:?}");
        server.join().expect("server");
    }
}

/// More rounds of the hash than anybody asks for, and messages without an end that nobody asked for.
#[test]
fn a_server_cannot_keep_a_client_busy() {
    let (port, server) = serve(|mut c| {
        body(&mut c).expect("startup");
        c.write_all(&msg(b'R', b"\0\0\0\x0aSCRAM-SHA-256\0\0")).expect("write");
        let (_, first) = message(&mut c).expect("first");
        let first = String::from_utf8_lossy(&first).into_owned();
        let nonce = first.split("r=").nth(1).expect("a nonce");
        let challenge = format!("r={nonce}more,s=c2FsdA==,i=600001");
        c.write_all(&msg(b'R', &[b"\0\0\0\x0b", challenge.as_bytes()].concat())).expect("write");
        assert!(message(&mut c).is_none_or(|m| m.0 != b'p'), "it went along with it");
    });
    let ran = ask(port, "secret", "", "");
    assert!(ran.status == Some(1) && ran.text().contains("600"), "{ran:?}");
    server.join().expect("server");
    let (port, server) = serve(|mut c| {
        body(&mut c).expect("startup");
        c.write_all(&[&msg(b'R', b"\0\0\0\0")[..], READY].concat()).expect("write");
        message(&mut c).expect("a query");
        let many = msg(b'A', b"\0\0\0\x01news\0what\0").repeat(1000);
        for _ in 0..10_000 {
            if c.write_all(&many).is_err() {
                return;
            }
        }
        panic!("ten million messages were taken");
    });
    let ran = ask(port, "secret", "", "select 1\n");
    assert!(ran.status == Some(0) && ran.text().starts_with("error: "), "{ran:?}");
    server.join().expect("server");
}

/// Nobody finds a part of a password in a message, wherever the address was cut at a character that is written in another way there.
#[test]
fn an_address_that_is_wrong_shows_no_password() {
    let dir = Dir::new("address");
    for scheme in ["postgres", "redis", "rediss"] {
        for c in ["@", "/", "?", "#", ":", "[", "]", "%", "%4", "%zz", "@@", "/@", "?@", "@/", " ", "\\"] {
            for user in ["ada", ""] {
                let address = format!("{scheme}://{user}:geh{c}eim@127.0.0.1:1/0");
                let ran = db(if scheme == "postgres" { "postgres" } else { "redis" }).run(Target::Native, &[&address], b"", &dir.0);
                let all = [ran.stdout, ran.stderr].concat();
                let text = String::from_utf8_lossy(&all);
                assert!(matches!(ran.status, Some(1 | 2)) && !text.contains("geh") && !text.contains("eim"), "{address}: {text}");
            }
        }
    }
}

/// An address in which the user or the password was cut off is not one of another server, with that part of the password as the host or the port.
#[test]
fn an_address_that_was_cut_leads_nowhere() {
    let dir = Dir::new("cut");
    let listener = std::net::TcpListener::bind("127.0.0.1:0").expect("listen");
    listener.set_nonblocking(true).expect("nonblocking");
    let port = listener.local_addr().expect("address").port();
    for scheme in ["postgres", "redis", "rediss"] {
        for c in ["#", "?", "/"] {
            let address = format!("{scheme}://127.0.0.1:{port}{c}geheim@127.0.0.1:1/0");
            let ran = db(if scheme == "postgres" { "postgres" } else { "redis" }).run(Target::Native, &[&address], b"", &dir.0);
            let text = String::from_utf8_lossy(&[ran.stdout, ran.stderr].concat()).into_owned();
            assert!(matches!(ran.status, Some(1 | 2)) && text.contains("%23") && !text.contains("geheim"), "{address}: {text}");
            assert!(listener.accept().is_err(), "{address}: somebody was asked");
        }
    }
}

/// `?` is a parameter outside of texts, names and comments only, also where a text has backslashes.
#[test]
fn where_parameters_are() {
    let (port, server) = serve(|mut c| {
        let mut heard = Vec::new();
        postgres(&mut c, |q| {
            heard.push(q.to_string());
            Ok(vec!["1".into()])
        });
        assert_eq!(
            heard,
            ["select E'a''b\\'?', $1", "select 'a\\', $1, '?'", "select $a$?$a$, \"?\", $1 /* ? /* ? */ ? */", "select $1 -- ?\r, $2 --"]
        );
    });
    let ran =
        ask(port, "secret", "", "select E'a''b\\'?', ?\tt:x\nselect 'a\\', ?, '?'\tt:x\nselect $a$?$a$, \"?\", ? /* ? /* ? */ ? */\tt:x\nselect ? -- ?\r, ? --\tt:x\tt:y\n");
    server.join().expect("server");
    assert_eq!(ran.text(), "text(\"1\")\n1 rows, 0 changed\n".repeat(4));
}

/// The statements of `pg.txt` against a real server, when one is named.
#[test]
fn a_real_server() {
    let Ok(address) = std::env::var("VOW_TEST_POSTGRES") else {
        eprintln!("VOW_TEST_POSTGRES is not set: no real Postgres server was asked");
        return;
    };
    let dir = Dir::new("real");
    let ran = db("postgres").run(Target::Native, &[&address], &data("pg.txt"), &dir.0);
    let want = data("pg.out");
    let text = String::from_utf8_lossy(&ran.stdout).replace(&"x".repeat(300_000), "300000 times x");
    assert_eq!((ran.status, text), (Some(0), String::from_utf8_lossy(&want).to_string()));
}

/// Lets a client in and gives `says` the messages of one round after another, up to the `Sync` or the simple query, or the end of the lines of a
/// copy. What it writes goes to the client.
fn rounds(c: &mut TcpStream, mut says: impl FnMut(&[(u8, Vec<u8>)], &mut TcpStream) -> Vec<u8>) {
    body(c).expect("startup");
    c.write_all(&[&msg(b'R', b"\0\0\0\0")[..], READY].concat()).expect("write");
    let mut round = Vec::new();
    while let Some(m) = message(c) {
        let ends = matches!(m.0, b'S' | b'Q' | b'c' | b'f');
        round.push(m);
        if ends {
            let out = says(&std::mem::take(&mut round), c);
            if c.write_all(&out).is_err() {
                break;
            }
        }
    }
}

fn fault(code: &str) -> Vec<u8> {
    msg(b'E', format!("SERROR\0C{code}\0Mno\0\0").as_bytes())
}

/// The prepared statements of a server: `at` keeps them as the messages of a round say, and the names of the closed ones.
#[derive(Default)]
struct Statements(Vec<Vec<u8>>, Vec<Vec<u8>>);

impl Statements {
    fn at(&mut self, round: &[(u8, Vec<u8>)]) {
        for (kind, text) in round {
            let name = text.split(|b| *b == 0).next().unwrap_or_default();
            match kind {
                b'P' => {
                    assert!(!self.0.iter().any(|n| n == name), "{:?} is there already", String::from_utf8_lossy(name));
                    self.0.push(name.to_vec());
                }
                b'C' => {
                    assert_eq!(name[0], b'S', "it closes a statement");
                    self.0.retain(|n| n != &name[1..]);
                    self.1.push(name[1..].to_vec());
                }
                b'Q' => assert!(!text.starts_with(b"deallocate"), "the program has statements of its own"),
                _ => {}
            }
        }
    }
}

const RAN: &[u8] = b"2\0\0\0\x04n\0\0\0\x04C\0\0\0\x09CALL\0Z\0\0\0\x05I";

/// A statement that has begun to run is sent once, whatever its error is: a procedure can have committed. Only when the server refuses the prepared
/// statement itself, before it is bound, it is sent again, and once. The one that does not fit any more is closed.
#[test]
fn a_statement_that_ran_is_not_sent_again() {
    // What the server says to the second round, and to the third one if there is to be one.
    let ran = |code: &str| [&msg(b'2', b"")[..], &msg(b'n', b""), &fault(code), READY].concat();
    let stale = |code: &str| [&fault(code)[..], READY].concat();
    let again = [&msg(b'3', b"")[..], &msg(b'1', b""), RAN].concat();
    let twice = [&msg(b'3', b"")[..], &fault("0A000"), READY].concat();
    type Case = (&'static str, Vec<u8>, Option<Vec<u8>>);
    let cases: [Case; 7] = [
        ("0A000 while it runs", ran("0A000"), None),
        ("26000 while it runs", ran("26000"), None),
        ("0A000 of the statement", stale("0A000"), Some(again.clone())),
        ("26000 of the statement", stale("26000"), Some(again)),
        ("another error of the statement", stale("42P01"), None),
        ("always", stale("0A000"), Some(twice)),
        ("in a transaction", [&fault("0A000")[..], b"Z\0\0\0\x05E"].concat(), None),
    ];
    for (name, second, third) in cases {
        let sent = 2 + usize::from(third.is_some());
        let tx = name == "in a transaction";
        let (port, server) = serve(move |mut c| {
            let (mut n, mut all) = (0, Statements::default());
            rounds(&mut c, |round, _| {
                all.at(round);
                if round[0].0 == b'Q' {
                    return [&msg(b'C', b"BEGIN\0")[..], b"Z\0\0\0\x05T"].concat();
                }
                n += 1;
                match n {
                    1 if tx => [&msg(b'1', b"")[..], &RAN[..RAN.len() - 1], b"T"].concat(),
                    1 => [&msg(b'1', b"")[..], RAN].concat(),
                    2 => second.clone(),
                    3 => third.clone().unwrap_or_default(),
                    _ => panic!("{name}: it was sent {n} times"),
                }
            });
            assert_eq!(n, sent, "{name}");
            assert_eq!(all.1, if sent == 3 { vec![b"vow_1".to_vec()] } else { vec![] }, "{name}");
        });
        let ran = ask(port, "secret", "", if tx { "\\begin\ncall p()\ncall p()\n" } else { "call p()\ncall p()\n" });
        server.join().unwrap_or_else(|_| panic!("{name}"));
        let last = ran.text().lines().last().unwrap_or_default().to_string();
        assert_eq!(last.starts_with("error: "), !(sent == 3 && name != "always"), "{name}: {}", ran.text());
    }
}

/// The server has no more than 250 statements of this library, also in a transaction, and none is left of those that were given up. Those that the
/// program has made with `prepare` stay.
#[test]
fn prepared_statements_are_closed_on_the_server() {
    let (port, server) = serve(|mut c| {
        let (mut all, mut most, mut sent) = (Statements::default(), 0, 0);
        rounds(&mut c, |round, _| {
            all.at(round);
            most = most.max(all.0.len());
            if round[0].0 == b'Q' {
                return [&msg(b'C', b"BEGIN\0")[..], b"Z\0\0\0\x05T"].concat();
            }
            sent += 1;
            let closed = round.iter().filter(|m| m.0 == b'C').count();
            let mut out = msg(b'3', b"").repeat(closed);
            if round.iter().any(|m| m.0 == b'P') {
                out.extend(msg(b'1', b""));
                out.extend(&RAN[..RAN.len() - 1]);
            } else {
                // The same text for the second time: it never fits, and is prepared anew.
                out.extend(fault("0A000"));
                out.extend(&RAN[RAN.len() - 6..RAN.len() - 1]);
            }
            out.push(b'T');
            out
        });
        assert_eq!((sent, most), (420, 250));
        assert!(all.0.len() < 250 && all.0.iter().all(|n| n.starts_with(b"vow_")));
    });
    let mut text = "\\begin\n".to_string();
    (0..300).for_each(|i| text += &format!("select {i}\n"));
    text += &"select 'same'\n".repeat(120);
    let ran = ask(port, "secret", "", &text);
    server.join().expect("server");
    assert_eq!(ran.text().matches("error: ").count(), 60, "{}", ran.text());
}

/// A program can have a statement with the name that this library would give to the next one. Nothing has run when the server says so, and another
/// name is taken; in a transaction, which that error has ended, the next statement gets one. A server that has all names gets no endless questions.
#[test]
fn names_of_statements_that_are_taken() {
    let (port, server) = serve(|mut c| {
        let (mut names, mut tx) = (Vec::new(), false);
        rounds(&mut c, |round, _| {
            if round[0].0 == b'Q' {
                tx = round[0].1.starts_with(b"begin");
                return [&msg(b'C', if tx { b"BEGIN\0" } else { b"ROLLBACK\0" })[..], if tx { b"Z\0\0\0\x05T" } else { READY }].concat();
            }
            let name = String::from_utf8_lossy(round[0].1.split(|b| *b == 0).next().unwrap_or_default()).into_owned();
            names.push(name.clone());
            if ["vow_1", "vow_2", "vow_5"].contains(&&name[..]) {
                [&fault("42P05")[..], if tx { b"Z\0\0\0\x05E" } else { READY }].concat()
            } else {
                [&msg(b'1', b"")[..], RAN].concat()
            }
        });
        assert_eq!(names, ["vow_1", "vow_2", "vow_4", "vow_5", "vow_6"]);
    });
    let ran = ask(port, "secret", "", "select 1\n\\begin\nselect 2\n\\rollback\nselect 2\n");
    server.join().expect("server");
    let lines: Vec<String> = ran.text().lines().map(|l| l.split(':').next().unwrap_or_default().to_string()).collect();
    assert_eq!(lines, ["0 rows, 0 changed", "0 rows, 0 changed", "error", "0 rows, 0 changed", "0 rows, 0 changed"], "{}", ran.text());
    let (port, server) = serve(|mut c| {
        let mut n = 0;
        rounds(&mut c, |_, _| {
            n += 1;
            [&fault("42P05")[..], READY].concat()
        });
        assert_eq!(n, 41);
    });
    let ran = ask(port, "secret", "", "select 1\n");
    server.join().expect("server");
    assert!(ran.text().starts_with("error: ") && ran.text().contains("(42P05)"), "{}", ran.text());
}

/// A server that is slow and takes something all the time keeps its connection. In each `wait` it takes less than a third of what the system
/// holds for it, and Linux does not tell of room before that. On macOS 2.7 seconds were never enough, and 3 were not in 10 of 48 runs.
#[test]
fn a_slow_server_is_waited_for() {
    let wait = if cfg!(target_os = "macos") { "6000" } else { "3000" };
    let (port, server) = serve(|mut c| {
        body(&mut c).expect("startup");
        c.write_all(&[&msg(b'R', b"\0\0\0\0")[..], READY].concat()).expect("write");
        message(&mut c).expect("the copy");
        c.write_all(&msg(b'G', b"\0\0\0")).expect("write");
        let mut start = vec![0; 32768];
        c.read_exact(&mut start).expect("lines");
        for _ in 0..36 {
            std::thread::sleep(Duration::from_millis(250));
            let from = start.len();
            start.resize(from + 32768, 0);
            c.read_exact(&mut start[from..]).expect("the client goes on");
        }
        // The rest at once.
        let mut rest = std::io::Read::chain(&start[..], c.try_clone().expect("the same connection"));
        let (mut size, mut kind) = (0, [0; 5]);
        loop {
            rest.read_exact(&mut kind).expect("a message");
            let n = u32::from_be_bytes(kind[1..].try_into().expect("four bytes")) as usize - 4;
            if kind[0] == b'c' {
                break;
            }
            assert_eq!(kind[0], b'd');
            std::io::copy(&mut rest.by_ref().take(n as u64), &mut std::io::sink()).expect("lines");
            size += n;
        }
        c.write_all(&[msg(b'C', format!("COPY {}\0", size / 2).as_bytes()), READY.to_vec()].concat()).expect("write");
    });
    let dir = Dir::new("slow-server");
    let address = format!("postgres://ada@127.0.0.1:{port}/shop");
    let text = b"\\copyraw\tcopy t from stdin\t30000000\n";
    let ran = db("postgres").run(Target::Native, &[&address, wait], text, &dir.0);
    assert!(!ran.text().contains("error"), "{}", ran.text());
    server.join().expect("server");
}

/// A server that speaks and reads nothing: what it says does not make the time to write longer, and there is a bound for it.
#[test]
fn a_server_that_only_speaks() {
    fn copy(c: &mut TcpStream) {
        body(c).expect("startup");
        c.write_all(&[&msg(b'R', b"\0\0\0\0")[..], READY].concat()).expect("write");
        message(c).expect("the copy");
        c.write_all(&msg(b'G', b"\0\0\0")).expect("write");
    }
    let dir = Dir::new("speaks-only");
    let text = b"\\copyraw\tcopy t from stdin\t30000000\nselect 1\n";
    // For a minute: a client that waits as long says that the connection was ended.
    let (port, server) = serve(|mut c| {
        copy(&mut c);
        let one = msg(b'N', b"SNOTICE\0Mx\0\0");
        let start = Instant::now();
        while start.elapsed() < Duration::from_secs(60) && c.write_all(&one).is_ok() {
            std::thread::sleep(Duration::from_millis(50));
        }
    });
    let ran = db("postgres").run(Target::Native, &[&format!("postgres://ada@127.0.0.1:{port}/shop"), "500"], text, &dir.0);
    server.join().expect("server");
    assert_eq!(ran.text().matches("timed out").count(), 2, "{}", ran.text());
    let (port, server) = serve(|mut c| {
        copy(&mut c);
        let one = msg(b'N', format!("SNOTICE\0M{}\0\0", "x".repeat(8000)).as_bytes()).repeat(100);
        let mut sent = 0;
        while c.write_all(&one).is_ok() {
            sent += one.len();
            assert!(sent < 512 << 20, "the client takes everything");
        }
    });
    let ran = db("postgres").run(Target::Native, &[&format!("postgres://ada@127.0.0.1:{port}/shop")], text, &dir.0);
    server.join().expect("server");
    assert_eq!(ran.text().matches("too long").count(), 2, "{}", ran.text());
}

/// 16 MB of notices, more than all buffers on the way hold.
fn noise(c: &mut TcpStream) {
    let one = msg(b'N', format!("SNOTICE\0C00000\0M{}\0\0", "n".repeat(1000)).as_bytes()).repeat(1000);
    (0..16).for_each(|_| c.write_all(&one).expect("the client reads"));
}

/// A server that says much before it reads what the client sends: the lines of a copy, and a parameter. Both go through, also with TLS.
#[test]
fn a_server_that_speaks_while_we_send() {
    fn talk(mut c: TcpStream) {
        body(&mut c).expect("startup");
        c.write_all(&[&msg(b'R', b"\0\0\0\0")[..], READY].concat()).expect("write");
        assert_eq!(message(&mut c).expect("the copy").0, b'Q');
        c.write_all(&msg(b'G', b"\0\0\0")).expect("write");
        noise(&mut c);
        // Somebody said something in the middle of it.
        c.write_all(&msg(b'A', b"\0\0\0\x07c\0hi\0")).expect("write");
        let mut size = 0;
        loop {
            let (kind, text) = message(&mut c).expect("lines");
            if kind == b'c' {
                break;
            }
            assert_eq!(kind, b'd');
            size += text.len();
        }
        c.write_all(&[msg(b'C', format!("COPY {}\0", size / 2).as_bytes()), READY.to_vec()].concat()).expect("write");
        noise(&mut c);
        let mut long = 0;
        loop {
            let (kind, text) = message(&mut c).expect("a parameter");
            long = long.max(text.len());
            if kind == b'S' {
                break;
            }
        }
        assert!(long > 12_000_000, "{long}");
        c.write_all(&[&msg(b'1', b"")[..], RAN].concat()).expect("write");
        assert_eq!(message(&mut c).expect("the end").0, b'X');
    }
    let text = "\\copyraw\tcopy t from stdin\t6000000\n\\long\tinsert into t values (?)\t12000000\n\\wait\t10\n";
    let want = "6000000 in\n0 rows, 0 changed\nheard c: hi\n";
    let (port, server) = serve(talk);
    let ran = ask(port, "secret", "", text);
    assert_eq!((ran.status, ran.text()), (Some(0), want));
    server.join().expect("server");
    let (port, server) = serve(talk);
    let dir = Dir::new("speaks");
    let safe = Safe::new("postgres", port, &dir);
    let address = format!("postgres://ada:secret@127.0.0.1:{}/shop?sslmode=require&sslrootcert=root.pem", safe.1);
    let ran = db("postgres").run(Target::Native, &[&address], text.as_bytes(), &dir.0);
    assert_eq!((ran.status, ran.text()), (Some(0), want));
    server.join().expect("server");
}

/// A server that neither reads nor says anything, while lines are sent: the wait ends in time. One that refuses the first lines gets no `c`, which
/// would say that they were all.
#[test]
fn a_copy_that_does_not_go_on() {
    let (over, is_over) = std::sync::mpsc::channel();
    let (port, server) = serve(move |mut c| {
        body(&mut c).expect("startup");
        c.write_all(&[&msg(b'R', b"\0\0\0\0")[..], READY].concat()).expect("write");
        message(&mut c).expect("the copy");
        c.write_all(&msg(b'G', b"\0\0\0")).expect("write");
        // Until the client has given up. When it does not, the connection ends, and that is another error.
        let _ = is_over.recv_timeout(Duration::from_secs(60));
    });
    let dir = Dir::new("still");
    let address = format!("postgres://ada@127.0.0.1:{port}/shop");
    db("postgres").build(Target::Native);
    let text = b"\\copyraw\tcopy t from stdin\t30000000\nselect 1\n";
    let ran = db("postgres").run(Target::Native, &[&address, "500"], text, &dir.0);
    let _ = over.send(());
    let text = ran.text();
    assert!(text.matches("error: ").count() == 2 && text.matches("timed out").count() == 2, "{text}");
    server.join().expect("server");
    let (port, server) = serve(|mut c| {
        body(&mut c).expect("startup");
        c.write_all(&[&msg(b'R', b"\0\0\0\0")[..], READY].concat()).expect("write");
        message(&mut c).expect("the copy");
        // More than fits, so that the client reads the error while it sends.
        c.write_all(&[msg(b'G', b"\0\0\0"), fault("22P02"), READY.to_vec()].concat()).expect("write");
        std::thread::sleep(Duration::from_millis(500));
        let mut size = 0;
        loop {
            let (kind, text) = message(&mut c).expect("lines");
            size += text.len();
            assert_ne!(kind, b'c');
            if kind == b'f' {
                break;
            }
        }
        assert!(size < 60_000_000, "{size}");
        // It threw away the lines and `f`, as Postgres does, and goes on.
        rounds_after(&mut c);
    });
    let ran = ask(port, "secret", "", "\\copyraw\tcopy t from stdin\t30000000\nselect 1\n");
    server.join().expect("server");
    let text = ran.text();
    assert!(text.starts_with("error: ") && text.contains("(22P02)") && text.ends_with("\n0 rows, 0 changed\n"), "{text}");
}

/// One more statement on a connection that is ready.
fn rounds_after(c: &mut TcpStream) {
    while message(c).expect("a statement").0 != b'S' {}
    c.write_all(&[&msg(b'1', b"")[..], RAN].concat()).expect("write");
}

/// A statement that asks for no lines, or gives none, is an error: it has run, and the lines went nowhere.
#[test]
fn a_copy_that_is_none() {
    let (port, server) = serve(|mut c| {
        rounds(&mut c, |round, _| {
            assert_eq!(round.len(), 1);
            [&msg(b'C', b"INSERT 0 1\0")[..], READY].concat()
        });
    });
    let ran = ask(port, "secret", "", "\\copyraw\tinsert into t values (1)\t10\n\\copyout\tinsert into t values (1)\n");
    server.join().expect("server");
    let text = ran.text();
    let lines: Vec<&str> = text.lines().collect();
    assert!(lines.len() == 2 && lines[0].contains("copy .. from stdin") && lines[1].contains("copy .. to stdout"), "{text}");
}

/// Passwords in the form of RFC 4013, as `libpq` and the server have them; what is no UTF-8, or has a character that is not allowed, stays as it is.
#[test]
fn passwords_that_are_prepared() {
    let cases: [(&str, &[u8]); 15] = [
        ("pa%C2%B2ss", b"pa2ss"),
        ("a%C2%A0b", b"a b"),
        ("x%C2%ADy", b"xy"),
        ("%EF%AC%81ne%E2%91%A0", b"fine1"),
        ("cafe%CC%81", "caf\u{e9}".as_bytes()),
        ("caf%C3%A9", "caf\u{e9}".as_bytes()),
        // The examples of the RFC: a Roman nine, and a letter from right to left before a digit.
        ("%E2%85%A8", b"IX"),
        ("%D8%A71", "\u{627}1".as_bytes()),
        ("%D8%A7%C2%B2%D8%A7", "\u{627}2\u{627}".as_bytes()),
        // Not UTF-8, a character that is not allowed, one that Unicode 3.2 did not know, and nothing.
        ("%FF%C2%B2", b"\xff\xc2\xb2"),
        ("%E2%80%8E%C2%B2", "\u{200e}\u{b2}".as_bytes()),
        ("%F0%9F%A6%8A%C2%B2", "\u{1f98a}\u{b2}".as_bytes()),
        ("%C2%AD", "\u{ad}".as_bytes()),
        // Newer than the Unicode of the servers: that these stand for `S` and `A` they do not know.
        ("a%EA%9F%B1", "a\u{a7f1}".as_bytes()),
        ("%F0%9C%B3%96%C2%B2", "\u{1ccd6}\u{b2}".as_bytes()),
    ];
    for (address, password) in cases {
        let (port, server) = serve(move |mut c| assert!(scram_for(&mut c, password, |s| s), "{address}"));
        let ran = ask(port, address, "", "");
        assert_eq!((ran.status, ran.text()), (Some(0), ""), "{address}");
        server.join().unwrap_or_else(|_| panic!("{address}"));
    }
}

/// Half of what somebody said: waiting ends in time, and the other half completes it later, once. The same with TLS, where the piece ends in the
/// middle of a record or behind one.
#[test]
fn half_a_message_of_postgres() {
    fn talk(mut c: TcpStream) {
        let mut n = 0;
        rounds(&mut c, |_, c| {
            n += 1;
            let hi = msg(b'A', format!("\0\0\0\x07c\0{}\0", "x".repeat(2000)).as_bytes());
            if n == 1 {
                c.write_all(&[&msg(b'1', b"")[..], RAN, &hi[..700]].concat()).expect("write");
                std::thread::sleep(Duration::from_secs(1));
                hi[700..].to_vec()
            } else {
                [&msg(b'1', b"")[..], RAN].concat()
            }
        });
    }
    let text = "\\listen\tc\n\\wait\t100\n\\wait\t0\n\\wait\t20000\n\\wait\t50\nselect 1\n";
    let want = format!("ok\nheard nothing\nheard nothing\nheard c: {}\nheard nothing\n0 rows, 0 changed\n", "x".repeat(2000));
    let (port, server) = serve(talk);
    let ran = ask(port, "secret", "", text);
    assert_eq!((ran.status, ran.text()), (Some(0), &want[..]));
    server.join().expect("server");
    let (port, server) = serve(talk);
    let dir = Dir::new("half");
    let safe = Safe::new("postgres", port, &dir);
    let address = format!("postgres://ada:secret@127.0.0.1:{}/shop?sslmode=require&sslrootcert=root.pem", safe.1);
    let ran = db("postgres").run(Target::Native, &[&address], text.as_bytes(), &dir.0);
    assert_eq!((ran.status, ran.text()), (Some(0), &want[..]));
    server.join().expect("server");
}

/// A pool of one connection: when it breaks in the middle of a transaction, whoever comes next gets another one that is in none. A
/// transaction that somebody left open is undone.
#[test]
fn a_pool_whose_connection_breaks() {
    let listener = TcpListener::bind("127.0.0.1:0").expect("bind");
    let address = format!("postgres://ada@{}/shop", listener.local_addr().expect("address"));
    let server = std::thread::spawn(move || {
        let mut heard = Vec::new();
        for n in 1..=2 {
            let mut c = accept(&listener);
            let end = c.try_clone().expect("clone");
            postgres(&mut c, |q| {
                heard.push(format!("{n} {q}"));
                if q == "insert into t values (1)" {
                    let _ = end.shutdown(std::net::Shutdown::Both);
                }
                Ok(vec![])
            });
        }
        heard
    });
    let dir = Dir::new("pool");
    let ran = db("pool").run(Target::Native, &[&address], b"", &dir.0);
    let heard = server.join().expect("server");
    assert_eq!((ran.status, ran.text()), (Some(0), "begun\nlost\nbegun\nran\nbegun\nran\n"));
    let want = [
        "1 begin",
        "1 insert into t values (1)",
        "2 begin",
        "2 insert into t values (2)",
        "2 rollback",
        "2 begin",
        "2 insert into t values (2)",
        "2 rollback",
    ];
    assert_eq!(heard, want);
}

// ----- Redis ----------------------------------------------------------------------------

/// Answers each command with the next of `says` and gives back what it heard.
fn redis(says: &'static [&'static str], text: &str) -> (Ran, String) {
    let (heard, all) = std::sync::mpsc::channel();
    let (port, server) = serve(move |mut c| {
        let mut input = BufReader::new(c.try_clone().expect("clone"));
        let mut line = || {
            let mut s = String::new();
            input.read_line(&mut s).ok().filter(|n| *n > 0).map(|_| s.trim_end().to_string())
        };
        let mut out = String::new();
        for answer in says {
            let Some(n) = line() else { break };
            let mut words = Vec::new();
            for _ in 0..n[1..].parse().expect("a number") {
                line();
                words.push(line().expect("a word"));
            }
            out += &format!("{}\n", words.join(" "));
            let _ = c.write_all(answer.as_bytes());
        }
        let _ = heard.send(out);
    });
    let dir = Dir::new("redis");
    let ran = db("redis").run(Target::Native, &[&format!("redis://127.0.0.1:{port}")], text.as_bytes(), &dir.0);
    server.join().expect("server");
    (ran, all.recv().expect("what it heard"))
}

#[test]
fn commands_and_answers_of_redis() {
    let (ran, heard) = redis(
        &[
            "+PONG\r\n", "+OK\r\n", "$3\r\na b\r\n", "$-1\r\n", ":-5\r\n", "-ERR no\r\n", "*3\r\n:1\r\n*1\r\n$0\r\n\r\n*-1\r\n", "+OK\r\n", ":2\r\n",
            "+OK\r\n", "+QUEUED\r\n", "+QUEUED\r\n", "*2\r\n:1\r\n:2\r\n",
        ],
        "set\tk\ta b\nget\tk\nget\tno\nincrby\tn\t-5\nbad\nlist\n\\all\nset\ta\tx flushall\nincrby\tb\t2\n\\end\n\\together\nincrby\tc\t1\nincrby\tc\t1\n\\end\n",
    );
    let want =
        "ping\nset k a b\nget k\nget no\nincrby n -5\nbad\nlist\nset a x flushall\nincrby b 2\nmulti\nincrby c 1\nincrby c 1\nexec\n";
    assert_eq!(heard, want);
    assert_eq!(ran.text(), "'OK'\n'a b'\nnull\n-5\nerror: ERR no\n[1 [''] null]\n['OK' 2]\n[1 2]\n");
}

/// Commands that belong together run together or not at all. The server gets none before it has taken `multi`, and after an error the connection is
/// in no transaction, or over.
#[test]
fn a_transaction_that_the_server_refuses() {
    const TWO: &str = "\\together\nincr\ta\nincr\tb\n\\end\nget\tk\n";
    // What the server says after the greeting, what the program sends beside `TWO`, what the server hears, and what the two lines of the program say.
    let cases: [(&[&str], &str, &str, [&str; 2]); 13] = [
        (&["+PONG\r\n", "-NOPERM no multi\r\n", "$1\r\nv\r\n"], TWO, "multi\nget k\n", ["error: NOPERM no multi", "'v'"]),
        // The connection ends: this is another error, because nobody knows whether they have run.
        (&["+PONG\r\n", "+OK\r\n"], TWO, "multi\n", ["error: the connection to Redis is over", "error: "]),
        (&["+PONG\r\n", "-LOADING wait\r\n", "$1\r\nv\r\n"], TWO, "multi\nget k\n", ["error: LOADING wait", "'v'"]),
        (&["+PONG\r\n", ":1\r\n", "$1\r\nv\r\n"], TWO, "multi\n", ["error: ", "error: "]),
        // One command is refused, and so is the whole. The reason is the first one.
        (
            &["+PONG\r\n", "+OK\r\n", "-ERR no incr\r\n", "+QUEUED\r\n", "-EXECABORT because of errors\r\n", "$1\r\nv\r\n"],
            TWO,
            "multi\nincr a\nincr b\nexec\nget k\n",
            ["error: ERR no incr", "'v'"],
        ),
        // The server refuses `exec`, and still waits for one.
        (
            &["+PONG\r\n", "+OK\r\n", "+QUEUED\r\n", "+QUEUED\r\n", "-NOPERM no exec\r\n", "+OK\r\n", "$1\r\nv\r\n"],
            TWO,
            "multi\nincr a\nincr b\nexec\ndiscard\nget k\n",
            ["error: NOPERM no exec", "'v'"],
        ),
        (
            &["+PONG\r\n", "+OK\r\n", "+QUEUED\r\n", "+QUEUED\r\n", "-NOPERM no exec\r\n", "-ERR DISCARD without MULTI\r\n", "$1\r\nv\r\n"],
            TWO,
            "multi\nincr a\nincr b\nexec\ndiscard\nget k\n",
            ["error: NOPERM no exec", "'v'"],
        ),
        (
            &["+PONG\r\n", "+OK\r\n", "+QUEUED\r\n", "+QUEUED\r\n", "-NOPERM no exec\r\n", "-NOPERM no discard\r\n", "$1\r\nv\r\n"],
            TWO,
            "multi\nincr a\nincr b\nexec\ndiscard\n",
            ["error: NOPERM no exec", "error: "],
        ),
        // One command runs at once and does not wait: which answer is whose is not known any more.
        (
            &["+PONG\r\n", "+OK\r\n", ":1\r\n", "+QUEUED\r\n", "*1\r\n:1\r\n", "$1\r\nv\r\n"],
            TWO,
            "multi\nincr a\nincr b\nexec\n",
            ["error: ", "error: "],
        ),
        // A server that runs the rest all the same: that is said.
        (
            &["+PONG\r\n", "+OK\r\n", "-ERR no incr\r\n", "+QUEUED\r\n", "*1\r\n:1\r\n", "$1\r\nv\r\n"],
            TWO,
            "multi\nincr a\nincr b\nexec\nget k\n",
            ["error: ERR no incr (and the server has run the other commands)", "'v'"],
        ),
        // Somebody else's transaction, behind a proxy: it is ended.
        (
            &["+PONG\r\n", "-ERR MULTI calls can not be nested\r\n", "+OK\r\n", "$1\r\nv\r\n"],
            TWO,
            "multi\ndiscard\nget k\n",
            ["error: ERR MULTI calls can not be nested", "'v'"],
        ),
        // These say what the connection is, so nothing is sent.
        (&["+PONG\r\n"], "\\together\nincr\ta\ndiscard\n\\end\n\\together\nsubscribe\ta\n\\end\n", "", ["error: ", "error: "]),
        (&["+PONG\r\n", "+OK\r\n", "+OK\r\n", "*0\r\n"], "watch\tk\n\\together\n\\end\n", "watch k\nmulti\nexec\n", ["'OK'", "[]"]),
    ];
    for (i, (says, text, want, lines)) in cases.into_iter().enumerate() {
        let (ran, heard) = redis(says.to_vec().leak(), text);
        assert_eq!(heard, format!("ping\n{want}"), "{i}: {}", ran.text());
        let got: Vec<&str> = ran.text().lines().collect();
        assert_eq!(got.len(), 2, "{i}: {got:?}");
        for (got, want) in got.iter().zip(lines) {
            let begins = want == "error: " || want.ends_with("is over");
            assert!(if begins { got.starts_with(want) } else { *got == want }, "{i}: {got:?} and not {want:?}");
        }
    }
    // The transaction of the program itself stays open.
    let (ran, heard) = redis(
        &["+PONG\r\n", "+OK\r\n", "+QUEUED\r\n", "*1\r\n:1\r\n", "+OK\r\n", "+QUEUED\r\n", "*1\r\n:2\r\n"],
        "multi\nincr\ta\n\\together\nincr\tb\n\\end\nexec\n\\together\nincr\tb\n\\end\n",
    );
    assert_eq!(heard, "ping\nmulti\nincr a\nexec\nmulti\nincr b\nexec\n");
    let text = ran.text();
    assert!(text.starts_with("'OK'\n'QUEUED'\nerror: ") && text.ends_with("\n[1]\n[2]\n"), "{text}");
}

/// While a transaction of the program is open, no command is sent that changes for what the connection is there: the server would tell what it did in
/// the answer of `exec`, and messages of a channel would be taken for the answers of the next commands.
#[test]
fn a_transaction_does_not_change_the_connection() {
    const NO: &str = "error: between `multi` and `exec` ";
    let ok = |n: usize| ["+PONG\r\n"].into_iter().chain(["+OK\r\n"; 9].into_iter().take(n)).collect::<Vec<_>>();
    let cases = [
        (ok(3), "multi\nsubscribe\tnews\nexec\nget\ta\n", "multi\nexec\nget a\n", vec!["'OK'", NO, "'OK'", "'OK'"]),
        (ok(1), "\\all\nmulti\nsubscribe\tnews\nexec\n\\end\nget\ta\n", "get a\n", vec![NO, "'OK'"]),
        (ok(1), "\\all\nget\ta\nmulti\nHELLO\t3\n\\end\nget\ta\n", "get a\n", vec![NO, "'OK'"]),
        (
            ok(2),
            "multi\nunsubscribe\tnews\nreset\nquit\npsubscribe\tn*\nssubscribe\tnews\nhello\t2\ndiscard\n",
            "multi\ndiscard\n",
            vec!["'OK'", NO, NO, NO, NO, NO, NO, "'OK'"],
        ),
        // Behind the end of the transaction it can.
        (
            vec!["+PONG\r\n", "+OK\r\n", "+QUEUED\r\n", "*1\r\n:1\r\n", "*3\r\n+subscribe\r\n+news\r\n:1\r\n"],
            "\\all\nmulti\nincr\ta\nexec\nsubscribe\tnews\n\\end\nget\ta\n",
            "multi\nincr a\nexec\nsubscribe news\n",
            vec!["['OK' 'QUEUED' [1] ['subscribe' 'news' 1]]", "error: this connection listens"],
        ),
        // Something on the way has a transaction of which nobody here knows.
        (vec!["+PONG\r\n", "+QUEUED\r\n", "+OK\r\n"], "subscribe\tnews\nget\ta\n", "subscribe news\n", vec!["error: ", "error: "]),
    ];
    for (i, (says, text, want, lines)) in cases.into_iter().enumerate() {
        let (ran, heard) = redis(says.leak(), text);
        assert_eq!(heard, format!("ping\n{want}"), "{i}: {}", ran.text());
        let got: Vec<&str> = ran.text().lines().collect();
        assert!(got.len() == lines.len() && got.iter().zip(&lines).all(|(g, w)| g.starts_with(w)), "{i}: {got:?} and not {lines:?}");
    }
}

/// A connection listens when the server has said so, and to as many channels as it said.
#[test]
fn a_subscription_that_the_server_refuses() {
    const NO: &str = "-NOPERM no channel\r\n";
    const ONE: &str = "*3\r\n$9\r\nsubscribe\r\n$1\r\na\r\n:1\r\n";
    const NONE: &str = "*3\r\n$11\r\nunsubscribe\r\n$1\r\na\r\n:0\r\n";
    let (ran, heard) = redis(&["+PONG\r\n", NO, "$1\r\nv\r\n"], "\\listen\ta\nget\tk\n");
    assert_eq!((heard.as_str(), ran.text()), ("ping\nsubscribe a\nget k\n", "error: NOPERM no channel\n'v'\n"));
    // One is confirmed and one refused: it listens to the first, a message is one, and other commands need another connection.
    let note = "*3\r\n$9\r\nsubscribe\r\n$1\r\na\r\n:1\r\n*3\r\n$7\r\nmessage\r\n$1\r\na\r\n$2\r\nhi\r\n";
    let says = [&["+PONG\r\n", note, NO, NONE, "$1\r\nv\r\n"][..]].concat().leak();
    let (ran, heard) = redis(says, "\\listen\ta\n\\listen\tb\nget\tk\n\\wait\t1000\nunsubscribe\ta\nget\tk\n");
    assert_eq!(heard, "ping\nsubscribe a\nsubscribe b\nunsubscribe a\nget k\n");
    let text = ran.text();
    let lines: Vec<&str> = text.lines().collect();
    assert!(lines[..2] == ["ok", "error: NOPERM no channel"] && lines[2].contains("listens to channels"), "{text}");
    assert_eq!(lines[3..], ["heard a: hi", "['unsubscribe' 'a' 0]", "'v'"], "{text}");
    // Both in one go, and a channel of a shard beside them, which has a count of its own.
    const SHARD: &str = "*3\r\n$10\r\nssubscribe\r\n$1\r\ns\r\n:1\r\n";
    let (ran, heard) =
        redis(&["+PONG\r\n", ONE, NO, SHARD, NONE], "\\all\nsubscribe\ta\nsubscribe\tb\nssubscribe\ts\n\\end\nunsubscribe\ta\nget\tk\n");
    assert_eq!(heard, "ping\nsubscribe a\nsubscribe b\nssubscribe s\nunsubscribe a\n");
    assert!(ran.text().lines().last().is_some_and(|l| l.contains("listens to channels")), "{}", ran.text());
    // `reset` ends all of it. What looks like a confirmation in the answer of another command is none.
    let (ran, heard) = redis(&["+PONG\r\n", ONE, "+RESET\r\n", ONE, "$1\r\nv\r\n"], "\\listen\ta\nreset\nlrange\tl\t0\t2\nget\tk\n");
    assert_eq!(heard, "ping\nsubscribe a\nreset\nlrange l 0 2\nget k\n");
    assert_eq!(ran.text(), "ok\n'RESET'\n['subscribe' 'a' 1]\n'v'\n");
    // RESP3: other commands are allowed, and the server can end a subscription unasked in front of an answer.
    let hello = "%2\r\n$6\r\nserver\r\n$5\r\nredis\r\n$5\r\nproto\r\n:3\r\n";
    let push = ">3\r\n$10\r\nssubscribe\r\n$1\r\ns\r\n:1\r\n";
    let moved = ">3\r\n$12\r\nsunsubscribe\r\n$1\r\ns\r\n:0\r\n$1\r\nv\r\n";
    let says = [&["+PONG\r\n", hello, push, moved][..]].concat().leak();
    let (ran, heard) = redis(says, "hello\t3\nssubscribe\ts\nget\tk\n");
    assert_eq!(heard, "ping\nhello 3\nssubscribe s\nget k\n");
    assert_eq!(ran.text(), "['server' 'redis' 'proto' 3]\n['ssubscribe' 's' 1]\n'v'\n");
}

/// Attributes of RESP3 stand before an answer, in a list, before a message, and are not for the program.
#[test]
fn attributes_of_redis() {
    let (ran, _) = redis(
        &[
            "+PONG\r\n",
            "|1\r\n+ttl\r\n:3600\r\n$1\r\nv\r\n",
            "*3\r\n:1\r\n|2\r\n+a\r\n*2\r\n:1\r\n|0\r\n:2\r\n+b\r\n%1\r\n+c\r\n+d\r\n|0\r\n:2\r\n:3\r\n",
            ">3\r\n$9\r\nsubscribe\r\n$1\r\nc\r\n:1\r\n|1\r\n+k\r\n*1\r\n:7\r\n>3\r\n+message\r\n+c\r\n+hi\r\n",
            "$1\r\nw\r\n",
        ],
        "get\tk\nlist\n\\listen\tc\n\\wait\t2000\nget\tk\n",
    );
    assert_eq!(ran.text(), "'v'\n[1 2 3]\nok\nheard c: hi\n'w'\n");
    // Too many, too deep, wrong and without end.
    let deep = "|1\r\n".repeat(100_000);
    let long = "|0\r\n".repeat(100_000) + "?\r\n";
    for says in ["|-1\r\n+a\r\n", "|x\r\n+a\r\n", "|33554432\r\n", "|9223372036854775807\r\n", "|1\r\n+a\r\n", &deep, &long] {
        let says: &'static str = says.to_string().leak();
        let says = ["+PONG\r\n", says];
        let (ran, _) = redis(says.to_vec().leak(), "get\tk\n");
        assert!(ran.status == Some(0) && ran.text().starts_with("error: "), "{:?}: {ran:?}", &says[1][..says[1].len().min(40)]);
    }
}

/// A server that sends 16 MB of answers before it reads the rest of the commands.
#[test]
fn a_redis_server_that_speaks_while_we_send() {
    let (port, server) = serve(|mut c| {
        let mut some = [0; 200];
        let _ = c.read(&mut some).expect("ping");
        c.write_all(b"+PONG\r\n").expect("write");
        let _ = c.read(&mut some).expect("the first commands");
        let long = "x".repeat(16_000_000);
        c.write_all(format!("${}\r\n{long}\r\n+OK\r\n", long.len()).as_bytes()).expect("the client reads");
        let mut all = Vec::new();
        c.read_to_end(&mut all).expect("the rest");
        assert!(all.len() > 11_000_000);
    });
    let dir = Dir::new("much");
    let text = format!("\\all\nget\ta\nset\tb\t{}\n\\end\n", "y".repeat(12_000_000));
    let ran = db("redis").run(Target::Native, &[&format!("redis://127.0.0.1:{port}")], text.as_bytes(), &dir.0);
    server.join().expect("server");
    assert_eq!(ran.text(), "[<16000000 bytes> 'OK']\n");
}

/// Answers that are cut off, too long or no answers at all.
#[test]
fn a_redis_server_that_lies() {
    // One that ends too early has another error than one that says too much.
    let too_much = ["*2147483647\r\n", "*67108863\r\n*1\r\n:1\r\n*1\r\n", "%33554432\r\n%1\r\n"];
    for says in [
        "",
        "$5\r\nab",
        "$99999999999999999999\r\n",
        "$-2\r\n",
        "*2147483647\r\n",
        // Lists in a list count together: these are one more than there may be.
        "*67108863\r\n*1\r\n:1\r\n*1\r\n",
        "%33554432\r\n%1\r\n",
        ":x\r\n",
        "?\r\n",
        "$3\r\nabcde\r\n",
        "HTTP/1.1 400\r\n\r\n",
    ] {
        let says: &'static [&'static str] = Box::leak(Box::new(["+PONG\r\n", says]));
        let (ran, _) = redis(says, "get\tk\nget\tk\n");
        assert!(ran.status == Some(0) && ran.text().lines().all(|l| l.starts_with("error: ")), "{says:?}: {ran:?}");
        let malformed = ran.text().lines().next().is_some_and(|l| l.ends_with(": malformed message"));
        assert!(if says[1].is_empty() { !malformed } else { malformed || !too_much.contains(&says[1]) }, "{says:?}: {}", ran.text());
    }
    let deep: &'static str = Box::leak("*1\r\n".repeat(100_000).into_boxed_str());
    let (ran, _) = redis(Box::leak(Box::new(["+PONG\r\n", deep])), "get\tk\n");
    assert!(ran.status == Some(0) && ran.text().starts_with("error: "), "{ran:?}");
}

/// What looks like a message to a listener is an answer where nobody listens, a push stands between answers, and commands whose answers
/// cannot be counted are not sent.
#[test]
fn answers_and_messages_of_redis() {
    let (ran, heard) = redis(
        &[
            "+PONG\r\n",
            "*3\r\n$7\r\nmessage\r\n$1\r\nc\r\n$1\r\nx\r\n",
            ">3\r\n$7\r\nmessage\r\n$1\r\nc\r\n$1\r\nx\r\n$1\r\nv\r\n",
            "+OK\r\n",
            "*3\r\n$9\r\nsubscribe\r\n$1\r\nc\r\n:1\r\n",
        ],
        "lrange\tl\t0\t-1\nget\tk\nsubscribe\ta\tb\nmonitor\n\\set\ta\tx\t-5000\n\\set\ta\tx\t5000\n\\listen\tc\nget\tk\n",
    );
    assert_eq!(heard, "ping\nlrange l 0 -1\nget k\nset a x px 5000\nsubscribe c\n");
    let text = ran.text();
    let lines: Vec<&str> = text.lines().collect();
    assert_eq!((lines[0], lines[1]), ("['message' 'c' 'x']", "'v'"), "{text}");
    assert!(
        lines.len() == 8 && [2, 3, 4, 7].iter().all(|i| lines[*i].starts_with("error: ")) && lines[5] == "ok" && lines[6] == "ok",
        "{text}"
    );
}

/// Half a message: waiting ends in time, and the other half completes it later.
#[test]
fn waiting_for_messages_ends_in_time() {
    let (port, server) = serve(half_a_message);
    let dir = Dir::new("wait");
    let ran = db("redis").run(Target::Native, &[&format!("redis://127.0.0.1:{port}")], WAITS, &dir.0);
    server.join().expect("server");
    assert_eq!(ran.text(), "ok\nheard nothing\nheard c: hi\n");
}

/// Lists in a list count together: this message has one value more than there may be, and whoever waits hears that at once.
#[test]
fn waiting_for_too_long_a_message_is_an_error() {
    let (port, server) = serve(|mut c| {
        let mut some = [0; 200];
        for says in ["+PONG\r\n", "*3\r\n$9\r\nsubscribe\r\n$1\r\nc\r\n:1\r\n*2\r\n*67108863\r\n"] {
            let _ = c.read(&mut some).expect("read");
            c.write_all(says.as_bytes()).expect("write");
        }
        let _ = c.read(&mut some);
    });
    let dir = Dir::new("wait-long");
    let ran = db("redis").run(Target::Native, &[&format!("redis://127.0.0.1:{port}")], b"\\listen\tc\n\\wait\t20000\n", &dir.0);
    server.join().expect("server");
    assert!(ran.text().starts_with("ok\nerror: "), "{ran:?}");
}

const WAITS: &[u8] = b"\\listen\tc\n\\wait\t100\n\\wait\t20000\n";

/// A server that says half of a message, and the rest three seconds later.
fn half_a_message(mut c: TcpStream) {
    let mut some = [0; 200];
    let mut hears = |c: &mut TcpStream| c.read(&mut some).expect("read");
    hears(&mut c);
    c.write_all(b"+PONG\r\n").expect("write");
    hears(&mut c);
    c.write_all(b"*3\r\n$9\r\nsubscribe\r\n$1\r\nc\r\n:1\r\n*3\r\n$7\r\nmess").expect("write");
    std::thread::sleep(Duration::from_secs(3));
    c.write_all(b"age\r\n$1\r\nc\r\n$2\r\nhi\r\n").expect("write");
    let _ = c.read(&mut some);
}

// ----- TLS ------------------------------------------------------------------------------

/// `db/tls.mjs` in front of a server, until it is dropped.
struct Safe(std::process::Child, u16);

impl Safe {
    fn new(kind: &str, server: u16, dir: &Dir) -> Safe {
        let mut node = Command::new("node");
        node.arg(root().join("crates/cli/tests/db/tls.mjs")).args([kind, &server.to_string()]).arg(&dir.0);
        let mut child = node.stdout(Stdio::piped()).spawn().expect("node");
        let mut port = String::new();
        BufReader::new(child.stdout.take().expect("stdout")).read_line(&mut port).expect("read");
        Safe(child, port.trim().parse().expect("a port"))
    }
}

impl Drop for Safe {
    fn drop(&mut self) {
        let _ = self.0.kill();
        let _ = self.0.wait();
    }
}

/// An answer in hundreds of records, and a wait whose time is over, after which the connection goes on. A server whose certificate is
/// for another name or from somebody unknown hears nothing from us, and so no password.
#[test]
fn postgres_with_tls() {
    let long = "x".repeat(300_000);
    let (says, dir) = (long.clone(), Dir::new("safe"));
    let (server, thread) = serve(move |mut c| {
        postgres(&mut c, |q| {
            Ok(if q.starts_with("select") { vec![if q.contains("long") { says.clone() } else { "1".into() }] } else { vec![] })
        });
    });
    let safe = Safe::new("postgres", server, &dir);
    let ask = |host: &str, trusted: &str| {
        let address = format!("postgres://ada:secret@{host}:{}/shop?sslmode=require&sslrootcert={trusted}", safe.1);
        let text = b"select n from t\n\\wait\t200\nselect long from t\ninsert into t values (?)\tt:a\nselect n from t\n";
        db("postgres").run(Target::Native, &[&address], text, &dir.0)
    };
    for (host, trusted, why) in [("localhost", "root.pem", "name"), ("127.0.0.1", "other.pem", "certificate")] {
        let ran = ask(host, trusted);
        let text = ran.text();
        assert!(ran.status == Some(1) && text.contains(why) && !text.contains("secret"), "{host} {trusted}: {text}");
    }
    // The server had no connection until now: `serve` takes one, and this is it.
    let ran = ask("127.0.0.1", "root.pem");
    let want = format!("text(\"1\")\n1 rows, 0 changed\nheard nothing\ntext(\"{long}\")\n1 rows, 0 changed\n0 rows, 1 changed\ntext(\"1\")\n1 rows, 0 changed\n");
    assert!(ran.text() == want, "{}", ran.text().replace(&long, "LONG"));
    thread.join().expect("server");
}

/// A message that ends in a later record, after a wait that ended in the middle of it.
#[test]
fn redis_with_tls() {
    let (server, thread) = serve(half_a_message);
    let dir = Dir::new("safe");
    let safe = Safe::new("redis", server, &dir);
    let ask = |trusted: &str| db("redis").run(Target::Native, &[&safe.1.to_string(), trusted], WAITS, &dir.0);
    let ran = ask("other.pem");
    assert!(ran.status == Some(1) && ran.text().contains("certificate"), "{}", ran.text());
    assert_eq!(ask("root.pem").text(), "ok\nheard nothing\nheard c: hi\n");
    thread.join().expect("server");
}

/// Between a client and the server at `server`: what the server says arrives in pieces of `size` bytes, with a rest after each.
fn in_pieces(server: u16, size: usize, rest: Duration) -> u16 {
    let listener = TcpListener::bind("127.0.0.1:0").expect("bind");
    let port = listener.local_addr().expect("address").port();
    std::thread::spawn(move || {
        let mut client = accept(&listener);
        let mut server = TcpStream::connect(("127.0.0.1", server)).expect("connect");
        client.set_nodelay(true).expect("no delay");
        let (mut from, mut to) = (client.try_clone().expect("clone"), server.try_clone().expect("clone"));
        std::thread::spawn(move || {
            let _ = std::io::copy(&mut from, &mut to);
            let _ = to.shutdown(std::net::Shutdown::Write);
        });
        let mut some = vec![0; size];
        let mut due = Instant::now();
        while let Ok(n @ 1..) = server.read(&mut some) {
            if client.write_all(&some[..n]).is_err() {
                return;
            }
            // A rest that took too long, as they do on macOS, makes the next ones shorter: hundreds of them have to end before the client gives up.
            let now = Instant::now();
            due = (due + rest).max(now.checked_sub(Duration::from_millis(20)).unwrap_or(now));
            std::thread::sleep(due.saturating_duration_since(now));
        }
    });
    port
}

/// The time of a wait is over in the middle of a record of TLS, again and again, also in its first bytes and between two of one message. What came
/// stays, the messages arrive whole and in order, and so does an answer of many records after them.
#[test]
fn waits_that_end_inside_a_record() {
    let long = "x".repeat(1500);
    let dir = Dir::new("pieces");
    let waits = |n: usize| "\\wait\t25\n".repeat(n);
    for size in [3, 41] {
        let says = long.clone();
        let (server, thread) = serve(move |mut c| {
            let mut some = [0; 200];
            let mut hears = |c: &mut TcpStream| c.read(&mut some).expect("read");
            hears(&mut c);
            c.write_all(b"+PONG\r\n").expect("write");
            hears(&mut c);
            let mut text = "*3\r\n$9\r\nsubscribe\r\n$1\r\nc\r\n:1\r\n".to_string();
            for message in ["one", &says, "three", "four", "five", "six"] {
                text += &format!("*3\r\n$7\r\nmessage\r\n$1\r\nc\r\n${}\r\n{message}\r\n", message.len());
            }
            c.write_all(text.as_bytes()).expect("write");
            while c.read(&mut [0; 200]).is_ok_and(|n| 0 < n) {}
        });
        let safe = Safe::new("redis", server, &dir);
        let port = in_pieces(safe.1, size, Duration::from_millis(if size == 3 { 2 } else { 9 }));
        let text = format!("\\listen\tc\n{}\\wait\t20000\n\\wait\t20000\n\\wait\t20000\n", waits(12));
        let ran = db("redis").run(Target::Native, &[&port.to_string(), "root.pem"], text.as_bytes(), &dir.0);
        let all = ran.text();
        // How many of the messages come in the short waits depends on the machine; the long ones hear the next three.
        let (nothing, heard): (Vec<&str>, Vec<&str>) = all.lines().partition(|l| *l == "heard nothing");
        let want = [
            "ok".to_string(),
            "heard c: one".into(),
            format!("heard c: {long}"),
            "heard c: three".into(),
            "heard c: four".into(),
            "heard c: five".into(),
            "heard c: six".into(),
        ];
        assert!(
            ran.status == Some(0)
                && nothing.len() + heard.len() == 16
                && 4 <= heard.len()
                && want.starts_with(&heard.iter().map(|l| l.to_string()).collect::<Vec<_>>())
                && 3 <= nothing.len(),
            "{size}: {} times nothing\n{}",
            nothing.len(),
            all.replace(&long, "LONG")
        );
        drop(safe);
        thread.join().expect("server");
    }
    let says = long.clone();
    let (server, thread) =
        serve(move |mut c| postgres(&mut c, |q| Ok(if q.starts_with("select") { vec![says.clone(); 3] } else { vec![] })));
    let safe = Safe::new("postgres", server, &dir);
    let port = in_pieces(safe.1, 41, Duration::from_millis(3));
    let address = format!("postgres://ada:secret@127.0.0.1:{port}/shop?sslmode=require&sslrootcert=root.pem");
    let text = format!("{w}select long from t\n{w}select long from t\n", w = waits(3));
    let ran = db("postgres").run(Target::Native, &[&address], text.as_bytes(), &dir.0);
    let answer = format!("{}3 rows, 0 changed\n", format!("text(\"{long}\")\n").repeat(3));
    let nothing = "heard nothing\n".repeat(3);
    assert_eq!(ran.text().replace(&long, "LONG"), format!("{nothing}{answer}{nothing}{answer}").replace(&long, "LONG"));
    drop(safe);
    thread.join().expect("server");
}

// ----- std/query.vow --------------------------------------------------------------------

/// Checked queries with a schema, parameters and rows as types; what the check says of queries is in `sql_check.rs`.
#[test]
fn checked_queries_run() {
    let dir = Dir::new("query");
    for target in TARGETS {
        let ran = if target == Target::Wasm { in_node("query", &[], b"", &dir) } else { db("query").run(target, &[""; 0], b"", &dir.0) };
        let want = "1 1 1\n1 a@b.c Ada\n2 x'); drop table users; -- nobody\n\
             unsupported: the query was checked for PostgreSQL, and the connection is to another database\n2 users\n";
        assert_eq!((ran.status, ran.text()), (Some(0), want), "{target:?}");
    }
}

/// Rows with `derive (row)`: names with capitals, a field that takes every value, and texts of `@column` behind the types. The same type fits a table
/// of PostgreSQL with `bigint`, `double precision`, `boolean` and `bytea`.
#[test]
fn checked_queries_of_derived_rows() {
    let dir = Dir::new("query-rows");
    for target in TARGETS {
        let ran = if target == Target::Wasm {
            in_node("query_rows", &[], b"", &dir)
        } else {
            db("query_rows").run(target, &[""; 0], b"", &dir.0)
        };
        let want = "1 Ada a b true true text(\"007\") 0\n2 Bob a b false false null 1\nanother database\n";
        assert_eq!((ran.status, ran.text()), (Some(0), want), "{target:?}");
    }
}

/// A list is one parameter: a text that PostgreSQL reads as an array, whatever the values have in them.
#[test]
fn lists_for_postgres() {
    let dir = Dir::new("lists");
    let ran = db("lists").run(Target::Native, &[""; 0], b"", &dir.0);
    let want = "{-9223372036854775808,7}\n{0.1,1.0e300,-Infinity,NaN}\n{\"a\\\"b\\\\,{} c\",\"\",\"NULL\"}\n{}\n";
    assert_eq!((ran.status, ran.text()), (Some(0), want));
    let Ok(address) = std::env::var("VOW_TEST_POSTGRES") else {
        eprintln!("VOW_TEST_POSTGRES is not set: no real Postgres server was asked");
        return;
    };
    let ran = db("lists").run(Target::Native, &[&address], b"", &dir.0);
    let want = "ints: 1 5000000000\nno ints:\nnot in none: 1 2 3 5000000000\ntexts: 2 3 5000000000\nvarchar: 2 3\nreals: 1 5000000000\n\
         less than inf: 1 2 5000000000\nnumeric: 5000000000\nuuid: 1\nsmall: 3 5000000000\n";
    assert_eq!((ran.status, ran.text()), (Some(0), want));
}

/// Which whole numbers have 64 bits and which 32. A name that is written like a function does not change it.
#[test]
fn names_like_functions_do_not_change_the_types() {
    let dir = Dir::new("wide");
    let ran = db("wide").run(Target::Native, &[] as &[&str], b"", &dir.0);
    let want = ["iiiiw", "w-w", "wiw", "ww", "wwww", "ww", "ww", "wwww", "ww", "wwwwww", "wwww", "------iw", "wiwi-iw"];
    let text = ran.text();
    let got: Vec<&str> = text.lines().filter(|l| l.contains("  ") && !l.starts_with(' ')).collect();
    assert_eq!(got.len(), want.len(), "{ran:?}");
    for (line, letters) in got.iter().zip(want) {
        assert_eq!(line.split("  ").next(), Some(letters), "{line}");
    }
}

/// Whole numbers of a checked query have 64 bits, whatever they stand beside: the server is told their type. `substr` and `round` get the `integer` that they
/// want, also with names, texts, comments and brackets in between.
#[test]
fn whole_numbers_of_checked_queries_on_postgres() {
    // The types that the server finds for the parameters of each query, and those with which it is prepared: 20 is `bigint`, 1016 a list of them,
    // and 0 leaves it to the server.
    let cases: [(&[i32], &[i32]); 11] = [
        (&[23, 20, 21, 1700, 701, 25, 23], &[20, 0, 20, 0, 0, 0, 20]),
        (&[23], &[20]),
        (&[21], &[20]),
        (&[23], &[20]),
        (&[700, 701, 1700, 700], &[0, 0, 0, 0]),
        (&[23, 23], &[20, 20]),
        (&[21, 23, 1700, 700], &[20, 20, 0, 0]),
        (&[1007, 1231, 1022], &[1016, 0, 0]),
        (&[23, 23], &[20, 20]),
        // Arguments of `substr` and `round` have to be an `integer`: 23, and that is said when the server is asked, too.
        (&[23, 23, 23, 23, 23], &[23, 23, 0, 23, 20]),
        (&[20, 1700, 701, 23], &[0, 0, 0, 20]),
    ];
    let types = |t: &[i32]| [&(t.len() as u16).to_be_bytes()[..], &t.iter().flat_map(|n| n.to_be_bytes()).collect::<Vec<_>>()].concat();
    let dir = Dir::new("typed");
    let (port, server) = serve(move |mut c| {
        let (mut n, mut asked): (usize, Option<Vec<u8>>) = (0, None);
        rounds(&mut c, |round, _| {
            if round[0].0 == b'Q' {
                return [&msg(b'C', b"DROP TABLE\0")[..], READY].concat();
            }
            let kinds: Vec<u8> = round.iter().map(|m| m.0).collect();
            let name = round[0].1.iter().position(|b| *b == 0).expect("a name");
            let end = name + 1 + round[0].1[name + 1..].iter().position(|b| *b == 0).expect("a text");
            let (text, with) = (round[0].1[name + 1..end].to_vec(), &round[0].1[end + 1..]);
            if let Some(before) = asked.take() {
                // Another name, the same text, and the types.
                assert_eq!((&kinds[..], name), (&b"PBDES"[..], format!("vow_{n}").len()));
                assert_eq!((String::from_utf8_lossy(&text), with), (String::from_utf8_lossy(&before), &types(cases[n - 1].1)[..]));
                return [&msg(b'1', b"")[..], RAN].concat();
            }
            // Nothing runs when it asks for the types.
            assert_eq!((&kinds[..], name), (&b"PDS"[..], 0));
            let Some((found, _)) = cases.get(n) else { return [&fault("42P01")[..], READY].concat() };
            let said: Vec<i32> = cases[n].1.iter().map(|t| if *t == 23 { 23 } else { 0 }).collect();
            assert_eq!(with, types(&said), "{}", String::from_utf8_lossy(&text));
            (n, asked) = (n + 1, Some(text));
            [&msg(b'1', b"")[..], &msg(b't', &types(found)), &msg(b'n', b""), READY].concat()
        });
        assert_eq!(n, cases.len());
    });
    let ran = db("typed").run(Target::Native, &[&format!("postgres://ada@127.0.0.1:{port}/shop")], b"", &dir.0);
    server.join().unwrap_or_else(|_| panic!("{ran:?}"));
    // The server refuses the last one before it says the types.
    assert!(ran.status == Some(0) && ran.text().ends_with("\ntoo large: ERROR wrong: no (42P01)\n"), "{}", ran.text());
    let Ok(address) = std::env::var("VOW_TEST_POSTGRES") else {
        eprintln!("VOW_TEST_POSTGRES is not set: no real Postgres server was asked");
        return;
    };
    let ran = db("typed").run(Target::Native, &[&address], b"", &dir.0);
    let want = "insert: 2\nsum: 2;\ncoalesce: 5000000000;5000000000;\nproduct: 5000000000;10000000000;\nreal: 0.3 1666666666.6666667 5000000009.0;\n\
         cast: 2;\nlist: 1;\nany: 1;\ncase: 5000000000;\nsubstr: bcd(,?1.286;\nupdate: 2\ntoo large: ERROR mismatch: smallint out of range (22003)\n";
    assert_eq!((ran.status, ran.text()), (Some(0), want));
}

/// A driver can be asked for a statement that has more parameters than values, or fewer. The server says that it is wrong; it is no answer without rows.
#[test]
fn a_statement_with_another_number_of_parameters() {
    let types = |t: &[i32]| [&(t.len() as u16).to_be_bytes()[..], &t.iter().flat_map(|n| n.to_be_bytes()).collect::<Vec<_>>()].concat();
    let (port, server) = serve(move |mut c| {
        // What the server finds, and the types with which the statement is prepared then.
        let cases: [(&[i32], &[i32]); 3] = [(&[23, 23], &[20]), (&[23], &[20, 0]), (&[23], &[20])];
        let (mut n, mut asked) = (0, false);
        rounds(&mut c, |round, _| {
            let kinds: Vec<u8> = round.iter().map(|m| m.0).collect();
            asked = !asked;
            if asked {
                assert_eq!(&kinds[..], b"PDS");
                return [&msg(b'1', b"")[..], &msg(b't', &types(cases[n].0)), &msg(b'n', b""), READY].concat();
            }
            assert_eq!(&kinds[..], b"PBDES");
            assert!(round[0].1.ends_with(&types(cases[n].1)), "{:?}", round[0]);
            n += 1;
            if n < 3 {
                [&msg(b'1', b"")[..], &fault("08P01"), READY].concat()
            } else {
                [&msg(b'1', b"")[..], RAN].concat()
            }
        });
        assert_eq!(n, 3);
    });
    let dir = Dir::new("counts");
    let ran = db("counts").run(Target::Native, &[&format!("postgres://ada@127.0.0.1:{port}/shop")], b"", &dir.0);
    server.join().unwrap_or_else(|_| panic!("{ran:?}"));
    assert_eq!(
        (ran.status, ran.text()),
        (Some(0), "two for one: wrong: no (08P01)\none for two: wrong: no (08P01)\none for one: ok, 0 rows\n")
    );
    let Ok(address) = std::env::var("VOW_TEST_POSTGRES") else {
        eprintln!("VOW_TEST_POSTGRES is not set: no real Postgres server was asked");
        return;
    };
    let ran = db("counts").run(Target::Native, &[&address], b"", &dir.0);
    let text = ran.text();
    let lines: Vec<&str> = text.lines().collect();
    // The type of a second parameter that is nowhere is not known.
    let right = lines.len() == 3 && lines[0].ends_with("(08P01)") && lines[1].ends_with("(42P18)") && lines[2] == "one for one: ok, 1 rows";
    assert!(right, "{text}");
}

// ----- Files ----------------------------------------------------------------------------

/// `fs.resize`, `fs.lock` and `fs.find_lock` with two handles of one file.
#[test]
fn sizes_and_locks_of_files() {
    let sizes = "made: ok\ncut: ok\ngrow: ok\n5 bytes, zeros true\nless than nothing: invalid argument\n";
    let locks = "a writes 0..9: ok\nb reads 9: timed out\nb asks for 9: 1\nb writes 10: ok\na reads 0..9: ok\nb reads 9: ok\n\
         b writes 9: timed out\na gives back: ok\nb writes 9: ok\na writes all: timed out\na asks for 0..8: 0\nclosed: ok\nb writes 0: ok\nclosed: ok\n";
    let dir = Dir::new("locks");
    for target in [Target::Native, Target::Plain] {
        assert_eq!(db("locks").run(target, &["f"], b"", &dir.0).text(), format!("{sizes}{locks}"), "{target:?}");
    }
    let (it, _) = db("locks").interpret(|w| w.set_args(&["locks", "/f"]));
    assert_eq!(String::from_utf8_lossy(it.output()), format!("{sizes}{locks}"), "the interpreter");
    // Node has no locks, and says so.
    let ran = in_node("locks", &["f"], b"", &dir);
    let (text, none) = (ran.text(), ": not supported here\n");
    assert!(text.starts_with(sizes) && text.matches(none).count() == 12, "{text}");
}
