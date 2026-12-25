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
use std::time::Duration;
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
    static BUILD: Mutex<()> = Mutex::new(());
    let module = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("db-{name}-{}.wasm", std::process::id()));
    {
        let _one = BUILD.lock().unwrap_or_else(|e| e.into_inner());
        if !module.exists() {
            let file = root().join(format!("crates/cli/tests/db/{name}.vow"));
            let mut build = Command::new(env!("CARGO_BIN_EXE_vow"));
            let built = run(build.arg("build").arg(file).args(["--target", "wasm", "--threads", "-o"]).arg(&module), b"");
            assert_eq!(built.status, Some(0), "{}", String::from_utf8_lossy(&built.stderr));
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

/// Transfers between accounts on the disk of `std/fake.vow`, which stops after each change in turn and keeps
/// some of what was not synced: every transfer that was reported is there, whole, and the indexes agree.
#[test]
fn a_crash_after_any_write_loses_nothing() {
    let dir = Dir::new("crash");
    for (program, kind, seeds, turns) in
        [("crash", "0", "4", "3"), ("crash", "1", "8", "3"), ("crash_kv", "0", "10", "9"), ("crash_kv", "1", "10", "9")]
    {
        let ran = db(program).run(Target::Native, &[kind, seeds, turns], b"", &dir.0);
        assert!(ran.status == Some(0) && ran.text().ends_with("\n0 wrong\n"), "{program} {kind}: {}", ran.text());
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

// ----- std/kv.vow -----------------------------------------------------------------------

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

/// A server for one client on a port of its own.
fn serve(f: impl FnOnce(TcpStream) + Send + 'static) -> (u16, JoinHandle<()>) {
    let listener = TcpListener::bind("127.0.0.1:0").expect("bind");
    let port = listener.local_addr().expect("address").port();
    let thread = std::thread::spawn(move || {
        let (client, _) = listener.accept().expect("accept");
        client.set_read_timeout(Some(Duration::from_secs(20))).expect("timeout");
        f(client);
    });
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
    let mut u = hmac(b"secret", &[&salt[..], b"\0\0\0\x01"].concat());
    let mut salted = u;
    for _ in 1..4096 {
        u = hmac(b"secret", &u);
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
        &["+PONG\r\n", "+OK\r\n", "$3\r\na b\r\n", "$-1\r\n", ":-5\r\n", "-ERR no\r\n", "*3\r\n:1\r\n*1\r\n$0\r\n\r\n*-1\r\n", "+OK\r\n+OK\r\n", ":2\r\n", "+OK\r\n", "+QUEUED\r\n", "+QUEUED\r\n", "*2\r\n:1\r\n:2\r\n"],
        "set\tk\ta b\nget\tk\nget\tno\nincrby\tn\t-5\nbad\nlist\n\\all\nset\ta\tx flushall\nincrby\tb\t2\n\\end\n\\together\nincrby\tc\t1\nincrby\tc\t1\n\\end\n",
    );
    assert!(heard.starts_with("ping\nset k a b\nget k\nget no\nincrby n -5\nbad\nlist\nset a x flushall\nincrby b 2\n"), "{heard}");
    let text = ran.text();
    assert!(text.starts_with("'OK'\n'a b'\nnull\n-5\n") && text.contains("ERR no"), "{text}");
}

/// Answers that are cut off, too long or no answers at all.
#[test]
fn a_redis_server_that_lies() {
    for says in [
        "",
        "$5\r\nab",
        "$99999999999999999999\r\n",
        "$-2\r\n",
        "*2147483647\r\n",
        ":x\r\n",
        "?\r\n",
        "$3\r\nabcde\r\n",
        "HTTP/1.1 400\r\n\r\n",
    ] {
        let says: &'static [&'static str] = Box::leak(Box::new(["+PONG\r\n", says]));
        let (ran, _) = redis(says, "get\tk\nget\tk\n");
        assert!(ran.status == Some(0) && ran.text().lines().all(|l| l.starts_with("error: ")), "{says:?}: {ran:?}");
    }
    let deep: &'static str = Box::leak("*1\r\n".repeat(100_000).into_boxed_str());
    let (ran, _) = redis(Box::leak(Box::new(["+PONG\r\n", deep])), "get\tk\n");
    assert!(ran.status == Some(0) && ran.text().starts_with("error: "), "{ran:?}");
}

// ----- std/query.vow --------------------------------------------------------------------

#[test]
fn checked_queries_run() {
    let dir = Dir::new("query");
    for target in TARGETS {
        let ran = if target == Target::Wasm { in_node("query", &[], b"", &dir) } else { db("query").run(target, &[""; 0], b"", &dir.0) };
        let want = "1 1 1\n1 a@b.c Ada\n2 x'); drop table users; -- nobody\n";
        assert_eq!((ran.status, ran.text()), (Some(0), want), "{target:?}");
    }
}

const SCHEMA: &str = "create table users(id integer primary key, email text not null unique, name text, age integer not null);\n\
     create table if not exists orders(id integer primary key, user_id integer not null references users(id) on delete cascade, \
     total real not null check (total > 0), note text, paid integer not null default 0, unique(user_id, total));\n\
     create index by_user on orders(user_id); -- not a table\n";

/// Queries with the types of their parameters (`i`, `r`, `t`, `b`), the columns of a row and what is wrong.
const QUERIES: &[(&str, &str, &str, &str)] = &[
    ("select id, email, name from users where email = ?", "t", "id integer not null, email text not null, name text", ""),
    ("SELECT Id FROM Users WHERE NAME IS NULL;", "", "id integer not null", ""),
    ("select count(*) as n, sum(total) as s from orders where user_id = ?1 or paid = ?1", "i", "n integer not null, s real", ""),
    ("select u.name, max(o.total) as top from users u join orders o on o.user_id = u.id group by u.id having count(*) > ? order by top desc limit ?", "ii", "top real", ""),
    ("select o.note, (select name from users where id = o.user_id) as who from orders as o where o.total between ? and ?", "rr", "who text", ""),
    ("insert into users(email, age) values (?, ?), ('b', 2) on conflict(email) do update set age = excluded.age + users.age returning id", "ti", "id integer not null", ""),
    ("insert into orders(user_id, total) select id, 1.5 from users where age in (1, 2, ?)", "i", "", ""),
    ("update orders set note = coalesce(note, '') || ?, paid = 1 where id = ?", "ti", "", ""),
    ("delete from users where not exists (select 1 from orders where user_id = users.id)", "", "", ""),
    ("select case when age > 9 then 'old' else name end as x from users order by 1", "", "x text", ""),
    // Names.
    ("select nme from users", "", "", "no_column(7, 10)"),
    ("select u.nme from users u", "", "", "no_column(9, 12)"),
    ("select users.id from users u", "", "", "no_table(7, 12)"),
    ("select id from user", "", "", "no_table(15, 19)"),
    ("select id from users, orders", "", "", "unclear(7, 9)"),
    ("select frob(id) from users", "", "", "no_function(7, 11)"),
    ("update users set nme = 'x'", "", "", "no_column(17, 20)"),
    ("insert into users(email, agee) values('a', 1)", "", "", "no_column(25, 29)"),
    ("select id from users where id in (select user_id from orders where emale = 'x')", "", "", "no_column(67, 72)"),
    // Types.
    ("select id from users where email = ?", "i", "", "mismatch(27, 36)"),
    ("select id from users where age = 'x'", "", "", "mismatch(27, 36)"),
    ("insert into users(email, age) values('a', 'b')", "", "", "mismatch(42, 45)"),
    ("update users set age = ?", "t", "", "mismatch(17, 24)"),
    ("select lower(email) + 1 from users", "", "", "mismatch(7, 24)"),
    // Null.
    ("insert into users(email, age) values(?, null)", "t", "", "null_there(40, 44)"),
    ("update users set email = name", "", "", "null_there(17, 29)"),
    ("select name from users", "", "name text not null", "null_result(0, 4)"),
    ("select u.email from orders o left join users u on u.id = o.user_id", "", "email text not null", "null_result(0, 5)"),
    ("select max(age) as m from users", "", "m integer not null", "null_result(0, 1)"),
    // Counts.
    ("insert into users(email) values('a')", "", "", "left_out(82, 85)"),
    ("insert into users(email, age) values('a')", "", "", "count(40, 41)"),
    ("insert into users(email, age) values('a', 1, 2)", "", "", "count(45, 46)"),
    ("insert into users(email, age, email) values('a', 1, 'b')", "", "", "count(18, 23)"),
    ("insert into orders(user_id, total) select id from users", "", "", "count(35, 35)"),
    ("select id from users where id = ?", "", "", "parameters(1, 0)"),
    ("select id from users where id = ?", "ii", "", "parameters(1, 2)"),
    ("select id from users where id in (select id, email from users)", "", "", "count(34, 62)"),
    ("select id from users order by 2", "", "", "count(30, 31)"),
    ("select id from users where count(*) > 1", "", "", "misplaced(27, 32)"),
    // Results.
    ("select id from users", "", "email text not null", "no_result(0, 5)"),
    ("select id, email from users", "", "email integer not null", "other_result(0, 5)"),
    // Text that is not SQL, or not known.
    ("select id from users where", "", "", "unknown(26, 26)"),
    ("select id frm users", "", "", "no_column(7, 9)"),
    ("select id from users; drop table users", "", "", "unknown(22, 26)"),
    ("select 'x from users", "", "", "unknown(7, 20)"),
    ("select id from users union select 1", "", "", "unknown(21, 26)"),
    ("selekt id from users", "", "", "unknown(0, 6)"),
    ("", "", "", "unknown(0, 0)"),
];

/// Each query of the list does not compile, for the reason that stands there, or has a proof.
#[test]
fn wrong_queries_do_not_compile() {
    let mut text = format!("import \"std/query.vow\";\nconst S: Str = \"{}\";\n", SCHEMA.replace('\n', "\\n"));
    let first = text.lines().count();
    for (i, (q, kinds, columns, _)) in QUERIES.iter().enumerate() {
        let number = |c| "irtb".find(c).expect("a kind") + 1;
        let kinds = kinds.chars().fold("query.Kinds.nil".to_string(), |k, c| format!("query.Kinds.and({}, {k})", number(c)));
        text += &format!(
            "fn f{i}(u: Unit) -> Eq(Bool, query.right(query.verdict(S, \"{q}\", {kinds}, \"{columns}\")), true) {{ refl(Bool, true) }}\n"
        );
    }
    let checked = vow_cli::check_program(vow_cli::new_checker(true, false), "queries.vow", &text);
    let mut said = vec![String::new(); QUERIES.len()];
    for d in &checked.diags {
        let line = text[..d.span.start as usize].lines().count().max(1) - 1;
        let goal = d
            .notes
            .iter()
            .find_map(|n| n.strip_prefix("expected: Eq(Bool, query.")?.strip_suffix(", true)"))
            .unwrap_or_else(|| panic!("{d:?}"));
        said[line - first] = goal.to_string();
    }
    for ((q, kinds, columns, want), said) in QUERIES.iter().zip(&said) {
        assert_eq!(said, want, "{q}\n  {kinds:?}, {columns:?}");
    }
}

/// A call names the reason in its message, and nobody has to write a proof.
#[test]
fn a_call_with_a_wrong_query_says_why() {
    let text = "import \"std/query.vow\";\nconst S: Str = \"create table t(a integer not null)\";\n\
         proc f(ref c: sql.Conn) -> sql.Count { query.exec(c, S, \"delete from t where b = 1\", query.none()) }\n";
    let checked = vow_cli::check_program(vow_cli::new_checker(true, false), "call.vow", text);
    let [d] = &checked.diags[..] else { panic!("{:?}", checked.diags) };
    assert_eq!((d.code, &d.notes[0][..]), ("E2035", "goal: Eq(Bool, query.no_column(20, 21), true)"));
    // A query that is not known when the program is compiled has no proof either.
    let text = "import \"std/query.vow\";\nproc f(ref c: sql.Conn, ref q: Str) -> sql.Count { query.exec(c, \"create table t(a int)\", q, query.none()) }\n";
    let checked = vow_cli::check_program(vow_cli::new_checker(true, false), "call2.vow", text);
    assert_eq!(checked.diags.iter().map(|d| d.code).collect::<Vec<_>>(), ["E2035"]);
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
