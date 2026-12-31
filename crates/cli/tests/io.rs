//! The library over the outside world (`std/text.vow`, `io`, `fs`, `env`, `time`, `random`):
//! compared with what Rust's standard library and the system's tools say, on every target,
//! and in the interpreter's world when that goes wrong.
// Not on Windows: this compares with calls and tools of Unix.
#![cfg(unix)]

mod outside;

use outside::*;
use std::ffi::OsStr;
use std::fmt::Write as _;
use std::io::{self, Read, Write};
use std::os::unix::ffi::OsStrExt;
use std::path::Path;
use vow_backend::World;

fn encode(bytes: &[u8]) -> String {
    let mut s = String::new();
    for b in bytes {
        if b.is_ascii_alphanumeric() {
            s.push(*b as char);
        } else {
            let _ = write!(s, "%{b:02x}");
        }
    }
    s
}

fn is_space(b: &u8) -> bool {
    matches!(b, 9..=13 | 32)
}

fn list<'a>(parts: impl IntoIterator<Item = &'a [u8]>) -> String {
    parts.into_iter().map(|p| encode(p) + ",").collect()
}

fn option(n: Option<i64>) -> String {
    n.map_or("none".into(), |n| n.to_string())
}

fn words(a: &[u8]) -> Vec<&[u8]> {
    a.split(is_space).filter(|w| !w.is_empty()).collect()
}

fn find(a: &[u8], b: &[u8]) -> Option<usize> {
    if b.is_empty() {
        Some(0)
    } else {
        a.windows(b.len()).position(|w| w == b)
    }
}

fn split<'a>(mut a: &'a [u8], b: &[u8]) -> Vec<&'a [u8]> {
    let mut parts = Vec::new();
    while !b.is_empty() {
        let Some(at) = find(a, b) else { break };
        parts.push(&a[..at]);
        a = &a[at + b.len()..];
    }
    parts.push(a);
    parts
}

fn percent_decoded(a: &[u8], plus: bool) -> Option<Vec<u8>> {
    let mut r = Vec::new();
    let mut i = 0;
    while i < a.len() {
        match a[i] {
            b'%' => {
                let digit = |i: usize| a.get(i).and_then(|b| (*b as char).to_digit(16));
                r.push((digit(i + 1)? * 16 + digit(i + 2)?) as u8);
                i += 2;
            }
            b'+' if plus => r.push(b' '),
            b => r.push(b),
        }
        i += 1;
    }
    Some(r)
}

fn maybe(v: Option<Vec<u8>>) -> String {
    v.map_or("none".into(), |mut v| {
        v.push(b'!');
        encode(&v)
    })
}

/// A decimal number as `text.parse_i64` wants it.
fn parse(a: &[u8]) -> Option<i64> {
    let digits = a.strip_prefix(b"-").unwrap_or(a);
    if digits.is_empty() || !digits.iter().all(u8::is_ascii_digit) {
        return None;
    }
    std::str::from_utf8(a).ok()?.parse().ok()
}

/// What the operations of `texts.vow` must print.
fn expected(op: &str, a: &[u8], b: &[u8]) -> String {
    let bool = |b: bool| (b as i64).to_string();
    match op {
        "find" => option(find(a, b).map(|n| n as i64)),
        "contains" => bool(find(a, b).is_some()),
        "starts" => bool(a.starts_with(b)),
        "ends" => bool(a.ends_with(b)),
        "compare" => (a.cmp(b) as i64).to_string(),
        "same" => bool(a.eq_ignore_ascii_case(b)),
        "split" => list(split(a, b)),
        "join" => encode(&words(a).join(b)),
        "query" => {
            let query = a.iter().position(|b| *b == b'?').map(|at| &a[at + 1..]);
            let value = query.and_then(|q| {
                q.split(|b| *b == b'&').find_map(|p| {
                    let at = p.iter().position(|b| *b == b'=');
                    let (key, value) = at.map_or((p, &p[..0]), |at| (&p[..at], &p[at + 1..]));
                    (percent_decoded(key, true).as_deref() == Some(b)).then_some(value)
                })
            });
            maybe(value.and_then(|v| percent_decoded(v, true)))
        }
        "slice" => {
            let b = words(b);
            let n = a.len() as i64;
            let number = |i: usize| b.get(i).and_then(|w| parse(w)).unwrap_or(0).clamp(0, n) as usize;
            encode(a.get(number(0)..number(1)).unwrap_or(&[]))
        }
        "trim" => {
            let from = a.iter().position(|b| !is_space(b)).unwrap_or(a.len());
            let to = a.iter().rposition(|b| !is_space(b)).map_or(from, |i| i + 1);
            encode(&a[from..to])
        }
        "parse" => option(parse(a)),
        "hex" => {
            let good = !a.is_empty() && a.iter().all(u8::is_ascii_hexdigit);
            let n = std::str::from_utf8(a).ok().filter(|_| good).and_then(|s| i64::from_str_radix(s, 16).ok());
            option(n)
        }
        "tohex" => format!("{:x}", parse(a).unwrap_or(0)),
        "lines" => {
            let whole = a.strip_suffix(b"\n").unwrap_or(a);
            if a.is_empty() {
                String::new()
            } else {
                list(whole.split(|b| *b == b'\n'))
            }
        }
        "words" => list(words(a)),
        "sort" => {
            let mut w = words(a);
            w.sort();
            list(w)
        }
        "decode" => maybe(percent_decoded(a, false)),
        "ip" => {
            let ip = std::str::from_utf8(a).ok().and_then(|s| s.parse::<std::net::IpAddr>().ok());
            ip.map_or("none".into(), |ip| show_address(std::net::SocketAddr::new(ip, 80)))
        }
        "date" => format!("{} ", dates(parse(a).unwrap_or(0))),
        _ => panic!("{op}"),
    }
}

/// An address as RFC 5952 writes it. Rust shows IPv4 addresses inside of IPv6 ones in decimal.
fn show_address(a: std::net::SocketAddr) -> String {
    match a {
        std::net::SocketAddr::V6(v6) if v6.ip().to_string().contains('.') => {
            let g = v6.ip().segments();
            assert_eq!(g[..5], [0; 5]);
            let front = if g[5] == 0 { "::".to_string() } else { format!("::{:x}:", g[5]) };
            format!("[{front}{:x}:{:x}]:{}", g[6], g[7], v6.port())
        }
        a => a.to_string(),
    }
}

/// `time.rfc3339` and `time.http_date`, counted day by day.
fn dates(ns: i64) -> String {
    let seconds = ns.div_euclid(1_000_000_000);
    let (mut days, rest) = (seconds.div_euclid(86_400), seconds.rem_euclid(86_400));
    let weekday = (days + 4).rem_euclid(7) as usize;
    let leap = |y: i64| y % 4 == 0 && (y % 100 != 0 || y % 400 == 0);
    let mut year = 1970;
    while days < 0 {
        year -= 1;
        days += if leap(year) { 366 } else { 365 };
    }
    while days >= if leap(year) { 366 } else { 365 } {
        days -= if leap(year) { 366 } else { 365 };
        year += 1;
    }
    let lengths = [31, if leap(year) { 29 } else { 28 }, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31];
    let mut month = 0;
    while days >= lengths[month] {
        days -= lengths[month];
        month += 1;
    }
    let day = days + 1;
    let time = format!("{:02}:{:02}:{:02}", rest / 3600, rest / 60 % 60, rest % 60);
    let name = ["Jan", "Feb", "Mar", "Apr", "May", "Jun", "Jul", "Aug", "Sep", "Oct", "Nov", "Dec"][month];
    let weekday = ["Sun", "Mon", "Tue", "Wed", "Thu", "Fri", "Sat"][weekday];
    format!("{year:04}-{:02}-{day:02}T{time}Z {weekday}, {day:02} {name} {year:04} {time} GMT", month + 1)
}

const OPERATIONS: [&str; 19] = [
    "find", "contains", "starts", "ends", "compare", "same", "split", "join", "query", "slice", "trim", "parse", "hex", "tohex", "lines",
    "words", "sort", "decode", "ip",
];

/// A text in which matches, separators and odd bytes are likely.
fn some_text(rng: &mut Rng, op: &str) -> Vec<u8> {
    let alphabet: &[u8] = match op {
        "parse" | "tohex" => b"0123456789999988888-",
        "hex" => b"0123456789abcdefABCDEF7fffg",
        "query" => b"ab?&=+%263d",
        "decode" => b"ab%2F4gG%",
        "ip" => b"0123456789abcf::::....",
        "words" | "sort" | "trim" | "join" | "lines" => b"ab \t\n\r\x0b\x0c\x00\xff",
        _ => b"aabAB,\x00\xff ",
    };
    let n = match op {
        "parse" | "tohex" | "hex" if rng.chance(60) => 15 + rng.below(6),
        "ip" => rng.below(20),
        _ => rng.below(12),
    };
    (0..n).map(|_| *rng.pick(alphabet)).collect()
}

fn some_address(rng: &mut Rng) -> Vec<u8> {
    // A real address, perhaps with one byte changed.
    let mut g = [0u16; 8];
    for g in &mut g {
        *g = *rng.pick(&[0, 0, 0, 1, 0xffff, 0xa0, 0x1234]);
    }
    let v6 = std::net::Ipv6Addr::from(g);
    let v4 = std::net::Ipv4Addr::from(rng.next() as u32);
    let mut s = match rng.below(4) {
        0 => v4.to_string(),
        1 => v6.segments().map(|g| format!("{g:x}")).join(":"),
        2 => format!("{:x}:{:x}::{v4}", g[0], g[1]),
        _ => v6.to_string(),
    }
    .into_bytes();
    if rng.chance(40) {
        let at = rng.below(s.len());
        match rng.below(3) {
            0 => s[at] = *rng.pick(b"0:.f9 "),
            1 => drop(s.remove(at)),
            _ => s.insert(at, *rng.pick(b"0:.f9")),
        }
    }
    s
}

/// The library's operations on texts give what Rust's do, on random texts and on every target.
#[test]
fn texts_agree_with_rust() {
    let mut rng = Rng(7);
    let mut input = String::new();
    let mut want = String::new();
    let mut add = |op: &str, a: &[u8], b: &[u8]| {
        let _ = writeln!(input, "{op} {} {}", encode(a), encode(b));
        let _ = writeln!(want, "{}", expected(op, a, b));
    };
    for op in OPERATIONS {
        add(op, b"", b"");
        for _ in 0..400 {
            let a = if op == "ip" && rng.chance(80) { some_address(&mut rng) } else { some_text(&mut rng, op) };
            let mut b = match op {
                "slice" => format!("{} {}", rng.below(16) as i64 - 3, rng.below(16) as i64 - 3).into_bytes(),
                "same" | "compare" if rng.chance(50) => a.to_ascii_uppercase(),
                "find" | "contains" | "starts" | "ends" | "split" => some_text(&mut rng, op)[..].iter().take(2).copied().collect(),
                _ => some_text(&mut rng, op),
            };
            if op == "query" {
                b.truncate(1);
            }
            add(op, &a, &b);
        }
    }
    for n in [i64::MIN, i64::MIN + 1, i64::MAX, 0, -1, 1, i64::MAX / 10, i64::MIN / 10] {
        for by in -1..=1 {
            let s = n.wrapping_add(by).to_string();
            add("parse", s.as_bytes(), b"");
            add("parse", format!("{s}0").as_bytes(), b"");
            add("parse", format!("00{s}").as_bytes(), b"");
            add("tohex", s.as_bytes(), b"");
            add("hex", format!("{:x}", n.wrapping_add(by)).as_bytes(), b"");
        }
    }
    for _ in 0..500 {
        let ns = (rng.next() as i64) >> rng.below(20);
        add("date", ns.to_string().as_bytes(), b"");
    }
    for day in 0..1600i64 {
        // Every day around the leap days of four centuries: 2000 has one, 2100 has not.
        let ns = (10_950 + day * 23) * 86_400 * 1_000_000_000 - (day % 2);
        add("date", ns.to_string().as_bytes(), b"");
    }
    let p = program("crates/cli/tests/outside/texts.vow");
    let compare = |got: &[u8], what: &str| {
        let got = String::from_utf8_lossy(got);
        for (i, (g, w)) in got.lines().zip(want.lines()).enumerate() {
            assert_eq!(g, w, "{what}: `{}`", input.lines().nth(i).unwrap_or("?"));
        }
        assert_eq!(got.lines().count(), want.lines().count(), "{what}");
    };
    let (it, result) = p.interpret(|w| w.set_stdin(input.clone()));
    assert_eq!(result, 0);
    compare(it.output(), "interpreter");
    let dir = Dir::new("texts");
    for target in with_wasi() {
        let ran = p.run::<&str>(target, &[], input.as_bytes(), &dir.0);
        assert_eq!(ran.status, Some(0), "{target:?}");
        compare(&ran.stdout, &format!("{target:?}"));
    }
}

/// Results that Rust has no function for.
#[test]
fn texts_with_known_results() {
    let cases = [
        ("path", "/a/b?c=d?e", "", "/a/b"),
        ("path", "/", "", "/"),
        ("path", "*", "", "*"),
        ("path", "http://host:80/x/y?z", "", "/x/y"),
        ("path", "http://host?/x", "", "/"),
        // The scheme is the same in any letters.
        ("path", "HTTP://host", "", "/"),
        ("path", "hTTpS://host/a", "", "/a"),
        ("path", "http:/host/a", "", "http:/host/a"),
        ("name", "localhost", "", "1"),
        ("name", "a-b_c.example.", "", "1"),
        ("name", "", "", "0"),
        ("name", ".", "", "0"),
        ("name", "a..b", "", "0"),
        ("name", "a b", "", "0"),
        ("name", "a\0b", "", "0"),
        ("url", "http://example.org", "", "plain,example.org,80,/,"),
        ("url", "http://example.org:8080/a?b#c", "", "plain,example.org,8080,/a?b,"),
        ("url", "http://h?x=/y", "", "plain,h,80,/?x=/y,"),
        ("url", "http://h#/y", "", "plain,h,80,/,"),
        ("url", "http://[::1]:81/", "", "plain,::1,81,/,"),
        ("url", "http://[::1]/", "", "plain,::1,80,/,"),
        ("url", "HTTP://h/", "", "plain,h,80,/,"),
        ("url", "http://[::ffff:1.2.3.4]:65535?a", "", "plain,::ffff:1.2.3.4,65535,/?a,"),
        // Only an IPv6 address stands in brackets.
        ("url", "http://[localhost]:1/", "", "22"),
        ("url", "http://[127.0.0.1]/", "", "22"),
        ("url", "http://[]/", "", "22"),
        ("url", "http://[::1]:/", "", "22"),
        ("url", "http://[::1]:65536/", "", "22"),
        ("url", "http://[::1]:1:2/", "", "22"),
        ("url", "http://[[::1]]/", "", "22"),
        ("url", "http://::1/", "", "22"),
        ("url", "http://[::1", "", "22"),
        ("url", "http://[::1]x/", "", "22"),
        ("url", "http://user:pw@h/", "", "22"),
        ("url", "http://user@h/", "", "22"),
        ("url", "http://h:/", "", "22"),
        ("url", "http://h:65536/", "", "22"),
        ("url", "http://h:-1/", "", "22"),
        ("url", "http://h:+1/", "", "22"),
        ("url", "http:///a", "", "22"),
        ("url", "http://", "", "22"),
        ("url", "http://h/a b", "", "22"),
        ("url", "http://h/a\r\nx:y", "", "22"),
        ("url", "https://h/", "", "tls,h,443,/,"),
        ("url", "HTTPS://h:80?a#b", "", "tls,h,80,/?a,"),
        ("url", "https://[::1]:8443/x", "", "tls,::1,8443,/x,"),
        ("url", "https://user:pw@h/", "", "22"),
        ("url", "https://", "", "22"),
        ("url", "https:/h/", "", "22"),
        ("url", "httpss://h/", "", "22"),
        ("url", "ftp://h/", "", "22"),
        // The sum of two times, or the last or first time there is.
        ("after", "1", "2", "3"),
        ("after", "-5", "9223372036854775807", "9223372036854775802"),
        ("after", "9223372036854775806", "1", "9223372036854775807"),
        ("after", "9223372036854775806", "2", "9223372036854775807"),
        ("after", "9223372036854775807", "9223372036854775807", "9223372036854775807"),
        ("after", "7", "0", "7"),
        ("after", "5", "-9223372036854775808", "-9223372036854775803"),
        ("after", "-2", "-9223372036854775807", "-9223372036854775808"),
        ("after", "-9223372036854775808", "-9223372036854775808", "-9223372036854775808"),
        // SplitMix64 from its description.
        ("random", "0", "", "-2152535657050944081\n0"),
    ];
    let mut input = String::new();
    let mut want = String::new();
    for (op, a, b, result) in cases {
        let _ = writeln!(input, "{op} {} {}", encode(a.as_bytes()), encode(b.as_bytes()));
        let result = match op {
            "path" => encode(result.as_bytes()),
            "url" if result.contains(',') => {
                result.strip_suffix(',').expect("list").split(',').map(|p| encode(p.as_bytes()) + ",").collect()
            }
            _ => result.to_string(),
        };
        let _ = writeln!(want, "{result}");
    }
    for n in [63usize, 64] {
        let _ = writeln!(input, "name {} ", "a".repeat(n));
        let _ = writeln!(want, "{}", (n < 64) as i64);
    }
    for n in [250usize, 252, 254] {
        // Parts of 1 letter: 125 of them with 124 dots are 249 bytes.
        let name = "a%2e".repeat(n / 2) + "ab";
        let _ = writeln!(input, "name {name} ");
        let _ = writeln!(want, "{}", (n / 2 * 2 + 2 <= 253) as i64);
    }
    let p = program("crates/cli/tests/outside/texts.vow");
    let (it, _) = p.interpret(|w| w.set_stdin(input.clone()));
    assert_eq!(String::from_utf8_lossy(it.output()), want);
}

// ----- Files -----

/// What the operations of `files.vow` must print, done with Rust's library below `dir`.
fn file_operation(dir: &Path, op: &str, a: &[u8], b: &[u8]) -> String {
    use std::os::unix::fs::{FileExt, MetadataExt, OpenOptionsExt};
    let path = |bytes: &[u8]| dir.join(OsStr::from_bytes(bytes));
    let done = |r: io::Result<()>| r.map(|()| String::new());
    // An empty path joined to the directory would be the directory.
    if a.is_empty() {
        return match op {
            "exists" => "no".into(),
            "rename" if b.contains(&0) => "22".into(),
            _ => "2".into(),
        };
    }
    let a_path = path(a);
    let r = match op {
        "read" => std::fs::read(&a_path).map(|v| format!(" {}", encode(&v))),
        "write" => done(std::fs::write(&a_path, b)),
        "append" => done(std::fs::OpenOptions::new().append(true).create(true).open(&a_path).and_then(|mut f| f.write_all(b))),
        "new" => done(std::fs::OpenOptions::new().write(true).create_new(true).open(&a_path).and_then(|mut f| f.write_all(b))),
        "patch" => std::fs::OpenOptions::new().read(true).write(true).open(&a_path).and_then(|f| {
            f.write_all_at(b, 3)?;
            Ok(format!(" {}", f.metadata()?.size()))
        }),
        "copy" => std::fs::OpenOptions::new().read(true).custom_flags(0).open(&a_path).and_then(|mut f| {
            let same = |m: std::fs::Metadata| f.metadata().is_ok_and(|n| (m.dev(), m.ino()) == (n.dev(), n.ino()));
            if std::fs::metadata(path(b)).is_ok_and(same) {
                return Err(io::Error::from_raw_os_error(22));
            }
            let mut to = std::fs::File::create(path(b))?;
            let mut v = Vec::new();
            f.read_to_end(&mut v)?;
            to.write_all(&v)?;
            Ok(format!(" {}", v.len()))
        }),
        "rename" => done(std::fs::rename(&a_path, path(b))),
        "mkdir" => done(std::fs::create_dir(&a_path)),
        "mkdirs" => done(std::fs::create_dir_all(&a_path)),
        "remove" => done(std::fs::remove_file(&a_path)),
        "rmdir" => done(std::fs::remove_dir(&a_path)),
        "list" => std::fs::read_dir(&a_path).map(|entries| {
            let mut names: Vec<_> = entries.map(|e| e.expect("entry").file_name().as_bytes().to_vec()).collect();
            names.sort();
            format!(" {}", list(names.iter().map(|n| &n[..])))
        }),
        "stat" => std::fs::metadata(&a_path).map(|m| format!(" {} {}", m.mode() >> 12, if m.is_dir() { 0 } else { m.size() })),
        "exists" => return if std::fs::metadata(&a_path).is_ok() { "yes".into() } else { "no".into() },
        _ => panic!("{op}"),
    };
    match r {
        Ok(s) => format!("ok{s}"),
        // A path with a zero byte never reaches the system.
        Err(e) => e.raw_os_error().unwrap_or(22).to_string(),
    }
}

fn some_name(rng: &mut Rng) -> Vec<u8> {
    let long = [b'n'; 256];
    // The file system of macOS takes only UTF-8.
    let odd: &[u8] = if cfg!(target_os = "macos") { "\u{fffd}".as_bytes() } else { b"\xff\xfe" };
    let one = |rng: &mut Rng| -> Vec<u8> {
        let names: [&[u8]; 14] =
            [b"a", b"b", b"c", b"d", b"new\nline", odd, "ü".as_bytes(), b" ", b"-x", b"..", b".", b"", &long[..255], &long];
        match rng.below(20) {
            0 => b"nul\0byte".to_vec(),
            n if n < 12 => names[n % 4].to_vec(),
            _ => rng.pick(&names).to_vec(),
        }
    };
    let mut name = one(rng);
    while rng.chance(35) {
        name.push(b'/');
        name.extend(one(rng));
    }
    // Not above the directory of the test, and no absolute path.
    if name.starts_with(b"/") || name.windows(2).any(|w| w == b"..") {
        b"a/../b".to_vec()
    } else {
        name
    }
}

/// Random operations on files have the results that Rust's library has, on every target and
/// in the interpreter's world: also for names that are odd, too long, or not there.
#[test]
fn files_agree_with_rust() {
    compare_files(&TARGETS, |name| name);
    // Node takes `a/..` out of a path without looking whether there is an `a`.
    compare_files(&[Target::Wasi], |name| if name.contains(&b'.') { b"a".to_vec() } else { name });
}

fn compare_files(targets: &[Target], change: impl Fn(Vec<u8>) -> Vec<u8>) {
    const OPERATIONS: [&str; 14] =
        ["read", "write", "append", "new", "patch", "copy", "rename", "mkdir", "mkdirs", "remove", "rmdir", "list", "stat", "exists"];
    let mut rng = Rng(11);
    let mut input = String::new();
    let mut operations = Vec::new();
    for _ in 0..4000 {
        let op = *rng.pick(&OPERATIONS);
        let a = change(some_name(&mut rng));
        let b = match op {
            // (The model cannot say which of two errors comes first when `b` is empty.)
            "copy" | "rename" => Some(change(some_name(&mut rng))).filter(|b| !b.is_empty()).unwrap_or(b"b".to_vec()),
            _ => (0..rng.below(6)).map(|_| rng.next() as u8).collect(),
        };
        let _ = writeln!(input, "{op} {} {}", encode(&a), encode(&b));
        operations.push((op, a, b));
    }
    let model = Dir::new("model");
    let want: Vec<String> = operations.iter().map(|(op, a, b)| file_operation(&model.0, op, a, b)).collect();
    let good = want.iter().filter(|w| w.starts_with("ok")).count();
    assert!(good > 800, "only {good} operations succeeded");

    let p = program("crates/cli/tests/outside/files.vow");
    let (it, result) = p.interpret(|w| w.set_stdin(input.clone()));
    assert_eq!(result, 0);
    // The arguments and the environment are files in the same tree.
    let world = String::from_utf8_lossy(it.output()).replace("proc,", "");
    let world: Vec<&str> = world.lines().collect();
    // Which of several errors an operation reports is up to the system. The interpreter's world
    // says what Linux does, and so does a native program for macOS or FreeBSD. Rust's library and Node, which
    // runs WebAssembly, say there what the system does.
    let own_errors = cfg!(any(target_os = "macos", target_os = "freebsd"));
    let compare = |got: &[&str], what: &str, any_error: bool| {
        assert_eq!(got.len(), want.len(), "{what}");
        let mut wrong = String::new();
        for (i, (g, w)) in got.iter().zip(&want).enumerate() {
            // `c/` where `c` is a file: Rust says that it exists, the library that it is no directory.
            let alike = operations[i].0 == "mkdirs" && [g, &&w[..]].iter().all(|r| ["17", "20"].contains(r));
            let error = |r: &str| r.parse::<u32>().is_ok();
            let alike = alike || any_error && error(g) && error(w);
            if !alike && g != w {
                let _ = writeln!(wrong, "operation {i}, `{}`: {g} and not {w}", input.lines().nth(i).unwrap_or("?"));
            }
        }
        assert!(wrong.is_empty(), "{what}:\n{wrong}");
    };
    compare(&world, "interpreter", own_errors);
    for &target in targets {
        let dir = Dir::new("files");
        let ran = p.run::<&str>(target, &[], input.as_bytes(), &dir.0);
        assert_eq!(ran.status, Some(0), "{target:?}: {}", String::from_utf8_lossy(&ran.stderr));
        let got: Vec<&str> = ran.text().lines().collect();
        if own_errors && matches!(target, Target::Native | Target::Plain) {
            let differs = got.iter().zip(&world).position(|(g, w)| g != w);
            let line = |i: usize| format!("operation {i}, `{}`: {} and not {}", input.lines().nth(i).unwrap_or("?"), got[i], world[i]);
            assert_eq!((got.len(), differs.map(line)), (world.len(), None), "{target:?}");
        }
        compare(&got, &format!("{target:?}"), own_errors);
    }
}

/// The permissions of an open file, whatever the umask is, and what giving it an owner does to them, are what Rust's library makes of them.
#[test]
fn the_mode_and_the_owner_of_an_open_file() {
    use std::os::unix::fs::{fchown, MetadataExt, PermissionsExt};
    // macOS and FreeBSD refuse some of the higher bits, depending on the group of the directory.
    let modes: &[u32] = if cfg!(any(target_os = "macos", target_os = "freebsd")) {
        &[0, 0o600, 0o666, 0o4755]
    } else {
        &[0, 0o600, 0o644, 0o664, 0o666, 0o775, 0o4755, 0o2755, 0o2644, 0o7777]
    };
    let model = Dir::new("modes-model");
    let mut want = String::new();
    for mode in modes {
        let f = std::fs::File::create(model.0.join(mode.to_string())).expect("create");
        let now = || f.metadata().expect("metadata").mode() & 0o7777;
        f.set_permissions(std::fs::Permissions::from_mode(*mode)).expect("chmod");
        let first = now();
        fchown(&f, None, None).expect("chown");
        let _ = writeln!(want, "ok {first} ok {}", now());
    }
    want.push_str(&"22\n".repeat(6));
    // Only root can give a file away.
    let root = fchown(std::fs::File::create(model.0.join("root")).expect("create"), Some(12345), None).is_ok();
    want.push_str(if root { "ok\n" } else { "1\n" });

    let args: Vec<String> = modes.iter().map(|m| m.to_string()).collect();
    let args: Vec<&str> = args.iter().map(|a| &a[..]).collect();
    let p = program("crates/cli/tests/outside/modes.vow");
    let (it, result) = p.interpret(|w| w.set_args(&[&["modes"], &args[..]].concat()));
    assert_eq!(result, 0);
    if cfg!(target_os = "linux") && !root {
        assert_eq!(String::from_utf8_lossy(it.output()), want);
    }
    for target in TARGETS {
        let dir = Dir::new("modes");
        let ran = p.run(target, &args, b"", &dir.0);
        assert_eq!((ran.status, ran.text()), (Some(0), &want[..]), "{target:?}: {}", String::from_utf8_lossy(&ran.stderr));
    }

    // WASI has neither: every call is the error 38, "function not implemented", and the file stays as it is. What the library refuses comes first.
    let dir = Dir::new("modes-wasi");
    let ran = p.run(Target::Wasi, &args, b"", &dir.0);
    let want = "38 0 38 0\n".repeat(modes.len()) + &"22\n".repeat(6) + "38\n";
    assert_eq!((ran.status, ran.text()), (Some(0), &want[..]), "{}", String::from_utf8_lossy(&ran.stderr));
}

/// Extended attributes. The access list of a file is in the tests of the tools that keep it (`apps/rights.rs`).
#[test]
fn the_attributes_of_an_open_file() {
    let p = program("crates/cli/tests/outside/attributes.vow");
    let want = "list: 0\nset: ok\nempty: ok\nagain: ok\nzero: 22\nlist: 2\none: 1 bytes, 1\ntwo: 0 bytes, \nnone: 61\nzero: 22\n\
        remove: ok\ngone: 61\nzero: 22\nlist: 1\naccess: ok\n";
    for target in [Target::Native, Target::Plain] {
        let dir = Dir::new("attributes");
        let ran = p.run(target, &[] as &[&str], b"", &dir.0);
        assert_eq!((ran.text(), ran.status), (want, Some(0)), "{target:?}: {}", String::from_utf8_lossy(&ran.stderr));
    }
    // In the interpreter's world files have none, and in WebAssembly nobody can ask.
    let without = |code: &str, access: &str| {
        let all = want.replace(": ok", &format!(": {code}")).replace(": 61", &format!(": {code}"));
        let lines = all.lines().map(|l| match l.split_once(": ") {
            Some(("list" | "one" | "two", _)) => format!("{}: {code}\n", l.split(':').next().expect("a word")),
            Some(("access", _)) => format!("access: {access}\n"),
            _ => format!("{l}\n"),
        });
        lines.collect::<String>()
    };
    let (it, result) = p.interpret(|w| w.set_args(&["attributes"]));
    assert_eq!((String::from_utf8_lossy(it.output()).into_owned(), result), (without("95", "ok"), 0));
    for target in [Target::Loaded, Target::Wasi] {
        let dir = Dir::new("attributes");
        let ran = p.run(target, &[] as &[&str], b"", &dir.0);
        assert_eq!((ran.text(), ran.status), (&without("38", "38")[..], Some(0)), "{target:?}: {}", String::from_utf8_lossy(&ran.stderr));
    }
}

/// Where a program runs, and paths without links, are what the system says, whatever `PWD` is. Rust's library says the same.
#[test]
fn paths_without_links() {
    let dir = Dir::new("paths");
    let text = |path: &Path| path.to_str().expect("a text").to_string();
    let here = dir.0.canonicalize().expect("a path").join("files");
    std::fs::create_dir_all(here.join("a/b/c")).expect("directories");
    std::fs::create_dir_all(here.join("x/y")).expect("directories");
    std::fs::write(here.join("a/b/f"), "").expect("a file");
    // On macOS and FreeBSD a link holds 1023 bytes at most.
    let long = format!("{}a/b", "./".repeat(if cfg!(any(target_os = "macos", target_os = "freebsd")) { 400 } else { 1500 }));
    let absolute = text(&here.join("a/b/../b/c"));
    let links = [
        ("a/up", ".."),
        ("a/b/far", "../../x/y"),
        ("x/y/back", "../../a/b/far"),
        ("x/round", "round"),
        ("x/one", "two"),
        ("x/two", "one"),
        ("x/none", "nowhere"),
        ("x/slash", "../a//b/"),
        ("x/long", &long),
        ("x/root", &absolute),
        ("link", "a/b"),
    ];
    for (path, to) in links {
        std::os::unix::fs::symlink(to, here.join(path)).expect("a link");
    }
    // One link after the other, as many as Linux follows, and one more.
    for i in 0..42 {
        let to = if i == 0 { "../a".to_string() } else { format!("l{}", i - 1) };
        std::os::unix::fs::symlink(to, here.join(format!("x/l{i}"))).expect("a link");
    }
    // The third name is empty.
    let names =
        ". ..  / // /.. a/b/f a/b/f/ a/b/f/.. a/b/f/. a/b/far a/b/far/.. a/b/far/../y/back x/round x/one x/none x/none/.. x/slash/c \
                 x/long/f x/root/.. x/root/../far/../../a link link/ link/../b x/l39 x/l41 a/up/a/up/a/./b//c/ missing missing/.. \
                 a/b/c/../../../../files/x";
    let names: Vec<&str> = names.split(' ').collect();
    let shown = |r: io::Result<std::path::PathBuf>| match r {
        Ok(path) => text(&path),
        Err(e) => format!("error {}", e.raw_os_error().expect("a number")),
    };
    let p = program("crates/cli/tests/outside/paths.vow");
    for run_in in [here.clone(), here.join("link"), here.join("x/root")] {
        let real = run_in.canonicalize().expect("a path");
        let mut want = shown(Ok(real.clone()));
        for name in &names {
            // Joined to a directory, an empty path would be the directory.
            let full = if name.is_empty() { Path::new("").to_path_buf() } else { real.join(name) };
            // On macOS Rust's library goes on past a file, where the system itself says that it is no directory.
            let real = match cfg!(target_os = "macos") && name.starts_with("a/b/f/") {
                true => Err(io::Error::from_raw_os_error(20)),
                false => full.canonicalize(),
            };
            want += &format!("\n{}\n{}", shown(real), shown(std::fs::read_link(&full)));
        }
        for target in TARGETS {
            for pwd in ["/", "", &text(&run_in)] {
                let ran = run(p.command(target).args(&names).current_dir(&run_in).env("PWD", pwd), b"");
                assert_eq!(ran.status, Some(0), "{target:?}: {}", String::from_utf8_lossy(&ran.stderr));
                // (What runs a module prints the result behind it.)
                let got = ran.text().trim_end().trim_end_matches("\nmain: 0").to_string();
                // Which of the errors it is, macOS, FreeBSD and Rust's library say in another way.
                let plain = |all: &str| match cfg!(any(target_os = "macos", target_os = "freebsd")) {
                    true => all.lines().map(|l| if l.starts_with("error") { "error" } else { l }).collect::<Vec<_>>().join("\n"),
                    false => all.to_string(),
                };
                assert_eq!(plain(&got), plain(&want), "{target:?} in {}", run_in.display());
            }
        }
    }
    // The directory was removed: that is an error, and neither an empty text nor what `PWD` says.
    for target in [Target::Native, Target::Plain] {
        let exe = p.build(target);
        let script = format!("mkdir gone; cd gone; rmdir ../gone; exec {} . ..", exe.display());
        let ran = run(std::process::Command::new("sh").arg("-c").arg(script).current_dir(&here), b"");
        let printed = ran.text();
        assert_eq!(ran.status, Some(0), "{target:?}: {printed}");
        assert!(printed.lines().next().is_some_and(|l| l.starts_with("error ")), "{target:?}: {printed}");
        assert!(!printed.lines().any(|l| l.starts_with('/')), "{target:?}: {printed}");
    }
    // In the world of the interpreter there are no links.
    let (it, _) = p.interpret(|w| {
        w.add_file("/a", "");
        w.set_args(&["paths", ".", "a", "b", "/"]);
    });
    assert_eq!(String::from_utf8_lossy(it.output()), "/\n/\nerror 22\n/a\nerror 22\nerror 2\nerror 2\n/\nerror 22\n");
}

/// A program that asks whether a directory is in another one, and writes there. (`windows.rs` has the links of Windows.)
#[test]
fn a_directory_that_was_checked() {
    let dir = Dir::new("guard");
    std::fs::create_dir_all(dir.0.join("root/in")).expect("directories");
    std::fs::create_dir_all(dir.0.join("out/deep")).expect("directories");
    for (name, to) in [("root/far", "../out"), ("root/near", "in"), ("root/twice", "far/deep"), ("root/none", "gone")] {
        std::os::unix::fs::symlink(to, dir.0.join(name)).expect("a link");
    }
    let p = program("crates/cli/tests/outside/guard.vow");
    for target in TARGETS {
        let ran =
            run(p.command(target).args(["root", "in", "near", "far", "far/deep", "twice", "../out", "none"]).current_dir(&dir.0), b"");
        let want = ["wrote", "wrote", "outside", "outside", "outside", "outside", "error 2"];
        assert_eq!(ran.text().lines().take(7).collect::<Vec<_>>(), want, "{target:?}");
        assert!(!dir.0.join("out/new.txt").exists() && !dir.0.join("out/deep/new.txt").exists(), "{target:?}");
        std::fs::remove_file(dir.0.join("root/in/new.txt")).expect("the file inside");
    }
}

// ----- Lines -----

/// What `lines.vow` makes of an input: the numbered lines, or the error.
fn numbered(input: &[u8], most: usize) -> Result<Vec<u8>, i64> {
    let mut out = Vec::new();
    for (i, line) in input.split_inclusive(|b| *b == b'\n').enumerate() {
        let line = line.strip_suffix(b"\n").unwrap_or(line);
        if line.len() > most {
            return Err(90);
        }
        out.extend(format!("{} ", i + 1).bytes());
        out.extend(line);
        out.push(b'\n');
    }
    Ok(out)
}

fn some_lines(rng: &mut Rng, bytes: usize) -> Vec<u8> {
    let mut v = Vec::new();
    while v.len() < bytes {
        let n = match rng.below(10) {
            0 => 0,
            1 => 65_530 + rng.below(12),
            _ => rng.below(80),
        };
        v.extend((0..n).map(|_| *rng.pick(b"abc \r\0\xff")));
        if v.len() < bytes || rng.chance(50) {
            v.push(b'\n');
        }
    }
    v
}

/// Reading by lines and buffered writing keep every byte, wherever pieces end.
#[test]
fn lines_through_a_reader_and_a_writer() {
    let p = program("crates/cli/tests/outside/lines.vow");
    let mut rng = Rng(3);
    let dir = Dir::new("lines");
    let mut inputs: Vec<(Vec<u8>, usize)> =
        [&b""[..], b"\n", b"a", b"a\n", b"\n\n", b"abc\nabcd\n", b"abc\nabc", b"abcd"].map(|v| (v.to_vec(), 3)).to_vec();
    for bytes in [100, 65_536, 200_000] {
        inputs.push((some_lines(&mut rng, bytes), usize::MAX >> 1));
    }
    for size in 65_534..65_540 {
        // A newline at, before and after the end of the first piece.
        inputs.push(([vec![b'x'; size], b"\nend".to_vec()].concat(), usize::MAX >> 1));
        inputs.push((vec![b'y'; size], 65_537));
    }
    for (input, most) in &inputs {
        let want = numbered(input, *most);
        let count = want.as_ref().map(|w| format!("lines {}\n", w.split(|b| *b == b'\n').count() - 1)).unwrap_or_default();
        let check = |result: i64, code: fn(i64) -> i64, output: &[u8], file: Option<&[u8]>, what: &str| match (&want, file) {
            (Err(e), _) => assert_eq!(result, code(*e), "{what}"),
            (Ok(want), None) => {
                assert_eq!(result, 0, "{what}");
                assert!(output == [want, count.as_bytes()].concat(), "{what}: {} bytes", input.len());
            }
            (Ok(want), Some(file)) => {
                assert_eq!(result, 0, "{what}");
                assert_eq!(String::from_utf8_lossy(output), format!("{count}bytes {}\n", want.len()), "{what}");
                assert!(file == want, "{what}: {} bytes", input.len());
            }
        };
        let most = most.to_string();
        for transfer in [usize::MAX, 4096, 1 + rng.below(9000)] {
            for path in ["-", "/out"] {
                let (it, result) = p.interpret(|w| {
                    w.set_stdin(input.clone());
                    w.set_args(&["lines", &most, path]);
                    w.limit_transfers(transfer);
                });
                check(result, |e| e, it.output(), it.world().file("/out"), "interpreter");
            }
        }
        for target in with_wasi() {
            for path in ["-", "out"] {
                let ran = p.run(target, &[&most, path], input, &dir.0);
                let file = std::fs::read(dir.path("out")).ok().filter(|_| path == "out");
                // WASI 0.2 only has right and wrong.
                let code = if target.is_two() { |e| i64::from(e != 0) } else { |e| e };
                check(ran.status.expect("status") as i64, code, &ran.stdout, file.as_deref(), &format!("{target:?}"));
            }
        }
    }
}

/// An input that comes in small pieces, with pauses, from a pipe.
#[test]
fn slow_input() {
    let p = program("crates/cli/tests/outside/lines.vow");
    for target in with_wasi() {
        let mut child = p.command(target).stdin(std::process::Stdio::piped()).stdout(std::process::Stdio::piped()).spawn().expect("start");
        let mut to = child.stdin.take().expect("stdin");
        for piece in ["one\ntw", "o", "\n", "\nfour", "", " and more"] {
            to.write_all(piece.as_bytes()).expect("write");
            std::thread::sleep(std::time::Duration::from_millis(30));
        }
        drop(to);
        let mut s = String::new();
        child.stdout.take().expect("stdout").read_to_string(&mut s).expect("read");
        assert_eq!(wait(&mut child, std::time::Duration::from_secs(60)), Some(0));
        assert!(s.starts_with("1 one\n2 two\n3 \n4 four and more\nlines 4\n"), "{target:?}: {s}");
    }
}

/// A reader takes as many bytes as asked for or says that there are fewer, for every number.
#[test]
fn exact_numbers_of_bytes() {
    let mut input = "write a hello\n".to_string();
    let mut want = "ok\n".to_string();
    for (n, taken) in [
        (0, ""),
        (3, "hel"),
        (5, "hello"),
        (6, "end hello"),
        (i64::MAX, "end hello"),
        (i64::MAX - 1, "end hello"),
        (-1, ""),
        (i64::MIN, ""),
    ] {
        let _ = writeln!(input, "exact a {}", encode(n.to_string().as_bytes()));
        let text = taken.strip_prefix("end ").map_or(format!("<{taken}"), |s| format!("end <{s}"));
        let _ = writeln!(want, "ok {}", encode(text.as_bytes()));
    }
    let p = program("crates/cli/tests/outside/files.vow");
    for bytes in [1, 1000] {
        let (it, _) = p.interpret(|w| {
            w.set_stdin(input.clone());
            w.limit_transfers(bytes);
        });
        assert_eq!(String::from_utf8_lossy(it.output()), want);
    }
    let dir = Dir::new("exact");
    for target in with_wasi() {
        assert_eq!(p.run::<&str>(target, &[], input.as_bytes(), &dir.0).text(), want, "{target:?}");
    }
}

/// The time of a file is the one that the system says, or the last or first that a number of
/// nanoseconds can say: anybody can give a file one from another age.
#[test]
fn times_of_files() {
    use std::os::unix::fs::MetadataExt;
    use std::time::{Duration, UNIX_EPOCH};
    let dir = Dir::new("times");
    let times = [
        UNIX_EPOCH + Duration::new(1_600_000_000, 123_456_789),
        UNIX_EPOCH - Duration::from_millis(1500),
        UNIX_EPOCH + Duration::from_secs(9_000_000_000),
        UNIX_EPOCH + Duration::from_secs(9_300_000_000),
        UNIX_EPOCH + Duration::from_secs(15_000_000_000),
    ];
    let (mut input, mut want) = (String::new(), String::new());
    let mut far = 0;
    for (i, time) in times.into_iter().enumerate() {
        let f = std::fs::File::create(dir.path(&i.to_string())).expect("create");
        f.set_modified(time).expect("time");
        // What the file system could keep.
        let m = f.metadata().expect("metadata");
        let ns = i128::from(m.mtime()) * 1_000_000_000 + i128::from(m.mtime_nsec());
        far += i32::from(ns > i128::from(i64::MAX));
        let _ = writeln!(input, "modified {i} ");
        let _ = writeln!(want, "ok {}", ns.min(i64::MAX.into()));
    }
    if cfg!(target_os = "macos") {
        println!("skipped: a time after the year 2262, which the file system of macOS cannot keep");
    } else {
        assert!(far > 0, "this file system keeps no time after the year 2262");
    }
    for target in with_wasi() {
        let ran = program("crates/cli/tests/outside/files.vow").run::<&str>(target, &[], input.as_bytes(), &dir.0);
        // A time of WASI 0.2 has no sign. wasmtime makes a time before 1970 the start of 1970; jco makes nanoseconds of it that are no part of a second.
        let want = match target {
            Target::Wasmtime => want.replace("ok -1500000000\n", "ok 0\n"),
            Target::Jco => want.replace("ok -1500000000\n", "ok 2794967296\n"),
            _ => want.clone(),
        };
        assert_eq!(ran.text(), want, "{target:?}");
    }
}

/// Who starts a program can give it streams that do not block: what is written there arrives whole though nobody reads it for a while, and to
/// wait for input is no error. (A native program gets the system's error 11 where there is no input yet, as one in C does.)
#[test]
fn streams_that_do_not_block() {
    use std::os::fd::OwnedFd;
    use std::os::unix::net::UnixStream;
    let text = "import \"std/io.vow\";\nproc main() -> i64 {\n  match io.read_stdin() {\n    error(code) => code,\n    ok(s) => {\n      io.print_str(s);\n      \
                Str.drop(s);\n      for i in 0..30000 { io.print_i64(i); }\n      0\n    },\n  }\n}\n";
    let p = source("nonblocking.vow", text);
    let want = "late\n".to_string() + &(0..30_000).map(|i| format!("{i}\n")).collect::<String>();
    // As `vow.js` writes by itself, when nobody gives it an `output`.
    let script = "const { loadVow } = await import(process.argv[1]); const app = await loadVow((await import('node:fs')).readFileSync(process.argv[2])); \
                  process.exitCode = await app.main();";
    let mut alone = std::process::Command::new("node");
    alone.args(["--input-type=module", "-e", script]).arg(root().join("web/vow.js")).arg(p.build(Target::Loaded));
    let commands =
        [("native", p.command(Target::Native)), ("plain", p.command(Target::Plain)), ("WASI", p.command(Target::Wasi)), ("vow.js", alone)];
    for (what, mut command) in commands {
        let ends = || {
            let (ours, theirs) = UnixStream::pair().expect("a pair");
            theirs.set_nonblocking(true).expect("not to block");
            (ours, std::process::Stdio::from(OwnedFd::from(theirs)))
        };
        let ((to, stdin), (mut from, stdout)) = (ends(), ends());
        let mut to = Some(to);
        let mut give = || to.take().map(|mut to| to.write_all(b"late\n").unwrap_or_else(|e| panic!("{what}: {e}")));
        if matches!(what, "native" | "plain") {
            give();
        }
        let mut child = command.stdin(stdin).stdout(stdout).spawn().expect("start");
        drop(command); // which has their ends, too
        std::thread::sleep(std::time::Duration::from_millis(300));
        give();
        std::thread::sleep(std::time::Duration::from_millis(500));
        let mut got = String::new();
        from.read_to_string(&mut got).expect("read");
        assert_eq!(wait(&mut child, std::time::Duration::from_secs(60)), Some(0), "{what}: {} bytes", got.len());
        assert!(got == want, "{what}: {} bytes and not {}", got.len(), want.len());
    }
}

// ----- A world that goes wrong -----

const EIO: i64 = 5;
const ENOSPC: i64 = 28;

/// A run after an error said so with its status, or the error made no difference.
fn failed_or_same(good: &Outcome, failed: &Outcome, what: &str) {
    assert!(failed.result != 0 || failed == good, "{what}: {failed:?}");
}

#[test]
fn every_operation_can_fail() {
    let files =
        |paths: &'static [&'static str]| move |w: &World| paths.iter().map(|p| w.file(p).unwrap_or(b"(none)").to_vec()).collect::<Vec<_>>();
    let lines = program("crates/cli/tests/outside/lines.vow");
    for path in ["-", "/out"] {
        let input = "first\nsecond\n\nlast";
        let setup = |w: &mut World| {
            w.set_stdin(input);
            w.set_args(&["lines", "100", path]);
        };
        let good = with_faults(lines, &[EIO, ENOSPC], setup, files(&["/out"]), failed_or_same);
        assert_eq!(good.result, 0);
    }
    // More than one piece of 64 KiB.
    let long = "0123456789abcdef".repeat(4100) + "\n";
    let setup = |w: &mut World| {
        w.set_stdin(long.clone());
        w.set_args(&["lines", "1000000", "/out"]);
    };
    with_faults(lines, &[EIO], setup, files(&["/out"]), failed_or_same);

    let three = |w: &mut World| {
        w.add_file("/a", "one two\nthree\n");
        w.add_file("/b", "Two\n");
    };
    for args in [&["wc", "/a", "/b"][..], &["wc", "/a"], &["wc"]] {
        let setup = |w: &mut World| {
            three(w);
            w.set_stdin("x y z\n");
            w.set_args(args);
        };
        let good = with_faults(program("examples/wc.vow"), &[EIO], setup, |_| Vec::new(), failed_or_same);
        assert_eq!(good.result, 0);
    }
    for args in [&["grep", "-i", "-n", "two", "/a", "/b"][..], &["grep", "o"], &["grep", "-c", "-v", "o", "/a"]] {
        let setup = |w: &mut World| {
            three(w);
            w.set_stdin("one\ntwo\nthree\n");
            w.set_args(args);
        };
        let good = with_faults(program("examples/grep.vow"), &[EIO], setup, |_| Vec::new(), failed_or_same);
        assert_eq!(good.result, 0);
    }
    let setup = |w: &mut World| {
        w.add_file("/a", "0123456789".repeat(7_000));
        w.set_args(&["copy", "/a", "/copy"]);
    };
    let good = with_faults(program("examples/copy.vow"), &[EIO, ENOSPC], setup, files(&["/a", "/copy"]), |good, failed, what| {
        assert_eq!(failed.world[0], good.world[0], "{what}");
        if failed.result == 0 {
            assert_eq!(failed, good, "{what}");
        } else {
            // What could not be finished was removed, unless removing failed.
            assert!(failed.world[1] == b"(none)" || failed.world[1] == good.world[1], "{what}");
        }
    });
    assert_eq!(good.world[1].len(), 70_000);

    // Each kind of operation on files. A failed one prints its number.
    let script = "write a hello\nappend a more\nnew b x\npatch a XY\ncopy a c\nrename c d\nmkdirs x%2fy%2fz\nlist x\nlist %2f\n\
                  read a\nstat a\nstat x\nexists b\nremove b\nrmdir x%2fy%2fz\n";
    let setup = |w: &mut World| w.set_stdin(script);
    let good = with_faults(
        program("crates/cli/tests/outside/files.vow"),
        &[EIO],
        setup,
        |_| Vec::new(),
        |good, failed, what| {
            assert!(failed.result != 0 || failed.output != good.output || failed == good, "{what}");
            if failed.result == 0 {
                let count = |o: &Outcome| o.output.iter().filter(|b| **b == b'\n').count();
                assert_eq!(count(failed), count(good), "{what}");
            }
        },
    );
    let want = "ok\nok\nok\nok 9\nok 9\nok\nok\nok y,\nok a,b,d,proc,x,\nok helXYmore\nok 8 9\nok 4 0\nyes\nok\nok\n";
    assert_eq!(String::from_utf8_lossy(&good.output), want);
}

/// Every error of copying a file is one of the copy, also when it cannot be found out whether the two
/// paths lead to the same file: writing to it would destroy what is to be copied.
#[test]
fn a_copy_that_goes_wrong_says_so() {
    let run = |fail: Option<u64>| {
        let (it, _) = program("crates/cli/tests/outside/files.vow").interpret(|w| {
            w.set_stdin("copy a b\n");
            w.add_file("/a", "new");
            w.add_file("/b", "old!");
            if let Some(at) = fail {
                w.fail_at(at, EIO);
            }
        });
        let b = String::from_utf8_lossy(it.world().file("/b").expect("file")).into_owned();
        (String::from_utf8_lossy(it.output()).into_owned(), b, it.world().operations())
    };
    let (said, b, operations) = run(None);
    assert_eq!((&said[..], &b[..]), ("ok 3\n", "new"));
    let mut silent = 0;
    for at in 0..operations {
        match run(Some(at)) {
            (said, b, _) if said == "ok 3\n" => {
                assert_eq!(b, "new", "operation {at}");
                silent += 1;
            }
            (said, _, _) => assert!(said == "5\n" || said.is_empty(), "operation {at}: {said}"),
        }
    }
    // Closing what was only read, which are the file and the standard input, and the end of that.
    assert_eq!(silent, 3);
}

// ----- Arguments, environment, and odd files -----

#[test]
fn arguments_environment_clocks_and_large_files() {
    let p = program("crates/cli/tests/outside/environment.vow");
    let want = "a\n\nx y\n\u{fc}\n--\na=b\n\nmissing\n0\n0\nend\n";
    let dir = Dir::new("environment");
    for target in with_wasi() {
        let ran = run(
            p.command(target)
                .args(["a", "", "x y", "\u{fc}", "--"])
                .env("VOW_TEST", "a=b")
                .env("VOW_TEST_EMPTY", "")
                .env_remove("VOW_TEST_NONE")
                .current_dir(&dir.0),
            b"",
        );
        assert_eq!(ran.text(), if target == Target::Wasm { format!("{want}main: 0\n") } else { want.into() }, "{target:?}");
        assert_eq!(ran.status, Some(0));
    }
    // The world has no files of 5 GB: only the last two lines differ.
    let (it, _) = p.interpret(|w| {
        w.set_args(&["program", "a", "", "x y", "\u{fc}", "--"]);
        w.set_env(&["VOW_TESTX=c", "VOW_TEST=a=b", "VOW_TEST_EMPTY=", "VOW_TEST=second"]);
        w.set_time(1_600_000_000_000_000_000);
    });
    assert!(String::from_utf8_lossy(it.output()).starts_with(want.strip_suffix("end\n").expect("suffix")));
}

/// `vow run FILE -- ARG...`: every argument arrives as it was, and nothing else is one.
#[test]
fn vow_run_passes_arguments() {
    let dir = Dir::new("run");
    let file = root().join("examples/wc.vow");
    let vow = |args: &[&OsStr], stdin: &[u8]| {
        run(
            std::process::Command::new(env!("CARGO_BIN_EXE_vow"))
                .arg("run")
                .args(args)
                .env(vow_cli::CACHE_DIR_VAR, dir.path("cache"))
                .current_dir(&dir.0),
            stdin,
        )
    };
    // (The file system of macOS takes only UTF-8.)
    let first: &[u8] = if cfg!(target_os = "macos") { b"\xc3\xbc odd\nname" } else { b"\xff odd\nname" };
    let odd = [OsStr::from_bytes(first), OsStr::new("--no-opt"), OsStr::new("--"), OsStr::new("")];
    for name in &odd[..3] {
        std::fs::write(dir.0.join(name), "a b\n").expect("write");
    }
    let f = file.as_os_str();
    let dashes = OsStr::new("--");
    let ran = vow(&[&[f, dashes][..], &odd].concat(), b"");
    let want = [b"1 2 4 ", first, b"\n1 2 4 --no-opt\n1 2 4 --\n3 6 12 total\n"].concat();
    assert_eq!((ran.status, String::from_utf8_lossy(&ran.stdout)), (Some(1), String::from_utf8_lossy(&want)));
    assert!(ran.stderr.ends_with(b"wc: : no such file or directory\n"), "{}", String::from_utf8_lossy(&ran.stderr));
    // No arguments, with and without the dashes; and the standard input arrives, too.
    for args in [&[f][..], &[f, dashes], &[OsStr::new("--no-opt"), f, dashes]] {
        let ran = vow(args, b"one\n");
        assert_eq!((ran.status, ran.text()), (Some(0), "1 1 4\n"), "{args:?}");
    }
    // Arguments without the dashes are a mistake.
    for args in [&[f, OsStr::new("x")][..], &[f, OsStr::new("--unknown")], &[dashes, f], &[dashes]] {
        assert_eq!(vow(args, b"").status, Some(2), "{args:?}");
    }
}

/// A file whose size says nothing, a pipe, a terminal's name for the standard input, a
/// device without room, and standard streams that are closed.
#[test]
fn odd_files() {
    let dir = Dir::new("odd");
    let wc = program("examples/wc.vow");
    let lines = program("crates/cli/tests/outside/lines.vow");
    let files = program("crates/cli/tests/outside/files.vow");
    std::fs::write(dir.path("empty"), "").expect("write");
    let linux = cfg!(target_os = "linux");
    if !linux {
        println!("skipped: a file of the system without a size, and /dev/full, which only Linux has");
    }
    for target in with_wasi() {
        let ran = wc.run(target, &["/dev/stdin", "empty", "/dev/null"], b"a b\n", &dir.0);
        assert_eq!((ran.status, ran.text()), (Some(0), "1 2 4 /dev/stdin\n0 0 0 empty\n0 0 0 /dev/null\n1 2 4 total\n"), "{target:?}");
        let ran = wc.run(target, &["."], b"", &dir.0);
        assert_eq!((ran.status, &ran.stderr[..]), (Some(1), &b"wc: .: is a directory\n"[..]), "{target:?}");
        if !linux {
            continue;
        }
        // Size 0 and yet not empty.
        let ran = files.run::<&str>(target, &[], b"read %2fproc%2fself%2fmounts\n", &dir.0);
        assert!(ran.text().starts_with("ok ") && ran.stdout.len() > 50, "{target:?}: {}", ran.text());
        if target == Target::Jco {
            // It ends a program that writes to a full file.
            continue;
        }
        let ran = lines.run(target, &["100", "/dev/full"], b"a\n", &dir.0);
        assert_eq!((ran.status, &ran.stderr[..]), (Some(status_on(target, 28)), &b"no space left\n"[..]), "{target:?}");
    }
    for target in [Target::Native, Target::Plain] {
        // What `print` holds back does not fit: the status says so. (A file that is only open for
        // reading is as good as a full one.)
        let full = std::fs::OpenOptions::new().read(true).write(linux).open(if linux { "/dev/full" } else { "/dev/null" });
        let status = wc.command(target).arg("/dev/null").stdout(full.expect("open")).status().expect("run");
        assert_ne!(status.code(), Some(0), "{target:?}");
        // Without standard streams, the file that is opened first does not take their place.
        let exe = wc.build(target);
        let script = format!("echo a > f; {0} f <&- >&- 2>&-; echo $?; {0} <&- 2>&1; echo $?; cat f", exe.display());
        let ran = run(std::process::Command::new("sh").arg("-c").arg(script).current_dir(&dir.0), b"");
        let text = ran.text();
        assert!(text.ends_with("\nwc: standard input: bad handle\n1\na\n"), "{target:?}: {text}");
        assert_ne!(text.lines().next(), Some("0"), "{target:?}: {text}");
    }
}

// ----- The examples and the tools of the system -----

#[test]
fn examples_agree_with_the_tools_of_the_system() {
    let dir = Dir::new("tools");
    let mut rng = Rng(21);
    let mut names = Vec::new();
    for i in 0..12 {
        let text: Vec<u8> = (0..rng.below(4000)).map(|_| *rng.pick(b"aabbAB  \n.")).collect();
        let name = format!("f{i}");
        std::fs::write(dir.path(&name), text).expect("write");
        names.push(name);
    }
    names.push("missing".into());
    let tool = |name: &str, args: &[&str]| {
        run(std::process::Command::new(name).args(args).env("LC_ALL", "C").current_dir(&dir.0), b"a word\nand Another\n")
    };
    let names: Vec<&str> = names.iter().map(|n| &n[..]).collect();
    let wc = program("examples/wc.vow");
    let grep = program("examples/grep.vow");
    for target in with_wasi() {
        for files in [&names[..], &names[..1], &names[3..7], &[]] {
            // The same but for the width of the columns.
            let columns = |ran: &Ran| ran.text().lines().map(|l| l.split_whitespace().collect::<Vec<_>>().join(" ")).collect::<Vec<_>>();
            let (ours, theirs) = (wc.run(target, files, b"a word\nand Another\n", &dir.0), tool("wc", files));
            assert_eq!(
                (ours.status, columns(&ours)),
                (theirs.status.map(|s| status_on(target, s)), columns(&theirs)),
                "{target:?} {files:?}"
            );
        }
        for options in [&[][..], &["-n"], &["-v"], &["-c"], &["-i"], &["-i", "-v", "-n"], &["-c", "-v"]] {
            for wanted in ["ab", "", "A b", "nothing"] {
                for files in [&names[..], &names[..1], &names[2..5], &[]] {
                    if wanted.is_empty() && options.contains(&"-v") {
                        continue; // GNU grep knows that nothing can match and does not even count.
                    }
                    let args = [options, &[wanted], files].concat();
                    let ours = grep.run(target, &args, b"a word\nand Another\n", &dir.0);
                    let theirs = tool("grep", &[&["-F", "-a"], &args[..]].concat());
                    assert_eq!(ours.status, theirs.status.map(|s| status_on(target, s)), "{target:?} {args:?}");
                    assert!(ours.stdout == theirs.stdout, "{target:?} {args:?}");
                }
            }
        }
        let copy = program("examples/copy.vow");
        for name in &names[..3] {
            let _ = std::fs::remove_file(dir.path("copy"));
            let ran = copy.run(target, &[name, "copy"], b"", &dir.0);
            let bytes = std::fs::read(dir.path(name)).expect("read");
            assert_eq!((ran.status, ran.text()), (Some(0), &format!("copied and checked {} bytes\n", bytes.len())[..]), "{target:?}");
            assert!(std::fs::read(dir.path("copy")).expect("read") == bytes);
            // It does not touch what is there, itself included, and leaves nothing half made.
            assert_eq!(copy.run(target, &[name, "copy"], b"", &dir.0).status, Some(1));
            assert_eq!(copy.run(target, &[name, name], b"", &dir.0).status, Some(1));
            assert!(std::fs::read(dir.path(name)).expect("read") == bytes);
        }
        for args in [&["missing", "new"][..], &[".", "new"], &["f1", "missing/new"], &["f1"], &["f1", ""]] {
            assert_ne!(copy.run(target, args, b"", &dir.0).status, Some(0), "{args:?}");
            assert!(!dir.path("new").exists());
        }
    }
}

// ----- What must not check -----

/// Programs that would misuse a handle or a buffer, each with the error that stops it.
#[test]
fn misuse_does_not_check() {
    let open = "import \"std/fs.vow\";\nproc main() -> i64 { let p = \"f\"; let o = fs.open(p); Str.drop(p); match o { error(code) => code, ok(h) => ";
    let cases = [
        // Handles: closed twice, used after closing, forgotten, made up.
        (format!("{open} {{ io.close(h); io.close(h); 0 }} }} }}"), "E2502"),
        (format!("{open} {{ io.close(h); let r = io.read_all(h); 0 }} }} }}"), "E2501"),
        (format!("{open} 0 }} }}"), "E2503"),
        (format!("{open} {{ let r = io.reader(h); io.close(h); io.close_reader(r); 0 }} }} }}"), "E2502"),
        (format!("{open} {{ match io.read_all(h) {{ ok(s) => 0, error(code) => code }} }} }} }}"), "E2503"),
        ("import \"std/io.vow\";\nproc main() -> i64 { let h = io.Handle.mk(1); io.close(h); 0 }".into(), "E1001"),
        ("import \"std/io.vow\";\nproc main() -> i64 { io.close(1); 0 }".into(), "E2002"),
        ("import \"std/io.vow\";\nproc main() -> i64 { match io.standard(3, refl(Bool, true), refl(Bool, true)) { ok(h) => { io.close(h); 0 }, error(code) => code } }".into(), "E2002"),
        // Ranges outside of the buffer.
        (format!("{open} {{ let b = Bytes.new(8, 0, refl(Bool, true), refl(Bool, true), refl(Bool, true));
            let r = match io.read(8, h, b, 0, 9, refl(Bool, true), refl(Bool, true), refl(Bool, true)) {{ ok(b, n, lo, hi) => {{ Bytes.drop(8, b); n }}, error(b, code) => {{ Bytes.drop(8, b); code }} }};
            io.close(h); r }} }} }}"), "E2002"),
        (format!("{open} {{ let b = Bytes.new(8, 0, refl(Bool, true), refl(Bool, true), refl(Bool, true));
            let r = match io.read(8, h, b, 0 - 1, 2, refl(Bool, true), refl(Bool, true), refl(Bool, true)) {{ ok(b, n, lo, hi) => {{ Bytes.drop(8, b); n }}, error(b, code) => {{ Bytes.drop(8, b); code }} }};
            io.close(h); r }} }} }}"), "E2002"),
        // The number of bytes read is a promise about the buffer, not about what was asked for.
        (format!("{open} {{ let b = Bytes.new(8, 0, refl(Bool, true), refl(Bool, true), refl(Bool, true));
            let r = match io.read(8, h, b, 0, 8, refl(Bool, true), refl(Bool, true), refl(Bool, true)) {{ ok(b, n, lo, hi) => {{ let x = Bytes.get(8, b, n, lo, hi); Bytes.drop(8, b); x }}, error(b, code) => {{ Bytes.drop(8, b); code }} }};
            io.close(h); r }} }} }}"), "E2002"),
        // A path that is not known to end with a zero byte.
        ("import \"std/fs.vow\";\nproc main() -> i64 { let p = \"f\"; let r = fs.unlink_once(p, 0, refl(Bool, true), refl(Bool, true), refl(i64, 0)); Str.drop(p); 0 }".into(), "E2002"),
        // An option of a socket whose value could be an address.
        ("import \"std/net.vow\";\nproc f(ref h: io.Handle, ref b: Bytes(16)) -> io.Done { net.option_once(h, 1, 26, b, refl(Bool, true)) }".into(), "E2002"),
        // An effect in a function.
        ("import \"std/io.vow\";\nfn f(ref h: io.Handle) -> io.Text { io.read_all(h) }".into(), "E1010"),
        // An unanswered request, and one answered twice.
        ("import \"std/http.vow\";\nproc f(w: http.Waiting) -> Unit { Unit.unit }".into(), "E2503"),
        ("import \"std/http.vow\";\nproc f(w: http.Waiting, a: http.Response, b: http.Response) -> http.Conn { http.close(http.respond(w, a)); http.respond(w, b) }".into(), "E2502"),
        // A trusted declaration outside of the library.
        ("builtin proc io.close_all() -> Unit;\nproc main() -> i64 { 0 }".into(), "E"),
    ];
    let dir = Dir::new("misuse");
    for (text, code) in cases {
        std::fs::write(dir.path("misuse.vow"), &text).expect("write");
        let ran = run(
            std::process::Command::new(env!("CARGO_BIN_EXE_vow"))
                .args(["check", "misuse.vow", "--no-recheck"])
                .env(vow_cli::CACHE_DIR_VAR, dir.path("cache"))
                .current_dir(&dir.0),
            b"",
        );
        let said = String::from_utf8_lossy(&ran.stderr);
        assert_eq!(ran.status, Some(1), "accepted: {text}");
        assert!(said.contains(&format!("error[{code}")), "{code} expected: {said}\n{text}");
    }
}

/// Every second operation is interrupted, and each moves one byte. All is written, however many interruptions that makes: only those in a row
/// count (`io.tries`, which is 3 here).
#[test]
fn interruptions_are_counted_since_the_last_part() {
    let text = r#"import "std/io.vow"; import "std/random.vow";
proc main() -> i64 {
  match io.stdout() {
    ok(out) => {
      match io.write_all(out, "twenty bytes of text") { ok => Unit.unit, error(code) => io.print_i64(code) }
      let b = Bytes.new(20, 65);
      match io.write(out, b, 0, 20) { ok => Unit.unit, error(code) => io.print_i64(code) }
      Bytes.drop(b);
      let _ = io.close(out);
    },
    error(code) => io.print_i64(code),
  }
  match random.fill(20, Bytes.new(20, 0)) { ok(b) => { Bytes.drop(b); 0 }, error(b, code) => { Bytes.drop(b); code } }
}
"#;
    let ir = vow_kernel::with_big_stack(move || {
        let mut loaded = vow_cli::load::load("t.vow", Some(text.into()), vow_cli::FIRST_USER_FILE).expect("loads");
        for f in &mut loaded.files {
            f.text = f.text.replace("fn io.tries() -> i64 { 1000000 }", "fn io.tries() -> i64 { 3 }");
        }
        assert!(loaded.files.iter().any(|f| f.text.contains("fn io.tries() -> i64 { 3 }")));
        let checked = vow_cli::check_loaded(vow_cli::new_checker(true, false), &loaded);
        assert!(checked.ok(), "{:?}", checked.diags);
        vow_lower::lower(checked.checker.env()).expect("lowers")
    });
    let run = |failures: &mut dyn Iterator<Item = u64>| {
        let mut it = vow_backend::Interpreter::new(&ir).expect("valid");
        it.world_mut().limit_transfers(1);
        failures.for_each(|at| it.world_mut().fail_at(at, 4));
        let exit = it.run_main();
        (format!("{exit:?}"), String::from_utf8_lossy(it.output()).into_owned())
    };
    let all = "twenty bytes of textAAAAAAAAAAAAAAAAAAAA";
    let (good, said) = run(&mut std::iter::empty());
    assert_eq!(said, all);
    assert_eq!(run(&mut (0..2000).step_by(2)), (good, said));
    // Always interrupted: it gives up.
    assert_ne!(run(&mut (0..2000)).1, all);
}
