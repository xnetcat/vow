//! The time that `std/` takes for what comes from the network is in proportion to the bytes, whatever they say and in however many pieces they come. Nothing
//! here looks at a clock: the interpreter counts the steps of a program, and four times the bytes may take about four times the steps. Work that begins
//! again for each line or each piece takes sixteen times as many.

mod outside;

use outside::*;
use vow_backend::Event;

const FEW: usize = 6000;
const MANY: usize = 4 * FEW;

/// `what` for `make(FEW)` and `make(MANY)`, which are about that long. `run` gives the steps and what the program printed.
fn grows(what: &str, make: &dyn Fn(usize) -> Vec<u8>, run: &dyn Fn(Vec<u8>) -> (u64, String), wrong: &mut Vec<String>) {
    let (few, many) = (make(FEW), make(MANY));
    let bytes = many.len() as f64 / few.len() as f64;
    let ((a, said), (b, last)) = (run(few), run(many));
    let steps = b as f64 / a as f64;
    eprintln!("{what}: {a} and {b} steps, {steps:.2} for {bytes:.2} of the bytes; it says {said:?} and {last:?}");
    assert!(!said.trim().starts_with('-') && !last.trim().starts_with('-'), "{what}: the program does not read it: {said}{last}");
    if steps > 1.3 * bytes {
        wrong.push(format!("{what}: {bytes:.2} times the bytes take {steps:.2} times the steps"));
    }
}

const STEPS: u64 = 1 << 60;

fn parse(what: &str, input: Vec<u8>) -> (u64, String) {
    read_by("crates/cli/tests/work/parse.vow", what, input)
}

fn read_by(file: &str, what: &str, input: Vec<u8>) -> (u64, String) {
    counted(program(file), |w| {
        w.set_args(&["parse", what]);
        w.set_stdin(input);
    })
}

fn counted(p: &'static Program, setup: impl FnOnce(&mut vow_backend::World)) -> (u64, String) {
    let (it, status) = p.interpret_counted(STEPS, setup);
    assert_eq!(status, 0);
    (STEPS - it.steps(), String::from_utf8_lossy(it.output()).into_owned())
}

fn repeated(part: &str, n: usize, last: &str) -> Vec<u8> {
    [part.repeat(n / part.len()).as_bytes(), last.as_bytes()].concat()
}

#[test]
fn texts() {
    let mut wrong = Vec::new();
    // What begins each time, for each parser: many short parts without the byte that is looked for, and one long part.
    let cases: &[(&str, &str, &str)] = &[
        ("cookie.find", "a;", "last=1"),
        ("cookie.find", "a=;", "last=1"),
        ("cookie.find", " ", "last=1"),
        ("cookie.hear", "", "a=1"),
        ("sse", "a\n", "\n"),
        ("sse", "data: a\n", "\n"),
        ("sse", "data: a\n\n", ""),
        ("sse", ": a\r\n", "\r\n"),
        ("accept", "a,", "gzip"),
        ("accept", "a;q=1,", "gzip"),
        ("tags", "\"a\",", "\"x\""),
        ("tags", "a,", "\"x\""),
        ("ranges", "", "bytes=0-1"),
        ("frames", "Content-Length: 2\r\n\r\n{}", ""),
        ("frames", "a\r\nContent-Length: 2\r\n\r\n{}", ""),
        ("parts", "--x\r\ncontent-disposition: form-data; name=a\r\n\r\nb\r\n", "--x--\r\n"),
        ("parts", "--x\r\ncontent-disposition: form-data; name=a\r\n\r\n", "\r\n--x--\r\n"),
        ("fields", "a&", "last=1"),
        ("fields", "a=b&", "last=1"),
    ];
    for (what, part, last) in cases {
        if !part.is_empty() {
            grows(&format!("{what} {part:?}"), &|n| repeated(part, n, last), &|s| parse(what, s), &mut wrong);
        }
    }
    let after =
        |first: &'static str, part: &'static str, last: &'static str| move |n| [first.as_bytes(), &repeated(part, n, last)].concat();
    // An answer sets a cookie of 4096 bytes at most, but its attributes are read before that is known.
    for part in ["; a", ";=", "; path=/a", "; domain=example.org", "; expires=Thu, 01 Jan 2099 00:00:00 GMT", "; max-age=1"] {
        grows(&format!("cookie.hear {part:?}"), &after("a=1", part, ""), &|s| parse("cookie.hear", s), &mut wrong);
    }
    grows("ranges", &after("bytes=0-0", ",0-0", ""), &|s| parse("ranges", s), &mut wrong);
    grows("one long line of events", &after("data: ", "a", "\n\n"), &|s| parse("sse", s), &mut wrong);
    for part in ["a&", "a=b&", "a"] {
        grows(&format!("http.query {part:?}"), &after("/?", part, "&last=1"), &|s| parse("query", s), &mut wrong);
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// The parsers of formats: many short parts, many that are open and never end, and many that look like the one that is sought.
#[test]
fn formats() {
    let mut wrong = Vec::new();
    let cases: &[(&str, &str, &str, &str)] = &[
        ("field", "", "a&", "last=1"),
        ("field", "", "&", "last=1"),
        ("field", "", "a=b&", "last=1"),
        ("field", "last=", "%41", ""),
        ("json", "[", "[1],", "1]"),
        ("json", "\"", "\\u0041", "\""),
        ("yaml", "", "- a\n", ""),
        ("yaml", "", "- &a b\n- *a\n", ""),
        ("yaml", "a: \"", "b ", "\""),
        ("toml", "", "# a\n", ""),
        ("toml", "a=[", "1,", "]"),
        ("xml", "<a>", "<b/>", "</a>"),
        ("xml", "<a>", "&amp;", "</a>"),
        ("csv", "", "\"a\",b\n", ""),
        ("pem", "", "-----BEGIN X-----\n-----END X-----\n", ""),
        ("url", "http://a/", "/..", ""),
        ("md", "", "[", ""),
        ("md", "", "*a ", ""),
        ("md", "", "`a``", ""),
        ("md", "", "<!-- a\n", ""),
        ("md", "", "<?a ", ""),
        ("md", "", "[a]: b\n", ""),
    ];
    for (what, first, part, last) in cases {
        let make = |n| [first.as_bytes(), &repeated(part, n, last)].concat();
        let read = |s| read_by("crates/cli/tests/work/formats.vow", what, s);
        grows(&format!("{what} {part:?}"), &make, &read, &mut wrong);
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// Runs `net.vow` with one other side that sends `bytes`, at most `most` at a time.
fn net(what: &str, bytes: Vec<u8>, most: usize) -> (u64, String) {
    counted(program("crates/cli/tests/work/net.vow"), |w| {
        w.set_args(&["net", what]);
        // 0: with some time after each piece.
        let events = match most {
            0 => bytes.chunks(200).flat_map(|c| [Event::Data(c.to_vec()), Event::Pause(1000)]).collect(),
            _ => vec![Event::Data(bytes)],
        };
        if matches!(what, "serve" | "room") {
            w.add_incoming(events);
            // Somebody else comes later and ends the server, which a WebSocket does not.
            if what == "room" {
                let ask = b"GET / HTTP/1.1\r\nhost: localhost\r\nconnection: close\r\n\r\n".to_vec();
                w.add_incoming(vec![Event::Pause(500_000_000), Event::Data(ask)]);
            }
        } else {
            w.add_server("127.0.0.1:81".parse().expect("address"), events);
        }
        w.limit_transfers(if most == 0 { usize::MAX } else { most });
    })
}

/// A frame of HTTP/2.
fn two(kind: u8, flags: u8, id: u32, body: &[u8]) -> Vec<u8> {
    [&(body.len() as u32).to_be_bytes()[1..], &[kind, flags], &id.to_be_bytes(), body].concat()
}

/// A field of HPACK that is in no table.
fn field(name: &str, value: &str) -> Vec<u8> {
    assert!(name.len() < 127 && value.len() < 127);
    [&[0, name.len() as u8], name.as_bytes(), &[value.len() as u8], value.as_bytes()].concat()
}

/// A frame of WebSocket from a client.
fn frame(kind: u8, last: bool, body: &[u8]) -> Vec<u8> {
    let mut s = vec![kind | if last { 128 } else { 0 }];
    match body.len() {
        n @ 0..126 => s.push(128 | n as u8),
        n => s.extend([&[128 | 126][..], &u16::try_from(n).expect("a short one").to_be_bytes()].concat()),
    }
    s.extend([1, 2, 3, 4]);
    s.extend(body.iter().zip([1u8, 2, 3, 4].iter().cycle()).map(|(a, b)| a ^ b));
    s
}

#[test]
fn connections_of_a_server() {
    connections(true);
}

#[test]
fn connections_of_a_client() {
    connections(false);
}

fn connections(server: bool) {
    let post = |fields: &str| format!("POST / HTTP/1.1\r\nhost: localhost\r\nconnection: close\r\n{fields}\r\n").into_bytes();
    let answer = |fields: &str| format!("HTTP/1.1 200 OK\r\nconnection: close\r\n{fields}\r\n").into_bytes();
    let room = b"GET /room HTTP/1.1\r\nhost: localhost\r\nconnection: upgrade\r\nupgrade: websocket\r\nsec-websocket-version: 13\r\n\
        sec-websocket-key: dGhlIHNhbXBsZSBub25jZQ==\r\n\r\n";
    let begin = |method: &str| {
        let mut block = Vec::new();
        for (name, value) in [(":method", method), (":scheme", "http"), (":authority", "localhost"), (":path", "/")] {
            block.extend(field(name, value));
        }
        ([&b"PRI * HTTP/2.0\r\n\r\nSM\r\n\r\n"[..], &two(4, 0, 0, b"")].concat(), block)
    };
    let pg = |kind: u8, body: &[u8]| [&[kind], &(4 + body.len() as u32).to_be_bytes()[..], body].concat();
    type Make = Box<dyn Fn(usize) -> Vec<u8>>;
    let cases: Vec<(&str, &str, Make)> = vec![
        ("serve", "a body", Box::new(move |n| [post(&format!("content-length: {n}\r\n")), vec![b'a'; n]].concat())),
        (
            "serve",
            "a body in chunks of one byte",
            Box::new(move |n| [post("transfer-encoding: chunked\r\n"), repeated("1\r\na\r\n", n, "0\r\n\r\n")].concat()),
        ),
        ("serve", "many fields", Box::new(move |n| post(&"a: b\r\n".repeat(n / 6)))),
        ("serve", "one long field", Box::new(move |n| post(&format!("cookie: {}\r\n", "a".repeat(n))))),
        ("serve", "many cookies over HTTP/1.1", Box::new(move |n| post(&format!("cookie: {}\r\n", "a=1; ".repeat(n / 5))))),
        (
            "serve",
            "HTTP/2: a body in frames of one byte",
            Box::new(move |n| {
                let (mut s, block) = begin("POST");
                s.extend(two(1, 4, 1, &block));
                for _ in 0..n / 10 {
                    s.extend(two(0, 0, 1, b"a"));
                }
                s.extend(two(0, 1, 1, b"a"));
                s
            }),
        ),
        (
            "serve",
            "HTTP/2: a body in one frame",
            Box::new(move |n| {
                let (mut s, block) = begin("POST");
                s.extend(two(1, 4, 1, &block));
                for part in vec![b'a'; n].chunks(16000) {
                    s.extend(two(0, 0, 1, part));
                }
                s.extend(two(0, 1, 1, b"a"));
                s
            }),
        ),
        (
            "serve",
            "HTTP/2: a cookie in many fields",
            Box::new(move |n| {
                let (mut s, mut block) = begin("GET");
                for _ in 0..n / 12 {
                    block.extend(field("cookie", "a=1"));
                }
                let pieces: Vec<&[u8]> = block.chunks(1000).collect();
                for (i, part) in pieces.iter().enumerate() {
                    let last = if i + 1 == pieces.len() { 4 } else { 0 };
                    s.extend(if i == 0 { two(1, 1 | last, 1, part) } else { two(9, last, 1, part) });
                }
                s
            }),
        ),
        (
            "room",
            "WebSocket: a message in fragments of one byte",
            Box::new(move |n| {
                let mut s = room.to_vec();
                s.extend(frame(1, false, b"a"));
                for _ in 0..n / 7 {
                    s.extend(frame(0, false, b"a"));
                }
                [s, frame(0, true, b"a"), frame(8, true, &1000u16.to_be_bytes())].concat()
            }),
        ),
        (
            "room",
            "WebSocket: a message in one frame",
            Box::new(move |n| [room.to_vec(), frame(1, true, &vec![b'a'; n]), frame(8, true, &1000u16.to_be_bytes())].concat()),
        ),
        ("fetch", "an answer", Box::new(move |n| [answer(&format!("content-length: {n}\r\n")), vec![b'a'; n]].concat())),
        ("fetch", "an answer with many fields", Box::new(move |n| answer(&"a: b\r\n".repeat(n / 6)))),
        (
            "sse",
            "one line of an event",
            Box::new(move |n| {
                [answer(&format!("content-length: {}\r\n", n + 8)), repeated("a", n, "")]
                    .concat()
                    .into_iter()
                    .chain(*b"\ndata:a\n")
                    .collect()
            }),
        ),
        (
            "sse",
            "an event of many lines",
            Box::new(move |n| {
                let body = repeated("data:a\n", n, "\n");
                [answer(&format!("content-length: {}\r\n", body.len())), body].concat()
            }),
        ),
        (
            "sse",
            "many events",
            Box::new(move |n| {
                let body = repeated("data:a\n\n", n, "");
                [answer(&format!("content-length: {}\r\n", body.len())), body].concat()
            }),
        ),
        (
            "redis",
            "a note in one long text",
            Box::new(|n| format!("+PONG\r\n>3\r\n$7\r\nmessage\r\n$1\r\na\r\n${n}\r\n{}\r\n", "a".repeat(n)).into_bytes()),
        ),
        (
            "redis",
            "a list of many",
            Box::new(|n| {
                format!("+PONG\r\n*{}\r\n{}>3\r\n$7\r\nmessage\r\n$1\r\na\r\n$1\r\na\r\n", n / 4, ":1\r\n".repeat(n / 4)).into_bytes()
            }),
        ),
        (
            "redis",
            "one long line",
            Box::new(|n| format!("+PONG\r\n+{}\r\n>3\r\n$7\r\nmessage\r\n$1\r\na\r\n$1\r\na\r\n", "a".repeat(n)).into_bytes()),
        ),
        ("postgres", "many settings", Box::new(move |n| [pg(b'R', &[0; 4]), pg(b'S', b"a\0b\0").repeat(n / 9), pg(b'Z', b"I")].concat())),
        ("postgres", "one long note", Box::new(move |n| [pg(b'R', &[0; 4]), pg(b'N', &vec![b'M'; n]), pg(b'Z', b"I")].concat())),
    ];
    let mut wrong = Vec::new();
    for (what, how, make) in cases.iter().filter(|(what, ..)| matches!(*what, "serve" | "room") == server) {
        for most in if *what == "room" { &[1 << 20, 13, 0][..] } else { &[1 << 20, 13] } {
            grows(&format!("{what}, {how}, at most {most} bytes at a time"), make, &|s| net(what, s, *most), &mut wrong);
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}
