//! `std/http.vow`: the server and the client against malformed, hostile, slow and broken
//! other sides, and against a second parser written here from the same rules.

mod common;
mod outside;

use outside::*;
use std::io::{BufRead, BufReader, Read, Write};
use std::net::{Shutdown, TcpListener, TcpStream};
use std::process::{Child, Stdio};
use std::sync::atomic::{AtomicBool, Ordering};
use std::time::{Duration, Instant};
use vow_backend::{Event, World};

const SECOND: i64 = 1_000_000_000;

fn server() -> &'static Program {
    program("crates/cli/tests/outside/serve.vow")
}

fn client() -> &'static Program {
    program("crates/cli/tests/outside/ask.vow")
}

/// How often `part` is in `whole`.
fn count(whole: &[u8], part: &[u8]) -> usize {
    whole.windows(part.len()).filter(|w| *w == part).count()
}

// ----- The second parser -----

#[derive(Clone, Debug, PartialEq, Eq)]
struct Request {
    method: Vec<u8>,
    target: Vec<u8>,
    minor: u8,
    headers: Vec<(Vec<u8>, Vec<u8>)>,
    body: Vec<u8>,
}

impl Request {
    /// As `serve.vow` describes it.
    fn described(&self) -> Vec<u8> {
        let mut v = [&self.method, &b" "[..], &self.target, format!(" {}\n", self.minor).as_bytes()].concat();
        for (name, value) in &self.headers {
            v.extend([name, &b"="[..], value, b"\n"].concat());
        }
        v.push(b'\n');
        v.extend(&self.body);
        v
    }

    fn values(&self, name: &str) -> Vec<&[u8]> {
        self.headers.iter().filter(|(n, _)| n.eq_ignore_ascii_case(name.as_bytes())).map(|(_, v)| &v[..]).collect()
    }

    /// Whether the connection ends after the answer.
    fn closes(&self) -> bool {
        let says = |what: &str| {
            self.values("connection").iter().any(|v| v.split(|b| *b == b',').any(|t| t.trim_ascii().eq_ignore_ascii_case(what.as_bytes())))
        };
        says("close") || (self.minor == 0 && !says("keep-alive"))
    }
}

type Fields = Vec<(Vec<u8>, Vec<u8>)>;

struct Limits {
    line: usize,
    headers: usize,
    count: usize,
    body: usize,
}

const LIMITS: Limits = Limits { line: 8192, headers: 65536, count: 100, body: 1 << 20 };

fn token(s: &[u8]) -> bool {
    !s.is_empty() && s.iter().all(|b| b.is_ascii_alphanumeric() || b"!#$%&'*+-.^_`|~".contains(b))
}

fn value(s: &[u8]) -> bool {
    s.iter().all(|b| *b == b'\t' || (*b >= 32 && *b != 127))
}

/// The host with its port in a target of the form `http://host/path`.
fn authority(target: &[u8]) -> Option<&[u8]> {
    let scheme = [&b"http://"[..], b"https://"].into_iter().find(|s| target.get(..s.len()).is_some_and(|t| t.eq_ignore_ascii_case(s)))?;
    target[scheme.len()..].split(|b| b"/?".contains(b)).next()
}

/// A name or an address, an IPv6 address in brackets, and perhaps `:` and the number of a port.
fn host(s: &[u8]) -> bool {
    let (good, rest) = match s.strip_prefix(b"[") {
        Some(s) => {
            let end = s.iter().position(|b| *b == b']').unwrap_or(s.len());
            let address = std::str::from_utf8(&s[..end]).unwrap_or("");
            (end < s.len() && address.parse::<std::net::Ipv6Addr>().is_ok(), s.get(end + 1..).unwrap_or(&[]))
        }
        None => {
            let (name, rest) = s.split_at(s.iter().position(|b| *b == b':').unwrap_or(s.len()));
            (!name.is_empty() && name.iter().all(|b| b.is_ascii_alphanumeric() || b"-._~!$&'*+".contains(b)), rest)
        }
    };
    let port = |p: &[u8]| {
        let number = p.iter().try_fold(0u32, |n, b| b.is_ascii_digit().then(|| (n * 10 + u32::from(b - b'0')).min(65536)));
        number.is_some_and(|n| n < 65536)
    };
    good && (rest.is_empty() || rest.strip_prefix(b":").is_some_and(port))
}

struct Parser<'a> {
    rest: &'a [u8],
}

impl<'a> Parser<'a> {
    fn line(&mut self, most: usize, long: i64) -> Result<&'a [u8], i64> {
        match self.rest.iter().position(|b| *b == b'\n') {
            Some(at) if at <= most + 1 => {
                let line = &self.rest[..at];
                self.rest = &self.rest[at + 1..];
                line.strip_suffix(b"\r").ok_or(400)
            }
            _ if self.rest.len() > most + 1 => Err(long),
            _ => Err(400),
        }
    }

    fn fields(&mut self, room: &mut usize, count: usize) -> Result<Fields, i64> {
        let mut fields = Vec::new();
        loop {
            // A line that alone is over the limit by its end counts with it.
            let line = self.line(*room, 431)?;
            if line.is_empty() {
                return Ok(fields);
            }
            let colon = line.iter().position(|b| *b == b':').ok_or(400)?;
            let (name, v) = (&line[..colon], &line[colon + 1..]);
            if !token(name) || !value(v) {
                return Err(400);
            }
            if fields.len() == count {
                return Err(431);
            }
            let blank = |b: &u8| *b == b' ' || *b == b'\t';
            let from = v.iter().position(|b| !blank(b)).unwrap_or(v.len());
            let to = v.iter().rposition(|b| !blank(b)).map_or(from, |i| i + 1);
            fields.push((name.to_vec(), v[from..to].to_vec()));
            // One byte over the limit is seen only at the next line.
            *room = match room.checked_sub(line.len() + 2) {
                Some(room) => room,
                None => return self.overdrawn(),
            };
        }
    }

    /// No room is left, not even for the empty line.
    fn overdrawn<T>(&self) -> Result<T, i64> {
        if self.rest.is_empty() || self.rest.starts_with(b"\n") {
            Err(400)
        } else {
            Err(431)
        }
    }

    fn take(&mut self, n: usize) -> Result<&'a [u8], i64> {
        let (now, rest) = self.rest.split_at_checked(n).ok_or(400)?;
        self.rest = rest;
        Ok(now)
    }

    fn chunked(&mut self, l: &Limits) -> Result<Vec<u8>, i64> {
        let mut body = Vec::new();
        let mut extra = l.headers;
        loop {
            let line = self.line(1024, 400)?;
            let digits = line.split(|b| *b == b';').next().unwrap_or(&[]);
            if digits.is_empty() || digits.len() > 15 || !digits.iter().all(u8::is_ascii_hexdigit) || !value(line) {
                return Err(400);
            }
            if line.len() > 16 {
                extra = extra.checked_sub(line.len()).ok_or(400)?;
            }
            let n = usize::from_str_radix(std::str::from_utf8(digits).unwrap(), 16).unwrap();
            if n > l.body - body.len() {
                return Err(413);
            }
            if n == 0 {
                self.fields(&mut extra, l.count)?;
                return Ok(body);
            }
            body.extend(self.take(n)?);
            if !self.line(0, 400)?.is_empty() {
                return Err(400);
            }
        }
    }

    fn request(&mut self, l: &Limits) -> Result<Request, i64> {
        let mut line = self.line(l.line, 414)?;
        if line.is_empty() {
            line = self.line(l.line, 414)?;
        }
        let parts: Vec<&[u8]> = line.splitn(3, |b| *b == b' ').collect();
        let [method, target, version] = parts[..] else { return Err(400) };
        if !token(method) {
            return Err(400);
        }
        let minor = match version {
            [b'H', b'T', b'T', b'P', b'/', b'1', b'.', minor] if minor.is_ascii_digit() => (*minor != b'0') as u8,
            [b'H', b'T', b'T', b'P', b'/', major, b'.', minor] if major.is_ascii_digit() && minor.is_ascii_digit() => return Err(505),
            _ => return Err(400),
        };
        let visible = !target.is_empty() && target.iter().all(u8::is_ascii_graphic);
        if visible && method.eq_ignore_ascii_case(b"CONNECT") {
            return Err(501);
        }
        let formed = target.starts_with(b"/") || authority(target).is_some_and(host) || (target == b"*" && method == b"OPTIONS");
        if !visible || target.contains(&b'#') || !formed {
            return Err(400);
        }
        let mut room = l.headers;
        let headers = self.fields(&mut room, l.count)?;
        let mut r = Request { method: method.into(), target: target.into(), minor, headers, body: Vec::new() };

        let coding = r.values("transfer-encoding");
        let length = r.values("content-length");
        let chunked = match (&coding[..], &length[..]) {
            ([], [] | [_]) => false,
            ([_], []) if minor == 0 => return Err(400),
            ([c], []) if c.eq_ignore_ascii_case(b"chunked") => true,
            ([_], []) => return Err(501),
            _ => return Err(400),
        };
        let length = match length[..] {
            [] => 0,
            [n] if (1..=18).contains(&n.len()) && n.iter().all(u8::is_ascii_digit) => {
                std::str::from_utf8(n).unwrap().parse::<usize>().unwrap()
            }
            _ => return Err(400),
        };
        r.good_host()?;
        // The host of the target is the host of the request.
        if let Some(host) = authority(target) {
            r.headers.retain(|(name, _)| !name.eq_ignore_ascii_case(b"host"));
            r.headers.insert(0, (b"host".to_vec(), host.to_vec()));
        }
        if r.values("expect").iter().any(|v| !v.eq_ignore_ascii_case(b"100-continue")) {
            return Err(417);
        }
        r.body = if chunked {
            self.chunked(l)?
        } else {
            if length > l.body {
                return Err(413);
            }
            self.take(length)?.to_vec()
        };
        Ok(r)
    }
}

impl Request {
    fn good_host(&self) -> Result<(), i64> {
        match self.values("host")[..] {
            [h] if h.is_empty() || host(h) => Ok(()),
            [] if self.minor == 0 => Ok(()),
            _ => Err(400),
        }
    }
}

/// The requests on a connection, and why it ends, as `http.next` says it.
fn reference(bytes: &[u8], l: &Limits) -> (Vec<Request>, i64) {
    let mut p = Parser { rest: bytes };
    let mut requests: Vec<Request> = Vec::new();
    loop {
        if p.rest.is_empty() || requests.last().is_some_and(Request::closes) {
            return (requests, 0);
        }
        match p.request(l) {
            Ok(r) => requests.push(r),
            Err(problem) => return (requests, problem),
        }
    }
}

// ----- Answers -----

#[derive(Clone, Debug, PartialEq, Eq)]
struct Answer {
    status: i64,
    headers: Vec<(String, String)>,
    body: Vec<u8>,
}

impl Answer {
    fn get(&self, name: &str) -> Option<&str> {
        self.headers.iter().find(|(n, _)| n == name).map(|(_, v)| &v[..])
    }
}

/// Reads one answer of the server; `bare`: to `HEAD`. Strict: this is our own server.
fn read_answer(from: &mut impl BufRead, bare: bool) -> Option<Answer> {
    let line = |from: &mut dyn BufRead| {
        let mut s = String::new();
        from.read_line(&mut s).expect("line");
        s.strip_suffix("\r\n").map(str::to_string)
    };
    let first = line(from)?;
    let status: i64 = first.strip_prefix("HTTP/1.1 ").expect("version")[..3].parse().expect("status");
    let mut headers = Vec::new();
    loop {
        let l = line(from).expect("field");
        if l.is_empty() {
            break;
        }
        let (name, value) = l.split_once(": ").expect("colon");
        headers.push((name.to_string(), value.to_string()));
    }
    let mut a = Answer { status, headers, body: Vec::new() };
    if bare || status < 200 || status == 204 || status == 304 {
        return Some(a);
    }
    if a.get("transfer-encoding") == Some("chunked") {
        loop {
            let n = usize::from_str_radix(&line(from).expect("size"), 16).expect("size");
            let mut piece = vec![0; n + 2];
            from.read_exact(&mut piece).expect("chunk");
            assert!(piece.ends_with(b"\r\n"));
            a.body.extend(&piece[..n]);
            if n == 0 {
                return Some(a);
            }
        }
    }
    if let Some(n) = a.get("content-length").map(|n| n.parse::<usize>().expect("length")) {
        a.body = vec![0; n];
        from.read_exact(&mut a.body).expect("body");
    } else {
        from.read_to_end(&mut a.body).expect("body");
    }
    Some(a)
}

fn answers(mut sent: &[u8]) -> Vec<Answer> {
    std::iter::from_fn(|| read_answer(&mut sent, false)).collect()
}

/// The answers to a connection's bytes are those that the second parser asks for. An answer
/// with the status 100 may come before the one to a request that asked for it.
fn check_answers(input: &[u8], sent: &[u8], what: &str) -> i64 {
    let (requests, why) = reference(input, &LIMITS);
    let context = || format!("{what}: {:?}", String::from_utf8_lossy(input));
    let got: Vec<Answer> = answers(sent).into_iter().filter(|a| a.status != 100).collect();
    assert_eq!(got.len(), requests.len() + (why != 0) as usize, "{}: {got:?} for {requests:?}, {why}", context());
    for (i, r) in requests.iter().enumerate() {
        assert_eq!(got[i].status, 200, "{}", context());
        assert_eq!(String::from_utf8_lossy(&got[i].body), String::from_utf8_lossy(&r.described()), "{}", context());
        assert_eq!(got[i].get("connection") == Some("close"), r.closes(), "{}", context());
    }
    if why != 0 {
        let last = got.last().expect("answer");
        assert_eq!(last.status, why, "{}", context());
        assert_eq!(last.get("connection"), Some("close"), "{}", context());
    }
    why
}

/// Runs the server in the interpreter with one connection for each input, whose bytes come
/// in the pieces that `cut` makes, and checks the answers.
fn serve_in_world(inputs: &[Vec<u8>], mut cut: impl FnMut(&[u8]) -> Vec<Event>) {
    let (it, result) = server().interpret(|w| {
        w.set_args(&["serve", &inputs.len().to_string()]);
        for input in inputs {
            w.add_incoming(cut(input));
        }
    });
    assert_eq!(result, 0);
    let output = String::from_utf8_lossy(it.output()).into_owned();
    let ends: Vec<i64> = output.lines().skip(1).map(|l| l.parse().expect("number")).collect();
    assert_eq!(it.world().connections().len(), inputs.len());
    for ((input, c), end) in inputs.iter().zip(it.world().connections()).zip(ends) {
        assert!(c.closed);
        let why = check_answers(input, &c.sent, "interpreter");
        assert_eq!(end, why, "{:?}", String::from_utf8_lossy(input));
        // It says that it sends no more, and reads the rest, unless the client was the first to end.
        let last = reference(input, &LIMITS).0.last().is_some_and(Request::closes);
        assert_eq!(c.finished, why != 0 || last, "{:?}", String::from_utf8_lossy(input));
    }
}

fn whole(bytes: &[u8]) -> Vec<Event> {
    if bytes.is_empty() {
        Vec::new()
    } else {
        vec![Event::Data(bytes.to_vec())]
    }
}

/// Requests and the status of the answer; 0: no answer, the connection just ends.
fn table() -> Vec<(Vec<u8>, Vec<i64>)> {
    let ok = "GET / HTTP/1.1\r\nHost: h\r\n\r\n";
    let long = |n: usize| "x".repeat(n);
    let post = |fields: &str, body: &str| format!("POST /p HTTP/1.1\r\nHost: h\r\n{fields}\r\n{body}");
    let cases: Vec<(String, &[i64])> = vec![
        (String::new(), &[]),
        (ok.into(), &[200]),
        (ok.repeat(3), &[200, 200, 200]),
        // One empty line before a request is passed over, two are not.
        (format!("\r\n{ok}"), &[200]),
        (format!("\r\n\r\n{ok}"), &[400]),
        // First lines.
        ("GET / HTTP/1.1\r\n\r\n".into(), &[400]),
        ("GET / HTTP/1.0\r\n\r\n".into(), &[200]),
        ("GET / HTTP/1.0\r\nHost: a\r\nHost: b\r\n\r\n".into(), &[400]),
        ("GET / HTTP/1.7\r\nHost: h\r\n\r\n".into(), &[200]),
        ("GET / HTTP/2.0\r\nHost: h\r\n\r\n".into(), &[505]),
        ("GET / HTTP/0.9\r\nHost: h\r\n\r\n".into(), &[505]),
        ("GET / HTTP/1.10\r\nHost: h\r\n\r\n".into(), &[400]),
        ("GET / http/1.1\r\nHost: h\r\n\r\n".into(), &[400]),
        ("GET /\r\n\r\n".into(), &[400]),
        ("GET  / HTTP/1.1\r\nHost: h\r\n\r\n".into(), &[400]),
        ("GET /  HTTP/1.1\r\nHost: h\r\n\r\n".into(), &[400]),
        ("GET / HTTP/1.1 \r\nHost: h\r\n\r\n".into(), &[400]),
        (" GET / HTTP/1.1\r\nHost: h\r\n\r\n".into(), &[400]),
        ("GET\t/\tHTTP/1.1\r\nHost: h\r\n\r\n".into(), &[400]),
        ("G@T / HTTP/1.1\r\nHost: h\r\n\r\n".into(), &[400]),
        ("GET /a b HTTP/1.1\r\nHost: h\r\n\r\n".into(), &[400]),
        ("GET /\u{e9} HTTP/1.1\r\nHost: h\r\n\r\n".into(), &[400]),
        ("GET /\0 HTTP/1.1\r\nHost: h\r\n\r\n".into(), &[400]),
        ("GET a HTTP/1.1\r\nHost: h\r\n\r\n".into(), &[400]),
        ("GET * HTTP/1.1\r\nHost: h\r\n\r\n".into(), &[400]),
        ("OPTIONS * HTTP/1.1\r\nHost: h\r\n\r\n".into(), &[200]),
        ("options * HTTP/1.1\r\nHost: h\r\n\r\n".into(), &[400]),
        ("OPTIONS *x HTTP/1.1\r\nHost: h\r\n\r\n".into(), &[400]),
        ("GET  HTTP/1.1\r\nHost: h\r\n\r\n".into(), &[400]),
        ("GET /a#b HTTP/1.1\r\nHost: h\r\n\r\n".into(), &[400]),
        ("GET /\x7f HTTP/1.1\r\nHost: h\r\n\r\n".into(), &[400]),
        ("GET /\t HTTP/1.1\r\nHost: h\r\n\r\n".into(), &[400]),
        ("GET ?a HTTP/1.1\r\nHost: h\r\n\r\n".into(), &[400]),
        ("GET h:80 HTTP/1.1\r\nHost: h\r\n\r\n".into(), &[400]),
        ("GET ftp://h/ HTTP/1.1\r\nHost: h\r\n\r\n".into(), &[400]),
        ("CONNECT h:443 HTTP/1.1\r\nHost: h\r\n\r\n".into(), &[501]),
        ("CONNECT \u{e9} HTTP/1.1\r\nHost: h\r\n\r\n".into(), &[400]),
        // Targets with a host: a wrong one is refused, a right one is the host of the request.
        ("GET http://h/x HTTP/1.1\r\nHost: h\r\n\r\n".into(), &[200]),
        ("GET http://right:81/x HTTP/1.1\r\nA: b\r\nHost: wrong\r\nC: d\r\n\r\n".into(), &[200]),
        ("GET HTTPS://right?x HTTP/1.1\r\nHost: wrong\r\n\r\n".into(), &[200]),
        ("GET http://right HTTP/1.0\r\nA: b\r\n\r\n".into(), &[200]),
        ("GET http://[::1]:81/ HTTP/1.1\r\nHost:\r\n\r\n".into(), &[200]),
        ("GET http://right/ HTTP/1.1\r\n\r\n".into(), &[400]),
        ("GET http://right/ HTTP/1.1\r\nHost: a\r\nHost: b\r\n\r\n".into(), &[400]),
        ("GET http:// HTTP/1.1\r\nHost: h\r\n\r\n".into(), &[400]),
        ("GET http:///x HTTP/1.1\r\nHost: h\r\n\r\n".into(), &[400]),
        ("GET http://?x HTTP/1.1\r\nHost: h\r\n\r\n".into(), &[400]),
        ("GET http://:80/ HTTP/1.1\r\nHost: h\r\n\r\n".into(), &[400]),
        ("GET http://a@b/ HTTP/1.1\r\nHost: h\r\n\r\n".into(), &[400]),
        ("GET http://a\\b/ HTTP/1.1\r\nHost: h\r\n\r\n".into(), &[400]),
        ("GET http://h:99999/ HTTP/1.1\r\nHost: h\r\n\r\n".into(), &[400]),
        ("GET http://[localhost]/ HTTP/1.1\r\nHost: h\r\n\r\n".into(), &[400]),
        ("GET http://h/a#b HTTP/1.1\r\nHost: h\r\n\r\n".into(), &[400]),
        ("GET http:/h/ HTTP/1.1\r\nHost: h\r\n\r\n".into(), &[400]),
        // Line ends that one reader takes for one and another does not.
        ("GET / HTTP/1.1\nHost: h\n\n".into(), &[400]),
        ("GET / HTTP/1.1\r\nHost: h\n\r\n".into(), &[400]),
        ("GET / HTTP/1.1\r\nHost: h\r\n\n".into(), &[400]),
        ("GET / HTTP/1.1\r\nHost: h\rX: y\r\n\r\n".into(), &[400]),
        ("GET / HTTP/1.1\r\nHost: h\r\r\n\r\n".into(), &[400]),
        ("GET / HTTP/1.1\r\r\nHost: h\r\n\r\n".into(), &[400]),
        // Fields.
        ("GET / HTTP/1.1\r\nHost : h\r\n\r\n".into(), &[400]),
        ("GET / HTTP/1.1\r\n Host: h\r\n\r\n".into(), &[400]),
        ("GET / HTTP/1.1\r\nHost: h\r\nA: b\r\n c\r\n\r\n".into(), &[400]),
        ("GET / HTTP/1.1\r\nHost: h\r\nA: b\r\n\tc: d\r\n\r\n".into(), &[400]),
        ("GET / HTTP/1.1\r\nHost: h\r\nA\r\n\r\n".into(), &[400]),
        ("GET / HTTP/1.1\r\nHost: h\r\n: b\r\n\r\n".into(), &[400]),
        ("GET / HTTP/1.1\r\nHost: h\r\nA(): b\r\n\r\n".into(), &[400]),
        ("GET / HTTP/1.1\r\nHost: h\r\nA: b\0c\r\n\r\n".into(), &[400]),
        ("GET / HTTP/1.1\r\nHost: h\r\nA: \x7f\r\n\r\n".into(), &[400]),
        ("GET / HTTP/1.1\r\nHost: h\r\nA: \t b\tc \t\r\nE:\r\n\r\n".into(), &[200]),
        ("GET / HTTP/1.1\r\nHost: h\r\nHost: h\r\n\r\n".into(), &[400]),
        ("GET / HTTP/1.1\r\nHost: a, b\r\n\r\n".into(), &[400]),
        ("GET / HTTP/1.1\r\nHost: a/b\r\n\r\n".into(), &[400]),
        ("GET / HTTP/1.1\r\nHost: a@b\r\n\r\n".into(), &[400]),
        ("GET / HTTP/1.1\r\nHost: [::1]:80\r\n\r\n".into(), &[200]),
        ("GET / HTTP/1.1\r\nHost: [::ffff:1.2.3.4]\r\n\r\n".into(), &[200]),
        ("GET / HTTP/1.1\r\nHost: h_1.example-2:65535\r\n\r\n".into(), &[200]),
        ("GET / HTTP/1.1\r\nHost: h:\r\n\r\n".into(), &[200]),
        ("GET / HTTP/1.1\r\nHost: h:65536\r\n\r\n".into(), &[400]),
        ("GET / HTTP/1.1\r\nHost: h:18446744073709551696\r\n\r\n".into(), &[400]),
        ("GET / HTTP/1.1\r\nHost: h:x\r\n\r\n".into(), &[400]),
        ("GET / HTTP/1.1\r\nHost: h:-1\r\n\r\n".into(), &[400]),
        ("GET / HTTP/1.1\r\nHost: :80\r\n\r\n".into(), &[400]),
        ("GET / HTTP/1.1\r\nHost: a:80:81\r\n\r\n".into(), &[400]),
        ("GET / HTTP/1.1\r\nHost: ::1\r\n\r\n".into(), &[400]),
        ("GET / HTTP/1.1\r\nHost: [::1\r\n\r\n".into(), &[400]),
        ("GET / HTTP/1.1\r\nHost: [::1]80\r\n\r\n".into(), &[400]),
        ("GET / HTTP/1.1\r\nHost: [h]\r\n\r\n".into(), &[400]),
        ("GET / HTTP/1.1\r\nHost: []\r\n\r\n".into(), &[400]),
        ("GET / HTTP/1.1\r\nHost: a#b\r\n\r\n".into(), &[400]),
        ("GET / HTTP/1.1\r\nHost: a%40b\r\n\r\n".into(), &[400]),
        ("GET http://a%40b/ HTTP/1.1\r\nHost: h\r\n\r\n".into(), &[400]),
        ("GET / HTTP/1.1\r\nHost:\r\n\r\n".into(), &[200]),
        // Lengths.
        (post("Content-Length: 3\r\n", "abc") + ok, &[200, 200]),
        (post("Content-Length: 0\r\n", "") + ok, &[200, 200]),
        (post("", "") + ok, &[200, 200]),
        (post("Content-Length: 3\r\n", "ab"), &[400]),
        (post("Content-Length: 3\r\nContent-Length: 3\r\n", "abc"), &[400]),
        (post("Content-Length: 3\r\nContent-Length: 5\r\n", "abcde"), &[400]),
        (post("Content-Length: 3, 3\r\n", "abc"), &[400]),
        (post("Content-Length: +3\r\n", "abc"), &[400]),
        (post("Content-Length: -3\r\n", "abc"), &[400]),
        (post("Content-Length: 0x3\r\n", "abc"), &[400]),
        (post("Content-Length: 3 3\r\n", "abc"), &[400]),
        (post("Content-Length: 3_0\r\n", "abc"), &[400]),
        (post("Content-Length:\r\n", "abc"), &[400]),
        (post("Content-Length: 03\r\n", "abc"), &[200]),
        (post("Content-Length: 1048577\r\n", "abc"), &[413]),
        (post("Content-Length: 999999999999999999\r\n", ""), &[413]),
        (post("Content-Length: 18446744073709551619\r\n", "abc"), &[400]),
        // A transfer coding, alone and with a length.
        (post("Transfer-Encoding: chunked\r\n", "3\r\nabc\r\n0\r\n\r\n") + ok, &[200, 200]),
        (post("Transfer-Encoding: CHUNKED\r\n", "0\r\n\r\n"), &[200]),
        (post("Content-Length: 3\r\nTransfer-Encoding: chunked\r\n", "0\r\n\r\n") + ok, &[400]),
        (post("Transfer-Encoding: chunked\r\nContent-Length: 3\r\n", "0\r\n\r\n") + ok, &[400]),
        (post("Transfer-Encoding: chunked\r\nTransfer-Encoding: chunked\r\n", "0\r\n\r\n"), &[400]),
        (post("Transfer-Encoding: chunked\r\nTransfer-Encoding: identity\r\n", "0\r\n\r\n"), &[400]),
        (post("Transfer-Encoding: identity\r\n", "0\r\n\r\n"), &[501]),
        (post("Transfer-Encoding: gzip, chunked\r\n", "0\r\n\r\n"), &[501]),
        (post("Transfer-Encoding: chunked, chunked\r\n", "0\r\n\r\n"), &[501]),
        (post("Transfer-Encoding: xchunked\r\n", "0\r\n\r\n"), &[501]),
        (post("Transfer-Encoding: \"chunked\"\r\n", "0\r\n\r\n"), &[501]),
        (post("Transfer-Encoding: \x0bchunked\r\n", "0\r\n\r\n"), &[400]),
        (post("Transfer-Encoding : chunked\r\n", "0\r\n\r\n"), &[400]),
        ("POST / HTTP/1.0\r\nTransfer-Encoding: chunked\r\n\r\n0\r\n\r\n".into(), &[400]),
        // Chunks.
        (post("Transfer-Encoding: chunked\r\n", "3;a=b;c=\"d\"\r\nabc\r\n00\r\nT: u\r\n\r\n") + ok, &[200, 200]),
        (post("Transfer-Encoding: chunked\r\n", "A\r\n0123456789\r\na\r\n0123456789\r\n0\r\n\r\n"), &[200]),
        (post("Transfer-Encoding: chunked\r\n", "3\nabc\n0\n\n"), &[400]),
        (post("Transfer-Encoding: chunked\r\n", "3\r\nabcd\r\n0\r\n\r\n"), &[400]),
        (post("Transfer-Encoding: chunked\r\n", "3\r\nab\r\n0\r\n\r\n"), &[400]),
        (post("Transfer-Encoding: chunked\r\n", "3\r\nabc\n0\r\n\r\n"), &[400]),
        (post("Transfer-Encoding: chunked\r\n", " 3\r\nabc\r\n0\r\n\r\n"), &[400]),
        (post("Transfer-Encoding: chunked\r\n", "3 \r\nabc\r\n0\r\n\r\n"), &[400]),
        (post("Transfer-Encoding: chunked\r\n", "+3\r\nabc\r\n0\r\n\r\n"), &[400]),
        (post("Transfer-Encoding: chunked\r\n", "-3\r\nabc\r\n0\r\n\r\n"), &[400]),
        (post("Transfer-Encoding: chunked\r\n", "0x3\r\nabc\r\n0\r\n\r\n"), &[400]),
        (post("Transfer-Encoding: chunked\r\n", ";a\r\nabc\r\n0\r\n\r\n"), &[400]),
        (post("Transfer-Encoding: chunked\r\n", "\r\nabc\r\n0\r\n\r\n"), &[400]),
        (post("Transfer-Encoding: chunked\r\n", "3;\r\r\nabc\r\n0\r\n\r\n"), &[400]),
        (post("Transfer-Encoding: chunked\r\n", "fffffffffffffff\r\nabc"), &[413]),
        (post("Transfer-Encoding: chunked\r\n", "ffffffffffffffff\r\nabc"), &[400]),
        (post("Transfer-Encoding: chunked\r\n", "10000000000000003\r\nabc\r\n0\r\n\r\n"), &[400]),
        (post("Transfer-Encoding: chunked\r\n", "100001\r\nabc"), &[413]),
        (post("Transfer-Encoding: chunked\r\n", &format!("80000\r\n{0}\r\n80001\r\n", long(0x80000))), &[413]),
        (post("Transfer-Encoding: chunked\r\n", "3\r\nabc\r\n0\r\n"), &[400]),
        (post("Transfer-Encoding: chunked\r\n", "3\r\nabc\r\n0\r\nT : u\r\n\r\n"), &[400]),
        (post("Transfer-Encoding: chunked\r\n", &format!("3;{}\r\nabc\r\n0\r\n\r\n", long(1100))), &[400]),
        (post("Transfer-Encoding: chunked\r\n", &format!("1;{}\r\na\r\n", long(1000)).repeat(70)), &[400]),
        // Expectations.
        (post("Content-Length: 1\r\nExpect: 100-continue\r\n", "a"), &[200]),
        (post("Expect: 200-ok\r\n", ""), &[417]),
        // Limits.
        (format!("GET /{} HTTP/1.1\r\nHost: h\r\n\r\n", long(8192 - 14)), &[200]),
        (format!("GET /{} HTTP/1.1\r\nHost: h\r\n\r\n", long(8192 - 13)), &[414]),
        (long(9000), &[414]),
        (format!("GET / HTTP/1.1\r\nHost: h\r\n{}\r\n", "a: b\r\n".repeat(99)), &[200]),
        (format!("GET / HTTP/1.1\r\nHost: h\r\n{}\r\n", "a: b\r\n".repeat(100)), &[431]),
        (format!("GET / HTTP/1.1\r\nHost: h\r\na: {}\r\n\r\n", long(60_000)), &[200]),
        (format!("GET / HTTP/1.1\r\nHost: h\r\na: {}\r\n\r\n", long(65_536)), &[431]),
        (format!("GET / HTTP/1.1\r\nHost: h\r\na: {}", long(70_000)), &[431]),
        // Ends of the connection.
        ("GET / HTTP/1.1\r\nHost: h\r\nConnection: close\r\n\r\n".to_string() + ok, &[200]),
        ("GET / HTTP/1.1\r\nHost: h\r\nConnection: x, CLOSE ,y\r\n\r\n".to_string() + ok, &[200]),
        ("GET / HTTP/1.1\r\nHost: h\r\nConnection: x\r\nConnection: close\r\n\r\n".to_string() + ok, &[200]),
        ("GET / HTTP/1.1\r\nHost: h\r\nConnection: closed\r\n\r\n".to_string() + ok, &[200, 200]),
        ("GET / HTTP/1.0\r\n\r\n".to_string() + ok, &[200]),
        ("GET / HTTP/1.0\r\nConnection: Keep-Alive\r\n\r\n".to_string() + ok, &[200, 200]),
        ("GET / HTTP/1.1\r\nHost".into(), &[400]),
        ("G".into(), &[400]),
    ];
    cases.into_iter().map(|(s, status)| (s.into_bytes(), status.to_vec())).collect()
}

/// Correct and incorrect requests, among them the known ways to hide one request in another,
/// get the answers written next to them, however the bytes are cut.
#[test]
fn requests_with_known_answers() {
    let cases = table();
    for (input, statuses) in &cases {
        let (requests, why) = reference(input, &LIMITS);
        let got: Vec<i64> = requests.iter().map(|_| 200).chain((why != 0).then_some(why)).collect();
        assert_eq!(&got, statuses, "second parser: {:?}", String::from_utf8_lossy(&input[..input.len().min(200)]));
    }
    let inputs: Vec<Vec<u8>> = cases.into_iter().map(|(input, _)| input).collect();
    serve_in_world(&inputs, whole);
    let small: Vec<Vec<u8>> = inputs.into_iter().filter(|i| i.len() < 2000).collect();
    serve_in_world(&small, |b| b.chunks(1).map(|c| Event::Data(c.to_vec())).collect());
    serve_in_world(&small, |b| b.chunks(7).map(|c| Event::Data(c.to_vec())).collect());
}

// ----- Random requests -----

/// One of the first `usual` texts with this chance in percent, else one of all.
fn mostly<'a>(rng: &mut Rng, chance: usize, usual: usize, texts: &[&'a str]) -> &'a [u8] {
    let n = if rng.chance(chance) { usual } else { texts.len() };
    texts[rng.below(n)].as_bytes()
}

/// A request that is mostly right, and sometimes followed by others.
fn some_requests(rng: &mut Rng) -> Vec<u8> {
    let mut v = Vec::new();
    for _ in 0..1 + rng.below(3) {
        let line_end: &[u8] = if rng.chance(2) { b"\n" } else { b"\r\n" };
        v.extend(mostly(rng, 95, 6, &["GET", "POST", "PUT", "HEADER", "OPTIONS", "get", "CONNECT"]));
        v.push(b' ');
        v.extend(mostly(
            rng,
            85,
            2,
            &["/", "/a/b?c=d", "*", "http://h/x", "/%00", "x", "HTTP://i:81?/", "http://a:b/", "http://[::1]/", "/#"],
        ));
        v.extend(mostly(rng, 90, 2, &[" HTTP/1.1", " HTTP/1.0", " HTTP/1.2", " HTTP/2.0", " HTTP/1.x", ""]));
        v.extend(line_end);
        let body: Vec<u8> = (0..rng.below(30)).map(|_| *rng.pick(b"ab\r\n0:3")).collect();
        let mut fields: Vec<Vec<u8>> = Vec::new();
        if rng.chance(95) {
            fields.push(mostly(rng, 95, 3, &["Host: h", "host:h:80", "HOST:\t h ", "Host: a b", "Host: [::2]:1", "Host: h:1:2"]).to_vec());
        }
        let chunked = rng.chance(40);
        if chunked {
            let names =
                ["Transfer-Encoding: chunked", "transfer-encoding:Chunked", "Transfer-Encoding: gzip", "Transfer-Encoding: chunked, x"];
            fields.push(mostly(rng, 95, 2, &names).to_vec());
        }
        if (!chunked && rng.chance(80)) || rng.chance(3) {
            let n = if rng.chance(95) { body.len() } else { rng.below(40) };
            fields.push(
                match rng.below(20) {
                    0 => format!("Content-Length: +{n}"),
                    1 => format!("Content-Length: {n}, {n}"),
                    2 => format!("content-length:0{n}"),
                    _ => format!("Content-Length: {n}"),
                }
                .into_bytes(),
            );
        }
        let others = [
            "A: b",
            "Connection: close",
            "Connection: keep-alive",
            "Connection: a,b",
            "Expect: 100-continue",
            "x-y: \u{fc}",
            "Expect: x",
            " folded",
            "bad name: x",
            "no colon",
            "A: b",
            "Content-Length: 1",
            "Transfer-Encoding: chunked",
            "Host: i",
        ];
        while rng.chance(40) {
            fields.push(mostly(rng, 93, 7, &others).to_vec());
        }
        for i in (1..fields.len()).rev() {
            fields.swap(i, rng.below(i + 1));
        }
        for f in fields {
            v.extend(f);
            v.extend(b"\r\n");
        }
        v.extend(b"\r\n");
        if chunked {
            let mut rest = &body[..];
            while !rest.is_empty() {
                let n = 1 + rng.below(rest.len());
                let extension = if rng.chance(10) { ";x=\"y\"" } else { "" };
                v.extend(format!("{}{n:x}{extension}\r\n", if rng.chance(5) { "0" } else { "" }).bytes());
                v.extend(&rest[..n]);
                v.extend(b"\r\n");
                rest = &rest[n..];
            }
            v.extend(b"0\r\n");
            if rng.chance(10) {
                v.extend(b"Trailer: x\r\n");
            }
            v.extend(b"\r\n");
        } else {
            v.extend(body);
        }
    }
    // Damage.
    if rng.chance(50) {
        for _ in 0..1 + rng.below(3) {
            let at = rng.below(v.len());
            match rng.below(5) {
                0 => drop(v.remove(at)),
                1 => v.insert(at, *rng.pick(b"\r\n :;,\t\0a0\xff\x7f")),
                2 => v[at] = *rng.pick(b"\r\n :;,\t\0a0\xff\x7f"),
                3 => v.truncate(at),
                _ => {
                    let to = (at + rng.below(12)).min(v.len());
                    let piece = v[at..to].to_vec();
                    let at = rng.below(v.len() + 1);
                    v.splice(at..at, piece);
                }
            }
            if v.is_empty() {
                break;
            }
        }
    }
    v
}

fn some_pieces(rng: &mut Rng, mut bytes: &[u8]) -> Vec<Event> {
    let mut events = Vec::new();
    while !bytes.is_empty() {
        let n = if rng.chance(30) { bytes.len() } else { 1 + rng.below(bytes.len().min(40)) };
        events.push(Event::Data(bytes[..n].to_vec()));
        if rng.chance(5) {
            events.push(Event::Pause(rng.below(1000) as i64));
        }
        bytes = &bytes[n..];
    }
    events
}

/// The server and the second parser agree about random bytes that look like requests: which
/// requests there are, and what is wrong with the first wrong one.
#[test]
fn random_requests_agree_with_the_second_parser() {
    let mut rng = Rng(1);
    let mut ends = std::collections::BTreeMap::new();
    let mut good = 0;
    for _ in 0..100 {
        let inputs: Vec<Vec<u8>> = (0..60).map(|_| some_requests(&mut rng)).collect();
        for i in &inputs {
            let (requests, why) = reference(i, &LIMITS);
            good += requests.len();
            *ends.entry(why).or_insert(0) += 1;
        }
        serve_in_world(&inputs, |b| some_pieces(&mut rng, b));
    }
    // The generator reaches what it is meant to reach.
    assert!(good > 2500, "{good} good requests");
    for (why, least) in [(0, 1000), (400, 1000), (417, 30), (501, 30), (505, 10)] {
        assert!(ends.get(&why).is_some_and(|n| *n > least), "{why}: {ends:?}");
    }
}

/// Bytes that look like nothing at all.
#[test]
fn random_bytes_are_refused() {
    let mut rng = Rng(2);
    for _ in 0..20 {
        let inputs: Vec<Vec<u8>> = (0..60)
            .map(|_| {
                let n = rng.below(400);
                let narrow = rng.chance(50);
                (0..n).map(|_| if narrow { *rng.pick(b"\r\n :/GETHTP1.0") } else { rng.next() as u8 }).collect()
            })
            .collect();
        serve_in_world(&inputs, |b| some_pieces(&mut rng, b));
    }
}

// ----- What the server sends -----

/// Runs the server in the interpreter on one connection and gives back what it sent.
fn sent(input: &str) -> Vec<u8> {
    let (it, _) = server().interpret(|w| {
        w.set_args(&["serve", "1"]);
        w.add_incoming(whole(input.as_bytes()));
    });
    it.world().connections()[0].sent.clone()
}

#[test]
fn answers_have_the_form_of_the_standard() {
    let ask = |target: &str| format!("GET {target} HTTP/1.1\r\nHost: h\r\n\r\n");
    let next = ask("/next");
    let text = |v: &[u8]| String::from_utf8(v.to_vec()).expect("text");

    // The fields of an answer, exactly.
    let a = answers(&sent(&ask("/")));
    let names: Vec<&str> = a[0].headers.iter().map(|(n, _)| &n[..]).collect();
    assert_eq!(names, ["date", "content-type", "content-length"]);
    assert_eq!(a[0].get("date"), Some("Sat, 01 Jan 2000 00:00:00 GMT"));

    // Answers that cannot be sent become the status 500, and nothing of them is sent.
    for target in ["/bad-name", "/bad-value", "/bad-length", "/bad-status", "/bad-stream"] {
        let v = sent(&(ask(target) + &next));
        let a = answers(&v);
        assert_eq!(a.iter().map(|a| a.status).collect::<Vec<_>>(), [500, 200], "{target}: {}", text(&v));
        assert_eq!(count(&v, b"cookie"), 0);
        assert_eq!(count(&v, target.as_bytes()), 0);
    }

    // No body, and no length that speaks of one.
    let v = sent(&(ask("/none") + &next));
    let a = answers(&v);
    assert_eq!((a.len(), a[0].status, a[0].get("content-length"), a[0].get("transfer-encoding")), (2, 204, None, None));

    // 205 says that nothing is in the body, whatever the program gave, also in pieces.
    for target in ["/reset", "/reset-stream"] {
        for old in [false, true] {
            let first = if old { format!("GET {target} HTTP/1.0\r\nConnection: keep-alive\r\n\r\n") } else { ask(target) };
            let v = sent(&(first + &next));
            let a = answers(&v);
            assert_eq!((a[0].status, a[0].get("content-length"), a[0].get("transfer-encoding")), (205, Some("0"), None), "{}", text(&v));
            assert_eq!(count(&v, format!("GET {target}").as_bytes()), 0, "{}", text(&v));
            // What was given in pieces ends a connection of HTTP/1.0, as before.
            assert_eq!(a.len(), if old && target == "/reset-stream" { 1 } else { 2 }, "{}", text(&v));
        }
    }

    // `HEAD`: the fields of `GET` without the body.
    let v = sent(&ask("/").replace("GET", "HEAD"));
    let a = read_answer(&mut &v[..], true).expect("answer");
    assert_eq!(a.get("content-length"), Some("17"));
    assert!(v.ends_with(b"\r\n\r\n"));
    let v = sent(&ask("/stream").replace("GET", "HEAD"));
    assert!(v.ends_with(b"\r\n\r\n") && count(&v, b"transfer-encoding: chunked") == 1, "{}", text(&v));

    // Pieces: chunks for HTTP/1.1, the end of the connection for HTTP/1.0.
    let v = sent(&(ask("/stream") + &next));
    let a = answers(&v);
    assert_eq!(a.len(), 2);
    assert_eq!(text(&a[0].body), "GET /stream 1\nHost=h\n\n");
    assert!(count(&v, b"\r\nb\r\n") >= 1 && count(&v, b"\r\n0\r\n\r\n") == 1, "{}", text(&v));
    let v = sent(&("GET /stream HTTP/1.0\r\nConnection: keep-alive\r\n\r\n".to_string() + &next));
    let a = answers(&v);
    assert_eq!((a.len(), a[0].get("connection"), a[0].get("transfer-encoding")), (1, Some("close"), None));
    assert_eq!(text(&a[0].body), "GET /stream 0\nConnection=keep-alive\n\n");

    // Who stays connected.
    let v = sent(&("GET / HTTP/1.0\r\nConnection: keep-alive\r\n\r\n".to_string() + &next));
    let a = answers(&v);
    assert_eq!((a.len(), a[0].get("connection"), a[1].get("connection")), (2, Some("keep-alive"), None));
    let a = answers(&sent(&(ask("/close") + &next)));
    assert_eq!((a.len(), a[0].get("connection")), (1, Some("close")));
    assert_eq!(sent(&(ask("/abandon") + &next)), b"");
}

/// A client that asks is told to go on: only when it waits, and only when it may.
#[test]
fn the_server_tells_a_waiting_client_to_go_on() {
    let head = |n: usize, minor: u8| format!("POST / HTTP/1.{minor}\r\nHost: h\r\nExpect: 100-continue\r\nContent-Length: {n}\r\n\r\n");
    let run = |events: Vec<Event>| {
        let (it, _) = server().interpret(|w| {
            w.set_args(&["serve", "1", "10"]);
            w.add_incoming(events);
        });
        let v = it.world().connections()[0].sent.clone();
        answers(&v).iter().map(|a| a.status).collect::<Vec<_>>()
    };
    let data = |s: String| Event::Data(s.into_bytes());
    assert_eq!(run(vec![data(head(3, 1)), data("abc".into())]), [100, 200]);
    assert_eq!(run(vec![data(head(3, 1) + "abc")]), [200]);
    assert_eq!(run(vec![data(head(3, 1) + "a"), data("bc".into())]), [200]);
    assert_eq!(run(vec![data(head(0, 1))]), [200]);
    assert_eq!(run(vec![data(head(3, 0)), data("abc".into())]), [200]);
    assert_eq!(run(vec![data(head(11, 1)), data("abc".into())]), [413]);
}

/// Time limits, by the clock of the interpreter's world: 10 seconds of silence, and 60 for a
/// request.
#[test]
fn slow_requests_end() {
    let run = |events: Vec<Event>| {
        let (it, _) = server().interpret(|w| {
            w.set_args(&["serve", "1"]);
            w.add_incoming(events);
        });
        let c = it.world().connections()[0].clone();
        assert!(c.closed);
        let why: i64 = String::from_utf8_lossy(it.output()).lines().nth(1).expect("line").parse().expect("number");
        (answers(&c.sent).iter().map(|a| a.status).collect::<Vec<_>>(), why)
    };
    let data = |s: &str| Event::Data(s.as_bytes().to_vec());
    let get = "GET / HTTP/1.1\r\nHost: h\r\n\r\n";
    // Nothing at all, or nothing after an answer: no answer.
    assert_eq!(run(vec![Event::Silence, data(get)]), (vec![], 0));
    assert_eq!(run(vec![data(get), Event::Pause(11 * SECOND), data(get)]), (vec![200], 0));
    assert_eq!(run(vec![data(get), Event::Pause(9 * SECOND), data(get)]), (vec![200, 200], 0));
    // Silence in the middle.
    assert_eq!(run(vec![data("GET /"), Event::Pause(11 * SECOND), data(&get[5..])]), (vec![408], 408));
    assert_eq!(run(vec![data("GET /"), Event::Pause(9 * SECOND), data(&get[5..])]), (vec![200], 0));
    // One byte every five seconds: never silent for long, but it does not end in time.
    let drip = |s: &str, every: i64| -> Vec<Event> { s.bytes().flat_map(|b| [Event::Pause(every), Event::Data(vec![b])]).collect() };
    assert_eq!(run(drip(get, 5 * SECOND)), (vec![408], 408));
    assert_eq!(run(drip(get, 2 * SECOND)), (vec![200], 0));
    let post = "POST / HTTP/1.1\r\nHost: h\r\nContent-Length: 30\r\n\r\n";
    let body = "x".repeat(30);
    assert_eq!(run([vec![data(post)], drip(&body, 5 * SECOND)].concat()), (vec![408], 408));
    assert_eq!(run([vec![data(post)], drip(&body, SECOND)].concat()), (vec![200], 0));
    // Each request has its own time.
    let many: Vec<Event> = (0..5).flat_map(|_| drip(get, 2 * SECOND)).collect();
    assert_eq!(run(many), (vec![200; 5], 0));
    // A connection that breaks.
    assert_eq!(run(vec![data("GET /"), Event::Error(104)]), (vec![], -104));
    assert_eq!(run(vec![Event::Error(104)]), (vec![], -104));
}

/// The largest number is a limit like any other: one that no message reaches. In the world of
/// the interpreter and in the real one, whose clock and whose limits for a connection differ.
#[test]
fn the_largest_limits_are_no_limits() {
    let largest = i64::MAX.to_string();
    let args = ["1", &largest, "-1", "-1", &largest];
    let input = "GET /a HTTP/1.1\r\nHost: h\r\n\r\nPOST /b HTTP/1.1\r\nHost: h\r\nContent-Length: 3\r\n\r\nabc\
                 POST /c HTTP/1.1\r\nHost: h\r\nConnection: close\r\nTransfer-Encoding: chunked\r\n\r\n3\r\nabc\r\n0\r\n\r\n";
    // Whole, in pieces with long pauses, and with answers that are taken one byte at a time.
    let slow: Vec<Event> = input.as_bytes().chunks(5).flat_map(|c| [Event::Pause(3600 * SECOND), Event::Data(c.to_vec())]).collect();
    for (events, bytes) in [(whole(input.as_bytes()), None), (slow, None), (whole(input.as_bytes()), Some(1))] {
        let (it, _) = server().interpret(|w| {
            w.set_args(&[&["serve"], &args[..]].concat());
            w.add_incoming(events);
            if let Some(bytes) = bytes {
                w.limit_transfers(bytes);
            }
        });
        assert_eq!(check_answers(input.as_bytes(), &it.world().connections()[0].sent, "interpreter"), 0);
    }
    for target in sockets() {
        let mut s = Running::start(server(), target, &args);
        let mut c = s.connect();
        for piece in input.as_bytes().chunks(50) {
            c.write_all(piece).expect("write");
            std::thread::sleep(Duration::from_millis(5));
        }
        let mut got = Vec::new();
        c.read_to_end(&mut got).expect("read");
        assert_eq!(check_answers(input.as_bytes(), &got, &format!("{target:?}")), 0);
        assert_eq!((s.line(), s.end()), ("0".to_string(), Some(0)));
    }
}

/// Every operation of the server fails once: it never keeps a block or a handle, and never
/// sends something else than a front part of what it should.
#[test]
fn every_operation_of_the_server_can_fail() {
    let requests =
        "GET /a HTTP/1.1\r\nHost: h\r\n\r\nPOST /stream HTTP/1.1\r\nHost: h\r\nTransfer-Encoding: chunked\r\n\r\n3\r\nabc\r\n0\r\n\r\n";
    let setup = |w: &mut World| {
        w.set_args(&["serve", "2"]);
        w.add_incoming(vec![Event::Data(requests.as_bytes()[..40].to_vec()), Event::Data(requests.as_bytes()[40..].to_vec())]);
        w.add_incoming(whole(b"GET / HTTP/1.1\r\n\r\n"));
    };
    // Without the dates: how often a clock was read changes them.
    let inspect = |w: &World| {
        let undated = |v: &[u8]| {
            let s = String::from_utf8_lossy(v).into_owned();
            s.split_inclusive("\r\n").filter(|l| !l.starts_with("date: ")).collect::<String>().into_bytes()
        };
        w.connections().iter().map(|c| undated(&c.sent)).collect::<Vec<_>>()
    };
    let good = with_faults(server(), &[5, 104, 11, 32], setup, inspect, |good, failed, what| {
        for (g, f) in good.world.iter().zip(&failed.world) {
            let timed_out = count(f, b"408 Request Timeout") > 0;
            assert!(g.starts_with(f) || timed_out, "{what}: {}", String::from_utf8_lossy(f));
        }
    });
    assert_eq!((good.result, good.world.len()), (0, 2));
    assert_eq!(count(&good.world[0], b"200 OK"), 2);
    assert_eq!(count(&good.world[1], b"HTTP/1.1 400 Bad Request"), 1);
}

/// Linux gives the error of a connection that is over to the `accept` that would have
/// returned it: a server must go on, and stop for errors of its own.
#[test]
fn a_connection_that_was_over_does_not_end_the_server() {
    let run = |fail: Option<(u64, i64)>| {
        let (it, result) = server().interpret(|w| {
            w.set_args(&["serve", "1"]);
            w.add_incoming(whole(b"GET /a HTTP/1.1\r\nHost: h\r\nConnection: close\r\n\r\n"));
            if let Some((at, error)) = fail {
                w.fail_at(at, error);
            }
        });
        let answers: usize = it.world().connections().iter().map(|c| count(&c.sent, b"200 OK")).sum();
        (result, answers, it.output().len(), it.world().operations())
    };
    let (result, answers, output, operations) = run(None);
    assert_eq!((result, answers), (0, 1));
    // Without a free file number `accept` fails after the port was printed.
    let ends_after_the_port = |&at: &u64| matches!(run(Some((at, 24))), (24, 0, 1.., _));
    let accept: Vec<u64> = (0..operations).filter(ends_after_the_port).collect();
    assert_eq!(accept.len(), 1, "{accept:?}");
    for error in [64, 71, 92, 95, 100, 101, 103, 112, 113] {
        assert_eq!(run(Some((accept[0], error))), (0, 1, output, operations + 1), "error {error}");
    }
    for error in [1, 9, 11, 12, 22, 23, 38, 105] {
        assert_eq!(run(Some((accept[0], error))).0, error);
    }
}

// ----- Real connections -----

/// A server that runs, killed when dropped.
struct Running {
    child: Child,
    port: u16,
    lines: std::io::Lines<BufReader<std::process::ChildStdout>>,
}

impl Running {
    fn start(p: &Program, target: Target, args: &[&str]) -> Running {
        let mut child = p.command(target).args(args).stdin(Stdio::null()).stdout(Stdio::piped()).spawn().expect("start");
        let mut lines = BufReader::new(child.stdout.take().expect("stdout")).lines();
        let first = lines.next().expect("line").expect("line");
        let port = first.rsplit(':').next().and_then(|p| p.trim_end_matches('/').parse().ok()).expect("port");
        Running { child, port, lines }
    }

    fn connect(&self) -> TcpStream {
        let s = TcpStream::connect(("127.0.0.1", self.port)).expect("connect");
        s.set_read_timeout(Some(PATIENCE)).expect("timeout");
        s
    }

    fn line(&mut self) -> String {
        self.lines.next().expect("line").expect("line")
    }

    fn end(mut self) -> Option<i32> {
        wait(&mut self.child, PATIENCE)
    }
}

impl Drop for Running {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

/// Where a program has sockets.
fn sockets() -> Vec<Target> {
    let mut all = vec![Target::Native, Target::Plain, Target::Loaded];
    all.extend(hosts_of_two());
    all
}

/// Where it has threads as well. The interpreter and WASI 0.2 have none.
fn sockets_and_threads() -> [Target; 3] {
    [Target::Native, Target::Plain, Target::Loaded]
}

/// Asks for a last answer and sends more behind that, with pauses of up to half a second, as a client does that is far away.
/// Whether this test did not stand still for so long that the server was right to close.
fn gets_the_last_answer(s: &Running, last: &str, status: &str, what: &str) -> bool {
    let mut c = s.connect();
    c.write_all(last.as_bytes()).expect("write");
    for pause in [20, 500, 20] {
        let from = Instant::now();
        std::thread::sleep(Duration::from_millis(pause));
        let sent = c.write_all(b"GET /b HTTP/1.1\r\n");
        if from.elapsed() > Duration::from_millis(900) {
            return false;
        }
        sent.unwrap_or_else(|e| panic!("{what}: {e} after {pause} ms"));
    }
    c.shutdown(Shutdown::Write).expect("shutdown");
    let mut got = Vec::new();
    c.read_to_end(&mut got).unwrap_or_else(|e| panic!("{what}: {e}"));
    assert!(
        got.starts_with(format!("HTTP/1.1 {status} ").as_bytes()) && count(&got, b"HTTP/1.1") == 1,
        "{what}: {}",
        String::from_utf8_lossy(&got)
    );
    true
}

/// A client that goes on sending behind its last answer holds the server for five seconds and no longer, also when the last of
/// what it sends comes just before that.
#[test]
fn who_goes_on_sending_holds_a_server_for_five_seconds() {
    // When the last was sent, and when the server had ended.
    let held = |target| {
        let mut s = Running::start(server(), target, &["1"]);
        let mut c = s.connect();
        let from = Instant::now();
        c.write_all(b"GET /a HTTP/1.0\r\n\r\n").expect("write");
        // The last one after 4.8 seconds, however late each of the others was. An error only says that the server has closed.
        for k in 1..=8 {
            std::thread::sleep((from + Duration::from_millis(600 * k)).saturating_duration_since(Instant::now()));
            let _ = c.write_all(b"more");
        }
        let sent = from.elapsed();
        assert_eq!(s.line(), "0");
        let ended = from.elapsed();
        assert_eq!(s.end(), Some(0));
        (sent, ended)
    };
    // A server that waited for a whole second behind the last one ends no sooner than that. One that closed after five seconds has
    // ended before this test looks, if that was late itself.
    let right = |(sent, ended): &(Duration, Duration)| ended.as_millis() >= 4900 && (*ended - *sent).as_millis() < 700;
    std::thread::scope(|scope| {
        for target in sockets() {
            scope.spawn(move || {
                // A machine that stands still makes one of them longer or shorter, but not three.
                let mut times = Vec::new();
                while !times.last().is_some_and(right) {
                    assert!(times.len() < 3, "{target:?}: {times:?}");
                    times.push(held(target));
                }
            });
        }
    });
}

/// A client that goes on sending after the last request that is answered still gets the
/// answer: a server that closes with something unread makes the system throw it away. So it
/// reads on until it has heard nothing for a second.
#[test]
fn an_answer_is_not_lost_when_more_is_sent_after_it() {
    let last = ["GET /a HTTP/1.0\r\n\r\n", "GET /a HTTP/1.1\r\nHost: h\r\nConnection: close\r\n\r\n"];
    for (target, last) in sockets().into_iter().flat_map(|t| last.map(|l| (t, l))) {
        let tried = (0..5).any(|_| {
            let mut s = Running::start(server(), target, &["1"]);
            let tried = gets_the_last_answer(&s, last, "200", &format!("{target:?} {last:?}"));
            if tried {
                assert_eq!(s.line(), "0");
                assert_eq!(s.end(), Some(0));
            }
            tried
        });
        assert!(tried, "this machine stands still");
    }
    // The server that has many clients at once. Behind an answer a thread reads on; behind a request that is refused, here for
    // want of a `Host`, the one that waits for all clients. It looks about once a second whose time is over, when a client
    // wakes it: so others ask all the time, and the test comes at different moments of that second.
    let wrong = "GET / HTTP/1.1\r\n\r\n";
    for target in sockets_and_threads() {
        let s = Running::start(states(), target, &["3"]);
        for last in last.map(|l| l.replace("/a", "/")) {
            let what = format!("{target:?} {last:?}, many at once");
            assert!((0..5).any(|_| gets_the_last_answer(&s, &last, "200", &what)), "this machine stands still");
        }
        let over = AtomicBool::new(false);
        std::thread::scope(|scope| {
            scope.spawn(|| {
                while !over.load(Ordering::Relaxed) {
                    let mut c = s.connect();
                    c.write_all(b"GET / HTTP/1.1\r\nHost: h\r\n\r\n").expect("write");
                    read_answer(&mut BufReader::new(&c), false).expect("answer");
                    drop(c);
                    std::thread::sleep(Duration::from_millis(20));
                }
            });
            let all = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                for k in 0..4 {
                    std::thread::sleep(Duration::from_millis(300 * k));
                    let what = format!("{target:?} {wrong:?}, many at once, {k}");
                    assert!((0..5).any(|_| gets_the_last_answer(&s, wrong, "400", &what)), "this machine stands still");
                }
            }));
            over.store(true, Ordering::Relaxed);
            all.unwrap_or_else(|e| std::panic::resume_unwind(e));
        });
    }
}

/// The same requests over real connections, in pieces.
#[test]
fn requests_over_real_connections() {
    let mut rng = Rng(5);
    let mut inputs: Vec<Vec<u8>> = table().into_iter().map(|(i, _)| i).collect();
    inputs.extend((0..150).map(|_| some_requests(&mut rng)));
    for target in sockets() {
        let mut s = Running::start(server(), target, &[&inputs.len().to_string()]);
        for input in &inputs {
            let mut c = s.connect();
            c.set_nodelay(true).expect("no delay");
            for piece in input.chunks(if rng.chance(50) { input.len().max(1) } else { 1 + input.len() / 3 }) {
                // The server may have answered and closed already.
                if c.write_all(piece).is_err() {
                    break;
                }
            }
            let _ = c.shutdown(Shutdown::Write);
            let mut got = Vec::new();
            c.read_to_end(&mut got).unwrap_or_else(|e| panic!("{target:?}: {e} after {:?}", String::from_utf8_lossy(input)));
            let why = check_answers(input, &got, &format!("{target:?}"));
            assert_eq!(s.line(), why.to_string());
        }
        assert_eq!(s.end(), Some(0));
    }
}

#[test]
fn slow_and_broken_clients() {
    let get = "GET / HTTP/1.1\r\nHost: h\r\n\r\n";
    for target in sockets() {
        // 400 ms of silence, 1 s for a request.
        let mut s = Running::start(server(), target, &["3", "20000000", "400", "1000"]);
        // Silence.
        let start = Instant::now();
        let mut c = s.connect();
        let mut v = Vec::new();
        c.read_to_end(&mut v).expect("read");
        assert_eq!((v.len(), s.line()), (0, "0".to_string()));
        assert!(start.elapsed() >= Duration::from_millis(390));
        // Silence in the middle.
        let mut c = s.connect();
        c.write_all(b"GET /").expect("write");
        c.read_to_end(&mut v).expect("read");
        assert_eq!((answers(&v)[0].status, s.line()), (408, "408".to_string()));
        // One byte every 50 ms.
        let start = Instant::now();
        let mut c = s.connect();
        for b in get.bytes().cycle() {
            if c.write_all(&[b]).is_err() {
                break;
            }
            std::thread::sleep(Duration::from_millis(50));
            if start.elapsed() > PATIENCE {
                break;
            }
            c.set_nonblocking(true).expect("nonblocking");
            let answered = matches!(c.read(&mut [0; 1]), Ok(1));
            c.set_nonblocking(false).expect("blocking");
            if answered {
                break;
            }
        }
        drop(c);
        assert_eq!(s.line(), "408");
        assert_eq!(s.end(), Some(0));
        // Now with time enough to send a long body even on a busy machine.
        let mut s = Running::start(server(), target, &["3", "20000000", "3000", "6000"]);
        // A client that goes away without reading: the server gets an error, not a signal.
        let mut c = s.connect();
        let body = vec![b'x'; 10_000_000];
        c.write_all(format!("POST / HTTP/1.1\r\nHost: h\r\nContent-Length: {}\r\n\r\n", body.len()).as_bytes()).expect("write");
        c.write_all(&body).expect("write");
        drop(c);
        s.line();
        // A client that does not take the answer.
        let mut c = s.connect();
        c.write_all(format!("POST / HTTP/1.1\r\nHost: h\r\nContent-Length: {}\r\n\r\n", body.len()).as_bytes()).expect("write");
        c.write_all(&body).expect("write");
        assert_eq!(s.line(), "0");
        drop(c);
        // And all is well with the next.
        let mut c = s.connect();
        c.write_all(get.as_bytes()).expect("write");
        assert_eq!(read_answer(&mut BufReader::new(&c), false).expect("answer").status, 200);
        c.shutdown(Shutdown::Write).expect("shutdown");
        assert_eq!(s.line(), "0");
        assert_eq!(s.end(), Some(0));
    }
}

/// The program in `examples/`, asked by a client of this test and by the one in the library.
#[test]
fn the_example_server_works() {
    for target in sockets_and_threads() {
        let mut s = Running::start(program("examples/http_server.vow"), target, &[]);
        let c = s.connect();
        let mut from = BufReader::new(c.try_clone().expect("clone"));
        let mut ask = |method: &str, target: &str, body: &str| {
            let head =
                format!("{method} {target} HTTP/1.1\r\nHost: h\r\nContent-Type: a/b\r\nContent-Length: {}\r\n\r\n{body}", body.len());
            (&c).write_all(head.as_bytes()).expect("write");
            let a = read_answer(&mut from, method == "HEAD").expect("answer");
            (a.status, String::from_utf8(a.body.clone()).expect("text"), a)
        };
        let two = |(status, body, _): (i64, String, Answer)| (status, body);
        assert_eq!(two(ask("GET", "/", "")), (200, "Hello from Vow.\n".into()));
        assert_eq!(two(ask("HEAD", "/", "")), (200, String::new()));
        assert_eq!(two(ask("GET", "/hello?a=b&name=%41da+L", "")), (200, "Hello, Ada L\n".into()));
        assert_eq!(ask("GET", "/hello", "").0, 400);
        let (status, body, a) = ask("POST", "/echo", "some\r\ntext");
        assert_eq!((status, &body[..], a.get("content-type")), (200, "some\r\ntext", Some("a/b")));
        let (status, _, a) = ask("GET", "/echo", "");
        assert_eq!((status, a.get("allow")), (405, Some("POST")));
        assert_eq!(two(ask("GET", "/count?to=12", "")), (200, (1..=12).map(|n| format!("{n}\n")).collect()));
        assert_eq!(ask("GET", "/count?to=-1", "").0, 400);
        assert_eq!(ask("GET", "/nothing", "").0, 404);
        assert_eq!(two(ask("GET", "/visits", "")), (200, "10\n".into()));
        drop((c, from));

        // The other client asks three things on one connection, the last ends the server.
        let port = s.port.to_string();
        let dir = Dir::new("ask");
        let args = ["localhost", &port, "1000", "5000", "5000", "GET", "/", "", "GET", "/count?to=3", "", "POST", "/stop", ""];
        let ran = client().run(target, &args, b"", &dir.0);
        let text: String = ran.text().lines().filter(|l| !l.starts_with("date=")).map(|l| format!("{l}\n")).collect();
        let want = "200\ncontent-type=text/plain; charset=utf-8\ncontent-length=16\n\nHello from Vow.\n\n\
                    200\ncontent-type=text/plain; charset=utf-8\ntransfer-encoding=chunked\n\n1\n2\n3\n\n\
                    200\ncontent-type=text/plain; charset=utf-8\ncontent-length=10\n\nGood bye.\n\n";
        assert_eq!((ran.status, &text[..]), (Some(0), want));
        assert!(s.lines.next().is_none());
        assert_eq!(s.end(), Some(0));
    }
}

/// Sends one request on `c` and reads its answer.
fn echo(c: &TcpStream, from: &mut impl BufRead, body: &str) {
    let text = format!("POST /echo HTTP/1.1\r\nHost: h\r\nContent-Length: {}\r\n\r\n{body}", body.len());
    let mut to = c;
    to.write_all(text.as_bytes()).expect("write");
    let a = read_answer(from, false).expect("answer");
    assert_eq!((a.status, String::from_utf8_lossy(&a.body)), (200, body.into()));
}

/// `http.serve_with`: a state for each thread, and one that all share.
fn states() -> &'static Program {
    program("crates/cli/tests/outside/states.vow")
}

/// What the server printed at the end: the states that were made, those that were freed, what these had counted,
/// twice, and what all of them counted together.
fn at_the_end(line: &str) -> Vec<i64> {
    line.split(' ').map(|n| n.parse().expect("number")).collect()
}

/// In the interpreter, in many orders of the threads: each has one state from the start to the end, and all are freed before
/// `http.serve_with` returns. (`interpret_in` checks that no block and no handle is left.)
#[test]
fn every_thread_has_a_state_of_its_own() {
    let connection =
        |targets: &[&str]| whole(targets.iter().map(|t| format!("GET {t} HTTP/1.1\r\nHost: h\r\n\r\n")).collect::<String>().as_bytes());
    for order in 0..60 {
        let (it, result) = states().interpret_in(Some(order), |w| {
            w.set_args(&["states", "3"]);
            w.add_incoming(connection(&["/a", "/b", "/c"]));
            w.add_incoming(connection(&["/d"]));
            w.add_incoming(connection(&["/e", "/stop", "/never"]));
        });
        let output = String::from_utf8_lossy(it.output()).into_owned();
        let end = at_the_end(output.lines().nth(1).expect("the last line"));
        let bodies: Vec<Vec<i64>> = it
            .world()
            .connections()
            .iter()
            .flat_map(|c| answers(&c.sent))
            .map(|a| at_the_end(std::str::from_utf8(&a.body).expect("text")))
            .collect();
        // A connection that nobody took before the end has no answers.
        let n = bodies.len() as i64;
        assert_eq!(end, [3, 3, n, n, n], "order {order}");
        // 11: a thread found that no other connection comes, before `/stop` was answered.
        assert!([0, 11].contains(&result), "order {order}: {result}");
        assert!((2..=6).contains(&n), "order {order}: {n}");
        let mut shared: Vec<i64> = bodies.iter().map(|b| b[2]).collect();
        shared.sort_unstable();
        assert_eq!(shared, (1..=n).collect::<Vec<_>>(), "order {order}: every request has its own number");
        for id in 1..=3 {
            let mut own: Vec<i64> = bodies.iter().filter(|b| b[0] == id).map(|b| b[1]).collect();
            own.sort_unstable();
            assert_eq!(own, (1..=own.len() as i64).collect::<Vec<_>>(), "order {order}: thread {id} keeps its count");
        }
    }
}

/// When something fails, the states that were made are freed as well.
#[test]
fn states_are_freed_after_every_error() {
    let setup = |w: &mut World| {
        w.set_args(&["states", "2"]);
        w.add_incoming(whole(b"GET /a HTTP/1.1\r\nHost: h\r\n\r\nGET /stop HTTP/1.1\r\nHost: h\r\n\r\n"));
    };
    let end = |o: &[u8]| String::from_utf8_lossy(o).lines().last().filter(|l| l.contains(' ')).map(at_the_end);
    let operations = states().interpret(setup).0.world().operations();
    let mut unwritten = 0;
    for (at, error) in (0..operations).flat_map(|at| [(at, 24), (at, 104)]) {
        let (it, result) = states().interpret(|w| {
            setup(w);
            // A server whose connection failed goes on, so it needs one more to be stopped by.
            for _ in 0..2 {
                w.add_incoming(whole(b"GET /stop HTTP/1.1\r\nHost: h\r\n\r\n"));
            }
            w.fail_at(at, error);
        });
        let Some(e) = end(it.output()) else {
            // It did not start, or the last line is what could not be written.
            unwritten += i64::from(result == 0);
            continue;
        };
        assert_eq!((e[0], e[2], e[3]), (e[1], e[4], e[4]), "operation {at} failed with {error}");
    }
    assert!(unwritten <= 2, "{unwritten} runs did not say how they ended");
}

/// With real threads: more clients than threads, and no request is counted twice or not at all.
#[test]
fn states_under_load() {
    for target in sockets_and_threads() {
        let mut s = Running::start(states(), target, &["5"]);
        let ask = |s: &Running, targets: &[&str]| -> Vec<Vec<i64>> {
            let c = s.connect();
            let mut from = BufReader::new(&c);
            let one = |t: &&str| {
                (&c).write_all(format!("GET {t} HTTP/1.1\r\nHost: h\r\n\r\n").as_bytes()).expect("write");
                at_the_end(std::str::from_utf8(&read_answer(&mut from, false).expect("answer").body).expect("text"))
            };
            targets.iter().map(one).collect()
        };
        let mut all: Vec<Vec<i64>> = std::thread::scope(|scope| {
            let clients: Vec<_> = (0..12).map(|_| scope.spawn(|| (0..20).flat_map(|_| ask(&s, &["/"; 10])).collect::<Vec<_>>())).collect();
            clients.into_iter().flat_map(|c| c.join().expect("client")).collect()
        });
        all.extend(ask(&s, &["/stop"]));
        let n = all.len() as i64;
        assert_eq!(n, 12 * 20 * 10 + 1);
        for (what, mut numbers) in
            [("shared", all.iter().map(|b| (0, b[2])).collect::<Vec<_>>()), ("own", all.iter().map(|b| (b[0], b[1])).collect())]
        {
            numbers.sort_unstable();
            numbers.dedup();
            assert_eq!(numbers.len() as i64, n, "{target:?}: the {what} numbers are all different");
        }
        assert_eq!(at_the_end(&s.line()), [5, 5, n, n, n], "{target:?}");
        assert_eq!(s.end(), Some(0));
    }
}

/// Connections on which nothing comes hold no thread: with six of them 300 are open, and each is answered whenever it asks, also when it sends several
/// requests at once, or all at the same time as the others.
#[test]
fn silent_clients_hold_no_thread() {
    for target in sockets_and_threads() {
        let s = Running::start(program("examples/http_server.vow"), target, &["0", "6"]);
        let all: Vec<TcpStream> = (0..300).map(|_| s.connect()).collect();
        for round in 0..3 {
            for (i, c) in all.iter().enumerate().skip(round).step_by(7) {
                echo(c, &mut BufReader::new(c), &format!("{round}-{i}"));
            }
            // 250 in one piece: more than a thread answers before it lets others in between.
            let c = &all[round];
            let get = "GET /hello?name=a HTTP/1.1\r\nHost: h\r\n\r\n".repeat(250);
            let mut to = c;
            to.write_all(get.as_bytes()).expect("write");
            let mut from = BufReader::new(c);
            for _ in 0..250 {
                assert_eq!(read_answer(&mut from, false).expect("answer").body, b"Hello, a\n");
            }
            for mut c in &all {
                c.write_all(b"GET / HTTP/1.1\r\nHost: h\r\n\r\n").expect("write");
            }
            for c in &all {
                assert_eq!(read_answer(&mut BufReader::new(c), false).expect("answer").status, 200, "{target:?}");
            }
        }
        // Those that go are forgotten, and the server ends when the others have gone.
        let mut stop = s.connect();
        drop(all);
        stop.write_all(b"POST /stop HTTP/1.1\r\nHost: h\r\nContent-Length: 0\r\n\r\n").expect("write");
        assert_eq!(read_answer(&mut BufReader::new(&stop), false).expect("answer").status, 200);
        drop(stop);
        assert_eq!(s.end(), Some(0), "{target:?}");
    }
}

/// What each handle of `child` is, on Linux.
fn files_of(child: &std::process::Child) -> Vec<std::path::PathBuf> {
    let all = std::fs::read_dir(format!("/proc/{}/fd", child.id())).into_iter().flatten().flatten();
    all.filter_map(|e| std::fs::read_link(e.path()).ok()).collect()
}

/// How many handles beside the standard streams every program gets that this process starts, on Linux: those that it was given
/// itself. The machines of GitHub hand on some of their own. What Rust opens is closed for others.
#[cfg(unix)]
fn handed_on() -> usize {
    let closed = |flags: &str| i64::from_str_radix(flags.trim(), 8).expect("flags") & 0o2000000 != 0;
    let given = |e: std::fs::DirEntry| {
        let number: usize = e.file_name().to_str()?.parse().ok()?;
        // Another test may close it meanwhile.
        let about = std::fs::read_to_string(e.path()).ok()?;
        (number > 2 && !closed(about.lines().find_map(|l| l.strip_prefix("flags:"))?)).then_some(())
    };
    std::fs::read_dir("/proc/self/fdinfo").map_or(0, |all| all.flatten().filter_map(given).count())
}

/// A server on several threads: all but one of them wait for clients that do not go on, and
/// the others are served; many clients at the same time get their own answers; and the end.
#[test]
fn a_server_on_several_threads() {
    // Only Linux has `taskset`.
    let one = cfg!(target_os = "linux").then_some((Target::Native, 1));
    for (target, cpus) in [(Target::Native, 4), (Target::Plain, 4)].into_iter().chain(one) {
        let mut s = Running::start(program("examples/http_server.vow"), target, &["0", "6"]);
        if cpus == 1 {
            let done = std::process::Command::new("taskset").args(["-a", "-c", "-p", "0", &s.child.id().to_string()]).output();
            assert!(done.expect("taskset").status.success());
        }
        // Half a request on five of the six threads.
        let slow: Vec<TcpStream> = (0..5)
            .map(|_| {
                let mut c = s.connect();
                c.write_all(b"GET / HTTP/1.1\r\nHo").expect("write");
                c
            })
            .collect();
        for i in 0..20 {
            let c = s.connect();
            echo(&c, &mut BufReader::new(&c), &format!("while others wait {i}"));
        }
        // They go on, and are answered.
        for mut c in slow {
            c.write_all(b"st: h\r\nConnection: close\r\n\r\n").expect("write");
            let a = read_answer(&mut BufReader::new(&c), false).expect("answer");
            assert_eq!(a.status, 200);
        }
        #[cfg(windows)]
        let before = outside::usage(&s.child).1;
        // More clients than threads, each with many requests of different lengths.
        std::thread::scope(|scope| {
            for k in 0..16 {
                let s = &s;
                scope.spawn(move || {
                    for part in 0..3 {
                        let c = s.connect();
                        let mut from = BufReader::new(&c);
                        for i in 0..25 {
                            echo(&c, &mut from, &format!("{k}-{part}-{i}-").repeat(1 + (i * 37 + k) % 90));
                        }
                    }
                });
            }
        });
        // Every connection was closed: what is open is as much as at the start, the standard
        // streams, the listener and the bell that wakes the thread that waits for all of them, and what whoever started the tests handed
        // on. On Windows threads and the system's own
        // libraries have handles, too, so it is compared with how many there were before, and 48 connections would show.
        #[cfg(windows)]
        let (open, most) = (|| outside::usage(&s.child).1, before + 20);
        #[cfg(unix)]
        let id = s.child.id();
        #[cfg(unix)]
        let most = 3 + 2 + handed_on();
        #[cfg(unix)]
        let open = || match std::fs::read_dir(format!("/proc/{id}/fd")) {
            Ok(files) => files.count(),
            // One line `fN` for each handle N, on macOS.
            Err(_) => {
                let out = std::process::Command::new("lsof").args(["-p", &id.to_string(), "-Ff"]).output().expect("lsof").stdout;
                out.split(|b| *b == b'\n').filter(|l| matches!(l, [b'f', b'0'..=b'9', ..])).count()
            }
        };
        let start = Instant::now();
        while open() > most {
            assert!(start.elapsed() < PATIENCE, "{target:?}: {} handles are open, not {most}: {:?}", open(), files_of(&s.child));
            std::thread::sleep(Duration::from_millis(5));
        }
        // A client that is there when the server is told to stop is served to its end.
        let c = s.connect();
        let mut from = BufReader::new(&c);
        echo(&c, &mut from, "before");
        let mut stop = s.connect();
        stop.write_all(b"POST /stop HTTP/1.1\r\nHost: h\r\nContent-Length: 0\r\n\r\n").expect("write");
        assert_eq!(read_answer(&mut BufReader::new(&stop), false).expect("answer").status, 200);
        echo(&c, &mut from, "after");
        drop((from, stop));
        drop(c);
        assert!(s.lines.next().is_none(), "{target:?}: it prints nothing else");
        assert_eq!(s.end(), Some(0), "{target:?}");
    }
}

/// Any number is a number of threads: more than any system can start are the most that a server has, and fewer than one are one.
/// With a chain of connections of that length, which is made before the first thread.
#[test]
fn a_server_with_any_number_of_threads() {
    let p = source(
        "a_server_with_any_number_of_threads.vow",
        r#"
import "std/http.vow";
import "std/env.vow";
import "std/task.vow";

proc answer(w: http.Waiting, q: http.Request) -> http.Step {
  http.drop_request(q);
  http.Step.stop(http.respond(w, http.text(200, "served")))
}

proc main() -> i64 {
  let ok(args) = env.args() else { error(code) => code };
  let n = text.nth(args, 0, "");
  let how = text.nth(args, 1, "");
  text.drop_list(args);
  let threads = option.or(text.parse_i64(n), 0);
  let until = Str.eq(how, "until");
  Str.drop(n);
  Str.drop(how);
  let ok(l) = net.listen(net.local(0)) else { error(code) => code };
  match net.listener_address(l) {
    ok(a) => std.print_line(http.put("listening on http://", net.show(a))),
    error(code) => io.print_i64(code),
  }
  let done = if until {
    let s = task.new();
    let done = http.serve_until(l, threads, http.limits(), s, 5000000000, answer);
    task.drop(s);
    done
  } else {
    http.serve(l, threads, http.limits(), answer)
  };
  match done {
    ok => 0,
    error(code) => code,
  }
}
"#,
    );
    for how in ["serve", "until"] {
        for threads in [i64::MIN, 0, 100_000_000, i64::MAX] {
            let mut s = Running::start(p, Target::Native, &[&threads.to_string(), how]);
            let mut c = s.connect();
            c.write_all(b"GET / HTTP/1.1\r\nHost: h\r\n\r\n").expect("write");
            let a = read_answer(&mut BufReader::new(&c), false).expect("answer");
            assert_eq!(a.status, 200, "{how} {threads}");
            drop(c);
            assert_eq!(wait(&mut s.child, PATIENCE), Some(0), "{how} {threads}");
        }
    }
}

// ----- The client -----

/// The client in the interpreter: what it prints, what it sent, against a server that sends
/// these pieces.
fn ask_in_world(events: Vec<Event>, method: &str, times: usize) -> (String, Vec<u8>) {
    ask_with(events, method, times, "")
}

/// The same with this in the place of the body, see `ask.vow`.
fn ask_with(events: Vec<Event>, method: &str, times: usize, body: &str) -> (String, Vec<u8>) {
    let (it, _) = client().interpret(|w| {
        w.add_server("127.0.0.1:81".parse().expect("address"), events);
        let mut args = vec!["ask", "127.0.0.1", "81", "1000", "10000", "60000"];
        for _ in 0..times {
            args.extend([method, "/a?b", body]);
        }
        w.set_args(&args);
    });
    let c = &it.world().connections()[0];
    assert!(c.closed);
    (String::from_utf8_lossy(it.output()).into_owned(), c.sent.clone())
}

#[test]
fn the_client_reads_right_and_wrong_answers() {
    let (_, sent) = ask_in_world(whole(b"HTTP/1.1 200 OK\r\n\r\n"), "GET", 1);
    assert_eq!(String::from_utf8_lossy(&sent), "GET /a?b HTTP/1.1\r\nhost: 127.0.0.1:81\r\nx-from: vow\r\n\r\n");
    let long = |n: usize| "x".repeat(n);
    // The answer and what the client prints of it: `error 71` is `io.malformed()`, 90
    // `io.too_long()`, 11 `io.timed_out()`.
    let cases: Vec<(String, &str)> = vec![
        ("HTTP/1.1 200 OK\r\nContent-Length: 3\r\n\r\nabc".into(), "200\nContent-Length=3\n\nabc\n"),
        ("HTTP/1.1 200 OK\r\nContent-Length: 0\r\n\r\n".into(), "200\nContent-Length=0\n\n\n"),
        ("HTTP/1.1 200\r\nContent-Length: 0\r\n\r\n".into(), "200\nContent-Length=0\n\n\n"),
        ("HTTP/1.1 200 \r\nContent-Length: 0\r\n\r\n".into(), "200\nContent-Length=0\n\n\n"),
        ("HTTP/1.0 200 OK\r\n\r\nup to the end".into(), "200\n\nup to the end\n"),
        (
            "HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n3\r\nabc\r\n1;x\r\nd\r\n0\r\nA: b\r\n\r\n".into(),
            "200\nTransfer-Encoding=chunked\n\nabcd\n",
        ),
        (
            "HTTP/1.1 100 Continue\r\n\r\nHTTP/1.1 103 Hints\r\nA: b\r\n\r\nHTTP/1.1 404 No\r\nContent-Length: 1\r\n\r\nx".into(),
            "404\nContent-Length=1\n\nx\n",
        ),
        ("HTTP/1.1 204 None\r\nContent-Length: 5\r\n\r\n".into(), "204\nContent-Length=5\n\n\n"),
        ("HTTP/1.1 304 Same\r\n\r\n".into(), "304\n\n\n"),
        ("".into(), "error 71\n"),
        ("HTTP/1.1 200 OK\r\nContent-Length: 3\r\n\r\nab".into(), "error 71\n"),
        ("HTTP/1.1 200 OK\r\nContent-Length: 3\r\nContent-Length: 4\r\n\r\nabcd".into(), "error 71\n"),
        ("HTTP/1.1 200 OK\r\nContent-Length: 3\r\nTransfer-Encoding: chunked\r\n\r\n0\r\n\r\n".into(), "error 71\n"),
        ("HTTP/1.1 200 OK\r\nTransfer-Encoding: gzip, chunked\r\n\r\n0\r\n\r\n".into(), "error 71\n"),
        ("HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n3\r\nabc\r\n".into(), "error 71\n"),
        ("HTTP/1.1 200 OK\nContent-Length: 3\n\nabc".into(), "error 71\n"),
        ("HTTP/1.1 101 Switching\r\n\r\n".into(), "error 71\n"),
        ("HTTP/1.1 20 OK\r\n\r\n".into(), "error 71\n"),
        ("HTTP/1.1 2000 OK\r\n\r\n".into(), "error 71\n"),
        ("HTTP/1.1  200 OK\r\n\r\n".into(), "error 71\n"),
        ("HTTP/2 200 OK\r\n\r\n".into(), "error 71\n"),
        ("HTTP/2.0 200 OK\r\n\r\n".into(), "error 71\n"),
        ("SSH-2.0-OpenSSH\r\n".into(), "error 71\n"),
        ("HTTP/1.1 200 OK\r\nA : b\r\n\r\n".into(), "error 71\n"),
        ("HTTP/1.1 100 C\r\n\r\n".repeat(30), "error 71\n"),
        (format!("HTTP/1.1 200 OK\r\nContent-Length: 1001\r\n\r\n{}", long(1001)), "error 90\n"),
        (format!("HTTP/1.1 200 OK\r\n\r\n{}", long(1001)), "error 90\n"),
        (format!("HTTP/1.1 200 OK\r\nA: {}\r\n\r\n", long(70_000)), "error 90\n"),
        (format!("HTTP/1.1 200 {}\r\n\r\n", long(9_000)), "error 90\n"),
    ];
    for (answer, want) in &cases {
        for size in [answer.len().max(1), 1, 5] {
            if answer.len() / size > 3000 {
                continue;
            }
            let events: Vec<Event> = answer.as_bytes().chunks(size).map(|c| Event::Data(c.to_vec())).collect();
            let (got, _) = ask_in_world(events.clone(), "GET", 1);
            assert_eq!(&got, want, "{answer:?}");
            let (got, _) = ask_with(events, "GET", 1, "pieces");
            assert_eq!(&got, want, "in pieces: {answer:?}");
        }
    }
    let data = |s: &str| Event::Data(s.as_bytes().to_vec());
    // `HEAD` has no body, whatever the fields say.
    let (got, _) = ask_in_world(vec![data("HTTP/1.1 200 OK\r\nContent-Length: 3\r\n\r\n")], "HEAD", 1);
    assert_eq!(got, "200\nContent-Length=3\n\n\n");
    // Time.
    let head = "HTTP/1.1 200 OK\r\nContent-Length: 40\r\n\r\n";
    assert_eq!(ask_in_world(vec![Event::Pause(11 * SECOND)], "GET", 1).0, "error 11\n");
    let drip = |every: i64| [vec![data(head)], (0..40).flat_map(|_| [Event::Pause(every), data("x")]).collect()].concat();
    assert_eq!(ask_in_world(drip(2 * SECOND), "GET", 1).0, "error 11\n");
    assert_eq!(ask_in_world(drip(SECOND), "GET", 1).0, format!("200\nContent-Length=40\n\n{}\n", long(40)));
    assert_eq!(ask_in_world(vec![data(head), Event::Error(104)], "GET", 1).0, "error 104\n");

    // Several requests on a connection, until the server says that it closes; an answer that
    // nobody asked for is not taken for the next one's.
    let one = "HTTP/1.1 200 OK\r\nContent-Length: 1\r\n\r\n1";
    let two = "HTTP/1.1 200 OK\r\nContent-Length: 1\r\nConnection: close\r\n\r\n2";
    let (got, sent) = ask_in_world(vec![data(one), data(two), data(one)], "GET", 3);
    assert_eq!(got, "200\nContent-Length=1\n\n1\n200\nContent-Length=1\nConnection=close\n\n2\nerror 32\n");
    assert_eq!(count(&sent, b"GET "), 2);
    let (got, _) = ask_in_world(vec![data(&(one.to_string() + one))], "GET", 2);
    assert_eq!(got, "200\nContent-Length=1\n\n1\nerror 32\n");
}

/// A client whose limits are the largest numbers takes an answer up to its end.
#[test]
fn a_client_without_limits() {
    let largest = i64::MAX.to_string();
    for answer in ["HTTP/1.1 200 OK\r\n\r\nup to the end", "HTTP/1.1 200 OK\r\nContent-Length: 13\r\n\r\nup to the end"] {
        for size in [answer.len(), 1] {
            let (it, _) = client().interpret(|w| {
                // A client that never gets on uses it up.
                w.add_server(
                    "127.0.0.1:81".parse().expect("address"),
                    answer.as_bytes().chunks(size).map(|c| Event::Data(c.to_vec())).collect(),
                );
                w.set_args(&["ask", "127.0.0.1", "81", &largest, "-1", "-1", "GET", "/", ""]);
            });
            let got = String::from_utf8_lossy(it.output()).into_owned();
            assert!(got.starts_with("200\n") && got.ends_with("\n\nup to the end\n"), "{got}");
        }
    }
}

/// A request that would not be one is not sent.
#[test]
fn the_client_sends_no_wrong_request() {
    let run = |method: &str, target: &str, body: &str| {
        let (it, _) = client().interpret(|w| {
            w.add_server("127.0.0.1:81".parse().expect("address"), whole(b"HTTP/1.1 200 OK\r\n\r\n"));
            w.set_args(&["ask", "127.0.0.1", "81", "1000", "10000", "60000", method, target, body]);
        });
        (String::from_utf8_lossy(it.output()).into_owned(), String::from_utf8_lossy(&it.world().connections()[0].sent).into_owned())
    };
    let wrong = [
        ("GET", "/a b"),
        ("GET", "/a\r\nX: y"),
        ("G T", "/"),
        ("", "/"),
        ("GET", ""),
        ("GET", "a"),
        ("GET", "/\u{e9}"),
        ("GET", "/a#b"),
        ("GET", "*"),
        ("OPTIONS", "*x"),
        ("GET", "http://h/"),
    ];
    for (method, target) in wrong {
        assert_eq!(run(method, target, ""), ("error 22\n".into(), String::new()), "{method} {target}");
    }
    // The host is said once: by the caller, or by the client.
    assert_eq!(run("GET", "/", "hosts"), ("error 22\n".into(), String::new()));
    let (got, sent) = run("GET", "/", "host");
    assert_eq!((&got[..], &sent[..]), ("200\n\n\n", "GET / HTTP/1.1\r\nHost: other:8080\r\nx-from: vow\r\n\r\n"));
    assert_eq!(run("OPTIONS", "*", "").1, "OPTIONS * HTTP/1.1\r\nhost: 127.0.0.1:81\r\nx-from: vow\r\n\r\n");
}

#[test]
fn every_operation_of_the_client_can_fail() {
    let setup = |w: &mut World| {
        w.add_file("/etc/hosts", "127.0.0.1 server\n");
        let answer =
            "HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n3\r\nabc\r\n0\r\n\r\nHTTP/1.1 404 No\r\nContent-Length: 4\r\n\r\nnone";
        w.add_server("127.0.0.1:80".parse().expect("address"), answer.as_bytes().chunks(30).map(|c| Event::Data(c.to_vec())).collect());
        w.set_args(&["ask", "server", "80", "1000", "10000", "60000", "GET", "/", ""]);
    };
    let sent = |w: &World| w.connections().iter().map(|c| c.sent.clone()).collect();
    let good = with_faults(client(), &[5, 104, 11], setup, sent, |good, failed, what| {
        assert!(failed.result != 0 || failed.output == good.output, "{what}: {failed:?}");
    });
    assert_eq!(String::from_utf8_lossy(&good.output), "200\nTransfer-Encoding=chunked\n\nabc\n");
}

/// "Broken pipe" says that a request can be sent again. The system says it for a write too, on a connection that the server has closed, and then the
/// server may have seen the beginning: that is another error.
#[test]
fn a_request_that_breaks_is_not_one_that_nobody_saw() {
    // The server takes the request and closes. Then what it said, and how much of a request went out.
    let run = |fail: Option<u64>, body: &str| {
        let (it, _) = client().interpret(|w| {
            w.add_server("127.0.0.1:81".parse().expect("address"), Vec::new());
            w.set_args(&["ask", "127.0.0.1", "81", "1000", "10000", "60000", "POST", "/", body]);
            if let Some(n) = fail {
                w.fail_at(n, 32);
            }
        });
        let sent = it.world().connections().first().map_or(0, |c| c.sent.len());
        (String::from_utf8_lossy(it.output()).into_owned(), sent)
    };
    for body in ["", "a body", "pieces"] {
        assert_eq!(run(None, body).0, "error 71\n");
        let said: Vec<(String, usize)> = (0..60).map(|n| run(Some(n), body)).collect();
        let breaks: Vec<usize> = (0..60).filter(|&n| said[n].0 == "error 104\n").collect();
        // The write and the read. Whatever fails before them is about a connection that has seen nothing.
        assert!(breaks.len() >= 2 && said[breaks[0]].1 == 0 && said[breaks[1]].1 > 0, "{body:?}: {breaks:?} {said:?}");
        assert!(said[breaks[0]..].iter().all(|(s, _)| s != "error 32\n"), "{body:?}: {said:?}");
        assert!(said[..breaks[0]].iter().any(|(s, _)| s == "error 32\n"), "{body:?}: {said:?}");
    }
}

/// The client against damaged answers: it returns, with an answer or an error, and what it
/// makes of one does not depend on how the bytes are cut.
#[test]
fn random_answers() {
    let mut rng = Rng(9);
    let mut errors = 0;
    for _ in 0..700 {
        let body: String = (0..rng.below(20)).map(|_| *rng.pick(&['a', '\r', '\n', '0'])).collect();
        let mut v = match rng.below(3) {
            0 => format!("HTTP/1.1 200 OK\r\nContent-Length: {}\r\n\r\n{body}", body.len()),
            1 => format!(
                "HTTP/1.1 100 C\r\n\r\nHTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n{:x}\r\n{body}\r\n0\r\n\r\n",
                body.len().max(1)
            ),
            _ => format!("HTTP/1.0 404\r\nA: b\r\n\r\n{body}"),
        }
        .into_bytes();
        for _ in 0..rng.below(3) {
            let at = rng.below(v.len());
            match rng.below(3) {
                0 => drop(v.remove(at)),
                1 => v.insert(at, *rng.pick(b"\r\n :;0a\0")),
                _ => v[at] = *rng.pick(b"\r\n :;0a\0"),
            }
        }
        let (first, _) = ask_in_world(whole(&v), "GET", 1);
        let (second, _) = ask_in_world(some_pieces(&mut rng, &v), "GET", 1);
        assert_eq!(first, second, "{:?}", String::from_utf8_lossy(&v));
        let (pieces, _) = ask_with(some_pieces(&mut rng, &v), "GET", 1, "pieces");
        assert_eq!(first, pieces, "in pieces: {:?}", String::from_utf8_lossy(&v));
        errors += first.starts_with("error") as i32;
    }
    assert!((100..600).contains(&errors), "{errors} errors");
}

/// The client against a server of this test, with a long body both ways.
#[test]
fn long_bodies_over_a_real_connection() {
    let listener = TcpListener::bind("127.0.0.1:0").expect("bind");
    let port = listener.local_addr().expect("address").port().to_string();
    let dir = Dir::new("long");
    // The body is on the command line, where Windows has room for 32 KiB. That is still several pieces.
    let body = "0123456789abcdef".repeat(if cfg!(windows) { 1900 } else { 6000 });
    for target in sockets() {
        std::thread::scope(|scope| {
            scope.spawn(|| {
                let (c, _) = listener.accept().expect("accept");
                let mut from = BufReader::new(&c);
                let mut line = String::new();
                let mut length = 0;
                while line != "\r\n" {
                    line.clear();
                    from.read_line(&mut line).expect("line");
                    if let Some(n) = line.strip_prefix("content-length: ") {
                        length = n.trim_end().parse().expect("length");
                    }
                }
                let mut v = vec![0; length];
                from.read_exact(&mut v).expect("body");
                (&c).write_all(b"HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n").expect("write");
                for piece in v.chunks(7001) {
                    (&c).write_all(format!("{:X}\r\n", piece.len()).as_bytes()).expect("write");
                    (&c).write_all(piece).expect("write");
                    (&c).write_all(b"\r\n").expect("write");
                }
                (&c).write_all(b"0\r\n\r\n").expect("write");
            });
            let ran = client().run(target, &["127.0.0.1", &port, "10000000", "5000", "20000", "POST", "/", &body], b"", &dir.0);
            assert_eq!(ran.status, Some(0));
            assert_eq!(ran.text(), format!("200\nTransfer-Encoding=chunked\n\n{body}\n"));
        });
    }
}

/// What the client does when nobody is there.
#[test]
fn no_server() {
    let listener = TcpListener::bind("127.0.0.1:0").expect("bind");
    let port = listener.local_addr().expect("address").port().to_string();
    drop(listener);
    let dir = Dir::new("none");
    for target in TARGETS.into_iter().chain([Target::Loaded]).chain(hosts_of_two()) {
        let ran = client().run(target, &["127.0.0.1", &port, "10", "1000", "1000", "GET", "/", ""], b"", &dir.0);
        // A module without threads has no sockets, as nothing in it can wait: `io.unsupported()`.
        assert_eq!(ran.text(), if target == Target::Wasm { "error 38\n" } else { "error 111\n" });
    }
}
