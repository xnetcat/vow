//! What `vow` gets from the network, which it does only when it is told to: a program for `vow run URL` and `vow check URL`, and the
//! newest release for `vow update`. `curl` does it. (`wget` has no option that keeps one download on https.)

use std::io::Read;
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

use vow_kernel::sha256;

/// The largest program.
const MAX_PROGRAM: u64 = 16 << 20;
/// How long a program may take.
const PROGRAM_TIME: Duration = Duration::from_secs(120);
/// How often an address may lead to another one.
const MAX_LEADS: usize = 5;
const DIGEST: &str = "sha256=";

pub(super) fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

/// Whether `url` is on this machine.
fn here(url: &str) -> bool {
    ["localhost", "127.0.0.1", "[::1]"].contains(&host(url))
}

/// Whether the address `from` may lead to `to`: to HTTPS always, and to HTTP only from there, on the same host.
fn may_lead(from: &str, to: &str) -> bool {
    to.starts_with("https://")
        || (to.starts_with("http://")
            && from.starts_with("http://")
            && !host(to).is_empty()
            && (host(to) == host(from) || (here(to) && here(from))))
}

/// What is at `url`: at most `most` bytes, and in at most `time`, wherever it leads.
pub(super) fn download(url: &str, most: u64, time: Duration) -> Result<Vec<u8>, String> {
    let end = Instant::now() + time;
    let mut at = url.to_string();
    for _ in 0..=MAX_LEADS {
        let left = end.saturating_duration_since(Instant::now()).as_secs().max(1);
        let (body, status, next) = one(&at, most, left).map_err(|why| format!("cannot download {url}: {why}"))?;
        if next.is_empty() {
            return if status == "200" { Ok(body) } else { Err(format!("cannot download {url}: the answer is {status}")) };
        }
        if !may_lead(&at, &next) {
            return Err(format!("cannot download {url}: it leads to {next}, which is not https://"));
        }
        at = next;
    }
    Err(format!("cannot download {url}: it leads on more than {MAX_LEADS} times"))
}

/// The answer at `url` itself: what it holds, its status, and the address that it leads to, if there is one.
fn one(url: &str, most: u64, seconds: u64) -> Result<(Vec<u8>, String, String), String> {
    let (seconds, limit) = (seconds.to_string(), most.to_string());
    let scheme = if url.starts_with("https://") { "=https" } else { "=http" };
    // Behind the bytes comes a line of its own. `-q`: a file of the user could let it follow by itself. `-g`: brackets in an address
    // stand for themselves.
    let mut child = Command::new("curl")
        .args([
            "-q",
            "-gfsS",
            "--proto",
            scheme,
            "--connect-timeout",
            "20",
            "--max-time",
            &seconds,
            "--speed-limit",
            "1000",
            "--speed-time",
            "30",
        ])
        .args(["--max-filesize", &limit, "-w", "\n%{http_code} %{redirect_url}", "--", url])
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| match e.kind() {
            std::io::ErrorKind::NotFound => "this needs `curl`, which is not installed".to_string(),
            _ => format!("cannot start `curl`: {e}"),
        })?;
    // The last line is short, and curl knows the size only when the answer says it.
    let mut all = Vec::new();
    let read = child.stdout.take().map(|out| out.take(most + 4096).read_to_end(&mut all));
    let too_much = || format!("it has more than {most} bytes, which are the most");
    if all.len() as u64 >= most + 4096 {
        let _ = child.kill();
        let _ = child.wait();
        return Err(too_much());
    }
    let done = child.wait_with_output().map_err(|e| e.to_string())?;
    if !done.status.success() {
        let why = String::from_utf8_lossy(&done.stderr);
        let why = why.trim().lines().last().unwrap_or("`curl` failed").to_string();
        return Err(if done.status.code() == Some(63) { too_much() } else { why });
    }
    read.transpose().map_err(|e| e.to_string())?;
    let line = all.iter().rposition(|b| *b == b'\n').ok_or("`curl` says nothing about the answer")?;
    let last = String::from_utf8_lossy(&all[line + 1..]).into_owned();
    let (status, next) = last.split_once(' ').ok_or("`curl` says nothing about the answer")?;
    all.truncate(line);
    if all.len() as u64 > most {
        return Err(too_much());
    }
    Ok((all, status.to_string(), next.to_string()))
}

/// Whether the command line means a place in the network with `file`.
pub fn is_url(file: &str) -> bool {
    file.starts_with("https://") || file.starts_with("http://")
}

/// The host in `url`.
fn host(url: &str) -> &str {
    let rest = url.split_once("://").map_or("", |(_, r)| r);
    let host = rest.split(['/', '?', '#']).next().unwrap_or_default();
    // Not `localhost:x@example.org`.
    if host.contains('@') {
        return "";
    }
    if let Some(end) = host.find(']') {
        return &host[..=end];
    }
    host.split(':').next().unwrap_or_default()
}

/// What `url` says: the address, and the digest that the program must have.
fn parts(url: &str) -> Result<(&str, Option<String>), String> {
    if url.contains(|c: char| c.is_whitespace() || c.is_control()) {
        return Err("the address has a space in it".into());
    }
    if !url.starts_with("https://") && !here(url) {
        return Err("a program comes over https://, or from this machine: anybody on the way could change it otherwise".into());
    }
    let (address, digest) = match url.split_once('#') {
        None => (url, None),
        Some((address, wanted)) => {
            let digest = wanted.strip_prefix(DIGEST).map(str::to_ascii_lowercase);
            let digest = digest.filter(|d| d.len() == 64 && d.bytes().all(|b| b.is_ascii_hexdigit()));
            (address, Some(digest.ok_or("what follows `#` is `sha256=` and 64 hexadecimal digits, or nothing")?))
        }
    };
    Ok((address, digest))
}

/// A program from the network. It is never a file: nobody can put another one in its place, and it is beside none that it could import.
pub struct Program {
    /// Where it is from, without the digest.
    pub address: String,
    pub text: Vec<u8>,
    pub digest: String,
}

/// Gets the program at `url`.
pub fn program(url: &str) -> Result<Program, String> {
    let (address, wanted) = parts(url)?;
    let text = download(address, MAX_PROGRAM, PROGRAM_TIME)?;
    let digest = hex(&sha256(&text));
    if let Some(w) = wanted.filter(|w| *w != digest) {
        return Err(format!("{address} has the SHA-256 {digest}, not {w}"));
    }
    Ok(Program { address: address.to_string(), text, digest })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn addresses() {
        let digest = "ab".repeat(32);
        let with = format!("https://example.org/a/b.vow?x=/c#sha256={}", digest.to_uppercase());
        assert_eq!(parts(&with), Ok(("https://example.org/a/b.vow?x=/c", Some(digest.clone()))));
        for url in ["https://example.org", "http://localhost:80/x.vow", "http://127.0.0.1/x.vow", "http://[::1]:1/x.vow"] {
            assert_eq!(parts(url), Ok((url, None)));
        }
        for bad in [
            "http://example.org/x.vow".to_string(),
            "http://localhost@example.org/x.vow".into(),
            "http://localhost:80@example.org/x.vow".into(),
            "http://localhost.example.org/x.vow".into(),
            "https://example.org/a b.vow".into(),
            "https://example.org/x.vow#".into(),
            "https://example.org/x.vow#sha256=".into(),
            "https://example.org/x.vow#sha256=zz".into(),
            format!("https://example.org/x.vow#md5={digest}"),
        ] {
            assert!(parts(&bad).is_err(), "{bad}");
        }
    }
    #[test]
    fn where_an_address_may_lead() {
        for (from, to) in [
            ("https://a.org/x", "https://b.org/y"),
            ("http://localhost:1/x", "https://b.org/y"),
            ("http://localhost:1/x", "http://127.0.0.1:2/y"),
            ("http://mirror.org/x", "http://mirror.org/y"),
        ] {
            assert!(may_lead(from, to), "{from} {to}");
        }
        for (from, to) in [
            ("https://a.org/x", "http://a.org/x"),
            ("https://a.org/x", "http://localhost/x"),
            ("http://localhost:1/x", "http://a.org/y"),
            ("http://localhost:1/x", "http://localhost@a.org/y"),
            ("http://mirror.org/x", "http://localhost/y"),
            ("http://a@b.org/x", "http://c@d.org/x"),
            ("http://localhost/x", "file:///etc/passwd"),
            ("http://localhost/x", "ftp://localhost/x"),
        ] {
            assert!(!may_lead(from, to), "{from} {to}");
        }
    }
}
