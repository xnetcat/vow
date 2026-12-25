//! What `vow` gets from the network, which it does only when it is told to: a program for `vow run URL` and `vow check URL`, and the
//! newest release for `vow update`. `curl` or `wget` does it, as for `install.sh`.

use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

use vow_kernel::sha256;

use super::test::scratch;
use super::Failure;

/// The largest program.
const MAX_PROGRAM: u64 = 16 << 20;
const DIGEST: &str = "sha256=";

pub(super) fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

/// Gets what is at `url` into the new file `to`. With `safe` only over HTTPS, also where it leads on.
pub(super) fn download(url: &str, to: &Path, safe: bool, most: u64) -> Result<Vec<u8>, String> {
    let start = |name: &str, args: &[&str]| {
        let all = args.iter().map(AsRef::as_ref).chain([to.as_os_str(), "--".as_ref(), url.as_ref()]);
        Command::new(name).args(all).stdin(Stdio::null()).output()
    };
    let curl = ["-fsSL", "--connect-timeout", "20", "--max-redirs", "5"];
    let limit = most.to_string();
    let curl = [&curl[..], &["--max-filesize", &limit], if safe { &["--proto", "=https"] } else { &["--proto", "=http,https"] }, &["-o"]];
    let done = match start("curl", &curl.concat()) {
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
            let wget = [&["-q", "--timeout=20", "--max-redirect=5"][..], if safe { &["--https-only"] } else { &[] }, &["-O"]];
            start("wget", &wget.concat())
        }
        done => done,
    };
    let done = done.map_err(|e| match e.kind() {
        std::io::ErrorKind::NotFound => "needs `curl` or `wget`".into(),
        _ => format!("cannot start the download: {e}"),
    })?;
    if !done.status.success() {
        let why = String::from_utf8_lossy(&done.stderr);
        let why = why.trim().lines().last().unwrap_or_default();
        return Err(format!("cannot download {url}{}{why}", if why.is_empty() { "" } else { ": " }));
    }
    let size = std::fs::metadata(to).map_err(|e| format!("cannot download {url}: {e}"))?.len();
    if size > most {
        return Err(format!("{url} has {size} bytes, and {most} are the most"));
    }
    std::fs::read(to).map_err(|e| format!("cannot read what came from {url}: {e}"))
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

/// What `url` says: the address, the digest that the program must have, and the name for its file.
fn parts(url: &str) -> Result<(&str, Option<String>, &str), String> {
    if url.contains(|c: char| c.is_whitespace() || c.is_control()) {
        return Err("the address has a space in it".into());
    }
    let here = ["localhost", "127.0.0.1", "[::1]"].contains(&host(url));
    if !url.starts_with("https://") && !here {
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
    let path = address.split('?').next().unwrap_or_default();
    let name = path.rsplit('/').next().unwrap_or_default();
    let plain = name.len() > 4 && name.ends_with(".vow") && !name.starts_with(['.', '-']);
    let plain = plain && name.bytes().all(|b| b.is_ascii_alphanumeric() || b"._-".contains(&b));
    Ok((address, digest, if plain { name } else { "program.vow" }))
}

/// A program from the network.
pub struct Program {
    /// Where it is while this value is there.
    pub path: PathBuf,
    pub digest: String,
    _dir: super::test::Scratch,
}

/// Gets the program at `url`. It has a directory of its own, so an `import` of another file finds none.
pub fn program(url: &str) -> Result<Program, String> {
    let (address, wanted, name) = parts(url)?;
    let dir = scratch().map_err(|e| match e {
        Failure::Io(e) | Failure::Usage(e) | Failure::Rejected(e) => e,
    })?;
    let path = dir.path().join(name);
    let bytes = download(address, &path, address.starts_with("https://"), MAX_PROGRAM)?;
    let digest = hex(&sha256(&bytes));
    if let Some(w) = wanted.filter(|w| *w != digest) {
        return Err(format!("{address} has the SHA-256 {digest}, not {w}"));
    }
    Ok(Program { path, digest, _dir: dir })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn addresses() {
        let digest = "ab".repeat(32);
        let with = format!("https://example.org/a/b.vow?x=/c#sha256={}", digest.to_uppercase());
        assert_eq!(parts(&with), Ok(("https://example.org/a/b.vow?x=/c", Some(digest.clone()), "b.vow")));
        for (url, name) in [
            ("https://example.org", "program.vow"),
            ("https://example.org/", "program.vow"),
            ("https://example.org/..vow", "program.vow"),
            ("https://example.org/-x.vow", "program.vow"),
            ("https://example.org/%2e%2e%2fx.vow", "program.vow"),
            ("http://localhost:80/x.vow", "x.vow"),
            ("http://127.0.0.1/x.vow", "x.vow"),
            ("http://[::1]:1/x.vow", "x.vow"),
        ] {
            assert_eq!(parts(url).map(|p| p.2), Ok(name), "{url}");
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
}
