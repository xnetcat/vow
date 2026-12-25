//! `vow update`: puts the newest release in the place of the `vow` that runs. What `install.sh` does the first time.

use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

use vow_kernel::sha256;

use super::remote::{download, hex};
use super::test::scratch;
use super::Failure;
use crate::say;

const RELEASE: &str = "https://github.com/xnetcat/vow/releases/latest/download";
/// Where the archive and SHA256SUMS are instead, as for `install.sh`.
const BASE_VAR: &str = "VOW_BASE_URL";
const SOURCE: &str = "build from source: https://github.com/xnetcat/vow";
/// The largest archive.
const MAX_ARCHIVE: u64 = 256 << 20;

/// The release for this system.
fn triple() -> Option<&'static str> {
    match (std::env::consts::OS, std::env::consts::ARCH) {
        ("linux", "x86_64") => Some("x86_64-unknown-linux-musl"),
        ("linux", "aarch64") => Some("aarch64-unknown-linux-musl"),
        ("macos", "aarch64") => Some("aarch64-apple-darwin"),
        ("macos", "x86_64") => Some("x86_64-apple-darwin"),
        _ => None,
    }
}

/// The digest of `archive` in the text of SHA256SUMS.
fn digest_in(sums: &str, archive: &str) -> Option<String> {
    let of = |line: &str| {
        let (digest, name) = line.split_once([' ', '\t'])?;
        (name.trim().trim_start_matches('*') == archive).then(|| digest.to_ascii_lowercase())
    };
    sums.lines().find_map(of).filter(|d| d.len() == 64 && d.bytes().all(|b| b.is_ascii_hexdigit()))
}

/// The numbers of `1.2.3`, and whether it is a release: `1.2.3-dev` comes before `1.2.3`.
fn version(text: &str) -> Option<([u64; 3], bool)> {
    let text = text.split('+').next()?;
    let (numbers, release) = text.split_once('-').map_or((text, true), |(n, _)| (n, false));
    let mut parts = numbers.split('.').map(|p| p.parse().ok());
    let all = [parts.next()??, parts.next()??, parts.next()??];
    parts.next().is_none().then_some((all, release))
}

/// Why the executable at `exe` is not one to replace.
fn not_ours(exe: &Path) -> Option<String> {
    let dir = exe.parent()?;
    // Cargo's lock is there in every version. What else it puts beside an executable has changed.
    if dir.join(".cargo-lock").is_file() || (dir.join("deps").is_dir() && dir.join(".fingerprint").is_dir()) {
        return Some(format!("{} was built by cargo in a clone: pull and build there", exe.display()));
    }
    if dir.parent().is_some_and(|d| d.join(".crates.toml").is_file()) {
        return Some(format!("{} was installed by cargo: `cargo install` replaces it", exe.display()));
    }
    None
}

/// Removes the file unless it was moved to its place.
struct Staged(PathBuf);

impl Drop for Staged {
    fn drop(&mut self) {
        let _ = std::fs::remove_file(&self.0);
    }
}

fn io(what: impl Into<String>) -> Failure {
    Failure::Io(what.into())
}

pub fn update(argv: &[String]) -> Result<u8, Failure> {
    let only_check = match argv {
        [] => false,
        [a] if a == "--check" => true,
        [a, ..] if a.starts_with('-') && a != "--check" => return Err(Failure::Usage(format!("unknown option `{a}`"))),
        _ => return Err(Failure::Usage("`vow update` takes only `--check`".into())),
    };
    let exe = std::env::current_exe().and_then(|e| e.canonicalize()).map_err(|e| io(format!("cannot find this executable: {e}")))?;
    if let Some(why) = not_ours(&exe).filter(|_| !only_check) {
        return Err(io(why));
    }
    let target = triple().ok_or_else(|| io(format!("there is no release for this system; {SOURCE}")))?;
    let archive = format!("vow-{target}.tar.gz");
    let other = std::env::var(BASE_VAR).ok().filter(|b| !b.is_empty());
    let (base, safe) = other.map_or((RELEASE.to_string(), true), |b| (b, false));
    let work = scratch()?;
    let get = |name: &str, most| download(&format!("{base}/{name}"), &work.path().join(name), safe, most).map_err(io);

    let sums = get("SHA256SUMS", 1 << 20)?;
    let wanted = digest_in(&String::from_utf8_lossy(&sums), &archive);
    let wanted = wanted.ok_or_else(|| io(format!("the newest release has no {archive}; {SOURCE}")))?;
    let digest = hex(&sha256(&get(&archive, MAX_ARCHIVE)?));
    if digest != wanted {
        return Err(io(format!("the checksum of {archive} is {digest}, not {wanted}; nothing was changed")));
    }
    let new = work.path().join("vow");
    let tar = Command::new("tar").arg("-xzf").arg(work.path().join(&archive)).arg("-C").arg(work.path()).arg("vow").output();
    let tar = tar.map_err(|e| io(format!("cannot start `tar`: {e}")))?;
    if !tar.status.success() || !std::fs::symlink_metadata(&new).is_ok_and(|m| m.is_file()) {
        return Err(io(format!("{archive} does not hold the file `vow`; nothing was changed")));
    }

    // Beside the old one, so that putting it in its place is one step, and because programs may not start in the directory for
    // temporary files.
    let staged = if only_check {
        std::fs::set_permissions(&new, std::fs::Permissions::from_mode(0o755)).map_err(|e| io(format!("cannot start the new vow: {e}")))?;
        Staged(new)
    } else {
        let dir = exe.parent().unwrap_or(Path::new("/"));
        let staged = Staged(dir.join(format!(".vow.{}.new", std::process::id())));
        let copied = std::fs::read(&new).and_then(|b| crate::files::write_file(&staged.0, &b, 0o755));
        copied.map_err(|e| io(format!("cannot write to {}: {e}; whatever installed vow there can replace it", dir.display())))?;
        staged
    };
    let said = Command::new(&staged.0).arg("--version").stdin(Stdio::null()).output();
    let said = said.ok().filter(|o| o.status.success()).map(|o| String::from_utf8_lossy(&o.stdout).trim().to_string());
    let newest = said.as_deref().and_then(|s| s.strip_prefix("vow ")).and_then(|v| Some((v, version(v)?)));
    let Some((newest, number)) = newest else { return Err(io("the newest release does not run on this system; nothing was changed")) };
    let own = env!("CARGO_PKG_VERSION");
    match version(own).map(|o| o.cmp(&number)) {
        Some(std::cmp::Ordering::Equal) => say!("vow {own} is the newest release"),
        Some(std::cmp::Ordering::Greater) => say!("this is vow {own}, and the newest release is {newest}"),
        _ if only_check => {
            say!("vow {newest} is there, and this is {own}; `vow update` installs it");
            return Ok(1);
        }
        _ => {
            std::fs::rename(&staged.0, &exe).map_err(|e| io(format!("cannot replace {}: {e}", exe.display())))?;
            say!("{}: vow {newest} in the place of {own}", exe.display());
        }
    }
    Ok(0)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn versions_have_an_order() {
        let all = ["0.1.0-dev", "0.1.0", "0.1.1", "0.2.0-a", "0.2.0", "0.10.0", "1.0.0"].map(|v| version(v).expect(v));
        assert!(all.windows(2).all(|w| w[0] < w[1]));
        assert_eq!(version("1.2.3+x"), version("1.2.3"));
        assert!(["", "1", "1.2", "1.2.3.4", "1.x.3", "v1.2.3"].iter().all(|v| version(v).is_none()));
    }

    #[test]
    fn the_sum_of_a_file() {
        let (a, b) = ("aa".repeat(32), "BB".repeat(32));
        let sums = format!("{a}  vow-x.tar.gz\n{b} *vow-y.tar.gz\nshort  vow-z.tar.gz\n");
        assert_eq!(digest_in(&sums, "vow-x.tar.gz"), Some(a));
        assert_eq!(digest_in(&sums, "vow-y.tar.gz"), Some(b.to_lowercase()));
        assert_eq!(digest_in(&sums, "vow-z.tar.gz"), None);
        assert_eq!(digest_in(&sums, "x.tar.gz"), None);
    }
}
