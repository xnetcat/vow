//! `vow update`: puts the newest release in the place of the `vow` that runs. What `install.sh` does the first time.

use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

use vow_kernel::sha256;

use super::remote::{download, hex};
use super::test::{scratch, sweep_scratch};
use super::Failure;
use crate::files::{mode_of, set_mode, with_mode};
use crate::host::has_ended;
use crate::say;

const RELEASE: &str = "https://github.com/xnetcat/vow/releases/latest/download";
/// Where the archive and SHA256SUMS are instead, as for `install.sh`.
const BASE_VAR: &str = "VOW_BASE_URL";
const SOURCE: &str = "build from source: https://github.com/xnetcat/vow";
/// The largest archive.
const MAX_ARCHIVE: u64 = 256 << 20;
/// The program in the archive.
const PROGRAM: &str = if cfg!(windows) { "vow.exe" } else { "vow" };
/// How long a file may take to come.
const DOWNLOAD_TIME: Duration = Duration::from_secs(15 * 60);
/// How long the new `vow` may take to say its version.
const START_TIME: Duration = Duration::from_secs(10);

/// The release for this system.
fn triple() -> Option<&'static str> {
    match (std::env::consts::OS, std::env::consts::ARCH) {
        ("linux", "x86_64") => Some("x86_64-unknown-linux-musl"),
        ("linux", "aarch64") => Some("aarch64-unknown-linux-musl"),
        ("macos", "aarch64") => Some("aarch64-apple-darwin"),
        ("macos", "x86_64") => Some("x86_64-apple-darwin"),
        ("windows", "x86_64") => Some("x86_64-pc-windows-msvc"),
        _ => None,
    }
}

/// The digest of `archive` in the text of SHA256SUMS. One that has two lines there has none: it is not clear which counts.
fn digest_in(sums: &str, archive: &str) -> Result<String, String> {
    let of = |line: &str| {
        let (digest, name) = line.split_once([' ', '\t'])?;
        (name.trim().trim_start_matches('*') == archive).then(|| digest.to_ascii_lowercase())
    };
    let mut found = sums.lines().filter_map(of);
    let digest = found.next().filter(|d| d.len() == 64 && d.bytes().all(|b| b.is_ascii_hexdigit()));
    let digest = digest.ok_or_else(|| format!("the newest release has no {archive}"))?;
    found.next().map_or(Ok(digest), |_| Err(format!("SHA256SUMS of the newest release names {archive} more than once")))
}

/// The numbers of `1.2.3`, and whether it is a release: `1.2.3-dev` comes before `1.2.3`.
fn version(text: &str) -> Option<([u64; 3], bool)> {
    let text = text.split('+').next()?;
    let (numbers, release) = text.split_once('-').map_or((text, true), |(n, _)| (n, false));
    let mut parts = numbers.split('.').map(|p| p.parse().ok());
    let all = [parts.next()??, parts.next()??, parts.next()??];
    parts.next().is_none().then_some((all, release))
}

/// The program `name` that a shell would start.
#[cfg(unix)]
fn in_path(name: &str) -> Option<PathBuf> {
    use std::os::unix::fs::MetadataExt;
    let starts = |p: &PathBuf| p.metadata().is_ok_and(|m| m.is_file() && m.mode() & 0o111 != 0);
    std::env::split_paths(&std::env::var_os("PATH")?).map(|d| d.join(name)).find(starts)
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
    let parts: Vec<_> = exe.components().map(|c| c.as_os_str().to_string_lossy().into_owned()).collect();
    if let Some(i) = parts.iter().position(|p| p == "Cellar") {
        let formula = parts.get(i + 1).map_or("vow", |f| f);
        return Some(format!("{} was installed by Homebrew: `brew upgrade {formula}` replaces it", exe.display()));
    }
    for (store, manager) in [("/nix/store", "Nix"), ("/gnu/store", "Guix"), ("/snap", "snap")] {
        if exe.starts_with(store) {
            return Some(format!("{} was installed by {manager}, which replaces it", exe.display()));
        }
    }
    owned_by_package(exe)
}

/// Windows has no packages that own single files.
#[cfg(windows)]
fn owned_by_package(_exe: &Path) -> Option<String> {
    None
}

/// The package of the system that has `exe`, as the reason not to replace it.
#[cfg(unix)]
fn owned_by_package(exe: &Path) -> Option<String> {
    // These say with status 0 that a package has the file, and with another one that none has. One that is there and says nothing leaves it open.
    for (ask, args) in [("dpkg-query", &["-S"][..]), ("rpm", &["-qf"]), ("pacman", &["-Qoq"]), ("apk", &["info", "--who-owns"])] {
        let Some(asked) = in_path(ask) else { continue };
        let manager = ask.trim_end_matches("-query");
        let no_answer = match Command::new(&asked).args(args).arg(exe).stdin(Stdio::null()).output() {
            Ok(o) if o.status.success() => {
                return Some(format!("{} belongs to a package of the system (`{manager}`), which replaces it", exe.display()));
            }
            Ok(o) if o.status.code().is_some() => continue,
            Ok(o) => o.status.to_string(),
            Err(e) => e.to_string(),
        };
        return Some(format!("{} may belong to a package of the system: {} did not answer ({no_answer})", exe.display(), asked.display()));
    }
    None
}

/// Whether what `m` is about belongs to this user.
#[cfg(unix)]
pub(super) fn is_own(m: &std::fs::Metadata) -> bool {
    use std::os::unix::fs::MetadataExt;
    // Who this is, says a file that it has just made: there is no call for it in the library of Rust.
    static USER: std::sync::OnceLock<Option<u32>> = std::sync::OnceLock::new();
    let user = USER.get_or_init(|| scratch().ok().and_then(|s| s.path().metadata().ok()).map(|m| m.uid()));
    *user == Some(m.uid())
}

/// Each user has a directory for temporary files, and the system lets nobody remove what is somebody else's.
#[cfg(windows)]
pub(super) fn is_own(_m: &std::fs::Metadata) -> bool {
    true
}

/// The name of the new executable until it takes its place.
fn staged_name(pid: u32) -> String {
    format!(".vow.{pid}.new{}", std::env::consts::EXE_SUFFIX)
}

/// The name that the old executable gets on Windows, which does not remove a program that runs. The next update does.
fn old_name(pid: u32) -> String {
    format!(".vow.{pid}.old")
}

/// Removes what updates left beside `exe` that were killed.
fn sweep_staged(dir: &Path) {
    for entry in std::fs::read_dir(dir).into_iter().flatten().flatten() {
        let name = entry.file_name();
        let pid = name.to_str().and_then(|n| n.strip_prefix(".vow.")?.split('.').next()?.parse::<u32>().ok());
        let gone = pid.is_some_and(|p| [staged_name(p), old_name(p)].iter().any(|n| name == **n) && has_ended(p));
        if gone && entry.path().symlink_metadata().is_ok_and(|m| m.is_file() && is_own(&m)) {
            let _ = std::fs::remove_file(entry.path());
        }
    }
}

/// Puts `bytes` as a new executable into `dir`.
fn stage(dir: &Path, bytes: &[u8], mode: u32) -> std::io::Result<Staged> {
    let path = dir.join(staged_name(std::process::id()));
    let mut options = std::fs::OpenOptions::new();
    options.write(true).create_new(true);
    let mut file = with_mode(&mut options, mode).open(&path)?;
    let staged = Staged(path);
    file.write_all(bytes)?;
    set_mode(&staged.0, mode)?;
    file.sync_all()?;
    // Closed here, before anything is started: a file that is open for writing does not run.
    Ok(staged)
}

/// What the executable `exe` says to `--version`, if it runs. An error is that it may not start where it is. Its words go into a file in `work`, for a pipe could stay open behind it.
fn version_of(exe: &Path, work: &Path) -> std::io::Result<Option<String>> {
    let said = work.join("version");
    let out = std::fs::File::create(&said)?;
    let mut child = match Command::new(exe).arg("--version").stdin(Stdio::null()).stdout(out).stderr(Stdio::null()).spawn() {
        Err(e) if e.kind() != std::io::ErrorKind::PermissionDenied => return Ok(None),
        started => started?,
    };
    let end = Instant::now() + START_TIME;
    let status = loop {
        match child.try_wait()? {
            Some(status) => break status,
            None if Instant::now() > end => {
                child.kill()?;
                child.wait()?;
                return Ok(None);
            }
            None => std::thread::sleep(Duration::from_millis(10)),
        }
    };
    let text = std::fs::read(&said)?;
    Ok(status.success().then(|| String::from_utf8_lossy(&text[..text.len().min(200)]).trim().to_string()))
}

/// Puts `new` in the place of `exe`, which runs.
#[cfg(unix)]
fn replace(new: &Path, exe: &Path) -> std::io::Result<()> {
    use std::os::unix::fs::MetadataExt;
    if let Ok(old) = exe.metadata() {
        // Only the system's administrator can give a file to somebody else, and then it stays with who had it.
        let _ = std::os::unix::fs::chown(new, Some(old.uid()), Some(old.gid()));
    }
    std::fs::rename(new, exe)
}

/// The same where nothing can be put in the place of a program that runs, though it can get another name.
#[cfg(windows)]
fn replace(new: &Path, exe: &Path) -> std::io::Result<()> {
    let old = exe.with_file_name(old_name(std::process::id()));
    std::fs::rename(exe, &old)?;
    std::fs::rename(new, exe).inspect_err(|_| {
        let _ = std::fs::rename(&old, exe);
    })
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
    let exe = std::env::current_exe().and_then(crate::disk::canonicalize).map_err(|e| io(format!("cannot find this executable: {e}")))?;
    let managed = not_ours(&exe);
    if let Some(why) = managed.as_ref().filter(|_| !only_check) {
        return Err(io(why));
    }
    let dir = exe.parent().unwrap_or(Path::new("/"));
    sweep_scratch();
    sweep_staged(dir);
    let target = triple().ok_or_else(|| io(format!("there is no release for this system; {SOURCE}")))?;
    let archive = format!("vow-{target}.tar.gz");
    let other = std::env::var(BASE_VAR).ok().filter(|b| !b.is_empty());
    let base = other.unwrap_or_else(|| RELEASE.to_string());
    let work = scratch()?;
    let get = |name: &str, most| download(&format!("{base}/{name}"), most, DOWNLOAD_TIME).map_err(io);

    let sums = get("SHA256SUMS", 1 << 20)?;
    let wanted = digest_in(&String::from_utf8_lossy(&sums), &archive);
    let wanted = wanted.map_err(|e| io(format!("{e}; {SOURCE}")))?;
    let bytes = get(&archive, MAX_ARCHIVE)?;
    let digest = hex(&sha256(&bytes));
    if digest != wanted {
        return Err(io(format!("the checksum of {archive} is {digest}, not {wanted}; nothing was changed")));
    }
    let new = work.path().join(PROGRAM);
    std::fs::write(work.path().join(&archive), &bytes).map_err(|e| io(format!("cannot write to {}: {e}", work.path().display())))?;
    // By its name alone: some take what stands before a `:` in a path for another machine.
    let tar = Command::new("tar").args(["-xzf", &archive, PROGRAM]).current_dir(work.path()).output();
    let tar = tar.map_err(|e| io(format!("cannot start `tar`: {e}")))?;
    if !tar.status.success() || !std::fs::symlink_metadata(&new).is_ok_and(|m| m.is_file()) {
        return Err(io(format!("{archive} does not hold the file `{PROGRAM}`; nothing was changed")));
    }

    // Beside the old one, so that putting it in its place is one step, and because programs may not start in the directory for
    // temporary files. Only to look, that is the first choice, for the other may be read-only.
    let bytes = std::fs::read(&new).map_err(|e| io(format!("cannot read what came: {e}")))?;
    let mode = mode_of(&exe).map_err(|e| io(format!("cannot read {}: {e}", exe.display())))?;
    let places: &[&Path] = if only_check { &[work.path(), dir] } else { &[dir] };
    let mut found = None;
    for (i, place) in places.iter().enumerate() {
        let last = i + 1 == places.len();
        // Without the bits that give a program the rights of its owner.
        let started = stage(place, &bytes, mode & 0o777).and_then(|s| version_of(&s.0, work.path()).map(|v| (s, v)));
        match started {
            Ok((staged, version)) => {
                found = Some((staged, version));
                break;
            }
            Err(e) if e.kind() == std::io::ErrorKind::PermissionDenied && !last => {}
            Err(e) if only_check => return Err(io(format!("cannot start the new vow: {e}"))),
            Err(e) => {
                let dir = place.display();
                return Err(io(format!(
                    "cannot start a new vow in {dir}: {e}; whatever installed vow there can replace it; nothing was changed"
                )));
            }
        }
    }
    let Some((staged, said)) = found else { return Err(io("the new vow does not start")) };
    let newest = said.as_deref().and_then(|s| s.strip_prefix("vow ")).and_then(|v| Some((v, version(v)?)));
    let Some((newest, number)) = newest else { return Err(io("the newest release does not run on this system; nothing was changed")) };
    let own = env!("CARGO_PKG_VERSION");
    match version(own).map(|o| o.cmp(&number)) {
        Some(std::cmp::Ordering::Equal) => say!("vow {own} is the newest release"),
        Some(std::cmp::Ordering::Greater) => say!("this is vow {own}, and the newest release is {newest}"),
        _ if only_check => {
            let how = managed.unwrap_or("`vow update` installs it".into());
            say!("vow {newest} is there, and this is {own}; {how}");
            return Ok(1);
        }
        _ => {
            replace(&staged.0, &exe).map_err(|e| io(format!("cannot replace {}: {e}", exe.display())))?;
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
        assert_eq!(digest_in(&sums, "vow-x.tar.gz"), Ok(a));
        assert_eq!(digest_in(&sums, "vow-y.tar.gz"), Ok(b.to_lowercase()));
        assert!(digest_in(&sums, "vow-z.tar.gz").is_err());
        assert!(digest_in(&sums, "x.tar.gz").is_err());
        assert!(digest_in(&format!("{sums}{sums}"), "vow-x.tar.gz").is_err());
    }
}
