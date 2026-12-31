//! `vow update`: puts the newest release in the place of the `vow` that runs, and of the tools that `install.sh` or `install.ps1`
//! put beside it. What these do the first time.

use std::collections::BTreeSet;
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
/// The list of the tools that were installed beside it, each with its sum as in SHA256SUMS.
const TOOLS: &str = ".vow-tools";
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
        ("windows", "aarch64") => Some("aarch64-pc-windows-msvc"),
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

/// How the name of a new file ends until it takes its place.
const NEW: &str = if cfg!(windows) { "new.exe" } else { "new" };
/// How the name of an old executable ends on Windows, which does not remove a program that runs. The next update does.
const OLD: &str = "old";

/// The name of `file` until it takes its place, or after it lost it.
fn hidden_name(pid: u32, file: &str, end: &str) -> String {
    format!(".vow.{pid}.{file}.{end}")
}

/// The update that gave a file this name, and the file that it is an old one of. Updates of 0.3.0 and before hid only `vow`, and did not say so.
fn who_hid(name: &str) -> Option<(u32, Option<&str>)> {
    let (pid, rest) = name.strip_prefix(".vow.")?.split_once('.')?;
    let of = |end: &str| rest.strip_suffix(end).filter(|r| r.is_empty() || r.ends_with('.')).map(|r| r.trim_end_matches('.'));
    let old = of(OLD).map(|f| if f.is_empty() { PROGRAM } else { f });
    (old.is_some() || of(NEW).is_some()).then(|| Some((pid.parse().ok()?, old)))?
}

/// Removes what updates left beside `exe` that were killed. An old file whose new one did not come gets its place again.
fn sweep_staged(dir: &Path) {
    for entry in std::fs::read_dir(dir).into_iter().flatten().flatten() {
        let (at, name) = (entry.path(), entry.file_name());
        let Some((pid, old)) = name.to_str().and_then(who_hid) else { continue };
        if !has_ended(pid) || !at.symlink_metadata().is_ok_and(|m| m.is_file() && is_own(&m)) {
            continue;
        }
        let back = old.map(|f| dir.join(f)).filter(|to| to.symlink_metadata().is_err());
        let _ = match back {
            Some(to) => std::fs::rename(&at, to),
            None => std::fs::remove_file(&at),
        };
    }
}

/// Puts `bytes` into `dir`, as what will be `file`.
fn stage(dir: &Path, file: &str, bytes: &[u8], mode: u32) -> std::io::Result<Staged> {
    let path = dir.join(hidden_name(std::process::id(), file, NEW));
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

/// What the executable `exe` says to `word`, if it runs. An error is that it may not start where it is. Its words go into a file in `work`, for a pipe could stay open behind it.
fn answer(exe: &Path, word: &str, work: &Path) -> std::io::Result<Option<String>> {
    let said = work.join("said");
    let out = std::fs::File::create(&said)?;
    let mut child = match Command::new(exe).arg(word).stdin(Stdio::null()).stdout(out).stderr(Stdio::null()).spawn() {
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
    // In one step, if it does not run.
    if std::fs::rename(new, exe).is_ok() {
        return Ok(());
    }
    // The new one ran a moment ago, and Windows or a virus scanner can still have it open.
    const SHARING_VIOLATION: Option<i32> = Some(32);
    let moved = |from: &Path, to: &Path| {
        let end = Instant::now() + Duration::from_secs(5);
        loop {
            match std::fs::rename(from, to) {
                Err(e)
                    if (e.kind() == std::io::ErrorKind::PermissionDenied || e.raw_os_error() == SHARING_VIOLATION)
                        && Instant::now() < end =>
                {
                    std::thread::sleep(Duration::from_millis(100));
                }
                done => return done,
            }
        }
    };
    let file = exe.file_name().unwrap_or_default().to_string_lossy();
    let old = exe.with_file_name(hidden_name(std::process::id(), &file, OLD));
    moved(exe, &old)?;
    moved(new, exe).inspect_err(|_| {
        let _ = moved(&old, exe);
    })?;
    // Not the `vow` that does this.
    let _ = std::fs::remove_file(&old);
    Ok(())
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

/// Unpacks `files` of an archive, or all, into `dir`.
fn unpack(dir: &Path, archive: &str, bytes: &[u8], files: &[&str]) -> Result<(), String> {
    let write = std::fs::create_dir_all(dir).and_then(|()| std::fs::write(dir.join(archive), bytes));
    write.map_err(|e| format!("cannot write to {}: {e}", dir.display()))?;
    // By its name alone: some take what stands before a `:` in a path for another machine.
    let tar = Command::new("tar").args(["-xzf", archive]).args(files).current_dir(dir).output();
    let tar = tar.map_err(|e| format!("cannot start `tar`: {e}"))?;
    match files.iter().find(|f| !is_file(&dir.join(f))) {
        Some(file) => Err(format!("{archive} does not hold the file `{file}`")),
        None if !tar.status.success() => Err(format!("`tar` cannot read {archive}")),
        None => Ok(()),
    }
}

/// Whether a file is there, and not a link to one.
fn is_file(path: &Path) -> bool {
    path.symlink_metadata().is_ok_and(|m| m.is_file())
}

/// What the lines of a list of tools say: a sum and a name. A name is that of a file beside the list.
fn listed(list: &str) -> impl Iterator<Item = (&str, &str)> {
    let plain = |n: &str| !n.starts_with('.') && n != PROGRAM && n.bytes().all(|b| b.is_ascii_alphanumeric() || b"-_.".contains(&b));
    list.lines().filter_map(|l| l.split_once("  ")).filter(move |(_, name)| !name.is_empty() && plain(name))
}

/// A tool of the release that is to take the place of an older one.
struct Tool<'a> {
    name: &'a str,
    /// The sums of the old one and of the new one.
    sums: [String; 2],
    file: Staged,
}

/// Puts the tools of the release in the place of those in `dir` that an installer put there. One that somebody else put there stays. `archive`
/// gives the bytes of the archive with this name, and has compared their sum.
fn update_tools(dir: &Path, work: &Path, target: &str, archive: impl Fn(&str) -> Result<Vec<u8>, String>) -> Result<(), String> {
    let at = dir.join(TOOLS);
    if at.symlink_metadata().is_err() {
        return Ok(());
    }
    if !is_file(&at) {
        say!("the tools in {} stay as they are: {TOOLS} is no file there", dir.display());
        return Ok(());
    }
    let read = |p: &Path| std::fs::read(p).map_err(|e| format!("cannot read {}: {e}", p.display()));
    let read_list = || read(&at).map(|b| String::from_utf8_lossy(&b).into_owned());
    // The sum of a tool, if it is a file.
    let sum_of = |name: &str| is_file(&dir.join(name)).then(|| read(&dir.join(name)).map(|b| hex(&sha256(&b)))).transpose();
    let list = read_list()?;
    let (mut ours, mut others) = (Vec::new(), Vec::new());
    for name in listed(&list).map(|(_, n)| n).collect::<BTreeSet<_>>() {
        match sum_of(name)? {
            Some(sum) if listed(&list).any(|(s, n)| n == name && s == sum) => ours.push((name, sum, mode_of(&dir.join(name)))),
            None if dir.join(name).symlink_metadata().is_err() => {}
            _ => others.push(name),
        }
    }
    let (mut tools, mut wrong) = (Vec::new(), Vec::new());
    if !ours.is_empty() {
        let (archive_name, new) = (format!("vow-tools-{target}.tar.gz"), work.join("tools"));
        unpack(&new, &archive_name, &archive(&archive_name)?, &[])?;
        // All are beside their places and were tried before the first one is replaced.
        for (name, sum, mode) in ours {
            if !is_file(&new.join(name)) {
                others.push(name);
                continue;
            }
            let bytes = read(&new.join(name))?;
            let sums = [sum, hex(&sha256(&bytes))];
            if sums[0] == sums[1] {
                continue;
            }
            let staged = mode.and_then(|mode| stage(dir, name, &bytes, mode & 0o777));
            match staged.and_then(|file| Ok((answer(&file.0, "--help", work)?, file))) {
                Ok((Some(_), file)) => tools.push(Tool { name, sums, file }),
                Ok((None, _)) => wrong.push(format!("the new `{name}` does not run on this system")),
                Err(e) => wrong.push(format!("cannot start a new `{name}`: {e}")),
            }
        }
    }
    // That took a while. What somebody put there meanwhile stays, and so does what the list has about it.
    let write = |text: String| {
        let done = mode_of(&at).and_then(|mode| stage(dir, TOOLS, text.as_bytes(), mode)).and_then(|s| replace(&s.0, &at));
        done.map_err(|e| format!("cannot write {}: {e}", at.display()))
    };
    let line = |sum: &str, name: &str| format!("{sum}  {name}");
    let with = |list: &str, tools: &[Tool]| {
        let mut lines: Vec<String> = list.lines().map(str::to_string).collect();
        for new in tools.iter().map(|t| line(&t.sums[1], t.name)) {
            if !lines.contains(&new) {
                lines.push(new);
            }
        }
        lines
    };
    let text = |lines: Vec<String>| lines.iter().map(|l| format!("{l}\n")).collect::<String>();
    if !tools.is_empty() {
        // Both sums at first: whatever ends this, each tool is known afterwards.
        write(text(with(&read_list()?, &tools)))?;
        let mut done = Vec::new();
        for tool in tools {
            let place = dir.join(tool.name);
            if sum_of(tool.name)?.as_ref() != Some(&tool.sums[0]) {
                others.push(tool.name);
                continue;
            }
            match replace(&tool.file.0, &place) {
                Ok(()) => done.push(tool),
                Err(e) => wrong.push(format!("cannot replace {}: {e}", place.display())),
            }
        }
        let mut lines = with(&read_list()?, &done);
        lines.retain(|l| !done.iter().any(|t| *l == line(&t.sums[0], t.name)));
        write(text(lines))?;
        if !done.is_empty() {
            let names: Vec<&str> = done.iter().map(|t| t.name).collect();
            say!("{}: the tools of the release in the place of older ones: {}", dir.display(), names.join(" "));
        }
    }
    for name in others {
        say!("{} stays as it is: it is not one of the release, or not the one that was installed", dir.join(name).display());
    }
    if wrong.is_empty() {
        Ok(())
    } else {
        Err(wrong.join("; "))
    }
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
    let get = |name: &str, most| download(&format!("{base}/{name}"), most, DOWNLOAD_TIME);

    let nothing = |e: String| io(format!("{e}; nothing was changed"));
    let sums = get("SHA256SUMS", 1 << 20).map_err(nothing)?;
    let sums = String::from_utf8_lossy(&sums);
    let checked = |archive: &str| {
        let wanted = digest_in(&sums, archive).map_err(|e| format!("{e}; {SOURCE}"))?;
        let bytes = get(archive, MAX_ARCHIVE)?;
        let digest = hex(&sha256(&bytes));
        if digest == wanted {
            Ok(bytes)
        } else {
            Err(format!("the checksum of {archive} is {digest}, not {wanted}"))
        }
    };
    checked(&archive).and_then(|bytes| unpack(work.path(), &archive, &bytes, &[PROGRAM])).map_err(nothing)?;

    // Beside the old one, so that putting it in its place is one step, and because programs may not start in the directory for
    // temporary files. Only to look, that is the first choice, for the other may be read-only.
    let bytes = std::fs::read(work.path().join(PROGRAM)).map_err(|e| io(format!("cannot read what came: {e}")))?;
    let mode = mode_of(&exe).map_err(|e| io(format!("cannot read {}: {e}", exe.display())))?;
    let places: &[&Path] = if only_check { &[work.path(), dir] } else { &[dir] };
    let mut found = None;
    for (i, place) in places.iter().enumerate() {
        let last = i + 1 == places.len();
        // Without the bits that give a program the rights of its owner.
        let started = stage(place, PROGRAM, &bytes, mode & 0o777).and_then(|s| answer(&s.0, "--version", work.path()).map(|v| (s, v)));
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
        Some(std::cmp::Ordering::Greater) => {
            say!("this is vow {own}, and the newest release is {newest}");
            return Ok(0);
        }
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
    if !only_check {
        let done = update_tools(dir, work.path(), target, checked);
        done.map_err(|e| io(format!("vow is as new as the release, and not all tools beside it are: {e}")))?;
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
    fn names_of_hidden_files() {
        for end in [NEW, OLD] {
            let old = |file| (end == OLD).then_some(file);
            assert_eq!(who_hid(&hidden_name(12, "vow", end)), Some((12, old("vow"))));
            assert_eq!(who_hid(&hidden_name(12, "vjq.exe", end)), Some((12, old("vjq.exe"))));
            assert_eq!(who_hid(&hidden_name(12, TOOLS, end)), Some((12, old(TOOLS))));
            assert_eq!(who_hid(&format!(".vow.7.{end}")), Some((7, old(PROGRAM))));
        }
        for name in [".vow.x.new", ".vow.7.new.txt", ".vow.7", ".vow.7.renew", "vow.7.old", ".vow-tools"] {
            assert_eq!(who_hid(name), None, "{name}");
        }
    }

    #[test]
    fn names_in_a_list_of_tools() {
        let list = "aa  vgrep\r\nbb  vjq.exe\ncc  ../x\ndd  .vow-tools\nee  a b\nff  \ngg vfd\n\nhh  a\\b\n";
        assert_eq!(listed(list).collect::<Vec<_>>(), [("aa", "vgrep"), ("bb", "vjq.exe")]);
        assert_eq!(listed(&format!("aa  {PROGRAM}\n")).count(), 0);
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
