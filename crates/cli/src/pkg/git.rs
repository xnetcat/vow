//! Fetching one commit with the system `git`. There is no checkout: the files are read as
//! the objects of a bare repository, so no hook, filter, line-ending conversion or
//! submodule of the fetched repository can run or change a byte.

use std::io::{BufRead, BufReader, Read, Write};
use std::path::Path;
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};

use super::commit::{self, Objects};
use super::manifest::{is_commit, url_error, MANIFEST};
use super::tree::{self, Tree, MAX_BYTES};

/// Variables that would point `git` at another repository or configuration than ours.
const CLEARED: &[&str] = &[
    "GIT_DIR",
    "GIT_WORK_TREE",
    "GIT_INDEX_FILE",
    "GIT_OBJECT_DIRECTORY",
    "GIT_ALTERNATE_OBJECT_DIRECTORIES",
    "GIT_COMMON_DIR",
    "GIT_NAMESPACE",
    "GIT_CONFIG",
    "GIT_CONFIG_PARAMETERS",
    "GIT_CONFIG_COUNT",
    "GIT_EXEC_PATH",
    "GIT_TEMPLATE_DIR",
    "GIT_SHALLOW_FILE",
];

/// The most memory that `git` takes for one thing, such as an object that it unpacks: a few bytes can be a commit of a gigabyte. No file
/// of a package has more than a quarter of that. It is the only limit of memory that macOS has.
const MOST_AT_ONCE: &str = "256m";

fn git(repo: &Path) -> Command {
    let mut c = Command::new("git");
    for var in CLEARED {
        c.env_remove(var);
    }
    c.env("GIT_TERMINAL_PROMPT", "0")
        .env("GIT_ALLOW_PROTOCOL", "file:https:ssh")
        .env("GIT_NO_REPLACE_OBJECTS", "1")
        .env("GIT_ALLOC_LIMIT", MOST_AT_ONCE)
        .arg("--git-dir")
        .arg(repo)
        .args(["-c", "core.hooksPath=/dev/null", "-c", "fetch.fsckObjects=true", "-c", "fetch.recurseSubmodules=false"])
        .stdin(Stdio::null());
    if std::env::var_os("GIT_SSH_COMMAND").is_none() && std::env::var_os("GIT_SSH").is_none() {
        // `git` may end before `ssh`, which would then stay as long as a server that is no longer there says nothing.
        c.env("GIT_SSH_COMMAND", "ssh -oBatchMode=yes -oServerAliveInterval=30 -oServerAliveCountMax=4");
    }
    c
}

/// Text from `git` with anything before an `@` of an address removed, in case a setting of
/// the user's put a token into it.
fn redact(text: &str) -> String {
    let mut out = String::new();
    for line in text.lines().take(20) {
        let mut rest = line;
        while let Some(i) = rest.find("://") {
            let (head, tail) = rest.split_at(i + 3);
            out.push_str(head);
            let end = tail.find(|c: char| c == '/' || c.is_whitespace() || c == '\'').unwrap_or(tail.len());
            rest = match tail[..end].rfind('@') {
                Some(at) => {
                    out.push_str("***@");
                    &tail[at + 1..]
                }
                None => tail,
            };
        }
        out.push_str(rest);
        out.push('\n');
    }
    out.trim_end().to_string()
}

/// What `git fetch` may use. A server can send without end, and send little that unpacks to much.
#[derive(Clone, Copy)]
struct Limits {
    /// Of the disk, in bytes.
    disk: u64,
    /// Of memory, for each process, where the system can limit it (see [`MOST_AT_ONCE`]).
    memory: u64,
    time: Duration,
    /// How long the server may send nothing at all.
    silence: Duration,
}

/// The limits for everybody: a package has 64 MiB, but the commit can have more, and some servers give only whole branches.
const LIMITS: Limits = Limits { disk: 1 << 30, memory: 4 << 30, time: Duration::from_secs(1800), silence: Duration::from_secs(180) };

/// Settings that keep `git` within such limits: everything goes to one file as it comes, large files are not taken into memory, and a
/// server that sends nothing for a minute is given up.
const SPARING: &[&str] = &[
    "fetch.unpackLimit=1",
    "core.bigFileThreshold=1m",
    "core.packedGitWindowSize=32m",
    "pack.threads=2",
    "http.lowSpeedLimit=1",
    "http.lowSpeedTime=60",
];

/// Why `git fetch` gave nothing.
enum Failed {
    /// It says so. Another way to ask may work.
    Git(String),
    /// It was too much.
    Limit(String),
}

impl Failed {
    fn text(self) -> String {
        match self {
            Failed::Git(t) | Failed::Limit(t) => t,
        }
    }
}

/// The bytes of the files below `dir`.
fn size_of(dir: &Path) -> u64 {
    let (mut bytes, mut todo) = (0, vec![dir.to_path_buf()]);
    while let Some(dir) = todo.pop() {
        for e in std::fs::read_dir(dir).into_iter().flatten().flatten() {
            match e.metadata() {
                Ok(m) if m.is_dir() => todo.push(e.path()),
                Ok(m) => bytes += m.len(),
                Err(_) => {}
            }
        }
    }
    bytes
}

/// Runs `git fetch`, which writes to `repo` and to nothing else.
fn run_within(mut c: Command, repo: &Path, limits: Limits) -> Result<(), Failed> {
    use crate::host;
    c.stdout(Stdio::null()).stderr(Stdio::piped());
    let group = host::Group::new(&mut c, limits.memory, limits.time.as_secs(), limits.disk);
    let start = Instant::now();
    let mut child = c.spawn().map_err(|e| Failed::Git(format!("cannot run git: {e}")))?;
    group.started(&child);
    let said = Arc::new(Mutex::new(Vec::new()));
    let reads = child.stderr.take().map(|mut err| {
        let said = said.clone();
        std::thread::spawn(move || {
            let mut some = [0; 4096];
            while let Ok(n @ 1..) = err.read(&mut some) {
                // What the server says comes here, too: a part of it is kept.
                let mut said = said.lock().unwrap_or_else(|e| e.into_inner());
                let room = (1usize << 16).saturating_sub(said.len());
                said.extend_from_slice(&some[..n.min(room)]);
            }
        })
    });
    let too_much = || Failed::Limit(format!("the repository gives more than {} MiB for this commit", limits.disk >> 20));
    let mut looked = start;
    // `git` counts how long nothing comes only when something has come.
    let before = size_of(repo);
    let mut silent = true;
    let status = loop {
        let why = match child.try_wait() {
            Ok(Some(status)) => break status,
            Err(e) => Failed::Git(format!("cannot run git: {e}")),
            Ok(None) if start.elapsed() > limits.time => {
                Failed::Limit(format!("it takes more than {} minutes", limits.time.as_secs().div_ceil(60)))
            }
            Ok(None) if silent && start.elapsed() > limits.silence => {
                Failed::Limit(format!("the server has sent nothing for {} seconds", limits.silence.as_secs()))
            }
            Ok(None) if looked.elapsed() > Duration::from_millis(200) => {
                looked = Instant::now();
                let now = size_of(repo);
                silent &= now == before;
                if now < limits.disk {
                    continue;
                }
                too_much()
            }
            Ok(None) => {
                std::thread::sleep(Duration::from_millis(5));
                continue;
            }
        };
        group.ask_to_end(&child);
        for _ in 0..200 {
            if matches!(child.try_wait(), Ok(None)) {
                std::thread::sleep(Duration::from_millis(5));
            }
        }
        let _ = child.kill();
        let _ = child.wait();
        return Err(why);
    };
    if status.success() {
        return Ok(());
    }
    // A process that wrote as much as it may was ended by the system.
    if size_of(repo) >= limits.disk {
        return Err(too_much());
    }
    // Its text is there by now. The end of it comes when the last process has ended that could write more, and an `ssh` lives as long as the server
    // wants, but on Windows: nobody waits for that.
    let start = Instant::now();
    while reads.as_ref().is_some_and(|r| !r.is_finished()) && start.elapsed() < Duration::from_secs(1) {
        std::thread::sleep(Duration::from_millis(5));
    }
    let said = String::from_utf8_lossy(&said.lock().unwrap_or_else(|e| e.into_inner())).into_owned();
    Err(Failed::Git(redact(&said)))
}

fn run(mut c: Command) -> Result<Vec<u8>, String> {
    let out = c.output().map_err(|e| format!("cannot run git: {e}"))?;
    if out.status.success() {
        Ok(out.stdout)
    } else {
        Err(redact(&String::from_utf8_lossy(&out.stderr)))
    }
}

/// The files of the package at commit `rev` of the repository at `url`, and what proves that they are. Works in a
/// temporary directory of `cache`, which is removed.
pub fn fetch(url: &str, rev: &str, cache: &Path) -> Result<(Tree, Objects), String> {
    if let Some(e) = url_error(url) {
        return Err(format!("the address is refused: {e}"));
    }
    if !is_commit(rev) {
        return Err("a full commit hash is needed: 40 lower-case hexadecimal digits".into());
    }
    std::fs::create_dir_all(cache).map_err(|e| format!("cannot create {}: {e}", cache.display()))?;
    let repo = tree::temporary(cache);
    let result = fetch_into(url, rev, &repo, LIMITS);
    let _ = std::fs::remove_dir_all(&repo);
    result
}

fn fetching(repo: &Path, url: &str, refs: &[&str], shallow: bool) -> Command {
    let mut c = git(repo);
    c.args(SPARING.iter().flat_map(|s| ["-c", s]));
    c.args(["fetch", "--quiet", "--no-tags", "--no-recurse-submodules", "--no-auto-gc"]);
    if shallow {
        c.arg("--depth=1");
    }
    c.arg("--").arg(url).args(refs);
    c
}

fn fetch_into(url: &str, rev: &str, repo: &Path, limits: Limits) -> Result<(Tree, Objects), String> {
    let mut init = git(repo);
    init.args(["init", "--quiet", "--bare", "--template="]);
    run(init)?;
    let fetch = |refs: &[&str], shallow: bool| run_within(fetching(repo, url, refs, shallow), repo, limits);
    match fetch(&[rev], true) {
        Ok(()) => {}
        Err(Failed::Limit(why)) => return Err(why),
        // Not every server hands out a commit by its hash; then take every branch and tag.
        Err(Failed::Git(_)) => fetch(&["+refs/heads/*:refs/heads/*", "+refs/tags/*:refs/tags/*"], false).map_err(Failed::text)?,
    }
    read_package(rev, repo)
}

/// `git cat-file --batch`, which gives one object after the other.
struct Reader {
    child: Child,
    input: ChildStdin,
    output: BufReader<ChildStdout>,
}

impl Reader {
    fn new(repo: &Path) -> Result<Reader, String> {
        let mut c = git(repo);
        c.args(["cat-file", "--batch"]).stdin(Stdio::piped()).stdout(Stdio::piped()).stderr(Stdio::null());
        let mut child = c.spawn().map_err(|e| format!("cannot run git: {e}"))?;
        let input = child.stdin.take().ok_or("no pipe to git")?;
        let output = BufReader::new(child.stdout.take().ok_or("no pipe from git")?);
        Ok(Reader { child, input, output })
    }

    /// The kind of the object `name`, and its contents if it is a `kind`, of at most `most` bytes. `None` when it is not there.
    fn object(&mut self, name: &str, kind: &str, most: usize) -> Result<Option<(String, Vec<u8>)>, String> {
        let broken = |e: std::io::Error| format!("reading {name} from git: {e}");
        writeln!(self.input, "{name}").and_then(|()| self.input.flush()).map_err(broken)?;
        let mut header = String::new();
        self.output.read_line(&mut header).map_err(broken)?;
        let mut words = header.split_whitespace().skip(1);
        let (Some(is), Some(Ok(size))) = (words.next(), words.next().map(str::parse::<usize>)) else { return Ok(None) };
        let mut data = Vec::new();
        if is == kind {
            if size > most {
                return Err(format!("more than {} MiB", MAX_BYTES >> 20));
            }
            data.resize(size + 1, 0);
            self.output.read_exact(&mut data).map_err(broken)?;
            data.pop();
        }
        Ok(Some((is.to_string(), data)))
    }
}

impl Drop for Reader {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

/// The files of the commit `rev` in the bare repository `repo`, and the objects that prove them.
fn read_package(rev: &str, repo: &Path) -> Result<(Tree, Objects), String> {
    let mut reader = Reader::new(repo)?;
    let (files, objects) = commit::files_of(rev, |name, kind, most| match reader.object(name, kind, most)? {
        Some((is, data)) if is == kind => Ok(data),
        Some(_) if kind == "commit" => Err(format!("{rev} is not a commit (a tag's own hash is not accepted)")),
        None if kind == "commit" => Err(format!("the repository has no commit {rev} on any branch or tag")),
        _ => Err(format!("git does not give the {kind} {name}")),
    })?;
    if !files.iter().any(|(p, _)| p == MANIFEST) {
        return Err(format!("commit {rev} has no {MANIFEST} at its root"));
    }
    let mut tree = Tree::default();
    let mut left = MAX_BYTES as usize;
    for (path, object) in files {
        let data = match reader.object(&object, "blob", left)? {
            Some((kind, data)) if kind == "blob" => data,
            _ => return Err(format!("git does not give the contents of `{path}`")),
        };
        if commit::name_of("blob", &data) != object {
            return Err(format!("`{path}` has other contents than the commit says"));
        }
        left -= data.len();
        if tree.0.insert(path.clone(), data).is_some() {
            return Err(format!("`{path}` is listed twice"));
        }
    }
    Ok((tree, objects))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn refused_before_git_runs() {
        let nowhere = Path::new("/nonexistent/cache");
        let rev = "0".repeat(40);
        for url in ["--upload-pack=touch x", "-u", "ext::sh -c id", "git://x/y", "https://u:p@x/y"] {
            assert!(fetch(url, &rev, nowhere).expect_err(url).contains("refused"), "{url}");
        }
        for rev in ["main", "--all", "abc", &"A".repeat(40)] {
            assert!(fetch("https://x.example/y", rev, nowhere).expect_err(rev).contains("full commit hash"), "{rev}");
        }
    }

    /// Servers that send without end, or nothing: `git fetch` ends, and so does what sends to it.
    #[cfg(unix)]
    #[test]
    fn a_server_cannot_take_everything() {
        let dir = std::env::temp_dir().join(format!("vow-git-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).expect("mkdir");
        let rev = "1".repeat(40);
        // What a server says first: one branch, and that it can do nothing. Then the client asks, and gets a pack with one file.
        let line = |t: String| format!("{:04x}{t}", t.len() + 4);
        let hello = line(format!("{rev} refs/heads/main\0\n"));
        let mut pack = format!("{hello}00000008NAK\n").into_bytes();
        pack.extend(b"PACK\0\0\0\x02\0\0\0\x01\xbf\xff\xff\xff\xff\xff\x7f\x78\x01");
        // A part of a file, as it stands in a pack without compression; and names of branches.
        let zeros: Vec<u8> = [&[0, 0xff, 0xff, 0, 0][..], &[0; 65535]].concat().repeat(16);
        let names: String = (0..4000).map(|i| line(format!("{rev} refs/heads/{i}{}\n", "x".repeat(900)))).collect();
        let limits = Limits { disk: 8 << 20, memory: 512 << 20, time: Duration::from_secs(60), silence: Duration::from_secs(60) };
        for (name, first, then, limits, says) in [
            ("endless", pack, zeros, limits, "more than 8 MiB"),
            ("names", hello.into_bytes(), names.into_bytes(), limits, ""),
            // `git` ends at once, and what it started stays.
            ("stays", b"0003".to_vec(), Vec::new(), limits, "bad line length"),
            ("late", Vec::new(), Vec::new(), Limits { time: Duration::from_secs(1), ..limits }, "more than 1 minutes"),
            ("silent", Vec::new(), Vec::new(), Limits { silence: Duration::from_secs(1), ..limits }, "nothing for 1 seconds"),
        ] {
            // Only Linux limits the memory of a process.
            if name == "names" && !crate::host::LIMITS_MEMORY {
                continue;
            }
            let (repo, server, part) = (dir.join(name), dir.join(format!("{name}.sh")), dir.join(format!("{name}.part")));
            let goes_on = if then.is_empty() {
                format!("while [ -d {} ]; do sleep 1; done", dir.display())
            } else {
                format!("while cat {}; do :; done", part.display())
            };
            std::fs::write(&part, then).expect("write");
            std::fs::write(dir.join(format!("{name}.first")), first).expect("write");
            std::fs::write(&server, format!("cat {}\n{goes_on}\n", dir.join(format!("{name}.first")).display())).expect("write");
            let mut init = git(&repo);
            init.args(["init", "--quiet", "--bare", "--template="]);
            run(init).expect("init");
            let mut c = fetching(&repo, "ssh://nowhere.invalid/x", &[&rev], false);
            c.env("GIT_SSH_COMMAND", format!("sh {}", server.display())).env("GIT_SSH_VARIANT", "ssh");
            let start = Instant::now();
            let said = run_within(c, &repo, limits).expect_err("it is given up").text();
            assert!(said.contains(says), "{name}: {said}");
            // The one that stays does so until the directory is gone.
            let most = Duration::from_secs(if name == "stays" { 100 } else { 50 });
            assert!(start.elapsed() < most, "{name} took {:?}", start.elapsed());
            assert!(size_of(&repo) <= 9 << 20, "{name} left {} bytes", size_of(&repo));
            eprintln!("{name}: given up after {:?}: {said}", start.elapsed());
            // The server goes when nobody listens. One that says nothing does not notice.
            if ["silent", "late", "stays"].contains(&name) {
                continue;
            }
            let runs = || {
                let ps = Command::new("ps").args(["-A", "-o", "args="]).output().expect("ps");
                String::from_utf8_lossy(&ps.stdout).lines().any(|l| l.contains(&*server.to_string_lossy()))
            };
            let start = Instant::now();
            while runs() {
                assert!(start.elapsed() < Duration::from_secs(20), "{name}: something of it still runs");
                std::thread::sleep(Duration::from_millis(50));
            }
        }
        std::fs::remove_dir_all(&dir).expect("rm");
    }

    /// The largest file of a package fits, and an object of many times that does not.
    #[test]
    fn one_object_does_not_take_all_memory() {
        let dir = std::env::temp_dir().join(format!("vow-git-most-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).expect("mkdir");
        let hash = |bytes: u64| {
            let mut c = git(&dir);
            c.args(["hash-object", "--stdin"]).stdin(Stdio::piped()).stdout(Stdio::null()).stderr(Stdio::piped());
            let mut child = c.spawn().expect("git");
            let mut input = child.stdin.take().expect("a pipe");
            // It may end before it has read all.
            let _ = std::io::copy(&mut std::io::repeat(b'a').take(bytes), &mut input);
            drop(input);
            let out = child.wait_with_output().expect("git");
            (out.status.success(), String::from_utf8_lossy(&out.stderr).into_owned())
        };
        assert_eq!(hash(MAX_BYTES), (true, String::new()));
        let (ok, said) = hash(600 << 20);
        assert!(!ok && said.contains("over limit"), "{said}");
        std::fs::remove_dir_all(&dir).expect("rm");
    }

    #[test]
    fn addresses_in_messages_lose_their_user() {
        assert_eq!(redact("fatal: 'https://tok@h/r' and ssh://u:p@h x"), "fatal: 'https://***@h/r' and ssh://***@h x");
        assert_eq!(redact("no address @ all"), "no address @ all");
    }
}
