//! Fetching one commit with the system `git`. There is no checkout: the files are read as
//! the objects of a bare repository, so no hook, filter, line-ending conversion or
//! submodule of the fetched repository can run or change a byte.

use std::io::{BufRead, BufReader, Read, Write};
use std::path::Path;
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};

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

fn git(repo: &Path) -> Command {
    let mut c = Command::new("git");
    for var in CLEARED {
        c.env_remove(var);
    }
    c.env("GIT_TERMINAL_PROMPT", "0")
        .env("GIT_ALLOW_PROTOCOL", "file:https:ssh")
        .env("GIT_NO_REPLACE_OBJECTS", "1")
        .arg("--git-dir")
        .arg(repo)
        .args(["-c", "core.hooksPath=/dev/null", "-c", "fetch.fsckObjects=true", "-c", "fetch.recurseSubmodules=false"])
        .stdin(Stdio::null());
    if std::env::var_os("GIT_SSH_COMMAND").is_none() && std::env::var_os("GIT_SSH").is_none() {
        c.env("GIT_SSH_COMMAND", "ssh -oBatchMode=yes");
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
    let result = fetch_into(url, rev, &repo);
    let _ = std::fs::remove_dir_all(&repo);
    result
}

fn fetching(repo: &Path, url: &str, refs: &[&str], shallow: bool) -> Command {
    let mut c = git(repo);
    c.args(["fetch", "--quiet", "--no-tags", "--no-recurse-submodules", "--no-auto-gc"]);
    if shallow {
        c.arg("--depth=1");
    }
    c.arg("--").arg(url).args(refs);
    c
}

fn fetch_into(url: &str, rev: &str, repo: &Path) -> Result<(Tree, Objects), String> {
    let mut init = git(repo);
    init.args(["init", "--quiet", "--bare", "--template="]);
    run(init)?;
    let fetch = |refs: &[&str], shallow: bool| run(fetching(repo, url, refs, shallow));
    // Not every server hands out a commit by its hash; then take every branch and tag.
    if fetch(&[rev], true).is_err() {
        fetch(&["+refs/heads/*:refs/heads/*", "+refs/tags/*:refs/tags/*"], false)?;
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

    #[test]
    fn addresses_in_messages_lose_their_user() {
        assert_eq!(redact("fatal: 'https://tok@h/r' and ssh://u:p@h x"), "fatal: 'https://***@h/r' and ssh://***@h x");
        assert_eq!(redact("no address @ all"), "no address @ all");
    }
}
