//! Fetching one commit with the system `git`. There is no checkout: the files are read as
//! the objects of a bare repository, so no hook, filter, line-ending conversion or
//! submodule of the fetched repository can run or change a byte.

use std::io::{BufRead, BufReader, Read, Write};
use std::path::Path;
use std::process::{Command, Stdio};

use super::manifest::{is_commit, url_error, MANIFEST};
use super::tree::{self, component_error, is_excluded_name, Tree, MAX_BYTES, MAX_FILES};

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

/// The files of the package at commit `rev` of the repository at `url`. Works in a
/// temporary directory of `cache`, which is removed.
pub fn fetch(url: &str, rev: &str, cache: &Path) -> Result<Tree, String> {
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

fn fetch_into(url: &str, rev: &str, repo: &Path) -> Result<Tree, String> {
    let mut init = git(repo);
    init.args(["init", "--quiet", "--bare", "--template="]);
    run(init)?;
    let fetch = |refs: &[&str], shallow: bool| {
        let mut c = git(repo);
        c.args(["fetch", "--quiet", "--no-tags", "--no-recurse-submodules"]);
        if shallow {
            c.arg("--depth=1");
        }
        c.arg("--").arg(url).args(refs);
        run(c)
    };
    // Not every server hands out a commit by its hash; then take every branch and tag.
    if fetch(&[rev], true).is_err() {
        fetch(&["+refs/heads/*:refs/heads/*", "+refs/tags/*:refs/tags/*"], false)?;
    }
    let mut kind = git(repo);
    kind.args(["cat-file", "-t", rev]);
    match run(kind) {
        Ok(k) if k == b"commit\n" => {}
        Ok(_) => return Err(format!("{rev} is not a commit (a tag's own hash is not accepted)")),
        Err(_) => return Err(format!("the repository has no commit {rev} on any branch or tag")),
    }
    let mut ls = git(repo);
    ls.args(["ls-tree", "-r", "-z", "--full-tree", rev]);
    let listing = run(ls)?;

    let mut files: Vec<(String, String)> = Vec::new();
    for entry in listing.split(|&b| b == 0).filter(|e| !e.is_empty()) {
        let text = std::str::from_utf8(entry).map_err(|_| "a file name that is not UTF-8".to_string())?;
        let (meta, path) = text.split_once('\t').ok_or("unexpected output of git ls-tree")?;
        let mut meta = meta.split(' ');
        let (mode, object) = (meta.next().unwrap_or(""), meta.nth(1).unwrap_or(""));
        if let Some(e) = path.split('/').find_map(component_error) {
            return Err(format!("the path {path:?} {e}"));
        }
        // A submodule is not part of the package.
        if mode == "160000" || path.split('/').any(is_excluded_name) {
            continue;
        }
        if mode != "100644" && mode != "100755" {
            return Err(format!("`{path}` is a symbolic link or a special file, which a package may not have"));
        }
        files.push((path.to_string(), object.to_string()));
    }
    let nested: Vec<String> =
        files.iter().filter_map(|(p, _)| p.strip_suffix(MANIFEST).filter(|d| d.ends_with('/')).map(str::to_string)).collect();
    files.retain(|(p, _)| !nested.iter().any(|d| p.starts_with(d.as_str())));
    if !files.iter().any(|(p, _)| p == MANIFEST) {
        return Err(format!("commit {rev} has no {MANIFEST} at its root"));
    }
    if files.len() > MAX_FILES {
        return Err(format!("more than {MAX_FILES} files"));
    }
    read_blobs(repo, &files)
}

fn read_blobs(repo: &Path, files: &[(String, String)]) -> Result<Tree, String> {
    let mut c = git(repo);
    c.args(["cat-file", "--batch"]).stdin(Stdio::piped()).stdout(Stdio::piped()).stderr(Stdio::null());
    let mut child = c.spawn().map_err(|e| format!("cannot run git: {e}"))?;
    let input = child.stdin.as_mut().ok_or("no pipe to git")?;
    let mut output = BufReader::new(child.stdout.take().ok_or("no pipe from git")?);
    let mut tree = Tree::default();
    let mut bytes = 0u64;
    let mut result = Ok(());
    for (path, object) in files {
        result = (|| {
            let broken = |e: std::io::Error| format!("reading `{path}` from git: {e}");
            writeln!(input, "{object}").and_then(|()| input.flush()).map_err(broken)?;
            let mut header = String::new();
            output.read_line(&mut header).map_err(broken)?;
            let mut words = header.split_whitespace().skip(1);
            let (Some("blob"), Some(Ok(size))) = (words.next(), words.next().map(str::parse::<u64>)) else {
                return Err(format!("git does not give the contents of `{path}`"));
            };
            bytes = bytes.saturating_add(size);
            if bytes > MAX_BYTES {
                return Err(format!("more than {} MiB", MAX_BYTES >> 20));
            }
            let mut data = vec![0; size as usize + 1];
            output.read_exact(&mut data).map_err(broken)?;
            data.pop();
            if tree.0.insert(path.clone(), data).is_some() {
                return Err(format!("`{path}` is listed twice"));
            }
            Ok(())
        })();
        if result.is_err() {
            break;
        }
    }
    if result.is_err() {
        let _ = child.kill();
    }
    // Closes the pipe to git first.
    let _ = child.wait();
    result.map(|()| tree)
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
