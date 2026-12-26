//! Whose cache it is: what was written with another key than that of the user counts for nothing (docs/TRUST.md).
#![cfg(unix)]

mod common;

use std::collections::BTreeMap;
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Duration;

use common::{native, run_cmd, vow_bin, Out, TempDir};
use vow_cache::KEY_VAR;

const GOOD: &str = "import \"lib.vow\";\n\nproc main() { print(lib.two()); }\n\nproc test.two() -> Bool { lib.two() == 2 }\n";
const LIB: &str = "type lib.T { a, b } derive (eq)\n\nfn lib.two() -> i64 { 2 }\n";

/// A directory with a program, and who works in it.
struct Place {
    dir: TempDir,
}

impl Place {
    fn new(tag: &str) -> Place {
        let dir = TempDir::new(tag);
        std::fs::write(dir.path("main.vow"), GOOD).expect("write");
        std::fs::write(dir.path("lib.vow"), LIB).expect("write");
        Place { dir }
    }

    fn cache(&self) -> PathBuf {
        self.dir.path("cache")
    }

    /// `vow` of a user whose state is in `home`, with more variables. Nothing of who runs the test is used.
    fn vow(&self, home: &str, more: &[(&str, &str)], args: &[&str]) -> Out {
        let mut c = Command::new(vow_bin());
        c.args(args).current_dir(self.dir.path(".")).env(vow_cli::CACHE_DIR_VAR, self.cache());
        c.env_remove(KEY_VAR).env_remove("HOME").env("XDG_STATE_HOME", self.dir.path(home));
        run_cmd(c.envs(more.iter().copied()), Duration::from_secs(120))
    }

    fn check(&self, home: &str, more: &[(&str, &str)]) -> Out {
        let out = self.vow(home, more, &["check", "main.vow"]);
        assert_eq!(out.status, Some(0), "{}{}", out.stdout, out.stderr);
        out
    }

    fn key(&self, home: &str) -> PathBuf {
        self.dir.path(home).join("vow/key")
    }

    /// The files of the cache by their directories.
    fn entries(&self) -> BTreeMap<String, Vec<PathBuf>> {
        let mut out = BTreeMap::new();
        for d in std::fs::read_dir(self.cache()).expect("the cache").flatten().filter(|d| d.path().is_dir()) {
            let all = std::fs::read_dir(d.path()).expect("a directory").flatten().map(|f| f.path()).collect();
            out.insert(d.file_name().to_string_lossy().into_owned(), all);
        }
        out
    }
}

/// How many declarations came from the cache.
fn reused(out: &Out) -> usize {
    let words: Vec<&str> = out.stdout.split_whitespace().collect();
    let at = words.iter().position(|w| *w == "reused").unwrap_or_else(|| panic!("{}{}", out.stdout, out.stderr));
    words[at - 1].parse().expect("a number")
}

/// Commands that together use every kind of entry.
fn commands() -> [Vec<&'static str>; 4] {
    [
        vec!["check", "main.vow"],
        vec!["build", "main.vow", "-o", "built", "--target", native()],
        vec!["run", "main.vow"],
        vec!["test", "main.vow"],
    ]
}

/// A cache that came with a repository, with every kind of entry: nothing of it is used, whatever kind alone is there, and what
/// this user does is remembered in the same place.
#[test]
fn what_another_user_wrote_counts_for_nothing() {
    let p = Place::new("key-other");
    let all = |home: &str| commands().map(|c| p.vow(home, &[], &c));
    let theirs = all("theirs");
    assert!(theirs.iter().all(|o| o.status == Some(0)), "{:?}", theirs.map(|o| o.stderr));
    let kinds = p.entries();
    assert_eq!(kinds.len(), 7, "every kind: {:?}", kinds.keys());
    let files: BTreeMap<PathBuf, Vec<u8>> = kinds.values().flatten().map(|f| (f.clone(), std::fs::read(f).expect("an entry"))).collect();
    assert!(reused(&p.check("theirs", &[])) > 0);
    for only in kinds.keys() {
        for f in p.entries().values().flatten() {
            std::fs::remove_file(f).expect("rm");
        }
        for (f, bytes) in files.iter().filter(|(f, _)| f.parent().and_then(|d| d.file_name()).is_some_and(|d| d == &**only)) {
            std::fs::write(f, bytes).expect("write");
        }
        // A fresh user each time.
        let home = format!("mine-{only}");
        let first = p.check(&home, &[]);
        assert_eq!(reused(&first), 0, "{only} of somebody else: {}", first.stdout);
        let tested = p.vow(&home, &[], &["test", "main.vow"]);
        assert!(tested.status == Some(0) && !tested.stdout.contains("unchanged"), "{only}: {}", tested.stdout);
        let again = p.check(&home, &[]);
        assert!(reused(&again) > 0, "{only}: {}", again.stdout);
        assert_eq!(reused(&p.check("theirs", &[])), 0, "what was written again is of the last one");
    }
}

/// What a run says and starts comes from an entry, so whoever can make one chooses that. A real one of another program in the place of
/// this one's is not taken, with the key of its writer either.
#[test]
fn an_entry_cannot_take_the_place_of_another() {
    let p = Place::new("key-place");
    let other = Place::new("key-evil");
    std::fs::write(other.dir.path("lib.vow"), LIB.replace("{ 2 }", "{ 3 }")).expect("write");
    for who in [&p, &other] {
        assert_eq!(who.vow("home", &[(KEY_VAR, &"k".repeat(32))], &["run", "main.vow"]).status, Some(0));
    }
    for kind in ["runs-1", "code-1"] {
        let (here, there) = (p.entries().remove(kind).expect("ours"), other.entries().remove(kind).expect("theirs"));
        assert!(!here.is_empty() && here.len() == there.len(), "{kind}: {here:?} {there:?}");
        for (place, from) in here.iter().flat_map(|h| there.iter().map(move |t| (h, t))) {
            let (own, evil) = (std::fs::read(place).expect("read"), std::fs::read(from).expect("read"));
            // With a checksum that everybody can make, too.
            let sum = vow_kernel::sha256(&[&own[8..40], &evil[40..evil.len() - 32]].concat());
            for (key, name) in [("k", "the same key"), ("e", "another")] {
                for end in [&evil[evil.len() - 32..], &sum] {
                    // The magic and the key of this one, and the rest of the other.
                    std::fs::write(place, [&own[..40], &evil[40..evil.len() - 32], end].concat()).expect("write");
                    let out = p.vow("home", &[(KEY_VAR, &key.repeat(32))], &["run", "main.vow"]);
                    assert_eq!((out.status, &*out.stdout), (Some(0), "2"), "{kind} with {name}: {}", out.stderr);
                }
            }
        }
    }
}

/// The key is made once, for its user alone, though many ask for it at the same time, and nothing shows it.
#[test]
fn the_key_is_made_once_and_for_its_user_alone() {
    let p = Place::new("key-made");
    let outs: Vec<Out> = std::thread::scope(|s| {
        let all: Vec<_> = (0..8).map(|_| s.spawn(|| p.check("home", &[]))).collect();
        all.into_iter().map(|t| t.join().expect("a run")).collect()
    });
    let key = std::fs::read(p.key("home")).expect("the key");
    let mode = |path: &Path| std::fs::metadata(path).expect("there").permissions().mode() & 0o777;
    assert_eq!((key.len(), mode(&p.key("home")), mode(&p.dir.path("home/vow"))), (32, 0o600, 0o700));
    assert_eq!(std::fs::read_dir(p.dir.path("home/vow")).expect("reads").count(), 1, "nothing else is left there");
    let again = p.check("home", &[]);
    assert!(again.stdout.contains(" 0 re-checked"), "all wrote with one key: {}", again.stdout);
    assert_eq!(std::fs::read(p.key("home")).expect("the key"), key);
    assert!(outs.iter().all(|o| o.stderr.is_empty()), "{:?}", outs.iter().map(|o| &o.stderr).collect::<Vec<_>>());
    p.check("other", &[]);
    assert_ne!(std::fs::read(p.key("other")).expect("another key"), key);
    // Not in the program's directory, nor in what is kept there.
    for f in p.entries().values().flatten() {
        assert!(!std::fs::read(f).expect("an entry").windows(32).any(|w| w == key), "{}", f.display());
    }
}

/// Without a key there is no cache. This is said once, and the command does its work.
#[test]
fn without_a_key_there_is_no_cache() {
    let p = Place::new("key-none");
    p.check("home", &[]);
    assert!(reused(&p.check("home", &[])) > 0);
    let key = p.key("home");
    let good = std::fs::read(&key).expect("the key");
    let refused = |more: &[(&str, &str)], says: &str| {
        for args in commands() {
            let out = p.vow("home", more, &args);
            assert_eq!(out.status, Some(0), "{args:?}: {}{}", out.stdout, out.stderr);
            assert_eq!(out.stderr.matches("cannot be used").count(), 1, "{args:?}: {}", out.stderr);
            assert!(out.stderr.contains(says) && !out.stdout.contains("unchanged"), "{args:?}: {}{}", out.stdout, out.stderr);
        }
        assert_eq!(reused(&p.check("home", more)), 0);
    };
    let mode = |m| std::fs::set_permissions(&key, std::fs::Permissions::from_mode(m)).expect("chmod");
    for m in [0o644, 0o640, 0o620] {
        mode(m);
        refused(&[], "it is not for its user alone; when it is deleted, the next run makes another");
    }
    mode(0o600);
    for wrong in [&b""[..], &good[1..], &[&good[..], b"x"].concat()] {
        std::fs::write(&key, wrong).expect("write");
        refused(&[], "this is no key");
    }
    std::fs::remove_file(&key).expect("rm");
    std::fs::write(p.dir.path("elsewhere"), &good).expect("write");
    std::fs::set_permissions(p.dir.path("elsewhere"), std::fs::Permissions::from_mode(0o600)).expect("chmod");
    std::os::unix::fs::symlink(p.dir.path("elsewhere"), &key).expect("link");
    refused(&[], "this is no key");
    std::fs::remove_file(&key).expect("rm");
    std::fs::write(&key, &good).expect("write");
    mode(0o600);
    assert!(reused(&p.check("home", &[])) > 0, "the key is there again");
    // Others could put another file there.
    let dir = p.dir.path("home/vow");
    std::fs::set_permissions(&dir, std::fs::Permissions::from_mode(0o777)).expect("chmod");
    refused(&[], "others can write to");
    std::fs::set_permissions(&dir, std::fs::Permissions::from_mode(0o700)).expect("chmod");
    // Nobody says where it is: a relative path would be in the project.
    for state in ["", "here"] {
        refused(&[("XDG_STATE_HOME", state)], "no home directory is set");
    }
    refused(&[(KEY_VAR, "short")], "a key has 32 or more");
    // Where it cannot be made.
    std::fs::write(p.dir.path("file"), "").expect("write");
    refused(&[("XDG_STATE_HOME", &p.dir.path("file").to_string_lossy())], "no key at");
}

/// A machine with an empty home for each job: with [`KEY_VAR`] the next one finds what the last one left, and without it nothing.
#[test]
fn a_key_from_the_environment() {
    let p = Place::new("key-ci");
    let (one, two) = ("one and thirty characters are too few"[..32].to_string(), "x".repeat(64));
    assert_eq!(reused(&p.check("job1", &[(KEY_VAR, &one)])), 0);
    assert!(!p.dir.path("job1").exists(), "no key is made then");
    assert!(reused(&p.check("job2", &[(KEY_VAR, &one)])) > 0);
    // A job that has not the secret, such as one for a change of somebody else, neither finds anything nor makes others find it.
    assert_eq!(reused(&p.check("job3", &[])), 0);
    assert_eq!(reused(&p.check("job4", &[(KEY_VAR, &one)])), 0);
    assert_eq!(reused(&p.check("job4", &[(KEY_VAR, &two)])), 0);
    // An empty variable is none.
    assert_eq!(reused(&p.check("job5", &[(KEY_VAR, "")])), 0);
    assert!(p.key("job5").exists());
}

/// In the home of a user, where the system has such things.
#[test]
fn the_key_is_in_the_home() {
    let p = Place::new("key-home");
    let home = p.dir.path("someone");
    let mut c = Command::new(vow_bin());
    c.args(["check", "main.vow"]).current_dir(p.dir.path(".")).env(vow_cli::CACHE_DIR_VAR, p.cache());
    c.env_remove(KEY_VAR).env_remove("XDG_STATE_HOME").env("HOME", &home);
    let out = run_cmd(&mut c, Duration::from_secs(120));
    assert!(out.status == Some(0) && out.stderr.is_empty(), "{}", out.stderr);
    let state = if cfg!(target_os = "macos") { "Library/Application Support" } else { ".local/state" };
    assert!(home.join(state).join("vow/key").is_file());
}
