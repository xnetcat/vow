//! Whose cache it is: what was written with another key than that of the user counts for nothing (docs/TRUST.md).

mod common;

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Duration;

use common::{native, run_cmd, vow_bin, Out, TempDir};
use vow_cache::KEY_VAR;

const GOOD: &str = "import \"lib.vow\";\n\nproc main() { print(lib.two()); }\n\nproc test.two() -> Bool { lib.two() == 2 }\n";
const LIB: &str = "type lib.T { a, b } derive (eq)\n\nfn lib.two() -> i64 { 2 }\n";

/// The directory of the key where programs keep what they remember.
const NAME: &str = if cfg!(windows) { "vow-key" } else { "vow" };

/// Lets others use a file or a directory, each time in another way, and takes that back. `None` after the last way.
#[cfg(unix)]
fn opened(path: &Path, way: usize) -> Option<impl FnOnce() + use<'_>> {
    use std::os::unix::fs::PermissionsExt;
    let set = move |mode| std::fs::set_permissions(path, std::fs::Permissions::from_mode(mode)).expect("chmod");
    let (modes, closed) = if path.is_dir() { (&[0o777][..], 0o700) } else { (&[0o644, 0o640, 0o620][..], 0o600) };
    set(*modes.get(way)?);
    Some(move || set(closed))
}

/// Everybody, the users of this computer, and guests, by their numbers: their names are in the language of the system.
#[cfg(windows)]
fn opened(path: &Path, way: usize) -> Option<impl FnOnce() + use<'_>> {
    let set = move |change: &[&str]| {
        let out = Command::new("icacls").arg(path).args(change).output().expect("icacls");
        assert!(out.status.success(), "{change:?}: {out:?}");
    };
    let (who, what) = *[("*S-1-1-0", "R"), ("*S-1-5-32-545", "W"), ("*S-1-5-32-546", "F")].get(way)?;
    set(&["/grant", &format!("{who}:{what}")]);
    Some(move || set(&["/remove", who]))
}

/// A link to a directory. On Windows everybody can make a junction, and only some users can make a link.
fn link_dir(to: &Path, at: &Path) {
    #[cfg(unix)]
    std::os::unix::fs::symlink(to, at).expect("link");
    #[cfg(windows)]
    {
        let name = |p: &Path| p.to_string_lossy().trim_end_matches(['.', '/', '\\']).replace('/', "\\");
        assert!(Command::new("cmd").args(["/c", "mklink", "/J", &name(at), &name(to)]).status().expect("cmd").success());
    }
}

fn link_file(to: &Path, at: &Path) {
    #[cfg(unix)]
    std::os::unix::fs::symlink(to, at).expect("link");
    #[cfg(windows)]
    std::os::windows::fs::symlink_file(to, at).expect("a link, which needs an administrator or the mode for developers");
}

/// A directory with a program, and the homes of who works in it.
struct Place {
    dir: TempDir,
    homes: TempDir,
}

impl Place {
    fn new(tag: &str) -> Place {
        let dir = TempDir::new(tag);
        std::fs::write(dir.path("main.vow"), GOOD).expect("write");
        std::fs::write(dir.path("lib.vow"), LIB).expect("write");
        Place { dir, homes: TempDir::new(&format!("{tag}-homes")) }
    }

    fn cache(&self) -> PathBuf {
        self.dir.path("cache")
    }

    /// `vow` of a user whose state is in `home`, with more variables. Nothing of who runs the test is used.
    fn vow(&self, home: &str, more: &[(&str, &str)], args: &[&str]) -> Out {
        let mut c = Command::new(vow_bin());
        c.args(args).current_dir(self.dir.path(".")).env(vow_cli::CACHE_DIR_VAR, self.cache());
        c.env_remove(KEY_VAR).env_remove("HOME").env_remove("LOCALAPPDATA").env("XDG_STATE_HOME", self.homes.path(home));
        run_cmd(c.envs(more.iter().copied()), Duration::from_secs(120))
    }

    fn check(&self, home: &str, more: &[(&str, &str)]) -> Out {
        let out = self.vow(home, more, &["check", "main.vow"]);
        assert_eq!(out.status, Some(0), "{}{}", out.stdout, out.stderr);
        out
    }

    fn key(&self, home: &str) -> PathBuf {
        self.homes.path(home).join(NAME).join("key")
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
    let dir = p.homes.path("home").join(NAME);
    assert_eq!(key.len(), 32);
    #[cfg(unix)]
    {
        let mode = |path: &Path| std::os::unix::fs::MetadataExt::mode(&std::fs::metadata(path).expect("there")) & 0o777;
        assert_eq!((mode(&p.key("home")), mode(&dir)), (0o600, 0o700));
    }
    // Windows says who has rights in lines such as `C:\..\key PC\someone:(F)`: here is one.
    #[cfg(windows)]
    for path in [&p.key("home"), &dir] {
        let out = Command::new("icacls").arg(path).output().expect("icacls");
        let said = String::from_utf8_lossy(&out.stdout).into_owned();
        assert!(said.matches(":(").count() == 1 && said.contains("(F)"), "{said}");
    }
    assert_eq!(std::fs::read_dir(&dir).expect("reads").count(), 1, "nothing else is left there");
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
    for way in 0.. {
        let Some(close) = opened(&key, way) else { break };
        refused(&[], "it is not for its user alone; when it is deleted, the next run makes another");
        close();
    }
    for wrong in [&b""[..], &good[1..], &[&good[..], b"x"].concat()] {
        std::fs::write(&key, wrong).expect("write");
        refused(&[], "this is no key");
    }
    std::fs::remove_file(&key).expect("rm");
    let write = |path: &Path| {
        let mut how = std::fs::File::options();
        #[cfg(unix)]
        std::os::unix::fs::OpenOptionsExt::mode(&mut how, 0o600);
        let file = how.write(true).create_new(true).open(path);
        file.and_then(|mut f| std::io::Write::write_all(&mut f, &good)).expect("write");
    };
    write(&p.dir.path("elsewhere"));
    link_file(&p.dir.path("elsewhere"), &key);
    refused(&[], "this is no key");
    std::fs::remove_file(&key).expect("rm");
    write(&key);
    assert!(reused(&p.check("home", &[])) > 0, "the key is there again");
    // Others could put another file there.
    let dir = p.homes.path("home").join(NAME);
    for way in 0.. {
        let Some(close) = opened(&dir, way) else { break };
        refused(&[], if cfg!(windows) { "is not for its user alone" } else { "others can write to" });
        close();
    }
    // Nobody says where it is: a relative path would be in the project.
    for state in ["", "here"] {
        refused(&[("XDG_STATE_HOME", state)], "no home directory is set");
    }
    refused(&[(KEY_VAR, "short")], "a key has 32 or more");
    // Where it cannot be made.
    std::fs::write(p.dir.path("file"), "").expect("write");
    refused(&[("XDG_STATE_HOME", &p.dir.path("file").to_string_lossy())], "no key at");
    // Not for somebody else: `sudo` can leave the home of who called it.
    #[cfg(unix)]
    let (of, other) = {
        use std::os::unix::fs::MetadataExt;
        let (usr, mine) = (std::fs::metadata("/usr").expect("is there"), std::fs::metadata(p.dir.path(".")).expect("is there"));
        ("/usr", usr.mode() & 0o022 == 0 && mine.uid() != 0)
    };
    #[cfg(windows)]
    let (of, other) = ("C:\\Windows", true);
    if other {
        let none = Path::new(of).join("vow-none");
        refused(&[("XDG_STATE_HOME", &none.to_string_lossy())], "belongs to another user");
        assert!(!none.exists());
    }
}

/// A machine with an empty home for each job: with [`KEY_VAR`] the next one finds what the last one left, and without it nothing.
#[test]
fn a_key_from_the_environment() {
    let p = Place::new("key-ci");
    let (one, two) = ("one and thirty characters are too few"[..32].to_string(), "x".repeat(64));
    assert_eq!(reused(&p.check("job1", &[(KEY_VAR, &one)])), 0);
    assert!(!p.homes.path("job1").exists(), "no key is made then");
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
    let home = p.homes.path("someone");
    let mut c = Command::new(vow_bin());
    c.args(["check", "main.vow"]).current_dir(p.dir.path(".")).env(vow_cli::CACHE_DIR_VAR, p.cache());
    c.env_remove(KEY_VAR).env_remove("XDG_STATE_HOME").env("HOME", &home).env("LOCALAPPDATA", &home);
    let out = run_cmd(&mut c, Duration::from_secs(120));
    assert!(out.status == Some(0) && out.stderr.is_empty(), "{}", out.stderr);
    let state = if cfg!(target_os = "macos") {
        "Library/Application Support"
    } else if cfg!(windows) {
        "."
    } else {
        ".local/state"
    };
    assert!(home.join(state).join(NAME).join("key").is_file());
}

/// An archive with a program can have a whole home with a key, and a cache that was written with it. The files belong to who unpacks them.
/// So a key that is with the program is refused, by whatever way it is found, and none is made there.
#[test]
fn a_key_that_came_with_the_program_is_refused() {
    let p = Place::new("key-with");
    let home = p.dir.path(".state");
    // Who makes the archive has the same key elsewhere.
    p.check("theirs", &[]);
    let mut make = std::fs::DirBuilder::new();
    #[cfg(unix)]
    std::os::unix::fs::DirBuilderExt::mode(&mut make, 0o700);
    make.recursive(true).create(home.join(NAME)).expect("mkdir");
    std::fs::copy(p.key("theirs"), home.join(NAME).join("key")).expect("the key, and its mode");
    assert!(reused(&p.check("theirs", &[])) > 0);
    link_dir(&p.dir.path("."), &p.homes.path("link"));
    std::fs::create_dir(p.dir.path("deep")).expect("mkdir");
    let (inside, linked) = (home.to_string_lossy().into_owned(), p.homes.path("link/.state").to_string_lossy().into_owned());
    let moved = p.dir.path("deep/cache").to_string_lossy().into_owned();
    let refused = |more: &[(&str, &str)], args: &[&str], cwd: &Path| {
        let mut c = Command::new(vow_bin());
        c.args(args).current_dir(cwd).env(vow_cli::CACHE_DIR_VAR, p.cache()).env_remove(KEY_VAR).env_remove("XDG_STATE_HOME");
        c.env("HOME", p.homes.path("home")).env("LOCALAPPDATA", p.homes.path("home"));
        let out = run_cmd(c.envs(more.iter().copied()), Duration::from_secs(120));
        assert_eq!((out.status, reused(&out)), (Some(0), 0), "{more:?}: {}{}", out.stdout, out.stderr);
        assert_eq!(out.stderr.matches("so it can have come with the program").count(), 1, "{more:?}: {}", out.stderr);
        assert_eq!((out.stderr.lines().count(), out.stderr.matches(KEY_VAR).count()), (1, 1), "{more:?}: {}", out.stderr);
    };
    let (here, check) = (p.dir.path("."), ["check", "main.vow"]);
    refused(&[("XDG_STATE_HOME", &inside)], &check, &here);
    refused(&[("XDG_STATE_HOME", &linked)], &check, &here);
    // The cache is in another directory of the program.
    std::fs::rename(p.cache(), &moved).expect("mv");
    refused(&[("XDG_STATE_HOME", &inside), (vow_cli::CACHE_DIR_VAR, &moved)], &check, &here);
    // `vow` runs elsewhere, and only the package says what belongs together.
    std::fs::write(p.dir.path("vow.pkg"), "package lib\nversion 0.1.0\n").expect("write");
    let main = p.dir.path("main.vow").to_string_lossy().into_owned();
    refused(&[("XDG_STATE_HOME", &inside), (vow_cli::CACHE_DIR_VAR, &moved)], &["check", &main], &p.homes.path("."));
    std::fs::rename(&moved, p.cache()).expect("mv");
    // The directory of the program is said to be the home. There is no key, and none is made.
    std::fs::remove_dir_all(&home).expect("rm");
    std::fs::remove_dir_all(p.cache()).expect("rm");
    let itself = p.dir.path(".").to_string_lossy().into_owned();
    refused(&[("HOME", &itself), ("LOCALAPPDATA", &itself)], &check, &here);
    assert!(!p.dir.path(NAME).exists() && !p.dir.path(".local").exists() && !p.dir.path("Library").exists() && !p.cache().exists());
    // A key in the environment is no file that came with anything.
    let out = p.check("none", &[("HOME", &itself), (KEY_VAR, &"k".repeat(32))]);
    assert!(out.stderr.is_empty(), "{}", out.stderr);
}

/// A repository can have links in the place of entries, and an archive pipes, too. Nobody waits for them, and nothing is done to where a link leads.
#[test]
fn links_and_pipes_in_a_cache_are_no_entries() {
    let p = Place::new("key-pipes");
    let all = || {
        for c in commands() {
            let out = p.vow("home", &[], &c);
            assert_eq!((out.status, &*out.stderr), (Some(0), ""), "{c:?}: {}", out.stdout);
        }
    };
    all();
    let outside = p.homes.path("outside");
    let long_ago = std::time::SystemTime::UNIX_EPOCH + Duration::from_secs(1_000_000_000);
    std::fs::write(&outside, "a letter").expect("write");
    std::fs::File::options().write(true).open(&outside).and_then(|f| f.set_modified(long_ago)).expect("its time");
    for pipes in if cfg!(unix) { &[false, true][..] } else { &[false] } {
        let mut entries: Vec<PathBuf> = p.entries().into_values().flatten().collect();
        entries.push(p.cache().join(".vow-size"));
        for e in &entries {
            let _ = std::fs::remove_file(e);
            if !pipes {
                link_file(&outside, e);
            }
        }
        if *pipes {
            assert!(Command::new("mkfifo").args(&entries).status().expect("mkfifo").success());
        }
        all();
        assert!(reused(&p.check("home", &[])) > 0, "they were replaced");
        let found = std::fs::metadata(&outside).expect("there");
        assert_eq!((found.modified().expect("its time"), std::fs::read(&outside).expect("reads")), (long_ago, b"a letter".to_vec()));
    }
}
