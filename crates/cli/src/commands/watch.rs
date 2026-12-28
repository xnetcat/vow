//! `vow check --watch` and `vow test --watch`: the same command again after each change of a file that it can depend on.
//!
//! Each round is a process of its own, the command without `--watch`. So it says exactly what the command says, and one
//! that a change makes pointless is ended in the middle. What a round learns is in the cache directory, where the next one finds
//! it. The files are looked at ten times a second, which works on every system and file system.

use std::collections::BTreeMap;
use std::io::{IsTerminal, Write};
use std::path::{Path, PathBuf};
use std::process::{Child, Command};
use std::time::{Duration, Instant, SystemTime};

use super::Failure;
use crate::files::number_of;
use crate::load::{self, package_dir};
use crate::pkg::manifest::{LOCK, MANIFEST};
use crate::{complain, processors, FIRST_USER_FILE};

/// How often the files are looked at, unless a look takes more than a twentieth of this.
const PAUSE: Duration = Duration::from_millis(100);
/// An editor may write a file in several steps. Nothing starts before two looks this far apart see the same.
const SETTLE: Duration = Duration::from_millis(20);
/// The most files of one directory tree that are watched.
const MAX_FILES: usize = 20_000;

/// The option that brings a command here.
pub const WATCH: &str = "--watch";

/// What tells one version of a file from another.
type Stamp = (Option<SystemTime>, u64, u64);
type Seen = BTreeMap<PathBuf, Stamp>;

/// The options of the commands here that take a value.
const VALUES: &[&str] = &[
    "--filter",
    "--timeout",
    "--memory",
    "--jobs",
    "--cases",
    "--seed",
    "--shrink",
    "--schedules",
    "--order",
    "--replay",
    "--std",
    "--most",
    "--rule",
];

/// The arguments, each with whether it is the value of the option before it, and then it is no option itself.
fn words(argv: &[String]) -> impl Iterator<Item = (&String, bool)> {
    argv.iter().scan(false, |next, a| {
        let value = std::mem::take(next);
        *next = !value && VALUES.contains(&a.as_str());
        Some((a, value))
    })
}

/// Whether the command `argv` is to be repeated. What follows `--` belongs to a program.
pub fn asked(argv: &[String]) -> bool {
    matches!(argv.first().map(String::as_str), Some("check" | "test" | "lint"))
        && words(argv).filter(|(_, value)| !value).take_while(|(a, _)| *a != "--").any(|(a, _)| a == WATCH)
}

fn stamp(path: &Path) -> Option<Stamp> {
    let m = std::fs::metadata(path).ok()?;
    Some((m.modified().ok(), m.len(), number_of(&m)))
}

/// The files of the tree at `dir` that a program can be made of, without hidden directories.
fn tree(dir: &Path, seen: &mut Seen) {
    let mut todo = vec![dir.to_path_buf()];
    while let Some(at) = todo.pop() {
        for entry in std::fs::read_dir(&at).into_iter().flatten().flatten() {
            let (name, path) = (entry.file_name(), entry.path());
            if name.to_string_lossy().starts_with('.') || seen.len() >= MAX_FILES {
                continue;
            }
            let Ok(kind) = entry.file_type() else { continue };
            if kind.is_dir() {
                todo.push(path);
            } else if path.extension().is_some_and(|x| x == "vow") || name == MANIFEST || name == LOCK {
                seen.extend(stamp(&path).map(|s| (path, s)));
            }
        }
    }
}

/// Where the files are that the command can depend on.
struct Places {
    /// The package around each root, or its directory.
    dirs: Vec<PathBuf>,
    /// What the programs import from elsewhere.
    others: Vec<PathBuf>,
}

impl Places {
    fn of(roots: &[PathBuf]) -> Places {
        let mut dirs: Vec<PathBuf> = Vec::new();
        for root in roots {
            let canon = vow_lsp::engine::identity(root);
            let dir = package_dir(&canon).or_else(|| canon.parent().map(Path::to_path_buf));
            dirs.extend(dir.filter(|d| !dirs.contains(d)));
        }
        let mut others = Vec::new();
        for root in roots.iter().filter(|r| r.is_file()) {
            let Ok(loaded) = load::load(&root.to_string_lossy(), None, FIRST_USER_FILE) else { continue };
            let outside = |f: &load::LoadedFile| !f.library && !f.verified && !dirs.iter().any(|d| f.canon.starts_with(d));
            others.extend(loaded.files.into_iter().filter(outside).map(|f| f.canon));
        }
        Places { dirs, others }
    }

    /// The files as they are now.
    fn look(&self) -> Seen {
        let mut seen = Seen::new();
        for dir in &self.dirs {
            tree(dir, &mut seen);
        }
        for file in &self.others {
            seen.extend(stamp(file).map(|s| (file.clone(), s)));
        }
        seen
    }

    /// The files if they are not what they were.
    fn changed(&self, seen: &Seen) -> Option<Seen> {
        let now = self.look();
        (now != *seen).then_some(now)
    }
}

fn start(argv: &[String]) -> Result<Child, Failure> {
    let me = std::env::current_exe().map_err(|e| Failure::Io(format!("cannot find the program itself: {e}")))?;
    let args = words(argv).filter(|(a, value)| *value || *a != WATCH).map(|(a, _)| a);
    let threads = processors::all_but_one().map(|n| (processors::THREADS_VAR, n.to_string()));
    Command::new(me).args(args).envs(threads).spawn().map_err(|e| Failure::Io(format!("cannot start a round: {e}")))
}

/// The files that the command names.
fn roots(argv: &[String]) -> Vec<PathBuf> {
    words(argv).skip(1).filter(|(a, value)| !value && !a.starts_with('-')).map(|(a, _)| PathBuf::from(a)).collect()
}

/// Repeats the command until something ends this process.
pub fn watch(argv: &[String]) -> Result<u8, Failure> {
    let mut roots = roots(argv);
    if roots.is_empty() {
        // Any file of the package stands for it.
        roots.push(super::project::current_package()?.join(MANIFEST));
    }
    let screen = std::io::stdout().is_terminal() && !words(argv).any(|(a, value)| !value && a == "--json");
    let mut places = Places::of(&roots);
    let mut seen = places.look();
    if seen.is_empty() {
        return Err(Failure::Io("there is no file to watch".into()));
    }
    let mut first = true;
    let mut pause = PAUSE;
    loop {
        if screen {
            let _ = std::io::stdout().write_all(b"\x1b[2J\x1b[H").and_then(|()| std::io::stdout().flush());
        } else if !first {
            complain!("---- changed, once more");
        }
        first = false;
        let mut round = start(argv)?;
        let mut running = true;
        let now = loop {
            std::thread::sleep(pause);
            if running && !matches!(round.try_wait(), Ok(None)) {
                running = false;
                complain!("watching {} files; Ctrl-C ends it", seen.len());
            }
            let begun = Instant::now();
            let now = places.changed(&seen);
            pause = PAUSE.max(begun.elapsed() * 20);
            if let Some(now) = now {
                break now;
            }
        };
        if running {
            let _ = round.kill();
            let _ = round.wait();
        }
        seen = now;
        while let Some(now) = {
            std::thread::sleep(SETTLE);
            places.changed(&seen)
        } {
            seen = now;
        }
        places = Places::of(&roots);
        seen = places.look();
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn words(line: &str) -> Vec<String> {
        line.split_whitespace().map(String::from).collect()
    }

    #[test]
    fn only_its_own_option_repeats_a_command() {
        assert!(asked(&words("check a.vow --watch")) && asked(&words("test --watch")));
        assert!(!asked(&words("check a.vow")) && !asked(&words("run a.vow -- --watch")) && !asked(&words("fmt --watch")));
    }

    #[test]
    fn the_value_of_an_option_is_no_option() {
        assert!(!asked(&words("test a.vow --filter --watch")) && asked(&words("test --filter --watch --watch")));
        assert!(!asked(&words("lint --rule --watch")) && asked(&words("test --filter -- --watch")));
        // Every option with a value is known here.
        for c in super::super::help::ALL.iter().filter(|c| ["check", "test", "lint"].contains(&c.name)) {
            for name in c.words() {
                assert_eq!(c.takes_value(name), VALUES.contains(&name), "`{name}` of `vow {}`", c.name);
            }
        }
    }

    #[test]
    fn the_value_of_an_option_is_no_file() {
        assert_eq!(roots(&words("test a.vow --filter b.vow --rerun --watch c.vow")), [PathBuf::from("a.vow"), PathBuf::from("c.vow")]);
        assert!(roots(&words("test --watch")).is_empty());
    }
}
