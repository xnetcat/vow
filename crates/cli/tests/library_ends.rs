//! Which procs of the library have no known end (docs/LANGUAGE.md 5.12). `library_ends/left.txt` has those with a reason of their own, and
//! `library_ends/calls.txt` those that only call one without an end, each with one that it calls. Every other proc must end. So a new loop
//! without an end is seen here, and so is a new call that takes the end from all that lead to it.
//!
//! The modules that are only for windows on a desktop (`WINDOW_MODULES`) are not looked at: which of them there are depends on the system.

mod common;
use common::*;

use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::process::Command;
use std::time::Duration;

use vow_cli::load::load;
use vow_cli::{check_loaded, new_checker, FIRST_USER_FILE, STD_MODULES};
use vow_core::{Decl, Ends, FnKind};

const LEFT: &str = include_str!("library_ends/left.txt");
const CALLS: &str = include_str!("library_ends/calls.txt");

/// The proc without a known end that a place calls. That is no reason of its own.
fn called(what: &str) -> Option<&str> {
    what.strip_prefix("calls `")?.strip_suffix("`, which may go on for ever")
}

/// The lines of a list, each with its number, without notes.
fn lines(list: &str) -> impl Iterator<Item = (usize, &str)> {
    (1..).zip(list.lines()).filter(|(_, l)| !l.is_empty() && !l.starts_with('#'))
}

#[test]
fn a_proc_without_an_end_is_in_the_list() {
    vow_cli::processors::choose().unwrap();
    let mut listed: BTreeMap<&str, usize> = BTreeMap::new();
    for (i, line) in lines(LEFT) {
        assert!(listed.insert(line, i).is_none(), "left.txt:{i}: `{line}` is there twice");
    }
    let mut callers: BTreeMap<&str, (usize, &str)> = BTreeMap::new();
    for (i, line) in lines(CALLS) {
        let (name, by) = line.split_once(" calls ").unwrap_or_else(|| panic!("calls.txt:{i}: `{line}` is not `NAME calls NAME`"));
        assert!(callers.insert(name, (i, by)).is_none(), "calls.txt:{i}: `{name}` is there twice");
    }
    vow_kernel::with_big_stack(|| {
        let imports: String = STD_MODULES.iter().map(|(name, _)| format!("import \"std/{name}\";\n")).collect();
        let loaded = load("all.vow", Some(imports + "proc main() -> i64 { 0 }\n"), FIRST_USER_FILE).expect("the library loads");
        let checked = check_loaded(new_checker(true, false), &loaded);
        assert!(checked.ok(), "{:?}", checked.diags.first());
        let env = checked.checker.env();
        let (mut ends, mut unknown, mut wrong) = (0, 0, String::new());
        for f in env.decls().into_iter().flat_map(Decl::fns).filter(|f| f.kind == FnKind::Proc) {
            if f.ends != Ends::Unsaid {
                ends += 1;
                continue;
            }
            unknown += 1;
            let places = env.endless(&f.name);
            let Some(e) = places.iter().find(|e| called(&e.what).is_none()) else {
                let calls: Vec<&str> = places.iter().filter_map(|e| called(&e.what)).collect();
                match callers.remove(&*f.name) {
                    Some((_, by)) if calls.contains(&by) => {}
                    Some((i, by)) => writeln!(wrong, "calls.txt:{i}: `{}` does not call `{by}`, but `{}`", f.name, calls[0]).unwrap(),
                    None => writeln!(wrong, "`{}` has no known end any more. For calls.txt:\n{0} calls {}", f.name, calls[0]).unwrap(),
                }
                continue;
            };
            if listed.remove(&*f.name).is_none() {
                let source = checked.sources.get(e.span.file as usize);
                let at =
                    source.map_or(String::new(), |s| format!("{}:{}", s.path, s.text[..e.span.start as usize].matches('\n').count() + 1));
                writeln!(wrong, "{at}: `{}` has no known end: it {}", f.name, e.what).unwrap();
            }
        }
        for (name, line) in listed {
            writeln!(wrong, "left.txt:{line}: `{name}` ends now, or only calls others that do not. Take it out of the list").unwrap();
        }
        for (name, (line, _)) in callers {
            writeln!(wrong, "calls.txt:{line}: `{name}` ends now, or is in left.txt. Take it out of the list").unwrap();
        }
        assert!(
            wrong.is_empty(),
            "{wrong}\nSay why it ends (docs/LANGUAGE.md 5.12), or write it into crates/cli/tests/library_ends/left.txt with the reason; one that \
             only calls another without an end goes into calls.txt"
        );
        println!("{ends} procs end and {unknown} do not"); // For docs/ROADMAP.md.
    });
}

/// Builds `library_ends/NAME.vow`, whose `main` says `ends`, and runs it.
fn runs(name: &str) -> String {
    let dir = TempDir::new("library-ends");
    let exe = dir.path("t");
    let file = format!("{}/tests/library_ends/{name}.vow", env!("CARGO_MANIFEST_DIR"));
    let out = vow(&["build", &file, "-o", exe.to_str().unwrap()]);
    assert_eq!(out.status, Some(0), "{}", out.stderr);
    let out = run_cmd(&mut Command::new(&exe), Duration::from_secs(120));
    assert_eq!(out.status, Some(0), "{}{}", out.stdout, out.stderr);
    out.stdout
}

/// Input that is deep, long, cut off or broken gets an answer from every parser of the library, and the compiler knows that it comes.
#[test]
fn every_parser_ends() {
    assert_eq!(runs("parsers"), include_str!("library_ends/parsers.expected"));
}

/// Channels, tasks, cells and work that is divided among threads: the end of a channel frees what is in it, and that ends.
#[test]
fn a_program_with_channels_and_tasks_ends() {
    assert_eq!(runs("threads"), include_str!("library_ends/threads.expected"));
}
