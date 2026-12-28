//! `std/dir.vow`: what is below an open directory, whatever somebody else puts there.

mod outside;

use outside::*;

fn dirs() -> &'static Program {
    program("crates/cli/tests/dirs/dirs.vow")
}

/// What the program says about each of the lines: only the answers.
fn said(target: Target, dir: &Dir, at: &str, lines: &[&str]) -> Vec<String> {
    let ran = dirs().run(target, &[at], (lines.join("\n") + "\n").as_bytes(), &dir.0);
    assert_eq!(ran.status, Some(0), "{target:?}: {}", String::from_utf8_lossy(&ran.stderr));
    let text = ran.text().to_owned();
    let all: Vec<&str> = text.lines().collect();
    assert_eq!(all.len(), lines.len(), "{target:?}: {text}");
    all.iter().zip(lines).map(|(a, line)| a.strip_prefix(&format!("{line}: ")).unwrap_or_else(|| panic!("{a}")).to_owned()).collect()
}

/// Each line with its answer.
fn check(target: Target, dir: &Dir, at: &str, cases: &[(&str, &str)]) {
    let lines: Vec<&str> = cases.iter().map(|c| c.0).collect();
    let said = said(target, dir, at, &lines);
    // The WASI of Node lists no directory on Windows.
    let no_lists = cfg!(windows) && target == Target::Wasi;
    let wants = cases.iter().map(|(line, want)| if no_lists && line.starts_with("list|") { NOT_THERE } else { *want });
    let wrong: Vec<String> = said
        .iter()
        .zip(&lines)
        .zip(wants)
        .filter(|((got, _), want)| *got != want)
        .map(|((got, line), want)| format!("{line}: {got} and not {want}"))
        .collect();
    assert!(wrong.is_empty(), "{target:?}: {wrong:#?}");
}

const NOT_FOUND: &str = "2";
#[cfg(unix)]
const DENIED: &str = "13";
const EXISTS: &str = "17";
const NOT_DIRECTORY: &str = "20";
const IS_DIRECTORY: &str = "21";
const INVALID: &str = "22";
const NOT_THERE: &str = "38";
const NOT_EMPTY: &str = "39";

/// Every target runs, also after one that failed: a system that only CI has shows all its differences at once.
#[test]
fn files_and_directories_below_one() {
    let failed: Vec<Target> = WITH_WASI.into_iter().filter(|target| std::panic::catch_unwind(|| below_one(*target)).is_err()).collect();
    assert!(failed.is_empty(), "{failed:?}");
}

fn below_one(target: Target) {
    let dir = Dir::new("dirs");
    std::fs::create_dir(dir.path("top")).expect("a directory");
    std::fs::write(dir.path("out"), "out").expect("a file");
    check(
        target,
        &dir,
        "top",
        &[
            ("list|.", ""),
            ("about|.", "directory"),
            ("read|a", NOT_FOUND),
            ("read|a/b", NOT_FOUND),
            ("write|a/b/x|one", "ok"),
            ("list|a/b", "x,"),
            ("about|a/b/x", "3"),
            ("about|a/b", "directory"),
            ("write|a/b/x|two!", "ok"),
            ("read|a/b/x", "two!"),
            ("read|./a//b/../b/x", "two!"),
            ("new|a/b/x|three", EXISTS),
            ("new|a/b/y|three", "ok"),
            ("create|a/b/y", EXISTS),
            ("create|a/b/z", "ok"),
            ("drop|a/b/w", "ok"),
            ("list|a/b", "x,y,z,"),
            ("place|a/b/y|a/b/x", EXISTS),
            ("place|a/b/y|y", "ok"),
            ("rename|y|a/b/x", "ok"),
            ("read|a/b/x", "three"),
            ("place|none|other", NOT_FOUND),
            ("make|a/b", "ok"),
            ("make|m/n/o", "ok"),
            ("make|.", "ok"),
            ("make|a/b/x/c", NOT_DIRECTORY),
            ("write|a/b/x/c|no", NOT_DIRECTORY),
            ("read|a/b", IS_DIRECTORY),
            ("read|.", IS_DIRECTORY),
            ("write|.|no", IS_DIRECTORY),
            ("remove_dir|m/n", NOT_EMPTY),
            ("remove_dir|m/n/o", "ok"),
            ("remove_dir|a/b/x", NOT_DIRECTORY),
            ("remove_dir|.", INVALID),
            ("remove|a/b/z", "ok"),
            ("remove|a/b/z", NOT_FOUND),
            ("list|a/b", "x,"),
            // Nothing of this is a path in the directory.
            ("read|../out", INVALID),
            ("read|a/../../out", INVALID),
            ("write|/out|no", INVALID),
            ("rename|a/b/x|../in", INVALID),
            ("read|", INVALID),
            ("read|a\\b", INVALID),
            ("enter|a", "ok"),
            ("read|b/x", "three"),
            ("read|../out", INVALID),
            ("rename_new|top/a/b/x|top/x", "ok"),
            ("rename_new|top/x|out", EXISTS),
            // Files called as those that `dir` makes on the way.
            ("new|.vow-0.part|a", "ok"),
            ("new|.vow-0.new|b", "ok"),
            ("new|.vow-0.part|c", EXISTS),
            ("write|.vow-0.new|d", "ok"),
            ("list|.", ".vow-0.new,.vow-0.part,b,"),
            ("read|.vow-0.part", "a"),
            ("read|.vow-0.new", "d"),
        ],
    );
    assert_eq!(std::fs::read(dir.path("out")).expect("a file"), b"out");
    assert_eq!(std::fs::read(dir.path("top/x")).expect("a file"), b"three");
    // WASI does not say that it is on Windows.
    if cfg!(windows) && target != Target::Wasi {
        check(target, &dir, "top", &[("rename_new|top\\x|.\\top\\w", "ok"), ("read|w", "three")]);
    }
}

/// No link is followed below the directory, wherever it stands and whatever it leads to; what only names it is about the link itself.
#[cfg(unix)]
#[test]
fn links_below_a_directory() {
    use std::os::unix::fs::symlink;
    for target in WITH_WASI {
        let dir = Dir::new("dir-links");
        std::fs::create_dir_all(dir.path("top/real")).expect("a directory");
        std::fs::create_dir(dir.path("else")).expect("a directory");
        std::fs::write(dir.path("else/x"), "secret").expect("a file");
        std::fs::write(dir.path("top/real/x"), "mine").expect("a file");
        for (to, at) in [("../else", "out"), ("real", "in"), ("../else/x", "file"), ("nowhere", "gone"), ("loop", "loop")] {
            symlink(to, dir.path("top").join(at)).expect("a link");
        }
        let lines: Vec<String> = [
            "read|out/x",
            "write|out/x|no",
            "write|out/y|no",
            "new|out/y|no",
            "create|out/y",
            "append|out/x",
            "list|out",
            "make|out/d",
            "make|out",
            "remove|out/x",
            "remove_dir|out",
            "rename|out/x|x",
            "rename|real/x|out/y",
            "place|real/x|out/y",
            "about|out/x",
            "enter|out",
            "read|in/x",
            "write|in/y|no",
            "read|file",
            "append|file",
            "read|gone",
            "append|gone",
            "create|gone",
            "read|loop",
            "write|loop/x|no",
            "read|real/../out/x",
        ]
        .into_iter()
        .map(String::from)
        .collect();
        let lines: Vec<&str> = lines.iter().map(|s| &**s).collect();
        for (line, got) in lines.iter().zip(said(target, &dir, "top", &lines)) {
            // The size of a file is a number, too.
            let good =
                if line.starts_with("about") { got == NOT_DIRECTORY } else { got.parse::<i64>().is_ok() || got.starts_with("draft ") };
            assert!(good, "{target:?}: {line}: {got}");
        }
        // A link that has the name of a draft is passed over.
        symlink("nowhere", dir.path("top/real/.vow-0.part")).expect("a link");
        check(
            target,
            &dir,
            "top",
            &[("new|real/z|z", "ok"), ("create|real/.vow-0.part", EXISTS), ("remove|real/.vow-0.part", "ok"), ("remove|real/z", "ok")],
        );
        assert_eq!(std::fs::read(dir.path("else/x")).expect("a file"), b"secret");
        assert_eq!(std::fs::read_dir(dir.path("else")).expect("a list").count(), 1);
        assert!(!dir.path("top/nowhere").exists() && !dir.path("top/real/y").exists());
        check(
            target,
            &dir,
            "top",
            &[
                ("about|out", "link"),
                ("about|gone", "link"),
                ("list|.", "file,gone,in,loop,out,real,"),
                ("list|out", NOT_DIRECTORY),
                ("list|gone", NOT_DIRECTORY),
                ("rename|gone|real/gone", "ok"),
                ("remove|real/gone", "ok"),
                // Written over is the link and not the file.
                ("write|file|new", "ok"),
                ("read|file", "new"),
                ("remove|loop", "ok"),
                ("remove|out", "ok"),
                ("list|.", "file,in,real,"),
            ],
        );
        assert_eq!(std::fs::read(dir.path("else/x")).expect("a file"), b"secret");
        // The path of the directory itself is the program's own: links in it lead on.
        symlink("top", dir.path("other")).expect("a link");
        check(target, &dir, "other", &[("read|real/x", "mine"), ("enter|real", "ok"), ("read|x", "mine")]);
    }
}

/// A directory stays the one that was opened, and a draft ends where it began. `node:wasi` keeps the path of an open directory and not the directory, so
/// it is left out here, and so is Node outside of Linux.
#[cfg(unix)]
#[test]
fn a_directory_that_is_replaced() {
    let node: &[Target] = if cfg!(target_os = "linux") { &[Target::Wasm] } else { &[] };
    for &target in [Target::Native, Target::Plain].iter().chain(node) {
        let dir = Dir::new("dir-late");
        for (name, late, there) in [("a", "late", false), ("b", "late", true), ("c", "late new", false), ("d", "late new", true)] {
            std::fs::create_dir_all(dir.path(&format!("top/{name}"))).expect("a directory");
            if there {
                std::fs::write(dir.path(&format!("top/{name}/x")), "old").expect("a file");
            }
            std::fs::create_dir(dir.path(&format!("victim-{name}"))).expect("a directory");
            std::os::unix::fs::symlink(format!("../victim-{name}"), dir.path(&format!("link-{name}"))).expect("a link");
            let line = format!("{late}|{name}/x|top/{name}|top/{name}-was|link-{name}");
            let kept = !there || late == "late";
            check(target, &dir, "top", &[(&line, if kept { "ok" } else { EXISTS })]);
            assert!(dir.path(&format!("top/{name}")).is_symlink(), "{target:?}: {line}");
            assert_eq!(std::fs::read_dir(dir.path(&format!("victim-{name}"))).expect("a list").count(), 0, "{target:?}: {line}");
            let names: Vec<_> = std::fs::read_dir(dir.path(&format!("top/{name}-was")))
                .expect("a list")
                .map(|e| e.expect("an entry").file_name())
                .collect();
            assert_eq!(names, ["x"], "{target:?}: {line}");
            assert_eq!(std::fs::read(dir.path(&format!("top/{name}-was/x"))).expect("a file"), if kept { &b"late"[..] } else { b"old" });
        }
    }
}

/// Puts a link to `victim` in the place of the directory `at` and takes it away again, until `f` is done.
#[cfg(unix)]
fn while_swapped(dir: &Dir, at: &str, f: impl FnOnce()) {
    use std::sync::atomic::{AtomicBool, Ordering};
    let (at, away, link) = (dir.path(at), dir.path("away"), dir.path("link"));
    std::os::unix::fs::symlink(dir.path("victim"), &link).expect("a link");
    let over = AtomicBool::new(false);
    struct Over<'a>(&'a AtomicBool);
    impl Drop for Over<'_> {
        fn drop(&mut self) {
            self.0.store(true, Ordering::SeqCst);
        }
    }
    std::thread::scope(|s| {
        s.spawn(|| {
            while !over.load(Ordering::SeqCst) {
                // The program may have made a new directory there in the meantime: then this round changes nothing.
                if std::fs::rename(&at, &away).is_ok() {
                    let there = std::fs::rename(&link, &at).is_ok();
                    std::thread::yield_now();
                    if there {
                        std::fs::rename(&at, &link).expect("the link");
                    }
                    if std::fs::rename(&away, &at).is_err() {
                        std::fs::remove_dir_all(&away).expect("the directory");
                    }
                }
            }
        });
        let _over = Over(&over);
        f();
    });
}

/// Another process puts a link in the place of a directory again and again, and nothing arrives where that leads.
#[cfg(unix)]
#[test]
fn a_link_that_comes_and_goes() {
    let dir = Dir::new("dir-race");
    std::fs::create_dir_all(dir.path("top/a/b")).expect("a directory");
    std::fs::create_dir_all(dir.path("victim/b")).expect("a directory");
    while_swapped(&dir, "top/a", || {
        // Either thread can stand still for a while: until some files were written and some refused.
        let (mut tried, mut done) = (0, 0);
        for round in 0..1000 {
            let ran = dirs().run(Target::Native, &["top", "2000"], b"", &dir.0);
            tried += 2000;
            done += ran.text().trim().parse::<i64>().expect("a number");
            if 10 <= round && 0 < done && done < tried {
                return;
            }
        }
        panic!("{done} of {tried} files were written");
    });
    assert_eq!(std::fs::read_dir(dir.path("victim/b")).expect("a list").count(), 0);
    assert_eq!(std::fs::read_dir(dir.path("victim")).expect("a list").count(), 1);
}

/// The same with the files of an archive.
#[cfg(unix)]
#[test]
fn an_archive_and_a_link_that_comes_and_goes() {
    let dir = Dir::new("archive-race");
    std::fs::create_dir_all(dir.path("from/a/b")).expect("a directory");
    for i in 0..400 {
        std::fs::write(dir.path(&format!("from/a/b/{i}")), "text").expect("a file");
    }
    std::fs::create_dir_all(dir.path("victim/b")).expect("a directory");
    std::fs::create_dir_all(dir.path("to/a/b")).expect("a directory");
    let varc = program("examples/tools/varc/varc.vow");
    let ran = varc.run(Target::Native, &["pack", "from", "x.tar"], b"", &dir.0);
    assert_eq!(ran.status, Some(0), "{ran:?}");
    while_swapped(&dir, "to/a", || {
        for _ in 0..20 {
            varc.run(Target::Native, &["unpack", "x.tar", "to"], b"", &dir.0);
        }
    });
    assert_eq!(std::fs::read_dir(dir.path("victim/b")).expect("a list").count(), 0);
    assert_eq!(std::fs::read_dir(dir.path("victim")).expect("a list").count(), 1);
}

/// A pipe in the directory holds nobody up, and a directory that may be passed through but not be read is gone through.
#[cfg(unix)]
#[test]
fn what_is_no_file_and_what_cannot_be_read() {
    use std::os::unix::fs::PermissionsExt;
    let dir = Dir::new("dir-odd");
    std::fs::create_dir_all(dir.path("top/dark")).expect("a directory");
    std::fs::write(dir.path("top/dark/x"), "seen").expect("a file");
    assert!(std::process::Command::new("mkfifo").arg(dir.path("top/pipe")).status().expect("mkfifo").success());
    std::fs::set_permissions(dir.path("top/dark"), std::fs::Permissions::from_mode(0o300)).expect("mode");
    for target in WITH_WASI {
        check(target, &dir, "top", &[("read|pipe", INVALID)]);
        // Linux opens it as a place alone, for which WASI has no word.
        if cfg!(target_os = "linux") && target != Target::Wasi {
            check(target, &dir, "top", &[("write|dark/y|new", "ok"), ("read|dark/x", "seen")]);
            // Root may read every directory.
            if std::fs::read_dir(dir.path("top/dark")).is_err() {
                check(target, &dir, "top", &[("list|dark", DENIED)]);
            }
        }
    }
    std::fs::set_permissions(dir.path("top/dark"), std::fs::Permissions::from_mode(0o700)).expect("mode");
}

/// A page takes a link to a file of its directory for that file, also by way of another link, and none that leads out of it.
#[cfg(unix)]
#[test]
fn links_in_the_directory_of_a_page() {
    use std::os::unix::fs::symlink;
    let dir = Dir::new("page");
    std::fs::create_dir_all(dir.path("page/..1")).expect("a directory");
    std::fs::create_dir(dir.path("page/more")).expect("a directory");
    std::fs::write(dir.path("secret"), "secret").expect("a file");
    std::fs::write(dir.path("page/..1/index.html"), "<title>t</title><div id=\"app\"></div>").expect("a file");
    std::fs::write(dir.path("page/..1/a.js"), "a").expect("a file");
    for (to, at) in [
        ("..1", "page/..data"),
        ("..data/index.html", "page/index.html"),
        ("..data/a.js", "page/a.js"),
        ("more", "page/folder"),
        ("page", "other"),
        // The directory itself is one more directory.
        (".", "page/self"),
        ("../page", "page/again"),
    ] {
        symlink(to, dir.path(at)).expect("a link");
    }
    let site = |at: &str| program("crates/cli/tests/dirs/site.vow").run(Target::Native, &[at], b"", &dir.0).text().to_owned();
    assert_eq!(site("page"), "a.js: a\n");
    // Names that Windows would take for a way out are names like all others here.
    for odd in ["c:x.js", "x\\y.js"] {
        std::fs::write(dir.path("page").join(odd), "odd").expect("a file");
        assert_eq!(site("page"), if odd.starts_with('c') { "a.js: a\nc:x.js: odd\n" } else { "a.js: a\nx\\y.js: odd\n" });
        std::fs::remove_file(dir.path("page").join(odd)).expect("remove");
        // Also behind a link, in a directory with such a name.
        std::fs::create_dir(dir.path("page/more").join(odd)).expect("a directory");
        std::fs::write(dir.path("page/more").join(odd).join(odd), "behind").expect("a file");
        symlink(format!("more/{odd}/{odd}"), dir.path("page/z.js")).expect("a link");
        symlink(format!("more/{odd}"), dir.path("page/y")).expect("a link");
        assert_eq!(site("page"), "a.js: a\nz.js: behind\n", "{odd}");
        for link in ["z.js", "y"] {
            std::fs::remove_file(dir.path("page").join(link)).expect("remove");
        }
    }
    assert_eq!(site("other"), "a.js: a\n");
    assert_eq!(site("nothing"), "There is no index.html made by `vow build --target web`.\n");
    symlink("nowhere", dir.path("page/b.js")).expect("a link");
    assert_eq!(site("page"), "b.js: no such file or directory\n");
    for to in ["../secret", "../page-2", "..data/../../secret"] {
        std::fs::write(dir.path("page-2"), "beside").expect("a file");
        std::fs::remove_file(dir.path("page/b.js")).expect("remove");
        symlink(to, dir.path("page/b.js")).expect("a link");
        assert_eq!(site("page"), "b.js is a link that leads out of the directory\n", "{to}");
    }
}
