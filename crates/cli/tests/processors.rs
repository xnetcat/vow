//! `vow` says and writes the same with any number of threads (`VOW_THREADS`): messages and their order, exit status, `--json`, the
//! files that are built, and the cache.

mod common;

use std::collections::BTreeMap;
use std::path::Path;
use std::process::Command;
use std::time::Duration;

use common::{root, run_cmd, vow_bin, TempDir};
use vow_core::{Decl, Diag, Span};

/// A program that is large enough for several threads in each part of the work, and what it imports.
fn program(tag: &str) -> TempDir {
    let dir = TempDir::new(tag);
    for package in ["vsed", "posix"] {
        copy(&root().join("apps").join(package), &dir.path(package));
    }
    // One declaration that needs a deep stack in every thread that has it.
    let lets: String = (0..2_700).map(|i| format!("  let a{i} = n + {i};\n")).collect();
    let nested = format!("{}n{}", "(1 + ".repeat(240), ")".repeat(240));
    add(&dir, "vsed/script.vow", &format!("\nfn vsed.deep(n: i64) -> i64 {{\n{lets}  {nested}\n}}\n"));
    dir
}

fn add(dir: &TempDir, file: &str, text: &str) {
    let path = dir.path(file);
    let old = std::fs::read_to_string(&path).expect("read");
    std::fs::write(&path, old + text).expect("write");
}

fn copy(from: &Path, to: &Path) {
    std::fs::create_dir_all(to).expect("mkdir");
    for entry in std::fs::read_dir(from).expect("a directory").flatten() {
        let (from, to) = (entry.path(), to.join(entry.file_name()));
        if from.is_dir() {
            copy(&from, &to);
        } else {
            std::fs::copy(&from, &to).expect("copy");
        }
    }
}

/// Mistakes of several kinds in three files.
fn spoil(dir: &TempDir) {
    add(
        dir,
        "posix/files.vow",
        "\nfn posix.wrong(n: i64) -> Eq(i64, n, n + 1) { auto }\nfn posix.uses(n: i64) -> Eq(i64, n, n + 1) { posix.wrong(n) }\n",
    );
    add(
        dir,
        "vsed/machine.vow",
        "\nfn vsed.too_many(a: i64) -> i64 { vsed.too_many(a) }\nfn vsed.bad(xs: vec.Vec(i64)) -> i64 { xs[0] }\n",
    );
    add(dir, "vsed/script.vow", "\nfn vsed.right(a: i64) -> Eq(i64, a, a) { auto }\nfn vsed.other() -> Bool { 5 }\n");
}

/// The exit status and all that a run shows.
type Said = (Option<i32>, String, String);

fn vow(dir: &TempDir, threads: usize, cache: Option<&Path>, args: &[&str]) -> Said {
    let mut c = Command::new(vow_bin());
    c.args(args).args(cache.is_none().then_some("--no-cache")).current_dir(&dir.0).env("VOW_THREADS", threads.to_string());
    cache.iter().for_each(|cache| _ = c.env(vow_cli::CACHE_DIR_VAR, cache));
    let out = run_cmd(&mut c, Duration::from_secs(300));
    (out.status, out.stdout, out.stderr)
}

/// Each on one thread, then on others, twice on those that come in another order each time.
const THREADS: [usize; 4] = [1, 2, 16, 16];

fn same(dir: &TempDir, args: &[&str], status: i32) -> Said {
    let all = THREADS.map(|n| vow(dir, n, None, args));
    assert_eq!(all[0].0, Some(status), "{all:?}");
    for (n, said) in THREADS.iter().zip(&all) {
        assert_eq!(said, &all[0], "{args:?} with {n} threads");
    }
    let [one, ..] = all;
    one
}

#[test]
fn a_program_that_is_right() {
    let dir = program("threads-right");
    let said = same(&dir, &["check", "vsed/main.vow", "--json"], 0);
    assert!(said.1.contains("\"ok\":true"), "{said:?}");
}

#[test]
fn a_program_with_errors() {
    let dir = program("threads-wrong");
    spoil(&dir);
    let said = same(&dir, &["check", "vsed/main.vow"], 1);
    for name in ["posix.wrong", "vsed.too_many", "vsed.bad", "vsed.other"] {
        assert!(said.2.contains(name), "{name}: {}", said.2);
    }
}

fn built(target: &str) {
    let dir = program(&format!("threads-{target}"));
    let files = THREADS.map(|n| {
        let name = format!("out{n}");
        let said = vow(&dir, n, None, &["build", "vsed/main.vow", "--target", target, "-o", &name]);
        assert_eq!(said.0, Some(0), "{said:?}");
        std::fs::read(dir.path(&name)).expect("the program")
    });
    files.iter().zip(THREADS).for_each(|(f, n)| assert!(*f == files[0], "{target} with {n} threads"));
}

#[test]
fn what_is_built_for_x86() {
    built("linux-x86_64");
}

#[test]
fn what_is_built_for_arm() {
    built("linux-arm64");
}

#[test]
fn what_is_built_for_wasm() {
    built("wasm");
}

/// All files below `dir`.
fn files(dir: &Path, below: &str, all: &mut BTreeMap<String, Vec<u8>>) {
    for entry in std::fs::read_dir(dir).expect("a directory").flatten() {
        let name = format!("{below}/{}", entry.file_name().to_string_lossy());
        if entry.path().is_dir() {
            files(&entry.path(), &name, all);
        } else {
            all.insert(name, std::fs::read(entry.path()).expect("read"));
        }
    }
}

/// What a run shows and what it leaves behind: at first, once more, and after an edit that takes something away and makes mistakes.
#[test]
fn the_cache() {
    let dir = program("threads-cache");
    let run = |n: usize, args: &[&str]| {
        let cache = dir.path(&format!("cache{n}"));
        let said = [0; 2].map(|_| vow(&dir, n, Some(&cache), args));
        let mut kept = BTreeMap::new();
        files(&cache, "", &mut kept);
        (said, kept)
    };
    let same = |args: &[&str], status: i32| {
        let [one, others @ ..] = [1, 2, 16].map(|n| run(n, args));
        assert!(one.0[0].0 == Some(status) && one.1.len() > 1, "{:?}", one.0);
        for (said, kept) in others {
            assert_eq!(said, one.0);
            assert!(kept.keys().eq(one.1.keys()), "{:?} and {:?}", kept.keys(), one.1.keys());
            assert!(kept == one.1, "a file of the cache is another one");
        }
    };
    same(&["check", "vsed/main.vow", "--json"], 0);
    spoil(&dir);
    same(&["check", "vsed/main.vow"], 1);
}

/// Files that are remembered whole count for what comes after them. `b.vow` gives the type of `t.vow` a `free`, and `a.vow`, which stands before
/// it, is checked again: whoever has seen `b.vow` for another declaration must not find it there.
#[test]
fn a_remembered_file_counts_from_its_place_on() {
    let dir = TempDir::new("threads-late");
    let write = |file: &str, text: &str| std::fs::write(dir.path(file), text).expect("write");
    write(
        "t.vow",
        "type R : Own { ok(text: Str), error(code: i64) }\n\
         type S { ok(n: i64), error(code: i64) }\n\
         proc make(n: i64) -> R { if n < 3 { R.ok(Str.from_i64(n)) } else { R.error(n) } }\n\
         proc small(n: i64) -> S { if n < 5 { S.ok(n) } else { S.error(n) } }\n\
         proc done(r: R) -> i64 { match r { ok(t) => { let n = Str.len(t); Str.drop(t); n }, error(c) => c } }\n",
    );
    write("b.vow", "import \"t.vow\";\nproc R.free(r: R) -> Unit { let n = done(r); Unit.unit }\n");
    let rest = |seed: usize| {
        let mut a = String::from("import \"t.vow\";\n");
        for i in 0..150 {
            let own = seed + i;
            a += &format!(
                "proc a{i}(n: i64) -> S {{\n  let r = make(n + {own});\n  let k = small(n + {i})?;\n  \
                 let m = small(k + {seed})?;\n  S.ok(done(r) + m)\n}}\n"
            );
        }
        write("a.vow", &a);
        let mut main = String::from("import \"a.vow\";\nimport \"b.vow\";\nimport \"t.vow\";\n");
        let more = "(n - n) + ".repeat(14);
        for i in 0..1200 {
            let before = if i == 0 { "n".into() } else { format!("c{}(n)", i - 1) };
            main += &format!("fn c{i}(n: i64) -> i64 {{ if n < {} {{ {i} }} else {{ {before} + {more}{seed} }} }}\n", seed + i);
        }
        write("main.vow", &(main + "proc main() -> i64 { match a1(1) { ok(n) => n, error(c) => c } }\n"));
    };
    let run = |n: usize| {
        let cache = dir.path(&format!("cache{n}"));
        rest(1000);
        let first = vow(&dir, 1, Some(&cache), &["check", "main.vow"]);
        assert_eq!(first.0, Some(0), "{first:?}");
        rest(2000);
        let said = vow(&dir, n, Some(&cache), &["check", "main.vow"]);
        let mut kept = BTreeMap::new();
        files(&cache, "", &mut kept);
        (said, kept)
    };
    let one = run(1);
    assert!(one.0 .0 == Some(0) && one.1.keys().any(|k| k.contains("units")), "{:?} {:?}", one.0, one.1.keys());
    for n in [2, 3, 4] {
        let (said, kept) = run(n);
        assert_eq!(said, one.0, "{n} threads");
        assert!(kept == one.1, "a file of the cache is another one with {n} threads");
    }
}

#[test]
fn a_number_that_is_none() {
    for wrong in ["0", "-1", "many", "1.5"] {
        let mut c = Command::new(vow_bin());
        let out = run_cmd(c.args(["check", "examples/gcd.vow"]).current_dir(root()).env("VOW_THREADS", wrong), Duration::from_secs(60));
        assert_eq!(out.status, Some(2), "{wrong}");
        assert!(out.stderr.contains("VOW_THREADS") && out.stderr.contains(wrong) && out.stdout.is_empty(), "{}", out.stderr);
    }
}

/// Says of one declaration that it is right and has not looked at it, as if it were lost on the way from another thread.
struct Forgets(vow_cache::CachedEnv, &'static str);

impl vow_cli::DeclChecker for Forgets {
    fn check_decl(&mut self, decl: &Decl) -> Result<Decl, Vec<Diag>> {
        if **decl.name() == *self.1 {
            return Ok(decl.clone());
        }
        self.0.check_decl(decl)
    }

    fn place(&mut self, checked: &Decl, at: Span) {
        self.0.place(checked, at);
    }

    fn env(&self) -> &vow_kernel::Env {
        self.0.env()
    }

    fn reused(&self) -> usize {
        0
    }

    fn rechecked(&self) -> Option<usize> {
        Some(self.0.rechecked())
    }

    fn accepted(&self) -> (usize, Option<usize>) {
        self.0.accepted()
    }
}

/// The declarations are counted where the program would be taken as right.
#[test]
fn a_program_with_a_declaration_that_nobody_checked_is_refused() {
    let dir = TempDir::new("threads-forgets");
    let file = dir.path("lie.vow");
    std::fs::write(&file, "fn lie() -> Eq(i64, 1, 2) { refl(i64, 1) }\nproc main() -> i64 { 0 }\n").expect("write");
    vow_core::stack::run_program(|| {
        for (forgets, code) in [("lie", vow_kernel::codes::E_INTERNAL), ("nothing", vow_kernel::codes::E_MISMATCH)] {
            let loaded = vow_cli::load::load(common::s(&file), None, vow_cli::FIRST_USER_FILE).expect("read");
            let checked = vow_cli::check_loaded(Box::new(Forgets(vow_cache::CachedEnv::with_recheck(None), forgets)), &loaded);
            assert_eq!(checked.diags.iter().map(|d| d.code).collect::<Vec<_>>(), [code], "{:?}", checked.diags);
        }
    });
}
