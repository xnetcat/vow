//! Packages (LANGUAGE.md 4.3): `vow new`, `add`, `fetch`, `pkg:` imports, the lock and
//! the content hashes, and every way a package might reach outside itself. Git
//! dependencies come from bare repositories in temporary directories, never the network.
// Not on Windows: this makes symbolic links and changes permissions.
#![cfg(unix)]

mod common;
use common::*;

use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Duration;

/// A directory of packages with its own package cache.
struct World {
    dir: TempDir,
}

impl World {
    fn new(tag: &str) -> World {
        World { dir: TempDir::new(tag) }
    }

    fn path(&self, p: &str) -> PathBuf {
        std::fs::canonicalize(&self.dir.0).expect("canonical").join(p)
    }

    fn cache(&self) -> PathBuf {
        self.path("pkg-cache")
    }

    fn put(&self, p: &str, text: &str) {
        let p = self.path(p);
        std::fs::create_dir_all(p.parent().expect("parent")).expect("mkdir");
        std::fs::write(p, text).expect("write");
    }

    fn read(&self, p: &str) -> String {
        std::fs::read_to_string(self.path(p)).unwrap_or_else(|e| panic!("{p}: {e}"))
    }

    /// A package directory with its files.
    fn package(&self, dir: &str, name: &str, deps: &str, files: &[(&str, &str)]) {
        self.put(&format!("{dir}/vow.pkg"), &format!("package {name}\nversion 0.1.0\n{deps}"));
        for (file, text) in files {
            self.put(&format!("{dir}/{file}"), text);
        }
    }

    fn vow_in(&self, dir: &str, args: &[&str]) -> Out {
        let mut c = Command::new(vow_bin());
        c.args(args).current_dir(self.path(dir)).env("VOW_PKG_DIR", self.cache()).env("GIT_CONFIG_GLOBAL", "/dev/null");
        run_cmd(&mut c, Duration::from_secs(120))
    }

    fn ok(&self, dir: &str, args: &[&str]) -> Out {
        let out = self.vow_in(dir, args);
        assert_eq!(out.status, Some(0), "{args:?} in {dir}:\n{}{}", out.stdout, out.stderr);
        out
    }

    /// Runs `vow` and expects a diagnostic with `code`.
    fn fails(&self, dir: &str, args: &[&str], code: &str) -> Out {
        let out = self.vow_in(dir, args);
        assert!(
            out.status == Some(1) || (args.first() == Some(&"run") && out.status == Some(125)),
            "{args:?} in {dir}: {:?}\n{}{}",
            out.status,
            out.stdout,
            out.stderr
        );
        assert!(out.stderr.contains(&format!("error[{code}]")), "{args:?} in {dir} wants {code}:\n{}", out.stderr);
        out
    }

    fn git(&self, dir: &str, args: &[&str]) -> String {
        let mut c = Command::new("git");
        c.arg("-C")
            .arg(self.path(dir))
            .args(["-c", "user.name=t", "-c", "user.email=t@invalid", "-c", "commit.gpgsign=false", "-c", "core.hooksPath=/dev/null"])
            .args(args)
            .env("GIT_CONFIG_GLOBAL", "/dev/null")
            .env("GIT_CONFIG_SYSTEM", "/dev/null");
        let out = run_cmd(&mut c, Duration::from_secs(60));
        assert_eq!(out.status, Some(0), "git {args:?}: {}", out.stderr);
        out.stdout.trim().to_string()
    }

    /// Commits everything in `dir` and returns the address of a bare copy and the commit.
    fn publish(&self, dir: &str) -> (String, String) {
        if !self.path(dir).join(".git").exists() {
            self.git(dir, &["init", "--quiet"]);
        }
        self.git(dir, &["add", "-A"]);
        self.git(dir, &["commit", "--quiet", "--allow-empty", "-m", "c"]);
        let rev = self.git(dir, &["rev-parse", "HEAD"]);
        let bare = format!("{dir}.git");
        let _ = std::fs::remove_dir_all(self.path(&bare));
        let (from, to) = (self.path(dir), self.path(&bare));
        self.git(".", &["clone", "--quiet", "--bare", s(&from), s(&to)]);
        (format!("file://{}", to.display()), rev)
    }

    fn cached(&self) -> Vec<PathBuf> {
        let all = std::fs::read_dir(self.cache()).map(|d| d.map(|e| e.expect("entry").path()).collect::<Vec<_>>()).unwrap_or_default();
        all.into_iter().filter(|d| *d != self.cache().join("from")).collect()
    }

    /// The records of what an address gave for a commit.
    fn records(&self) -> Vec<PathBuf> {
        std::fs::read_dir(self.cache().join("from")).map(|d| d.map(|e| e.expect("entry").path()).collect()).unwrap_or_default()
    }

    /// The hash that the lock of `dir` records for its one package from git.
    fn locked(&self, dir: &str) -> String {
        let lock = self.read(&format!("{dir}/vow.lock"));
        lock.split_once("sha256 ").expect("a hash").1[..64].to_string()
    }
}

impl Drop for World {
    /// The cache is read-only, so it has to be made writable to be removed.
    fn drop(&mut self) {
        use std::os::unix::fs::PermissionsExt;
        let mut todo = vec![self.dir.0.clone()];
        while let Some(d) = todo.pop() {
            let _ = std::fs::set_permissions(&d, std::fs::Permissions::from_mode(0o755));
            for e in std::fs::read_dir(&d).into_iter().flatten().flatten() {
                if e.file_type().is_ok_and(|t| t.is_dir()) {
                    todo.push(e.path());
                }
            }
        }
    }
}

const MAIN_USES_A: &str = "import \"pkg:a/a.vow\";\nproc main() -> i64 { io.print_i64(a.f()); 0 }\n";

/// What `vow new` writes for coding agents: short, and each command in it works in the new package.
#[test]
fn a_new_package_tells_agents_how_to_work_in_it() {
    let w = World::new("pkg-agents");
    w.ok(".", &["new", "app"]);
    w.ok(".", &["new", "dep"]);
    // The line stands for the other file in Claude Code.
    assert_eq!(w.read("app/CLAUDE.md"), "@AGENTS.md\n");
    let text = w.read("app/AGENTS.md");
    assert!(text.lines().count() <= 60, "{} lines", text.lines().count());
    assert!(!text.contains("NAME") && !text.contains("MAIN"), "{text}");
    let commands: Vec<&str> = text.split("```sh\n").nth(1).expect("commands").split("```").next().unwrap().lines().collect();
    assert!(commands.len() >= 6, "{commands:?}");
    for line in commands {
        let line = line.split(" #").next().unwrap().replace("OTHER", "dep").replace("DIR", "../dep").replace("7:3", "4:20");
        let args: Vec<&str> = line.split_whitespace().skip(1).collect();
        w.ok("app", &args);
    }
    for named in text.split("`vow guide ").skip(1) {
        let args: Vec<&str> = std::iter::once("guide").chain(named.split('`').next().unwrap().split_whitespace()).collect();
        w.ok("app", &args);
    }
    // The files are in the layout that they are to be kept in.
    w.ok("app", &["fmt", "--check", "app.vow", "main.vow", "tests.vow"]);
    // A package without a `main` has no command that runs it.
    for (kind, runs) in [("--cli", 1), ("--lib", 0), ("--server", 1), ("--page", 1)] {
        // The library has names like `cli`.
        let name = format!("p{}", &kind[2..]);
        w.ok(".", &["new", kind, &name]);
        let text = w.read(&format!("{name}/AGENTS.md"));
        assert_eq!(text.lines().filter(|l| l.starts_with("vow ") && l.contains("vow run ")).count(), runs, "{kind}: {text}");
        assert_eq!(text.contains("vow run serve.vow"), kind == "--page");
        assert!(!text.contains("NAME") && !text.contains("MAIN"), "{text}");
    }
}

/// Every kind of package is in the layout, checks, passes its tests and, where it has a program, builds.
#[test]
fn every_kind_of_new_package_works_at_once() {
    let w = World::new("pkg-kinds");
    for (kind, tests, builds) in [("", 1, true), ("--cli", 2, true), ("--lib", 2, false), ("--server", 4, true), ("--page", 3, true)] {
        let name = format!("p{}", kind.trim_start_matches('-'));
        let args: Vec<&str> = ["new", &name, kind].into_iter().filter(|a| !a.is_empty()).collect();
        let out = w.ok(".", &args);
        let files: Vec<String> = vow_files(&w.path(&name)).iter().map(|f| s(f).to_string()).collect();
        let mut fmt = vec!["fmt", "--check"];
        fmt.extend(files.iter().map(String::as_str));
        w.ok(&name, &fmt);
        for f in &files {
            w.ok(&name, &["check", f]);
        }
        let run = w.ok(&name, &["test"]);
        assert!(run.stdout.contains(&format!("{tests} passed, 0 failed")), "{kind}: {}", run.stdout);
        assert_eq!(w.path(&name).join("main.vow").exists(), builds, "{kind}");
        // The command that the message names is one that works there.
        assert!(out.stdout.contains(if builds { "vow run" } else { "vow test" }), "{}", out.stdout);
        let ignored = w.read(&format!("{name}/.gitignore"));
        assert!(ignored.lines().any(|l| l == ".vow-cache/") && ignored.lines().any(|l| l == format!("/{name}")), "{ignored}");
    }
    w.ok("pcli", &["build", "main.vow", "-o", "pcli"]);
    w.put("pcli/fruit", "an apple\na pear\n");
    let run = w.ok("pcli", &["run", "main.vow", "--", "pear", "fruit"]);
    assert_eq!(run.stdout, "1\n");
    w.ok("ppage", &["build", "main.vow", "--target", "web", "-o", "out"]);
    w.ok("ppage", &["build", "serve.vow", "-o", "ppage"]);
    for bad in [&["new", "x", "--cli", "--lib"][..], &["new", "x", "--other"], &["new", "--cli"], &["new", "x", "y"]] {
        assert_eq!(w.vow_in(".", bad).status, Some(2), "{bad:?}");
    }
    assert!(!w.path("x").exists());
}

#[test]
fn new_add_and_run_with_path_dependencies() {
    let w = World::new("pkg-path");
    w.ok(".", &["new", "app"]);
    assert_eq!(w.read("app/vow.pkg"), "package app\nversion 0.1.0\n");
    assert_eq!(w.ok("app", &["run", "main.vow"]).stdout, "42\n");
    w.ok("app", &["check", "tests.vow"]);
    // An existing directory is never written into.
    assert_eq!(w.vow_in(".", &["new", "app"]).status, Some(2));
    for bad in ["std", "option", "test", "Main", "a-b", "-x", "io", "i64"] {
        assert_eq!(w.vow_in(".", &["new", bad]).status, Some(2), "{bad}");
        assert!(bad.starts_with('-') || !w.path(bad).exists(), "{bad}");
    }

    w.package("b", "b", "", &[("lib/b.vow", "fn b.g() -> i64 { 40 }\n")]);
    w.package(
        "a",
        "a",
        "dep b path \"../b\"\n",
        &[
            ("a.vow", "import \"sub/one.vow\";\n"),
            ("sub/one.vow", "import \"pkg:b/lib/b.vow\";\nimport \"../sub/two.vow\";\nfn a.f() -> i64 { b.g() + a.two() }\n"),
            ("sub/two.vow", "fn a.two() -> i64 { 2 }\n"),
        ],
    );
    // Before the dependency is added, its files cannot be named.
    w.put("app/main.vow", MAIN_USES_A);
    w.fails("app", &["check", "main.vow"], "E4024");
    let out = w.ok("app", &["add", "a", "--path", "../a"]);
    assert!(out.stdout.contains("added `a`") && out.stdout.contains("(2 package(s))"), "{}", out.stdout);
    assert_eq!(w.read("app/vow.pkg"), "package app\nversion 0.1.0\ndep a path \"../a\"\n");
    assert_eq!(
        w.read("app/vow.lock"),
        "// Written by `vow fetch`. Do not edit.\nlock 1\npath a \"../a\" version 0.1.0 deps b\npath b \"../b\" version 0.1.0 deps\n"
    );
    assert_eq!(w.ok("app", &["run", "main.vow"]).stdout, "42\n");
    // From outside the package's directory just the same, and for wasm.
    assert_eq!(w.ok(".", &["run", "app/main.vow"]).stdout, "42\n");
    w.ok("app", &["build", "main.vow", "--target", "wasm", "-o", "out.wasm"]);
    // Path dependencies are read as they are now.
    w.put("b/lib/b.vow", "fn b.g() -> i64 { 1 }\n");
    assert_eq!(w.ok("app", &["run", "main.vow"]).stdout, "3\n");

    // A transitive dependency is not a direct one.
    w.put("app/direct.vow", "import \"pkg:b/lib/b.vow\";\nproc main() -> i64 { 0 }\n");
    w.fails("app", &["check", "direct.vow"], "E4024");
    // A name from a dependency that is not imported says what to import.
    w.put("app/hidden.vow", "proc main() -> i64 { b.g() }\n");
    w.put("app/both.vow", "import \"pkg:a/a.vow\";\nimport \"hidden.vow\";\n");
    w.put("app/lib.vow", "fn app.h() -> i64 { b.g() }\n");
    w.put("app/hint.vow", "import \"pkg:a/a.vow\";\nimport \"lib.vow\";\nproc main() -> i64 { app.h() }\n");
    let out = w.fails("app", &["check", "hint.vow"], "E1015");
    assert!(out.stderr.contains("add `import \"pkg:b/lib/b.vow\";`"), "{}", out.stderr);
}

#[test]
fn the_lock_must_match_the_manifests() {
    let w = World::new("pkg-lock");
    w.package("app", "app", "dep a path \"../a\"\n", &[("main.vow", MAIN_USES_A)]);
    w.package("a", "a", "", &[("a.vow", "fn a.f() -> i64 { 1 }\n")]);
    w.fails("app", &["check", "main.vow"], "E4018");
    w.ok("app", &["fetch"]);
    w.ok("app", &["check", "main.vow"]);
    let lock = w.read("app/vow.lock");
    // A dependency gains a dependency, changes its version, or the lock is edited.
    w.package("c", "c", "", &[]);
    w.package("a", "a", "dep c path \"../c\"\n", &[]);
    w.fails("app", &["check", "main.vow"], "E4018");
    w.fails("app", &["run", "main.vow"], "E4018");
    w.package("a", "a", "", &[]);
    w.put("a/vow.pkg", "package a\nversion 0.2.0\n");
    w.fails("app", &["check", "main.vow"], "E4018");
    w.put("a/vow.pkg", "package a\nversion 0.1.0\n");
    for damaged in [lock.replace("\"../a\"", "\"../c\""), format!("{lock}path zz \"../c\" version 0.1.0 deps\n")] {
        w.put("app/vow.lock", &damaged);
        w.fails("app", &["check", "main.vow"], "E4018");
    }
    w.put("app/vow.lock", "lock 1\nnonsense\n");
    w.fails("app", &["check", "main.vow"], "E4019");
    w.fails("app", &["fetch"], "E4019");
    // One that cannot be looked at is not one that is missing: nothing is written over it.
    std::fs::remove_file(w.path("app/vow.lock")).expect("remove");
    std::os::unix::fs::symlink("vow.lock", w.path("app/vow.lock")).expect("link");
    for args in [&["fetch"][..], &["add", "a", "--path", "../a"]] {
        let out = w.vow_in("app", args);
        assert_eq!(out.status, Some(2), "{args:?}: {}{}", out.stdout, out.stderr);
        assert!(out.stderr.contains("cannot read ") && out.stderr.contains("vow.lock"), "{args:?}: {}", out.stderr);
        assert!(std::fs::read_link(w.path("app/vow.lock")).is_ok(), "{args:?}: the link is still there");
    }
    std::fs::remove_file(w.path("app/vow.lock")).expect("remove");
    w.put("app/vow.lock", &lock);
    w.ok("app", &["check", "main.vow"]);
    // Broken manifests are diagnostics with positions, in the file that is broken.
    w.put("a/vow.pkg", "package a\nversion one\n");
    let out = w.fails("app", &["check", "main.vow"], "E4012");
    assert!(out.stderr.contains("a/vow.pkg:2:9:"), "{}", out.stderr);
    w.put("a/vow.pkg", "package other\nversion 0.1.0\n");
    w.fails("app", &["check", "main.vow"], "E4015");
    std::fs::remove_file(w.path("a/vow.pkg")).expect("rm");
    w.fails("app", &["check", "main.vow"], "E4015");
    // A package whose manifest leads nowhere is broken, and not a directory without one.
    w.package("outer/inner", "inner", "", &[("main.vow", "proc main() -> i64 { 0 }\nproc test.t() -> Bool { false }\n")]);
    w.package("outer", "outer", "", &[]);
    w.ok("outer/inner", &["check", "main.vow"]);
    w.ok("outer", &["test"]);
    std::fs::remove_file(w.path("outer/inner/vow.pkg")).expect("rm");
    std::os::unix::fs::symlink("nowhere", w.path("outer/inner/vow.pkg")).expect("link");
    let out = w.fails("outer/inner", &["check", "main.vow"], "E4015");
    assert!(out.stderr.contains("vow.pkg: No such file"), "{}", out.stderr);
    w.ok("outer", &["test"]);
}

/// `snappy` was the name of a package before `std/snappy.vow` took it. The dependency has another name since, and the lock
/// with the old one can be written again.
#[test]
fn a_lock_with_a_name_that_the_library_took_later() {
    let w = World::new("pkg-lock-name");
    w.package("squeeze", "squeeze", "", &[("squeeze.vow", "fn squeeze.f() -> i64 { 1 }\n")]);
    w.package("other", "other", "", &[("other.vow", "fn other.f() -> i64 { 2 }\n")]);
    w.package("app", "app", "dep other path \"../other\"\ndep squeeze path \"../squeeze\"\n", &[]);
    w.ok("app", &["fetch"]);
    let right = w.read("app/vow.lock");
    let old = right.replace("path squeeze \"../squeeze\"", "path snappy \"../snappy\"").replace("deps\n", "deps snappy\n");
    assert!(old != right && old.contains("path snappy"));
    w.put("app/vow.lock", &old);
    w.ok("app", &["fetch"]);
    assert_eq!(w.read("app/vow.lock"), right);
    // In a manifest it is still refused.
    w.package("app", "app", "dep snappy path \"../squeeze\"\n", &[]);
    let out = w.vow_in("app", &["fetch"]);
    assert!(out.status == Some(1) && out.stderr.contains("the standard library uses it"), "{}", out.stderr);
}

#[test]
fn a_package_file_cannot_leave_its_package() {
    let w = World::new("pkg-escape");
    w.put("secret.vow", "fn a.secret() -> i64 { 1 }\n");
    w.package("app", "app", "dep a path \"../a\"\n", &[("main.vow", MAIN_USES_A), ("own.vow", "fn app.x() -> i64 { 1 }\n")]);
    w.package(
        "a",
        "a",
        "",
        &[
            ("a.vow", "fn a.f() -> i64 { 1 }\n"),
            ("inner/vow.pkg", "package inner\nversion 0.1.0\n"),
            ("inner/i.vow", "fn a.i() -> i64 { 1 }\n"),
        ],
    );
    w.ok("app", &["fetch"]);
    let secret = w.path("secret.vow");
    std::os::unix::fs::symlink(&secret, w.path("a/link.vow")).expect("link");
    std::os::unix::fs::symlink(w.path("."), w.path("a/up")).expect("link");
    for (import, code) in [
        ("../secret.vow", "E4026"),
        ("../app/own.vow", "E4026"),
        ("link.vow", "E4026"),
        ("up/secret.vow", "E4026"),
        ("inner/i.vow", "E4026"),
        ("pkg:a/../secret.vow", "E4025"),
        (secret.to_str().expect("utf-8"), "E4004"),
    ] {
        w.put("a/a.vow", &format!("import \"{import}\";\nfn a.f() -> i64 {{ 1 }}\n"));
        w.fails("app", &["check", "main.vow"], code);
    }
    w.put("a/a.vow", "fn a.f() -> i64 { 1 }\n");
    // The same through `pkg:`.
    for (import, code) in [
        ("pkg:a/link.vow", "E4026"),
        ("pkg:a/up/secret.vow", "E4026"),
        ("pkg:a/inner/i.vow", "E4026"),
        ("pkg:a//etc/x.vow", "E4025"),
        ("pkg:a/../secret.vow", "E4025"),
        ("pkg:a/./a.vow", "E4025"),
        ("pkg:a/a.txt", "E4025"),
        ("pkg:a", "E4025"),
        ("pkg:../secret.vow", "E4025"),
        ("pkg:nope/a.vow", "E4024"),
        ("pkg:app/own.vow", "E4024"),
        ("pkg:a/missing.vow", "E4002"),
        // The application may not reach into a dependency by a path either.
        ("../a/a.vow", "E4026"),
        ("../secret.vow", "E4026"),
    ] {
        w.put("app/main.vow", &format!("import \"{import}\";\nproc main() -> i64 {{ 0 }}\n"));
        w.fails("app", &["check", "main.vow"], code);
    }
    // A file outside every package has no dependencies.
    w.put("loose.vow", "import \"pkg:a/a.vow\";\nproc main() -> i64 { 0 }\n");
    w.fails(".", &["check", "loose.vow"], "E4023");
}

#[test]
fn packages_keep_to_their_names_and_have_no_builtins() {
    let w = World::new("pkg-names");
    w.package("app", "app", "dep a path \"../a\"\n", &[("main.vow", MAIN_USES_A)]);
    w.package("a", "a", "", &[("a.vow", "fn a.f() -> i64 { 1 }\n")]);
    w.ok("app", &["fetch"]);
    for decl in [
        "fn other() -> i64 { 1 }",
        "fn app.x() -> i64 { 1 }",
        "fn ab.x() -> i64 { 1 }",
        "type T { mk }",
        "proc main() -> i64 { 0 }",
        "proc test.one() -> Bool { true }",
        "axiom bad: Eq(i64, 0, 1);",
    ] {
        w.put("a/a.vow", &format!("fn a.f() -> i64 {{ 1 }}\n{decl}\n"));
        let out = w.fails("app", &["check", "main.vow"], "E4027");
        assert!(out.stderr.contains("a.vow:2:1:"), "{}", out.stderr);
    }
    // Any member of a group, not only the first.
    w.put("a/a.vow", "rec { proc a.p() -> i64 { other() }\nproc other() -> i64 { a.p() } }\nfn a.f() -> i64 { 1 }\n");
    let out = w.fails("app", &["check", "main.vow"], "E4027");
    assert!(out.stderr.contains("a.vow:2:1:"), "{}", out.stderr);
    w.put("a/a.vow", "fn a.f() -> i64 { 1 }\nbuiltin fn a.zero() -> i64;\n");
    w.fails("app", &["check", "main.vow"], "E1012");
    // A type named after the package is fine, and so are its constructors.
    w.put("a/a.vow", "type a { one }\ntype a.T { mk }\nfn a.f() -> i64 { match a.one { one => 1 } }\n");
    assert_eq!(w.ok("app", &["run", "main.vow"]).stdout, "1\n");
    // The program's own files, imported, keep to its name too; `main` and tests are fine.
    w.put("app/helper.vow", "fn helper() -> i64 { 1 }\n");
    w.put("app/two.vow", "import \"helper.vow\";\nproc main() -> i64 { 0 }\n");
    w.fails("app", &["check", "two.vow"], "E4027");
    w.put("app/helper.vow", "fn app.helper() -> i64 { 1 }\nproc test.t() -> Bool { true }\nproc main() -> i64 { 0 }\n");
    w.put("app/two.vow", "import \"helper.vow\";\n");
    w.ok("app", &["check", "two.vow"]);
}

/// Two packages called the same, from different places, cannot both be in a program.
#[test]
fn one_version_of_each_package() {
    let w = World::new("pkg-versions");
    w.package("app", "app", "dep a path \"../a\"\ndep b path \"../b\"\n", &[("main.vow", "proc main() -> i64 { 0 }\n")]);
    w.package("a", "a", "dep x path \"../x1\"\n", &[]);
    w.package("b", "b", "dep x path \"../x2\"\n", &[]);
    w.package("x1", "x", "", &[]);
    w.package("x2", "x", "", &[]);
    let out = w.fails("app", &["fetch"], "E4016");
    assert!(out.stderr.contains("app -> a -> x: path ") && out.stderr.contains("app -> b -> x: path "), "{}", out.stderr);
    assert!(!w.path("app/vow.lock").exists(), "nothing is written");
    // The same directory by two roads is one package, and a cycle between packages is
    // not one of versions.
    w.package("b", "b", "dep x path \"../a/../x1\"\n", &[]);
    w.package("x1", "x", "dep app path \"../app\"\n", &[]);
    w.ok("app", &["fetch"]);
    w.ok("app", &["check", "main.vow"]);
    // A dependency named like the program is another package.
    w.package("x1", "x", "dep app path \"../other\"\n", &[]);
    w.package("other", "app", "", &[]);
    w.fails("app", &["fetch"], "E4016");
}

#[test]
fn a_dependency_s_axioms_and_externs_are_reported_and_checked_at_run_time() {
    let w = World::new("pkg-axioms");
    w.package(
        "app",
        "app",
        "dep a path \"../a\"\n",
        &[("main.vow", "import \"pkg:a/a.vow\";\nproc main() -> i64 { a.read(100000000) }\n")],
    );
    // A false axiom "proves" every index in bounds.
    let lie = "axiom a.lie: (ghost i: i64) -> (ghost n: i64) -> Eq(Bool, i < n, true);\n\
               axiom a.low: (ghost i: i64) -> Eq(Bool, 0 <= i, true);\n\
               proc a.read(i: i64) -> i64 {\n  let v = Array.new(i64, 4, 0, auto);\n  \
               let x = Array.get(i64, 4, v, i, a.low(i), a.lie(i, 4));\n  Array.drop(i64, 4, v);\n  x\n}\n\
               extern proc a.host(n: i64) -> i64 = \"env\" \"host\";\n";
    w.package("a", "a", "", &[("a.vow", lie)]);
    w.ok("app", &["fetch"]);
    let out = w.ok("app", &["check", "main.vow"]);
    assert!(out.stdout.contains("assumed from package a: axioms a.lie, a.low; assumed from package a: externs a.host"), "{}", out.stdout);
    let out = w.ok("app", &["check", "main.vow", "--json"]);
    assert_eq!(
        node_json(&out.stdout, "j.packages[0].name + ':' + j.packages[0].axioms + ':' + j.packages[0].externs"),
        "a:a.lie,a.low:a.host"
    );
    // The bounds check stops the program.
    for args in [["run", "main.vow"].as_slice(), &["run", "main.vow", "--no-opt"]] {
        let out = w.vow_in("app", args);
        assert_eq!(out.status, None, "SIGILL from the check: {:?} {}{}", out.status, out.stdout, out.stderr);
    }
}

/// The dependencies `lib` (with its own dependency `base`) published as repositories, and
/// an application that uses `lib`.
fn git_world(tag: &str) -> (World, String, String) {
    let w = World::new(tag);
    w.package("base", "base", "", &[("base.vow", "fn base.one() -> i64 { 1 }\n")]);
    let (base_url, base_rev) = w.publish("base");
    let deps = format!("dep base git \"{base_url}\" rev {base_rev}\n");
    w.package(
        "lib",
        "lib",
        &deps,
        &[
            ("lib.vow", "import \"src/more.vow\";\n"),
            ("src/more.vow", "import \"pkg:base/base.vow\";\nfn lib.two() -> i64 { base.one() + 1 }\n"),
        ],
    );
    let (url, rev) = w.publish("lib");
    w.package("app", "app", "", &[("main.vow", "import \"pkg:lib/lib.vow\";\nproc main() -> i64 { io.print_i64(lib.two()); 0 }\n")]);
    (w, url, rev)
}

/// `vow` with these arguments in `app` and an empty `cache`, with a `git` that first does what `script` says, in the directory of the world: what happens while packages are fetched.
#[cfg(unix)]
fn while_it_fetches(w: &World, cache: &str, script: &str, args: &[&str]) -> Out {
    use std::os::unix::fs::PermissionsExt;
    let paths = std::env::var_os("PATH").expect("PATH");
    let real = std::env::split_paths(&paths).map(|d| d.join("git")).find(|p| p.is_file()).expect("git");
    let bin = w.path("bin");
    std::fs::create_dir_all(&bin).expect("a directory");
    let text = format!("#!/bin/sh\n(cd '{}' && {script}) || exit 9\nexec '{}' \"$@\"\n", s(&w.path(".")), s(&real));
    std::fs::write(bin.join("git"), text).expect("a file");
    std::fs::set_permissions(bin.join("git"), std::fs::Permissions::from_mode(0o755)).expect("permissions");
    let path = std::env::join_paths([bin].into_iter().chain(std::env::split_paths(&paths))).expect("a path");
    let mut command = Command::new(vow_bin());
    command.args(args).current_dir(w.path("app")).env("VOW_PKG_DIR", w.path(cache)).env("GIT_CONFIG_GLOBAL", "/dev/null").env("PATH", path);
    run_cmd(&mut command, Duration::from_secs(60))
}

/// Somebody changes the lock, or makes one, while `vow fetch` resolves the packages: theirs stays.
#[cfg(unix)]
#[test]
fn a_lock_that_changes_while_packages_are_fetched_stays() {
    let (w, url, rev) = git_world("pkg-lock-race");
    let manifest = w.read("app/vow.pkg") + &format!("dep lib git \"{url}\" rev {rev}\n");
    w.put("app/vow.pkg", &manifest);
    for (cache, before) in [("one", Some("lock 1\n")), ("two", None)] {
        let _ = std::fs::remove_file(w.path("app/vow.lock"));
        if let Some(text) = before {
            w.put("app/vow.lock", text);
        }
        let out = while_it_fetches(&w, cache, "printf 'lock 1\\n# theirs\\n' > app/vow.lock", &["fetch"]);
        assert_eq!(w.read("app/vow.lock"), "lock 1\n# theirs\n", "{before:?}: {}", out.stderr);
        assert!(out.status == Some(2) && out.stderr.contains("vow.lock: it changed while it was looked at"), "{before:?}: {}", out.stderr);
    }
}

/// `vow.pkg` is a link to a file of the package, and leads to one outside with the same text by the time that `vow add` writes.
#[cfg(unix)]
#[test]
fn a_manifest_that_leads_out_by_then_is_not_followed() {
    let (w, url, rev) = git_world("pkg-redirected");
    let text = w.read("app/vow.pkg");
    std::fs::rename(w.path("app/vow.pkg"), w.path("app/real.pkg")).expect("mv");
    std::os::unix::fs::symlink("real.pkg", w.path("app/vow.pkg")).expect("a link");
    w.put("outside.pkg", &text);
    let out = while_it_fetches(&w, "one", "ln -sfn ../outside.pkg app/vow.pkg", &["add", "lib", "--git", &url, "--rev", &rev]);
    assert_eq!(w.read("outside.pkg"), text, "{}{}", out.stdout, out.stderr);
    assert!(w.read("app/real.pkg").contains("dep lib git"), "{}{}", out.stdout, out.stderr);
}

/// A `vow.lock` that is a link to nothing is an error before anything is changed.
#[cfg(unix)]
#[test]
fn a_lock_that_leads_nowhere() {
    let w = World::new("pkg-lock-nowhere");
    w.package("lib", "lib", "", &[("lib.vow", "fn lib.one() -> i64 { 1 }\n")]);
    w.package("app", "app", "", &[]);
    let _ = std::fs::remove_file(w.path("app/vow.lock"));
    std::os::unix::fs::symlink("nowhere", w.path("app/vow.lock")).expect("a link");
    let text = w.read("app/vow.pkg");
    for args in [&["add", "lib", "--path", "../lib"][..], &["fetch"]] {
        let out = w.vow_in("app", args);
        assert!(
            out.status == Some(2) && out.stderr.contains("vow.lock: it is a link to a file that is not there"),
            "{args:?}: {}",
            out.stderr
        );
        assert_eq!(w.read("app/vow.pkg"), text);
        assert!(w.path("app/vow.lock").symlink_metadata().expect("a link").is_symlink() && !w.path("app/nowhere").exists());
    }
}

#[test]
fn git_dependencies_are_fetched_once_hashed_and_used_offline() {
    let (w, url, rev) = git_world("pkg-git");
    w.ok("app", &["add", "lib", "--git", &url, "--rev", &rev]);
    assert_eq!(w.ok("app", &["run", "main.vow"]).stdout, "2\n");
    let lock = w.read("app/vow.lock");
    assert!(lock.contains("git base \"") && lock.contains("git lib \"") && lock.matches("sha256 ").count() == 2, "{lock}");
    assert_eq!(w.cached().len(), 2, "no temporary left: {:?}", w.cached());
    for dir in w.cached() {
        assert!(!dir.join(".git").exists());
        assert!(std::fs::metadata(dir.join("vow.pkg")).expect("meta").permissions().readonly());
    }
    // With the repositories gone, everything still works: nothing is fetched again.
    for r in ["base.git", "lib.git"] {
        std::fs::rename(w.path(r), w.path(&format!("{r}.gone"))).expect("mv");
    }
    w.ok("app", &["run", "main.vow"]);
    w.ok("app", &["fetch"]);
    assert_eq!(w.read("app/vow.lock"), lock);
    // Changed contents in the cache are noticed by every build.
    let lib = w.cached().into_iter().find(|d| d.join("lib.vow").exists()).expect("lib");
    let more = lib.join("src/more.vow");
    let original = std::fs::read(&more).expect("read");
    let writable = |p: &Path| {
        use std::os::unix::fs::PermissionsExt;
        std::fs::set_permissions(p, std::fs::Permissions::from_mode(0o755)).expect("chmod");
    };
    writable(&more);
    std::fs::write(&more, "fn lib.two() -> i64 { 666 }\n").expect("write");
    for args in [["check", "main.vow"].as_slice(), &["run", "main.vow"], &["build", "main.vow", "--target", "wasm"]] {
        let out = w.fails("app", args, "E4021");
        assert!(out.stderr.contains("src/more.vow (") && out.stderr.contains("the hash covers these 3 file(s)"), "{}", out.stderr);
    }
    std::fs::write(&more, &original).expect("write");
    w.ok("app", &["check", "main.vow"]);
    // An added file, a nested package or a link count as changes too.
    writable(&lib);
    for (name, text) in [("extra.vow", "x"), ("src/vow.pkg", "package q\nversion 0.0.1\n")] {
        writable(lib.join(name).parent().expect("parent"));
        std::fs::write(lib.join(name), text).expect("write");
        w.fails("app", &["check", "main.vow"], "E4021");
        std::fs::remove_file(lib.join(name)).expect("rm");
    }
    std::os::unix::fs::symlink("/etc/passwd", lib.join("link.vow")).expect("link");
    w.fails("app", &["check", "main.vow"], "E4021");
    // A missing entry is not fetched by a build.
    std::fs::remove_file(lib.join("link.vow")).expect("rm");
    std::fs::rename(&lib, w.path("moved")).expect("mv");
    w.fails("app", &["run", "main.vow"], "E4020");
    w.fails("app", &["fetch"], "E4029");
    for r in ["base.git", "lib.git"] {
        std::fs::rename(w.path(&format!("{r}.gone")), w.path(r)).expect("mv");
    }
    w.ok("app", &["fetch"]);
    w.ok("app", &["run", "main.vow"]);
    // A lock that records other contents for the commit is not overwritten.
    let at = lock.find("git lib ").expect("lib");
    let sha = lock[at..].find("sha256 ").expect("sha") + at + 7;
    let mut forged = lock.clone();
    forged.replace_range(sha..sha + 64, &"0".repeat(64));
    w.put("app/vow.lock", &forged);
    w.fails("app", &["check", "main.vow"], "E4020");
    w.fails("app", &["fetch"], "E4021");
    assert_eq!(w.read("app/vow.lock"), forged);
}

/// What a package remembers of its own checks stays where it is: a fetched one has no cache, and that of its own is not part of what
/// it is.
#[test]
fn a_cache_in_a_package_is_not_fetched() {
    let w = World::new("pkg-cache");
    w.package("lib", "lib", "", &[("lib.vow", "fn lib.two() -> i64 { 2 }\n")]);
    let ours = |out: Out| (out.status, out.stdout, out.stderr);
    let clean = ours(w.vow_in("lib", &["check", "lib.vow", "--no-cache"]));
    let mut c = Command::new(vow_bin());
    c.args(["check", "lib.vow"]).current_dir(w.path("lib")).env(vow_cli::CACHE_DIR_VAR, ".vow-cache");
    assert_eq!(run_cmd(&mut c, Duration::from_secs(120)).status, Some(0));
    assert!(w.path("lib/.vow-cache").is_dir());
    for (file, text) in [(".vow-cache/.vow-size", "0"), (".vow-cache/more", "x"), ("deep/.vow-cache/v14/more", "x")] {
        w.put(&format!("lib/{file}"), text);
    }
    let (url, rev) = w.publish("lib");
    let there = w.git("lib", &["ls-files"]);
    assert!(there.contains(".vow-cache/.vow-size") && there.contains("deep/.vow-cache/v14/more"), "{there}");
    w.package("app", "app", "", &[("main.vow", "import \"pkg:lib/lib.vow\";\nproc main() -> i64 { io.print_i64(lib.two()); 0 }\n")]);
    w.ok("app", &["add", "lib", "--git", &url, "--rev", &rev]);
    assert_eq!(w.ok("app", &["run", "main.vow"]).stdout, "2\n");
    let [dir] = &w.cached()[..] else { panic!("{:?}", w.cached()) };
    let mut files: Vec<_> = std::fs::read_dir(dir).expect("reads").flatten().map(|f| f.file_name()).collect();
    files.sort();
    assert_eq!(files, ["lib.vow", "vow.pkg"]);
    // One that is put there later is not looked at.
    use std::os::unix::fs::PermissionsExt;
    std::fs::set_permissions(dir, std::fs::Permissions::from_mode(0o755)).expect("chmod");
    std::fs::create_dir_all(dir.join(".vow-cache/v14")).expect("mkdir");
    std::fs::write(dir.join(".vow-cache/.vow-size"), "0").expect("write");
    assert_eq!(w.ok("app", &["run", "main.vow"]).stdout, "2\n");
    assert_eq!(std::fs::read(dir.join(".vow-cache/.vow-size")).expect("there"), b"0");
    assert_eq!(ours(w.vow_in("lib", &["check", "lib.vow", "--no-cache"])), clean);
}

/// What is built has the files of the commit that `vow.pkg` names, also when `vow.lock` records other ones that are in the cache.
#[test]
fn a_lock_cannot_put_another_package_in_the_place_of_a_commit() {
    let w = World::new("pkg-other");
    let publish = |repo: &str, n: i64| {
        w.package(repo, "lib", "", &[("lib.vow", &format!("fn lib.n() -> i64 {{ {n} }}\n"))]);
        w.publish(repo)
    };
    let main = "import \"pkg:lib/lib.vow\";\nproc main() -> i64 { io.print_i64(lib.n()); 0 }\n";
    let app = |dir: &str, (url, rev): &(String, String)| {
        w.package(dir, "app", &format!("dep lib git \"{url}\" rev {rev}\n"), &[("main.vow", main)])
    };
    let (good, fork) = (publish("good", 1), publish("fork", 666));
    app("earlier", &fork);
    w.ok("earlier", &["fetch"]);
    let theirs = w.locked("earlier");
    app("app", &good);
    let (url, rev) = &good;
    let lock = format!("lock 1\ngit lib \"{url}\" rev {rev} version 0.1.0 sha256 {theirs} deps\n");
    w.put("app/vow.lock", &lock);
    let refused = |build: &str, fetch: &str| {
        for args in [["check", "main.vow"].as_slice(), &["run", "main.vow"], &["build", "main.vow"], &["check", "main.vow", "--no-cache"]] {
            let out = w.fails("app", args, build);
            assert!(!out.stdout.contains("666"), "{}", out.stdout);
        }
        w.fails("app", &["fetch"], fetch);
        assert_eq!(w.read("app/vow.lock"), lock, "it is left as it is");
    };
    // As with an empty cache: what the lock names was not fetched, and gives something else.
    refused("E4020", "E4021");
    std::fs::rename(w.cache(), w.path("full")).expect("mv");
    refused("E4020", "E4021");
    std::fs::rename(w.path("full"), w.cache()).expect("mv");
    // The address is asked, and not only the cache.
    std::fs::rename(w.path("good.git"), w.path("good.gone")).expect("mv");
    refused("E4020", "E4029");
    std::fs::rename(w.path("good.gone"), w.path("good.git")).expect("mv");
    // When the right one was fetched, too, a build knows what the commit has.
    app("right", &good);
    w.ok("right", &["fetch"]);
    assert_eq!(w.ok("right", &["run", "main.vow"]).stdout, "1\n");
    refused("E4021", "E4021");
    // Somebody writes into the cache that the fork is what the commit has: its objects do not have that name.
    let records: Vec<(PathBuf, Vec<u8>)> = w.records().into_iter().map(|p| (p.clone(), std::fs::read(p).expect("read"))).collect();
    let of = |(url, rev): &(String, String)| {
        let head = format!("vow-commit-1\n{url}\n{rev}\n").into_bytes();
        let (path, text) = records.iter().find(|(_, t)| t.starts_with(&head)).expect("a record");
        (path.clone(), head.clone(), text[head.len()..].to_vec())
    };
    let ((path, head, _), (_, _, objects)) = (of(&good), of(&fork));
    std::fs::write(&path, [head, objects].concat()).expect("write");
    refused("E4020", "E4021");
    // A cache of an earlier version has no records: a build says what to do, and that is all it takes.
    std::fs::remove_dir_all(w.cache().join("from")).expect("rm");
    let out = w.fails("right", &["check", "main.vow"], "E4020");
    assert!(out.stderr.contains("run `vow fetch`"), "{}", out.stderr);
    w.ok("right", &["fetch"]);
    assert_eq!(w.ok("right", &["run", "main.vow"]).stdout, "1\n");
}

/// A repository can be small and have more than fits anywhere.
#[test]
fn a_small_repository_with_much_in_it_is_given_up_early() {
    let w = World::new("pkg-bomb");
    w.package("g", "g", "", &[]);
    w.publish("g");
    let bare = w.path("g.git");
    let git = |args: &[&str], input: String| {
        let mut c = Command::new("git");
        c.arg("--git-dir").arg(&bare).args(["-c", "user.name=t", "-c", "user.email=t@invalid"]).args(args);
        let mut child = c.stdin(std::process::Stdio::piped()).stdout(std::process::Stdio::piped()).spawn().expect("git");
        std::io::Write::write_all(&mut child.stdin.take().expect("stdin"), input.as_bytes()).expect("write");
        String::from_utf8(child.wait_with_output().expect("git").stdout).expect("text").trim().to_string()
    };
    let blob = git(&["hash-object", "-w", "--stdin"], "x".into());
    let mut tree = git(&["mktree"], (0..8).map(|i| format!("100644 blob {blob}\tfile{i}\n")).collect());
    for _ in 0..12 {
        tree = git(&["mktree"], (0..8).map(|i| format!("040000 tree {tree}\tdir{i}\n")).collect());
    }
    let pkg = git(&["hash-object", "-w", "--stdin"], "package g\nversion 0.1.0\n".into());
    let many = git(&["mktree"], format!("040000 tree {tree}\tsub\n100644 blob {pkg}\tvow.pkg\n"));
    // A file of 200 MiB that takes 200 KiB.
    std::fs::File::create(w.path("zeros")).and_then(|f| f.set_len(200 << 20)).expect("a file");
    let large = git(&["hash-object", "-w", s(&w.path("zeros"))], String::new());
    let large = git(&["mktree"], format!("100644 blob {large}\tlarge\n100644 blob {pkg}\tvow.pkg\n"));
    for (tree, says) in [(many, "more than 20000 files"), (large, "more than 64 MiB")] {
        let rev = git(&["commit-tree", &tree, "-m", "x"], String::new());
        git(&["update-ref", "refs/heads/main", &rev], String::new());
        w.package("app", "app", &format!("dep g git \"file://{}\" rev {rev}\n", bare.display()), &[]);
        let mut c = Command::new("sh");
        let limit = if ULIMIT { "ulimit -v 1500000 && " } else { "" };
        c.arg("-c").arg(format!("{limit}exec \"$0\" fetch")).arg(vow_bin()).current_dir(w.path("app")).env("VOW_PKG_DIR", w.cache());
        let start = std::time::Instant::now();
        let out = run_cmd(c.env("GIT_CONFIG_GLOBAL", "/dev/null"), Duration::from_secs(60));
        assert!(
            out.status == Some(1) && out.stderr.contains("error[E4029]") && out.stderr.contains(says),
            "{:?} {}",
            out.status,
            out.stderr
        );
        eprintln!("{says}: {:?}", start.elapsed());
        assert!(w.cached().is_empty(), "nothing is left: {:?}", w.cached());
    }
}

#[test]
fn git_packages_cannot_reach_outside_or_carry_links() {
    let w = World::new("pkg-git-bad");
    w.package("app", "app", "", &[("main.vow", "import \"pkg:g/g.vow\";\nproc main() -> i64 { 0 }\n")]);
    let add = |url: &str, rev: &str| w.vow_in("app", &["add", "g", "--git", url, "--rev", rev]);
    let rejected = |out: Out, text: &str| {
        assert_eq!(out.status, Some(1), "{}{}", out.stdout, out.stderr);
        assert!(out.stderr.contains(text), "{}", out.stderr);
        assert!(!w.read("app/vow.pkg").contains("dep"), "nothing is written");
        assert!(w.cached().iter().all(|d| !d.to_string_lossy().contains(".tmp-")), "{:?}", w.cached());
    };
    // A path dependency of a git package would read the user's disk.
    w.package("secret", "secret", "", &[]);
    w.package("g", "g", "dep secret path \"../secret\"\n", &[("g.vow", "")]);
    let (url, rev) = w.publish("g");
    rejected(add(&url, &rev), "error[E4017]");
    // Symbolic links.
    w.package("g", "g", "", &[]);
    std::os::unix::fs::symlink("/etc/passwd", w.path("g/p.vow")).expect("link");
    let (url, rev) = w.publish("g");
    rejected(add(&url, &rev), "symbolic link");
    std::fs::remove_file(w.path("g/p.vow")).expect("rm");
    // No manifest, the wrong name, a commit that is not there.
    std::fs::remove_file(w.path("g/vow.pkg")).expect("rm");
    let (url, rev) = w.publish("g");
    rejected(add(&url, &rev), "has no vow.pkg");
    w.package("g", "other", "", &[]);
    let (url, rev) = w.publish("g");
    rejected(add(&url, &rev), "error[E4015]");
    rejected(add(&url, &"1".repeat(40)), "error[E4029]");
    // Partial hashes, branch names, options and other transports are refused outright.
    for (url, rev) in [
        (url.as_str(), "HEAD"),
        (url.as_str(), &rev[..12]),
        (url.as_str(), "--upload-pack=touch pwned"),
        ("--upload-pack=touch pwned", rev.as_str()),
        ("ext::sh -c 'touch pwned'", rev.as_str()),
        ("git://127.0.0.1/x", rev.as_str()),
        ("https://user:secret@127.0.0.1/x", rev.as_str()),
    ] {
        let out = add(url, rev);
        assert_eq!(out.status, Some(2), "{url} {rev}: {}", out.stderr);
        assert!(!out.stderr.contains("secret"), "a password is not echoed: {}", out.stderr);
    }
    assert!(!w.path("app/pwned").exists());
    // For Windows and macOS this is the manifest of another package: a program would be another one there.
    w.package("capitals", "capitals", "", &[("demo/VOW.PKG", "package demo\nversion 0.1.0\n"), ("demo/d.vow", "")]);
    let (url, rev) = w.publish("capitals");
    rejected(add(&url, &rev), "differs from `vow.pkg` only in its capitals");
    // Submodules are left out, and a nested package is not part of the package.
    w.package("g", "g", "", &[("g.vow", "fn g.x() -> i64 { 1 }\n"), ("demo/vow.pkg", "package demo\nversion 0.1.0\n"), ("demo/d.vow", "")]);
    std::fs::write(w.path("g/.gitattributes"), "*.vow text eol=crlf filter=nope\n").expect("write");
    let other = w.publish("secret").1;
    w.git("g", &["update-index", "--add", "--cacheinfo", &format!("160000,{other},sub")]);
    w.git("g", &["commit", "--quiet", "-m", "sub"]);
    let (url, rev) = w.publish("g");
    let out = add(&url, &rev);
    assert_eq!(out.status, Some(0), "{}", out.stderr);
    let has = |d: &PathBuf| std::fs::metadata(d.join("g.vow")).is_ok_and(|m| m.len() > 0);
    let dir = w.cached().into_iter().find(has).expect("g");
    assert!(!dir.join("sub").exists() && !dir.join("demo").exists());
    assert_eq!(std::fs::read(dir.join("g.vow")).expect("read"), b"fn g.x() -> i64 { 1 }\n", "no line ending conversion");
    w.ok("app", &["check", "main.vow"]);
}

/// The example workspace: its committed locks are current, its tests pass in each package,
/// and its files are in the canonical layout.
#[test]
fn the_example_workspace() {
    let dir = root().join("examples/workspace");
    for (at, passed) in [("", 2), ("packages/numbers", 3), ("packages/shapes", 3)] {
        let mut c = Command::new(vow_bin());
        c.arg("test").current_dir(dir.join(at));
        let out = run_cmd(&mut c, Duration::from_secs(120));
        assert_eq!(out.status, Some(0), "{at}: {}{}", out.stdout, out.stderr);
        assert!(out.stdout.ends_with(&format!("{passed} passed, 0 failed\n")), "{at}: {}", out.stdout);
    }
    let out = vow(&["run", s(&dir.join("main.vow"))]);
    assert_eq!((out.status, out.stdout.as_str()), (Some(0), "12\n100\n0\n144\n"), "{}", out.stderr);
    let mut files = vow_files(&dir);
    files.extend(vow_files(&dir.join("packages/numbers")));
    files.extend(vow_files(&dir.join("packages/shapes")));
    let mut args = vec!["fmt", "--check"];
    args.extend(files.iter().map(|p| s(p)));
    let out = vow(&args);
    assert_eq!(out.status, Some(0), "{}{}", out.stdout, out.stderr);
}
