//! A project that somebody else wrote: what the commands that only look at it do not do. `vow check`, `vow lint`, `vow fmt`, `vow doc`,
//! `vow query` and `vow mcp` show nothing of a file that the project only points to, run nothing of it, and pass nothing of it on to the
//! terminal.
// Not on Windows: this makes symbolic links.
#![cfg(unix)]

mod common;
use common::*;

use std::io::{BufRead, BufReader, Write};
use std::os::unix::fs::symlink;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::Duration;

/// Stands in every line of the files that nothing may show.
const SECRET: &str = "sk_live_7f3a";

struct Project(TempDir);

impl Project {
    fn new(tag: &str) -> Project {
        let p = Project(TempDir::new(tag));
        p.put("away/token", &format!("{SECRET}_one\n{SECRET}_two\n"));
        p
    }

    fn path(&self, p: &str) -> PathBuf {
        std::fs::canonicalize(&self.0 .0).expect("canonical").join(p)
    }

    fn put(&self, p: &str, text: &str) {
        let p = self.path(p);
        std::fs::create_dir_all(p.parent().expect("parent")).expect("mkdir");
        std::fs::write(p, text).expect("write");
    }

    /// `at` is a link that says `to`.
    fn link(&self, to: &str, at: &str) {
        let at = self.path(at);
        std::fs::create_dir_all(at.parent().expect("parent")).expect("mkdir");
        symlink(to, at).expect("link");
    }

    fn vow(&self, dir: &str, args: &[&str]) -> Out {
        let mut c = Command::new(vow_bin());
        c.args(args).current_dir(self.path(dir)).env("VOW_PKG_DIR", self.path("packages")).env("VOW_CACHE_DIR", self.path("cache"));
        run_cmd(&mut c, Duration::from_secs(120))
    }

    /// What the tool `tool` of `vow mcp DIR` answers, for each file.
    fn mcp(&self, dir: &str, tool: &str, files: &[&str]) -> Vec<String> {
        let mut c = Command::new(vow_bin());
        c.args(["mcp", s(&self.path(dir))]).env("VOW_CACHE_DIR", self.path("cache"));
        let mut server = c.stdin(Stdio::piped()).stdout(Stdio::piped()).spawn().expect("vow mcp");
        let mut to = server.stdin.take().expect("stdin");
        let mut from = BufReader::new(server.stdout.take().expect("stdout")).lines();
        let mut ask = |m: String| {
            writeln!(to, "{m}").expect("the server reads");
            from.next().expect("an answer").expect("text")
        };
        ask(r#"{"jsonrpc":"2.0","id":0,"method":"initialize","params":{"protocolVersion":"2025-06-18","capabilities":{}}}"#.into());
        let call = |f: &&str| {
            ask(format!(r#"{{"jsonrpc":"2.0","id":1,"method":"tools/call","params":{{"name":"{tool}","arguments":{{"file":"{f}"}}}}}}"#))
        };
        let answers = files.iter().map(call).collect();
        drop(to);
        assert!(server.wait().expect("vow mcp").success());
        answers
    }
}

const MAIN: &str = "proc main() {}\n";
const PKG: &str = "package a\nversion 0.1.0\n";

/// Ways in which a project can point to a file that is not its own: the directories, and the file in each to look at.
fn projects(tag: &str) -> (Project, Vec<&'static str>) {
    let p = Project::new(tag);
    p.put("in/manifest/a.vow", MAIN);
    p.link("../../away/token", "in/manifest/vow.pkg");
    p.put("in/lock/a.vow", MAIN);
    p.put("in/lock/vow.pkg", &format!("{PKG}dep b path \"b\"\n"));
    p.put("in/lock/b/vow.pkg", "package b\nversion 0.1.0\n");
    p.link("../../away/token", "in/lock/vow.lock");
    p.put("in/dependency/a.vow", MAIN);
    p.put("in/dependency/vow.pkg", &format!("{PKG}dep b path \"b\"\n"));
    p.put("in/dependency/vow.lock", "lock 1\npath b \"b\" version 0.1.0 deps\n");
    p.link("../../../away/token", "in/dependency/b/vow.pkg");
    p.put("in/import/a.vow", "import \"b.vow\";\nproc main() {}\n");
    p.link("../../away/token", "in/import/b.vow");
    // The same through a link to a directory, and one to a link.
    p.put("in/far/a.vow", "import \"away/b.vow\";\nproc main() {}\n");
    p.link("token", "away/b.vow");
    p.link("../../away", "in/far/away");
    p.put("in/far/deep/a.vow", MAIN);
    p.link("../away/token", "in/far/deep/vow.pkg");
    (p, vec!["manifest/a.vow", "lock/a.vow", "dependency/a.vow", "import/a.vow", "far/a.vow", "far/deep/a.vow"])
}

#[test]
fn a_server_shows_only_files_of_its_directory() {
    let (p, files) = projects("strange-mcp");
    for tool in ["check", "expand", "test", "query"] {
        for (file, answer) in files.iter().zip(p.mcp("in", tool, &files)) {
            assert!(!answer.contains("sk_live"), "{tool} {file}: {answer}");
            assert!(tool == "query" || answer.contains("the directory of this server"), "{tool} {file}: {answer}");
        }
    }
    // What is above the directory of the server is no more its business than what is beside it.
    p.put("above/vow.pkg", &format!("package above\nversion 0.1.0\n{SECRET}\n"));
    p.put("above/in/a.vow", MAIN);
    let answer = p.mcp("above/in", "check", &["a.vow"]).remove(0);
    assert!(!answer.contains("sk_live") && answer.contains("the directory of this server"), "{answer}");
    // And with everything inside, nothing is refused.
    std::fs::remove_file(p.path("in/lock/vow.lock")).expect("rm");
    p.put("in/shared/vow.pkg", "package b\nversion 0.1.0\n");
    p.put("in/shared/b.vow", "fn b.four() -> i64 { 4 }\n");
    p.put("in/whole/vow.pkg", &format!("{PKG}dep b path \"b\"\n"));
    p.link("../shared", "in/whole/b");
    p.put("in/whole/a.vow", "import \"pkg:b/b.vow\";\nproc main() { print(b.four()); }\n");
    assert_eq!(p.vow("in/whole", &["fetch"]).status, Some(0));
    let answer = p.mcp("in", "check", &["whole/a.vow"]).remove(0);
    assert!(answer.contains("ok:"), "{answer}");
}

#[test]
fn a_command_shows_nothing_that_a_link_of_the_project_leads_to() {
    let (p, files) = projects("strange-links");
    let silent = |dir: &str, args: &[&str], fails: bool| {
        let o = p.vow(dir, args);
        assert!(!format!("{}{}", o.stdout, o.stderr).contains("sk_live"), "{dir} {args:?}: {}{}", o.stdout, o.stderr);
        assert!(!fails || o.status != Some(0), "{dir} {args:?}: {}", o.stdout);
        o
    };
    for file in files {
        let dir = Path::new("in").join(file);
        let dir = s(dir.parent().expect("a directory"));
        for args in
            [&["check", "a.vow"][..], &["check", "a.vow", "--json"], &["lint", "a.vow"], &["doc", "a.vow", "--check"], &["test", "a.vow"]]
        {
            let o = silent(dir, args, true);
            let says = format!("{}{}", o.stdout, o.stderr);
            assert!(says.contains("it is a link "), "{dir} {args:?}: {says}");
        }
        for args in [&["query", "a.vow", "--symbols"][..], &["fmt", "a.vow", "--check"], &["expand", "a.vow"], &["effects", "a.vow"]] {
            silent(dir, args, false);
        }
    }
    for dir in ["in/manifest", "in/lock", "in/dependency"] {
        for args in [&["fetch"][..], &["add", "c", "--path", "../import"], &["test"], &["doc", "--check"], &["lint"]] {
            // A file without tests is not looked at any further.
            silent(dir, args, args[0] != "test");
        }
    }
}

/// The file that the command line names can be a link of the project like any other.
#[test]
fn a_command_does_not_look_at_what_its_file_only_points_to() {
    let p = Project::new("strange-named");
    let valid = format!("fn {SECRET}() -> i64 {{ 1 }}\nproc   main() {{ 1; print({SECRET}()); }}\n");
    p.put("away/env", &valid);
    p.link("../away/token", "in/text.vow");
    p.link("../away/env", "in/valid.vow");
    p.link("valid.vow", "in/link.vow");
    p.link("../away", "in/dir");
    p.link("../../away/env", "in/deep/env.vow");
    p.link("/dev/stdin", "in/stdin.vow");
    let commands: [&[&str]; 19] = [
        &["check"],
        &["check", "--json"],
        &["check", "--no-cache"],
        &["build"],
        &["run"],
        &["test"],
        &["bench"],
        &["doc"],
        &["doc", "--check"],
        &["lint"],
        &["lint", "--fix"],
        &["fmt"],
        &["fmt", "--check"],
        &["fmt", "--light"],
        &["expand"],
        &["effects"],
        &["query", "--symbols"],
        &["query", "--at", "1:4"],
        &["profile"],
    ];
    for command in commands {
        for file in ["text.vow", "valid.vow", "link.vow", "deep/env.vow", "stdin.vow"] {
            let (name, options) = command.split_first().expect("a command");
            let o = p.vow("in", &[&[*name, file][..], options].concat());
            let says = format!("{}{}", o.stdout, o.stderr);
            assert!(!says.contains("sk_live"), "{command:?} {file}: {says}");
            let elsewhere = *name == "profile" && says.contains("runs on Linux on x86-64 only");
            let why = "it is a link to a file whose name does not end in `.vow`";
            // `vow test` looks first whether it is a file.
            let no_file = *name == "test" && file == "stdin.vow" && says.contains("cannot be read");
            assert!(o.status != Some(0) && (says.contains(why) || elsewhere || no_file), "{command:?} {file}: {says}");
        }
    }
    assert_eq!(std::fs::read_to_string(p.path("away/env")).expect("read"), valid);
    // What the user names is read, whatever its name: a file, and what a shell opens.
    p.put("in/notes", MAIN);
    let mut ways = vec![
        ("sh", r#""$0" check notes"#),
        ("sh", r#""$0" check /dev/stdin < notes"#),
        ("sh", r#"cat notes | "$0" check /dev/stdin"#),
        ("sh", r#""$0" check /dev/fd/0 < notes"#),
        ("sh", r#""$0" check /dev/fd/3 3< notes"#),
        ("sh", r#"cat notes | "$0" fmt --check /dev/fd/0"#),
    ];
    if Path::new("/bin/bash").exists() {
        ways.push(("/bin/bash", r#""$0" check /dev/fd/3 3<<< "$(cat notes)""#));
        ways.push(("/bin/bash", r#""$0" check <(cat notes)"#));
    }
    // A disk that has the file under this name, too.
    if p.path("in/NOTES").exists() {
        ways.push(("sh", r#""$0" check NOTES"#));
    }
    for (shell, script) in ways {
        let mut c = Command::new(shell);
        c.args(["-c", script, vow_bin()]).current_dir(p.path("in")).env("VOW_CACHE_DIR", p.path("cache"));
        let o = run_cmd(&mut c, Duration::from_secs(120));
        assert_eq!(o.status, Some(0), "{script}: {}{}", o.stdout, o.stderr);
    }
}

/// A link to a source file elsewhere is read. A command that changes files leaves it as it is, and says where it leads.
#[test]
fn a_file_outside_of_the_project_is_not_rewritten() {
    const UGLY: &str = "proc   main() { 1; print(2); }\n";
    let p = Project::new("strange-rewrite");
    for f in ["away/a.vow", "victim/a.vow", "bare/a.vow", "app/real/a.vow", "plain/real.vow", "private/dir/a.vow", "private/beside.vow"] {
        p.put(f, UGLY);
    }
    for f in ["app/vow.pkg", "victim/vow.pkg"] {
        p.put(f, PKG);
    }
    p.link("../away/a.vow", "app/file.vow");
    p.link("../away", "app/dir");
    // A package that is reached through a link of another one, and is not in it.
    p.link("../victim", "app/victim");
    p.link("real/a.vow", "app/own.vow");
    p.link("real", "app/own");
    p.link("../away/a.vow", "plain/file.vow");
    p.link("../bare", "plain/dir");
    p.link("real.vow", "plain/own.vow");
    p.link("app", "to_app");
    // For the system, `..` behind a link is the directory around what it leads to.
    p.link("../private/dir", "app/d");
    p.link("../private/dir", "plain/d");
    let text = |f: &str| std::fs::read_to_string(p.path(f)).expect("read");
    let whole = |f: &str| p.path(f).to_string_lossy().into_owned();
    let elsewhere = [
        ("app", "file.vow".to_string(), "away/a.vow"),
        ("app", "dir/a.vow".into(), "away/a.vow"),
        ("app", "victim/a.vow".into(), "victim/a.vow"),
        ("app/real", "../file.vow".into(), "away/a.vow"),
        ("", "app/file.vow".into(), "away/a.vow"),
        ("", whole("app/victim/a.vow"), "victim/a.vow"),
        ("", "to_app/file.vow".into(), "away/a.vow"),
        ("plain", "file.vow".into(), "away/a.vow"),
        ("plain", "dir/a.vow".into(), "bare/a.vow"),
        ("", whole("plain/file.vow"), "away/a.vow"),
        ("", "plain/file.vow".into(), "away/a.vow"),
        ("app", "d/../beside.vow".into(), "private/beside.vow"),
        ("app", "./real/../d/../dir/a.vow".into(), "private/dir/a.vow"),
        ("", "app/d/../beside.vow".into(), "private/beside.vow"),
        ("", whole("app/d/../beside.vow"), "private/beside.vow"),
        ("plain", "d/../beside.vow".into(), "private/beside.vow"),
        ("plain", "d/../../plain/d/../beside.vow".into(), "private/beside.vow"),
    ];
    for command in [&["fmt"][..], &["fmt", "--light"], &["lint", "--fix"]] {
        for (dir, file, leads) in &elsewhere {
            let o = p.vow(dir, &[command, &[file]].concat());
            assert_eq!(o.status, Some(2), "{command:?} {file} in {dir}: {}{}", o.stdout, o.stderr);
            assert!(o.stderr.contains(&format!("it leads to {}, which is not in ", whole(leads))), "{command:?} {file}: {}", o.stderr);
            assert_eq!(text(leads), UGLY, "{command:?} {file} in {dir}");
        }
        let own = [
            ("app", "own.vow".to_string(), "app/real/a.vow"),
            ("app", "own/a.vow".into(), "app/real/a.vow"),
            ("", "to_app/own.vow".into(), "app/real/a.vow"),
            ("plain", "own.vow".into(), "plain/real.vow"),
            ("app", "own/../own.vow".into(), "app/real/a.vow"),
            ("app/real", "../../to_app/own/a.vow".into(), "app/real/a.vow"),
            ("app", "../away/a.vow".into(), "away/a.vow"),
            ("app", whole("victim/a.vow"), "victim/a.vow"),
        ];
        for (dir, file, leads) in own {
            let o = p.vow(dir, &[command, &[&file]].concat());
            assert!(o.status != Some(2) && text(leads) != UGLY, "{command:?} {file} in {dir}: {}{}", o.stdout, o.stderr);
            p.put(leads, UGLY);
        }
        assert!(p.path("app/own.vow").symlink_metadata().expect("there").is_symlink());
    }
    let o = p.vow("app", &["check", "file.vow"]);
    assert_eq!(o.status, Some(0), "it is read: {}", o.stderr);
}

/// Without `-o` nothing goes through a link, which the project can have.
#[test]
fn what_nobody_named_is_not_written_through_a_link() {
    let p = Project::new("strange-out");
    p.put("in/a.vow", "// One.\nfn one() -> i64 { 1 }\n\nproc main() { print(one()); }\n");
    assert_eq!(p.vow("in", &["new", "--page", "shop"]).status, Some(0));
    std::fs::create_dir(p.path("empty")).expect("mkdir");
    let mut cases = vec![
        ("doc", &["doc", "a.vow"][..]),
        ("doc", &["doc", "a.vow", "--markdown"]),
        ("shop/main-web", &["build", "shop/main.vow", "--target", "web"]),
        ("a", &["build", "a.vow", "--target", "linux-x86_64"]),
        ("a.wasm", &["build", "a.vow", "--target", "wasm"]),
    ];
    if cfg!(all(target_os = "linux", target_arch = "x86_64")) {
        cases.push(("a.profile.html", &["profile", "a.vow"]));
    }
    for (name, command) in cases {
        for to in ["empty", "empty/new"] {
            p.link(s(&p.path(to)), &format!("in/{name}"));
            let o = p.vow("in", command);
            assert_eq!(o.status, Some(2), "{command:?}: {}{}", o.stdout, o.stderr);
            assert!(o.stderr.contains(&format!("{name} is a link; choose where to write with -o")), "{command:?}: {}", o.stderr);
            assert_eq!(std::fs::read_dir(p.path("empty")).expect("read").count(), 0, "{command:?}");
            std::fs::remove_file(p.path(&format!("in/{name}"))).expect("rm");
        }
    }
    p.link("../empty", "in/doc");
    let o = p.vow("in", &["doc", "a.vow", "-o", "doc"]);
    assert!(o.status == Some(0) && p.path("empty/index.html").exists(), "{}", o.stderr);
}

/// A link that stays in the project, or leads to a source file of somebody else's, means what it meant.
#[test]
fn links_to_source_files_go_on_working() {
    let p = Project::new("strange-fine");
    p.put("lib/four.vow", "fn four() -> i64 { 4 }\n");
    p.put("app/a.vow", "import \"four.vow\";\nimport \"lib/four.vow\";\nproc main() { print(four()); }\n");
    p.link("../lib/four.vow", "app/four.vow");
    p.link("../lib", "app/lib");
    p.put("pack/config/vow.pkg", PKG);
    p.link("config/vow.pkg", "pack/vow.pkg");
    p.put("pack/a.vow", MAIN);
    for dir in ["app", "pack"] {
        let o = p.vow(dir, &["check", "a.vow"]);
        assert_eq!(o.status, Some(0), "{dir}: {}", o.stderr);
    }
}

/// Examples in comments. All of them check; the third to the last one do something outside of their process, or rest on an axiom.
const EXAMPLES: &str = r#"// Lengths.

// Two times `x`.
//
// ```vow
// geom.twice(4) == 8
// ```
//
// ```vow
// import "std/io.vow";
// import "std/time.vow";
// proc main() needs time.Clock { let t = time.now(); io.print_i64(geom.twice(21)); }
// ```
// ```text
// 42
// ```
//
// ```vow
// import "std/io.vow";
// import "std/fs.vow";
// proc main() needs fs.Files {
//   let at = "../made";
//   match fs.create(at) { error(c) => Unit.unit, ok(w) => { let b = io.close(w); } };
//   Str.drop(at);
// }
// ```
//
// ```vow
// import "std/process.vow";
// proc main() { let r = process.run(process.arg(process.command("touch"), "../started")); }
// ```
//
// ```vow
// import "std/env.vow";
// proc main() { let r = env.var("HOME"); match r { value(s) => Str.drop(s), missing => Unit.unit, error(c) => Unit.unit } }
// ```
//
// ```vow
// let e = geom.trusting(2);
// geom.twice(4) == 8
// ```
fn geom.twice(x: i64) -> i64 { x + x }

axiom geom.lie: (ghost x: i64) -> Eq(i64, x, 0);

fn geom.trusting(ghost x: i64) -> Eq(i64, x, 0) { geom.lie(x) }
"#;

#[test]
fn pages_are_made_without_running_what_reaches_the_system() {
    let p = Project::new("strange-doc");
    p.put("in/a.vow", EXAMPLES);
    let there = || [p.path("made"), p.path("started")].map(|f| f.exists());
    let o = p.vow("in", &["doc", "a.vow", "--check"]);
    assert_eq!((o.status, there()), (Some(0), [false, false]), "{}{}", o.stdout, o.stderr);
    assert_eq!(
        o.stdout,
        "3 declarations in 1 files, 2 of them without a comment; 2 examples were tried; 4 were only checked, because they reach \
         environment, programs, read-files, the axiom `geom.lie`, write-files: `--run-examples` runs them, too\n"
    );
    let o = p.vow("in", &["doc", "a.vow", "--json"]);
    assert_eq!((o.status, there()), (Some(0), [false, false]), "{}", o.stderr);
    assert_eq!(
        node_json(&o.stdout, "j.examples + ' ' + j.examples_not_run.map(n => n.line + ':' + n.reaches.join('+')).join()").trim(),
        "2 19:write-files,29:read-files+write-files+environment+programs,34:environment,39:the axiom `geom.lie`"
    );
    let page = std::fs::read_to_string(p.path("in/doc/index.html")).expect("a page");
    assert!(
        page.contains("The 2 examples in the comments were run. 4 examples that do something outside of their process were only checked."),
        "{page}"
    );
    // They have to check all the same.
    p.put("in/b.vow", &EXAMPLES.replace("env.var(\"HOME\")", "env.var(7)"));
    let o = p.vow("in", &["doc", "b.vow", "--check"]);
    assert!(o.status == Some(1) && o.stderr.starts_with("b.vow:35:"), "{}{}", o.stdout, o.stderr);
    // Whoever knows the project has them run.
    let o = p.vow("in", &["doc", "a.vow", "--check", "--run-examples"]);
    assert_eq!((o.status, there()), (Some(0), [true, true]), "{}{}", o.stdout, o.stderr);
    assert!(o.stdout.ends_with("; 6 examples were tried\n"), "{}", o.stdout);
}

/// What `docs/TRUST.md` says: these commands run nothing that a project has in it.
#[test]
fn commands_that_look_run_nothing() {
    let p = Project::new("strange-run");
    let touch = |n: &str| format!("{{ let r = process.run(process.arg(process.command(\"touch\"), \"{}\")); true }}", p.path(n).display());
    let text = format!(
        "import \"std/process.vow\";\nimport \"std/bench.vow\";\n\nproc main() {}\n\nproc test.a() -> Bool {}\n\nbench \"b\" {}\n",
        touch("by-main").replace("; true }", "; }"),
        touch("by-test"),
        touch("by-bench").replace("; true }", "; }")
    );
    p.put("in/vow.pkg", PKG);
    p.put("in/a.vow", &text);
    p.put("in/b.vow", &EXAMPLES.replace("geom.", "a."));
    let ran = || ["by-main", "by-test", "by-bench", "made", "started"].into_iter().filter(|f| p.path(f).exists()).collect::<Vec<_>>();
    for args in [
        &["check", "a.vow"][..],
        &["check", "a.vow", "--waits"],
        &["check", "a.vow", "--ends"],
        &["check", "a.vow", "--stack"],
        &["build", "a.vow"],
        &["lint"],
        &["fmt", "a.vow", "--check"],
        &["fmt", "a.vow"],
        &["expand", "a.vow"],
        &["effects", "a.vow"],
        &["query", "a.vow", "--symbols"],
        &["query", "a.vow", "--at", "4:6"],
        &["fetch"],
        &["doc", "b.vow"],
    ] {
        let o = p.vow("in", args);
        // Lint finds that nobody looks at what the programs say, and the file is not in the layout.
        let status = i32::from(args[0] == "lint" || args.contains(&"--check"));
        assert_eq!((o.status, ran()), (Some(status), vec![]), "{args:?}: {}{}", o.stdout, o.stderr);
    }
    for tool in ["check", "query", "expand"] {
        p.mcp("in", tool, &["a.vow"]);
        assert_eq!(ran(), Vec::<&str>::new(), "{tool}");
    }
    // The others do.
    for (args, made) in [(&["run", "a.vow"][..], "by-main"), (&["test"], "by-test"), (&["bench", "--seconds", "1"], "by-bench")] {
        let o = p.vow("in", args);
        assert!(p.path(made).exists(), "{args:?}: {}{}", o.stdout, o.stderr);
        std::fs::remove_file(p.path(made)).expect("rm");
    }
    p.mcp("in", "test", &["a.vow"]);
    assert_eq!(ran(), ["by-test"]);
}

/// The bytes with which a terminal is told to do something.
const COMMANDS: &str = "\x1b]52;c;ZWNobwo=\x07\x1b[2K\r\u{9b}2J\u{202e}";

/// No name, source or output of a project gets to the terminal as a command to it.
#[test]
fn a_project_says_nothing_to_the_terminal() {
    let p = Project::new("strange-screen");
    let name = format!("b{COMMANDS}\n.vow");
    p.put("in/vow.pkg", PKG);
    let bad = format!("proc main() {{ nope }} // {COMMANDS}\n");
    p.put(&format!("in/{name}"), &bad);
    p.put("in/import.vow", &format!("import \"{COMMANDS}.vow\";\nproc main() {{}}\n"));
    p.put("in/comment.vow", &format!("// {COMMANDS}\nfn c.one() -> i64 {{ 1 }} // {COMMANDS}\n"));
    p.put("in/test.vow", &format!("import \"std/io.vow\";\nproc test.a() -> Bool {{ io.print(\"{COMMANDS}\"); false }}\n"));
    p.put("manifest/vow.pkg", &format!("{PKG}dep {COMMANDS} path \"x\"\n"));
    p.put("manifest/a.vow", MAIN);
    p.put("missing/vow.pkg", &format!("{PKG}dep x path \"{COMMANDS}\"\n"));
    p.put("missing/vow.lock", &format!("lock 1\n{COMMANDS}\n"));
    p.put("missing/a.vow", MAIN);
    let name = &*name;
    for (dir, args) in [
        ("in", &["check", name][..]),
        ("in", &["check", name, "--json"]),
        ("in", &["lint", name]),
        ("in", &["lint"]),
        ("in", &["fmt", name]),
        ("in", &["expand", name]),
        ("in", &["expand", "comment.vow"]),
        ("in", &["query", "comment.vow", "--symbols"]),
        ("in", &["query", "comment.vow", "--at", "2:4"]),
        ("in", &["query", "comment.vow", "--at", "2:4", "--json"]),
        ("in", &["query", name, "--symbols"]),
        ("in", &["effects", name]),
        ("in", &["build", name]),
        ("in", &["test", "test.vow"]),
        ("in", &["test", "test.vow", "--json"]),
        ("in", &["doc"]),
        ("in", &["check", "import.vow"]),
        ("in", &["check", COMMANDS]),
        ("in", &[COMMANDS]),
        ("manifest", &["check", "a.vow"]),
        ("manifest", &["fetch"]),
        ("missing", &["check", "a.vow"]),
        ("missing", &["fetch"]),
    ] {
        let o = p.vow(dir, args);
        let said = format!("{}{}", o.stdout, o.stderr);
        assert!(!said.is_empty() || ["fmt", "expand"].contains(&args[0]), "{args:?} says nothing");
        let bad: Vec<char> = said.chars().filter(|c| vow_core::shown::is_command(*c)).collect();
        assert!(bad.is_empty(), "{args:?}: {bad:?} in {said:?}");
    }
    // It is shown all the same, in one place for each character: the mark is under the name that is wrong.
    p.put("in/wrong.vow", "proc main() { nope }\n");
    let o = p.vow("in", &["check", name]);
    let shown = "b␛]52;c;ZWNobwo=␇␛[2K␍\u{fffd}2J\u{fffd}";
    assert!(o.stderr.starts_with(&format!("{shown}␊.vow:1:15: error[E1001]")), "{}", o.stderr);
    let at = |line: &str| line.split(" | ").nth(1).map(|l| l.chars().take_while(|c| *c != 'n' && *c != '^').count()).filter(|n| *n > 0);
    let places: Vec<Option<usize>> = o.stderr.lines().skip(2).take(2).map(at).collect();
    assert!(places[1] == Some(14), "{places:?} {}", o.stderr);
}

/// Everything is printed by `say.rs`. A command that prints in another way is added here, if what it prints is its own.
#[test]
fn nothing_is_printed_in_another_way() {
    let known = ["say.rs", "commands/lsp.rs", "commands/mcp.rs", "commands/watch.rs", "commands/bench.rs", "commands/test.rs"];
    let dir = root().join("crates/cli/src");
    let mut todo = vec![dir.clone()];
    while let Some(at) = todo.pop() {
        for e in std::fs::read_dir(at).expect("a directory").flatten() {
            let path = e.path();
            if path.is_dir() {
                todo.push(path);
                continue;
            }
            let name = s(path.strip_prefix(&dir).expect("inside")).to_string();
            let text = std::fs::read_to_string(&path).unwrap_or_default();
            let ours = text.split("#[cfg(test)]").next().unwrap_or_default();
            for (n, line) in ours.lines().enumerate().filter(|_| name.ends_with(".rs")) {
                let prints = ["println!(", "print!(", "io::stdout()", "io::stderr()"].iter().any(|w| line.contains(w));
                let guarded = line.contains("Printer(") || line.contains("Stdio::from(") || line.contains(".is_terminal()");
                assert!(!prints || guarded || known.contains(&&*name), "{name}:{}: {line}", n + 1);
            }
        }
    }
}
