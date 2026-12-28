//! What the README of a tool shows as printed is what the tool prints. The command lines are those of the README; the files that they
//! read are made here, so that a line of a sample that changes needs its file here.

use super::*;

/// The command lines of the blocks of `apps/TOOL/README.md` that have lines `$ command`, each with what is shown under it.
fn shown(tool: &str) -> Vec<(String, String)> {
    let text = std::fs::read_to_string(root().join("apps").join(tool).join("README.md")).expect("a README");
    let mut found: Vec<(String, String)> = Vec::new();
    let (mut inside, mut command) = (false, false);
    for line in text.lines() {
        if line.starts_with("```") {
            inside = !inside;
            command = false;
        } else if let Some(typed) = line.strip_prefix("$ ").filter(|_| inside) {
            found.push((typed.to_string(), String::new()));
            command = true;
        } else if command {
            let under = &mut found.last_mut().expect("a command").1;
            under.push_str(line);
            under.push('\n');
        }
    }
    found
}

/// Types each command of the README in a directory with `files`, where the tool is in the path. What is shown under a command has
/// to be what it prints on both streams; a command with nothing under it has to print nothing, unless a remark stands beside it.
/// `typed` may change a command line before it is run, and do what happens between two of them.
fn check(tool: &str, files: &[(&str, &str)], typed: impl Fn(&Path, &str) -> String) {
    let (top, dir) = place(&format!("{tool}_readme"));
    build(tool, &top.path(tool), &[]);
    for (name, text) in files {
        let path = dir.join(name);
        std::fs::create_dir_all(path.parent().expect("a directory")).expect("a directory");
        std::fs::write(path, text).expect("a file");
    }
    let samples = shown(tool);
    assert!(!samples.is_empty(), "apps/{tool}/README.md shows no command");
    for (line, under) in samples {
        let command = typed(&dir, &line);
        let script = format!("PATH=\"{}:$PATH\"\nexec 2>&1\n{command}", s(&top.0));
        let out = run_cmd(Command::new("sh").args(["-c", &script]).current_dir(&dir), Duration::from_secs(120));
        if under.is_empty() && line.contains("  # ") {
            continue;
        }
        assert_eq!(undated(&out.stdout), undated(&under), "apps/{tool}/README.md: $ {line}");
    }
}

/// The lines `--- old<TAB>TIME` and `+++ new<TAB>TIME` of a diff without their times.
fn undated(text: &str) -> String {
    let line = |l: &str| match l.split_once('\t') {
        Some((name, _)) if name.starts_with("--- ") || name.starts_with("+++ ") => name.to_string(),
        _ => l.to_string(),
    };
    text.lines().map(|l| line(l) + "\n").collect()
}

fn as_typed(_: &Path, line: &str) -> String {
    line.to_string()
}

#[test]
fn what_the_readme_of_vawk_shows() {
    check("vawk", &[], as_typed);
}

#[test]
fn what_the_readme_of_vhash_shows() {
    check("vhash", &[("main.vow", "hello\n"), ("print.vow", "one\n")], |dir, line| {
        // One of the two files changes after its sum was taken.
        if line.starts_with("vhash -c ") {
            std::fs::write(dir.join("print.vow"), "two\n").expect("a file");
        }
        line.to_string()
    });
}

#[test]
fn what_the_readme_of_vmd_shows() {
    let notes = "# Tea\n\n- hot water\n- [leaves](https://example.org/leaves)\n\n| Kind | Minutes |\n|---|--:|\n| green | 2 |\n";
    check("vmd", &[("notes.md", notes), ("README.md", "# A page\n")], as_typed);
}

#[test]
fn what_the_readme_of_vreplace_shows() {
    let files =
        [("settings", "# the port\nport=80\n"), ("src/main.vow", "old_name\nold_name\nold_name\n"), ("src/print.vow", "old_name\n")];
    check("vreplace", &files, as_typed);
}

#[test]
fn what_the_readme_of_vtoml_shows() {
    let manifest =
        "[package]\nversion = \"0.1.0\"\n\n[dependencies]\nserde = { version = \"1.0\", features = [\"derive\"] }\nrand = \"0.8\"\n";
    check("vtoml", &[("Cargo.toml", manifest), ("config.toml", "a = 1\nb = \n")], as_typed);
}

#[test]
fn what_the_readme_of_vdiff_shows() {
    let files = [
        ("old", "the quick brown fox\nsame\nx = f(a, b)\n"),
        ("new", "the slow brown fox jumps\nsame\nx = g(a, b)\n"),
        ("before/a.c", "1\n"),
        ("before/sub/b.c", "1\n"),
        ("after/a.c", "2\n"),
        ("after/sub/b.c", "3\n"),
    ];
    check("vdiff", &files, as_typed);
}

/// The sample is what a terminal shows; in this pipe `vbat` has to be told to draw it.
#[test]
fn what_the_readme_of_vbat_shows() {
    let files = [("hello.c", "int main() {\n    return 1;\n}\n"), ("src/a.c", ""), ("a.py", "")];
    check("vbat", &files, |dir, line| {
        if line != "vbat hello.c" {
            // What the last one shows is the diff itself, which the sample leaves out.
            return if line.starts_with("git diff ") { format!("{line} >/dev/null") } else { line.to_string() };
        }
        let git = |args: &[&str]| {
            let mut git = Command::new("git");
            git.args(["-c", "user.name=a", "-c", "user.email=a"]).args(args).current_dir(dir);
            let out = run_cmd(git.env("GIT_CONFIG_NOSYSTEM", "1").env("HOME", dir), Duration::from_secs(60));
            assert_eq!(out.status, Some(0), "{args:?}: {}", out.stderr);
        };
        git(&["init", "-q"]);
        git(&["add", "hello.c"]);
        git(&["commit", "-qm", "x"]);
        std::fs::write(dir.join("hello.c"), "int main() {\n    return 0;\n}\n// new\n").expect("a file");
        "vbat --decorations=always --color=never --terminal-width=50 hello.c".to_string()
    });
}
