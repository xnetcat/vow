//! Every code sample in the documents under docs/ is checked: a `vow` block must pass
//! `vow check`, and one with a `main` is built for both targets and run natively; its
//! `// prints: LINE` comments, in order, are exactly what it prints. One with the comment
//! `// native only` needs what only a native program has; one with threads is run in Node, too. One with
//! `// not run` talks to a server elsewhere, which tests must not, and is only built. A `vow-error` block
//! must fail with the code named on its first line (`// expect: CODE`), so the guide
//! cannot rot. The tests in a `vow` block are run by `vow test` and must pass, except those that a line
//! `// fails: test.NAME` names.
// Not on Windows: this runs the commands of the guide in a shell.
#![cfg(unix)]

mod common;
use common::*;

/// `(info string, body, line)` of every fenced code block, those in lists without their indentation.
fn blocks(text: &str) -> Vec<(String, String, usize)> {
    let mut out = Vec::new();
    let mut cur: Option<(String, String, usize)> = None;
    let mut deep = 0;
    for (i, line) in text.lines().enumerate() {
        if let Some(rest) = line.trim_start().strip_prefix("```") {
            match cur.take() {
                Some(b) => out.push(b),
                None => {
                    deep = line.len() - line.trim_start().len();
                    cur = Some((rest.trim().to_string(), String::new(), i + 1));
                }
            }
        } else if let Some((_, body, _)) = cur.as_mut() {
            body.push_str(line.get(deep..).unwrap_or(""));
            body.push('\n');
        }
    }
    assert!(cur.is_none(), "unterminated code block");
    out
}

#[test]
fn a_block_in_a_list_is_a_block() {
    let found = blocks("- One:\n\n  ```vow\n  fn a() -> i64 {\n\n    1\n  }\n  ```\n\n```sh\nls\n```\n");
    assert_eq!(found, [("vow".into(), "fn a() -> i64 {\n\n  1\n}\n".into(), 3), ("sh".into(), "ls\n".into(), 10)]);
}

/// Checks every sample of `text`: how many are programs, and how many are rejected ones.
fn check_samples(name: &str, text: &str) -> (usize, usize) {
    let dir = TempDir::new(name);
    let (mut good, mut bad) = (0, 0);
    for (n, (info, body, line)) in blocks(text).into_iter().enumerate() {
        let file = dir.path(&format!("sample{n}.vow"));
        match info.as_str() {
            "vow" => {
                std::fs::write(&file, &body).expect("write");
                let out = vow(&["check", s(&file)]);
                assert_eq!(out.status, Some(0), "sample at line {line}:\n{body}\n{}", out.stderr);
                good += 1;
                if body.contains("proc test.") {
                    // All tests pass but those named in a line `// fails: test.NAME`.
                    let out = vow(&["test", s(&file)]);
                    let failed: Vec<_> = out.stdout.lines().chain(out.stderr.lines()).filter(|l| l.starts_with("FAIL ")).collect();
                    let named: Vec<_> = body.lines().filter_map(|l| l.strip_prefix("// fails: ")).collect();
                    let same = failed.len() == named.len() && named.iter().all(|n| failed.iter().any(|f| f.contains(&format!(": {n}: "))));
                    let status = if named.is_empty() { 0 } else { 1 };
                    assert!(same && out.status == Some(status), "tests of the sample at line {line}:\n{}{}", out.stdout, out.stderr);
                }
                if body.contains("proc main()") {
                    let exe = dir.path(&format!("sample{n}"));
                    let b = vow(&["build", s(&file), "--target", native(), "-o", s(&exe)]);
                    assert_eq!(b.status, Some(0), "sample at line {line} does not build:\n{}", b.stderr);
                    let wasm = dir.path(&format!("sample{n}.wasm"));
                    let w = vow(&["build", s(&file), "--target", "wasm", "-o", s(&wasm)]);
                    assert_eq!(w.status, Some(0), "sample at line {line} does not build for wasm:\n{}", w.stderr);
                    if body.contains("// not run") {
                        continue;
                    }
                    let run = run_cmd(&mut std::process::Command::new(&exe), std::time::Duration::from_secs(60));
                    assert!(run.status.is_some() && !run.timed_out, "sample at line {line} crashed or hung");
                    let prints: String = body.lines().filter_map(|l| l.strip_prefix("// prints: ")).map(|l| format!("{l}\n")).collect();
                    assert_eq!(run.stdout, prints, "output of the sample at line {line}");
                    let module = std::fs::read(&wasm).expect("the module");
                    if module.windows(11).any(|w| w == b"vow.threads") && !body.contains("// native only") {
                        let there = run_cmd(&mut in_engine("node", &wasm), std::time::Duration::from_secs(60));
                        assert_eq!(
                            (there.status, &*there.stdout),
                            (run.status, &*prints),
                            "sample at line {line} in Node: {}",
                            there.stderr
                        );
                    }
                }
            }
            "vow-error" => {
                let code = body
                    .lines()
                    .next()
                    .and_then(|l| l.strip_prefix("// expect: "))
                    .unwrap_or_else(|| panic!("sample at line {line} has no `// expect: CODE` line"))
                    .trim()
                    .to_string();
                std::fs::write(&file, &body).expect("write");
                let out = vow(&["check", s(&file)]);
                assert_eq!(out.status, Some(1), "sample at line {line} should fail:\n{body}");
                assert!(out.stderr.contains(&format!("error[{code}]")), "sample at line {line}:\n{}", out.stderr);
                bad += 1;
            }
            "sh" | "text" => {}
            other => panic!("code block at line {line} has an unknown tag `{other}`"),
        }
    }
    (good, bad)
}

#[test]
fn every_sample_in_the_agent_guide_checks() {
    let guide = std::fs::read_to_string(root().join("docs/AGENT_GUIDE.md")).expect("guide");
    assert!(guide.lines().count() <= 865, "the guide must stay short enough to read at once");
    let (good, bad) = check_samples("guide", &guide);
    assert!(good >= 5 && bad >= 1, "{good} samples, {bad} failing samples");
}

fn doc(name: &str) -> String {
    std::fs::read_to_string(root().join("docs").join(name)).unwrap_or_else(|e| panic!("docs/{name}: {e}"))
}

#[test]
fn every_sample_in_the_reference_checks() {
    let (good, bad) = check_samples("reference-doc", &doc("LANGUAGE.md"));
    assert!(good >= 6 && bad >= 1, "{good} samples, {bad} failing samples");
}

#[test]
fn every_sample_in_the_library_text_checks() {
    let (good, bad) = check_samples("library-doc", &doc("LIBRARY.md"));
    assert!(good >= 3 && bad == 0, "{good} samples, {bad} failing samples");
}

#[test]
fn every_sample_about_mcp_checks() {
    let (good, bad) = check_samples("mcp-doc", &doc("MCP.md"));
    assert!(good >= 2 && bad == 0, "{good} samples, {bad} failing samples");
}

#[test]
fn every_sample_about_http_checks() {
    let (good, bad) = check_samples("http-doc", &doc("HTTP.md"));
    assert!(good >= 6 && bad == 0, "{good} samples, {bad} failing samples");
}

#[test]
fn every_sample_in_the_text_about_data_checks() {
    let (good, bad) = check_samples("data-doc", &doc("DATA.md"));
    assert!(good >= 3 && bad == 0, "{good} samples, {bad} failing samples");
}

#[test]
fn every_sample_in_the_text_about_databases_checks() {
    let (good, bad) = check_samples("databases-doc", &doc("DATABASES.md"));
    assert!(good >= 6 && bad == 1, "{good} samples, {bad} failing samples");
}

/// Each of the codes that docs/ERRORS.md treats has programs with exactly this error, and one without it for each.
#[test]
fn every_error_that_is_explained_is_shown_and_repaired() {
    let text = doc("ERRORS.md");
    let (good, bad) = check_samples("errors-doc", &text);
    assert!(good >= bad && bad >= 21, "{good} samples, {bad} failing samples");
    for part in text.split("\n## ").skip(1) {
        let code = part.split(':').next().unwrap();
        let of = |tag: &str| blocks(part).into_iter().filter(|(info, _, _)| info == tag).map(|(_, body, _)| body).collect::<Vec<_>>();
        let wrong = of("vow-error");
        let expect = format!("// expect: {code}\n");
        assert!(!wrong.is_empty() && wrong.iter().all(|w| w.starts_with(&expect)), "the part on {code}");
        assert!(of("vow").len() >= wrong.len(), "the part on {code} lacks a repair");
    }
}

/// The rows of the tables "Write this, not that" of the guide and the skill: what to write, what not to, and the reason.
fn instead_rows(text: &str) -> Vec<(String, String)> {
    let table = text.split("\n| Write | Not | |\n").nth(1).expect("the table");
    let code = |cell: &str| cell.trim().trim_matches('`').to_string();
    table
        .lines()
        .skip(1)
        .take_while(|l| l.starts_with("| "))
        .map(|l| {
            let cells: Vec<&str> = l.trim_matches('|').split(" | ").collect();
            assert_eq!(cells.len(), 3, "{l}");
            (code(cells[0]), code(cells[1]))
        })
        .collect()
}

/// What stands on the left checks, and what stands on the right does not, in the same program.
#[test]
fn every_row_of_write_this_not_that_is_true() {
    const COLOUR: &str = "type Colour { red, green }\n";
    // The beginning of the left side, and a program around it, where `@` is the place of the row.
    let around: &[(&str, String)] = &[
        ("proc f(", "@".into()),
        ("let n = n + 1;", "fn f(n: i64) -> i64 { @ n }".into()),
        ("loop (i: i64", "proc f(n: i64) -> i64 { @ }".into()),
        ("if n < 0", "fn f(n: i64) -> i64 { @ }".into()),
        ("i64.div(", "fn f(n: i64) -> i64 { @ }".into()),
        ("s == ", "fn f(ref s: Str) -> Bool { @ }".into()),
        ("if b {", "fn f(b: Bool) -> i64 { @ }".into()),
        ("x *. 2.0", "fn f(x: f64) -> Bool { @ }".into()),
        ("Str.len(s)", "fn f(ref s: Str) -> i64 { @ }".into()),
        ("let t = ", "fn f(n: i64) -> i64 { @ k }".into()),
        ("$\"{s}", "fn f(ref s: Str, n: i64) -> Str { @ }".into()),
        ("Colour.red", format!("{COLOUR}fn f() -> Colour {{ @ }}")),
        ("Colour.green", format!("{COLOUR}fn f() -> Colour {{ @ }}")),
        ("match c {", format!("{COLOUR}fn f(c: Colour) -> i64 {{ @ }}")),
        ("option.Option.none()", "import \"std/option.vow\";\nfn f() -> option.Option(i64) { @ }".into()),
        ("vec.new(i64)", "import \"std/vec.vow\";\nproc f() { let v = @; vec.drop(v) }".into()),
        ("vec.push(v, 1)", "import \"std/vec.vow\";\nfn f(v: vec.Vec(i64)) -> vec.Vec(i64) { @ }".into()),
        (
            "let first = v[0]; first.qty",
            "import \"std/vec.vow\";\ntype Item : Own { item(name: Str, qty: i64) }\n\
             fn f(ref v: vec.Vec(Item)) -> i64 where 0 < vec.len(v) { @ }"
                .into(),
        ),
        (
            "vec.drain(v, close_item)",
            "import \"std/vec.vow\";\nproc close_item(s: Str) { std.print_line(s) }\nproc f(v: vec.Vec(Str)) { @ }".into(),
        ),
        ("fn(x: i64) => x + 1", "fn f() -> i64 { let g = @; g(1) }".into()),
        (
            "let j = end_of(s, i);",
            "proc end_of(ref s: Str, i: i64) -> i64 { Str.len(s) }\nproc length_of(ref s: Str, i: i64) -> i64 { 1 }\n\
             proc f(ref s: Str) -> i64 { loop (i: i64 = 0) -> i64 where 0 <= i { if i < Str.len(s) { @ } else { break(i) } } }"
                .into(),
        ),
        ("i < Str.len(s) - 1", "fn f(ref s: Str, i: i64) -> i64 { if 0 <= i && @ { s[i] } else { 0 } }".into()),
    ];
    let dir = TempDir::new("instead");
    let skill = std::fs::read_to_string(root().join("skills/vow/SKILL.md")).expect("the skill");
    let guide = instead_rows(&doc("AGENT_GUIDE.md"));
    let short = instead_rows(&skill);
    assert!(guide.len() >= 20 && short.len() >= 15, "{} and {} rows", guide.len(), short.len());
    assert!(short.iter().all(|row| guide.contains(row)), "the skill has a row that the guide has not");
    for (n, (write, not)) in guide.iter().enumerate() {
        let (_, program) = around.iter().find(|(start, _)| write.starts_with(start)).unwrap_or_else(|| panic!("no program for `{write}`"));
        for (code, right) in [(write, true), (not, false)] {
            let file = dir.path(&format!("row{n}{right}.vow"));
            std::fs::write(&file, program.replacen('@', code, 1)).expect("write");
            let out = vow(&["check", s(&file)]);
            assert_eq!(out.status, Some(i32::from(!right)), "`{code}`: {}", out.stderr);
        }
    }
}

/// The signatures that the guide gives of the library are those of its files.
#[test]
fn the_signatures_in_the_guide_are_those_of_the_library() {
    use vow_cli::commands::library::{of_name, used};
    let guide = doc("AGENT_GUIDE.md");
    let part = guide.split("\n## The library\n").nth(1).expect("the part on the library");
    let (_, list, _) = blocks(part).into_iter().find(|(info, _, _)| info == "text").expect("the list");
    let mut seen = 0;
    for line in list.lines().filter(|l| !l.starts_with("//")) {
        let signature = line.split("  // ").next().unwrap_or(line);
        let name = signature.split(' ').nth(1).and_then(|r| r.split('(').next()).unwrap_or("");
        let there = of_name(name).unwrap_or_else(|| panic!("the library has no `{name}`"));
        assert_eq!(there.lines().last(), Some(signature), "the guide on `{name}`");
        seen += 1;
    }
    assert!(seen >= 70, "{seen} signatures");
    // What `vow guide MODULE` shows is there, and nothing twice.
    for (module, names) in used() {
        let source = std::fs::read_to_string(root().join(format!("std/{module}.vow"))).unwrap_or_else(|e| panic!("std/{module}.vow: {e}"));
        for (i, name) in names.iter().enumerate() {
            assert!(!names[..i].contains(name), "{module} has {name} twice");
            let declared = ["fn", "proc", "type", "service"].iter().any(|kind| {
                [format!("{module}.{name}"), name.to_string()].iter().any(|full| {
                    source.lines().any(|l| {
                        let rest = l.trim_start_matches("builtin ").strip_prefix(kind).and_then(|r| r.strip_prefix(' '));
                        rest.and_then(|r| r.strip_prefix(full.as_str())).is_some_and(|r| r.starts_with(['(', ' ', '\n']) || r.is_empty())
                    })
                })
            });
            assert!(declared, "library.txt: std/{module}.vow has no `{name}`");
        }
    }
}

/// `vow guide vec` is short enough to read, has no laws, and says how to use what a function gives.
#[test]
fn the_guide_lists_the_functions_of_a_module() {
    let out = |args: &[&str]| {
        let out = vow(&[&["guide"], args].concat());
        assert_eq!(out.status, Some(0), "{args:?}: {}", out.stderr);
        out.stdout
    };
    for (module, _) in vow_cli::commands::library::used() {
        let file = format!("std/{module}.vow");
        let text = out(&[&file]);
        assert!(text.starts_with(&format!("import \"{file}\";\n")), "{text}");
        assert!(text.len() < 8000, "{file}: {} bytes", text.len());
        assert!(!text.lines().any(|l| l.starts_with("axiom ") || l.starts_with("fn ") && l.contains(") -> Eq(")), "{text}");
    }
    let vec = out(&["vec"]);
    assert_eq!(vec, out(&["std/vec.vow"]));
    assert!(vec.contains("\nfn vec.push(ghost T: Own, v: vec.Vec(T), x: T) -> vec.Vec(T)  // Appends `x`.\n"), "{vec}");
    let map = out(&["map"]);
    let insert = map.find("\nfn map.insert(").expect("insert");
    let next = map[insert + 1..].lines().nth(1).unwrap_or("");
    assert!(next.starts_with("type table.Inserted(") && next.contains("fresh(") && next.contains("replaced("), "{next}");
    // One function has its whole comment. A constructor leads to its type.
    let push = out(&["vec.push"]);
    assert!(push.starts_with("import \"std/vec.vow\";\n// Appends `x`. The memory"), "{push}");
    assert!(out(&["io.Text.ok"]).contains("type io.Text : Own { ok(s: Str)"));
    assert!(out(&["Str.len"]).starts_with("fn Str.len(") || out(&["Str.len"]).contains("\nfn Str.len("));
    // Numbers and the other types that are always there, whichever file declares their functions.
    let numbers = out(&["i64"]);
    assert_eq!(numbers.lines().filter(|l| l.starts_with("fn i64.")).count(), 12, "{numbers}");
    for l in numbers.lines().filter(|l| l.starts_with("fn ")) {
        let name = l[3..].split('(').next().unwrap_or("");
        assert!(
            vow_core::builtins::BUILTINS.iter().any(|(n, _)| *n == name) || out(&[name]).contains(l.split("  //").next().unwrap_or(l)),
            "{l}"
        );
    }
    assert!(out(&["i64.div"]).starts_with("fn i64.div(a: i64, b: i64) -> i64 where b != 0  // The quotient, cut toward zero"));
    for (ty, function) in [("Str", "fn Str.concat("), ("Array", "fn Array.set("), ("f64", "fn f64.sqrt("), ("Bytes", "fn Bytes.to_str(")] {
        assert!(out(&[ty]).contains(&format!("\n{function}")), "{ty}");
    }
    let dir = TempDir::new("numbers");
    let file = dir.path("numbers.vow");
    std::fs::write(&file, "proc main() { print_line($\"{i64.div(-19, 5)} {i64.rem(-19, 5)} {i64.div(-19, 10)} {i64.rem(-19, 10)}\"); }\n")
        .expect("write");
    assert_eq!(vow(&["run", s(&file)]).stdout, "-3 -4 -1 -9\n");
    // The name of a part of the guide goes before that of a module.
    assert!(out(&["http"]).starts_with("## An HTTP server"));
    // What comes without an import is shown without one.
    for (name, start) in
        [("std.Ord", "interface std.Ord(T: Own)"), ("std.Ord.le", "interface std.Ord(T: Own)"), ("std.le_str", "fn std.le_str(")]
    {
        let out = vow(&["guide", name]).stdout;
        assert!(out.lines().any(|l| l.starts_with(start)) && !out.contains("import"), "{name}: {out}");
    }
    let wrong = vow(&["guide", "vec.attach"]);
    assert_eq!(wrong.status, Some(2));
    assert!(wrong.stderr.contains("the library has no `vec.attach`: `vow guide vec`"), "{}", wrong.stderr);
}

/// agents.txt: the program checks and prints what is shown under the command that runs it.
#[test]
fn the_way_from_nothing_to_a_program_is_right() {
    let text = std::fs::read_to_string(root().join("site/templates/agents.txt")).expect("the template");
    let all = blocks(&text);
    let program = &all.iter().find(|(info, _, _)| info == "vow").expect("a program").1;
    let shown = &all.iter().find(|(info, _, _)| info == "text").expect("its output").1;
    let dir = TempDir::new("agents-txt");
    let run = |args: &[&str]| {
        run_cmd(std::process::Command::new(vow_bin()).args(args).current_dir(dir.path("")), std::time::Duration::from_secs(120))
    };
    std::fs::write(dir.path("count.vow"), program).expect("write");
    let commands: Vec<&str> = all.iter().filter(|(info, _, _)| info == "sh").flat_map(|(_, body, _)| body.lines()).collect();
    assert!(commands.contains(&"vow run count.vow") && commands.contains(&"vow guide instead library"), "{commands:?}");
    let out = run(&["run", "count.vow"]);
    assert_eq!((out.status, &out.stdout), (Some(0), shown), "{}", out.stderr);
    assert_eq!(run(&["guide", "instead", "library"]).status, Some(0));
    // It installs with the command of the page about it.
    assert!(doc("INSTALL.md").contains(commands[0]), "{}", commands[0]);
}

/// llms.txt is to be read at once: 60 lines with the pages it lists.
#[test]
fn the_list_for_agents_is_short() {
    let template = std::fs::read_to_string(root().join("site/templates/llms.txt")).expect("the template");
    let pages = std::fs::read_to_string(root().join("site/pages.toml")).expect("the pages");
    let listed = pages.split("[[page]]\n").skip(1).filter(|p| p.split("\n\n").next().unwrap_or("").contains("\nwhen = \"")).count();
    assert!((10..=40).contains(&listed), "{listed} pages");
    assert!(template.lines().count() + listed <= 60, "{} lines and {listed} pages", template.lines().count());
}

#[test]
fn every_sample_for_people_from_other_languages_checks() {
    let (good, bad) = check_samples("from-doc", &doc("FROM.md"));
    assert!(good >= 1 && bad == 0, "{good} samples, {bad} failing samples");
}

/// A program of docs/COOKBOOK.md: its name, its text, and what to type and what is printed, if it is not run alone.
struct Recipe {
    name: String,
    text: String,
    typed: Option<String>,
}

fn recipes() -> Vec<Recipe> {
    let all = blocks(&doc("COOKBOOK.md"));
    let programs = all.iter().enumerate().filter(|(_, (info, _, _))| info == "vow");
    programs
        .map(|(i, (_, text, line))| {
            let name = text.lines().next().and_then(|l| l.strip_prefix("// ")).filter(|n| n.ends_with(".vow"));
            let name = name.unwrap_or_else(|| panic!("the program at line {line} of docs/COOKBOOK.md has no name")).to_string();
            let typed = all.get(i + 1).filter(|(info, body, _)| info == "text" && body.starts_with("$ ")).map(|(_, body, _)| body.clone());
            Recipe { name, text: text.clone(), typed }
        })
        .collect()
}

/// Does what stands in the cookbook under a program: each line after `$ ` in a shell, one with ` &` at its end as a server.
/// Gives what a terminal would show.
fn type_in(dir: &TempDir, typed: &str, port: &str) -> String {
    use std::os::unix::process::CommandExt;
    let path = format!(
        "{}:{}",
        std::path::Path::new(vow_bin()).parent().expect("a directory").display(),
        std::env::var("PATH").unwrap_or_default()
    );
    let shell = |line: &str| {
        let mut c = std::process::Command::new("sh");
        c.args(["-c", line]).current_dir(dir.path("")).env("PATH", &path).env(vow_cli::CACHE_DIR_VAR, cache_dir());
        c
    };
    let (mut shown, mut servers) = (String::new(), Vec::new());
    for line in typed.lines().filter(|l| l.starts_with("$ ")) {
        shown += &format!("{line}\n");
        let command = line[2..].replace("8080", port);
        if let Some(server) = command.strip_suffix(" &") {
            let mut c = shell(&format!("exec {server}"));
            c.stdin(std::process::Stdio::null()).stdout(std::process::Stdio::null()).stderr(std::process::Stdio::null()).process_group(0);
            servers.push(c.spawn().expect("a server"));
            let start = std::time::Instant::now();
            while std::net::TcpStream::connect(format!("127.0.0.1:{port}")).is_err() {
                assert!(start.elapsed().as_secs() < 100, "`{server}` does not listen");
                std::thread::sleep(std::time::Duration::from_millis(50));
            }
        } else {
            let out = run_cmd(&mut shell(&command), std::time::Duration::from_secs(100));
            assert!(!out.timed_out, "`{command}` does not end");
            let printed = (out.stdout + &out.stderr).replace("\r\n", "\n");
            shown += &printed;
            if !printed.is_empty() && !printed.ends_with('\n') {
                shown.push('\n');
            }
        }
    }
    for mut server in servers {
        // The `kill` of the shell knows process groups on every system.
        let _ = std::process::Command::new("sh").args(["-c", &format!("kill -9 -{}", server.id())]).status();
        let _ = server.wait();
    }
    shown
}

/// Every program of the cookbook does what is said there, and is short.
#[test]
fn every_program_of_the_cookbook_runs() {
    let all = recipes();
    assert!(all.len() >= 30, "{} programs", all.len());
    let try_one = |r: &Recipe| {
        let dir = TempDir::new(&format!("cook-{}", r.name.trim_end_matches(".vow")));
        let port = {
            let free = std::net::TcpListener::bind("127.0.0.1:0").expect("a port");
            free.local_addr().expect("its address").port().to_string()
        };
        // Some programs talk to another one of the cookbook.
        for other in &all {
            std::fs::write(dir.path(&other.name), other.text.replace("8080", &port)).expect("write");
        }
        let lines = r.text.lines().skip(1).filter(|l| !l.starts_with("// prints: ")).count();
        assert!(lines <= 30, "{} has {lines} lines", r.name);
        let there = |args: &[&str]| {
            run_cmd(std::process::Command::new(vow_bin()).args(args).current_dir(dir.path("")), std::time::Duration::from_secs(100))
        };
        let checked = there(&["check", &r.name]);
        assert_eq!(checked.status, Some(0), "{}: {}", r.name, checked.stderr);
        if let Some(typed) = &r.typed {
            let shown = type_in(&dir, typed, &port);
            assert_eq!(&shown, typed, "{}", r.name);
        } else if r.text.contains("proc main()") {
            let out = there(&["run", &r.name]);
            let prints: String = r.text.lines().filter_map(|l| l.strip_prefix("// prints: ")).map(|l| format!("{l}\n")).collect();
            assert_eq!((out.status, out.stdout), (Some(0), prints), "{}: {}", r.name, out.stderr);
        } else {
            let out = there(&["test", &r.name]);
            assert_eq!(out.status, Some(0), "{}: {}{}", r.name, out.stdout, out.stderr);
        }
    };
    let next = std::sync::atomic::AtomicUsize::new(0);
    std::thread::scope(|scope| {
        for _ in 0..4 {
            scope.spawn(|| {
                while let Some(r) = all.get(next.fetch_add(1, std::sync::atomic::Ordering::Relaxed)) {
                    try_one(r);
                }
            });
        }
    });
}

#[test]
fn the_program_in_the_skill_checks() {
    let skill = std::fs::read_to_string(root().join("skills/vow/SKILL.md")).expect("the skill");
    assert!(skill.starts_with("---\nname: vow\ndescription: ") && skill.lines().count() < 150);
    let (good, bad) = check_samples("skill", &skill);
    assert!(good >= 1 && bad == 0, "{good} samples, {bad} failing samples");
}

/// The pages for people who are new to Vow. A step of the tour is a program that can be read at once.
#[test]
fn every_sample_for_newcomers_checks() {
    for (name, programs, rejected) in [("FIRST", 2, 1), ("TOUR", 10, 2), ("PROOFS", 8, 4), ("TESTING", 3, 0)] {
        let (good, bad) = check_samples(name, &doc(&format!("{name}.md")));
        assert!(good >= programs && bad >= rejected, "{name}: {good} samples, {bad} failing samples");
    }
    for (_, body, line) in blocks(&doc("TOUR.md")).iter().filter(|(info, _, _)| info.starts_with("vow")) {
        let lines = body.lines().filter(|l| !l.starts_with("// prints: ") && !l.starts_with("// expect: ")).count();
        assert!(lines <= 25, "the program at line {line} of docs/TOUR.md has {lines} lines");
    }
}

/// The message that docs/FIRST.md explains, and the failed test of docs/TESTING.md, are what `vow` prints.
#[test]
fn what_newcomers_read_about_is_what_vow_prints() {
    let dir = TempDir::new("newcomers");
    let vow_there = |args: &[&str]| {
        run_cmd(std::process::Command::new(vow_bin()).args(args).current_dir(dir.path("")), std::time::Duration::from_secs(120))
    };
    let first = blocks(&doc("FIRST.md"));
    let shown = &first.iter().find(|(info, _, _)| info == "text").expect("a message").1;
    let wrong = &first.iter().find(|(info, _, _)| info == "vow-error").expect("a wrong program").1;
    std::fs::write(dir.path("hello.vow"), wrong.split_once('\n').expect("two lines").1).expect("write");
    let out = vow_there(&["check", "hello.vow"]);
    assert!(out.stderr.starts_with(shown.as_str()), "docs/FIRST.md shows\n{shown}but vow prints\n{}", out.stderr);

    let tests = blocks(&doc("TESTING.md"));
    let shown = &tests.iter().find(|(info, _, _)| info == "text").expect("a failed test").1;
    let wrong = &tests.iter().find(|(_, body, _)| body.starts_with("// fails: ")).expect("a test that fails").1;
    std::fs::write(dir.path("largest.vow"), wrong).expect("write");
    // Another test here may have run the same program, and what is known would be said in other words.
    let out = vow_there(&["test", "largest.vow", "--rerun"]);
    let untimed = |t: &str| t.lines().map(|l| l.split(" tried in ").next().unwrap().to_string() + "\n").collect::<String>();
    let printed = untimed(&(out.stdout + &out.stderr));
    assert!(printed.contains(&untimed(shown)), "docs/TESTING.md shows\n{shown}but vow prints\n{printed}");
}

#[test]
fn every_sample_on_threads_checks() {
    let (good, bad) = check_samples("threads-doc", &doc("THREADS.md"));
    assert!(good >= 4 && bad >= 3, "{good} samples, {bad} failing samples");
}

#[test]
fn every_sample_on_floating_point_checks() {
    let (good, bad) = check_samples("guide-float", &float_text());
    assert!(good >= 5 && bad >= 2, "{good} samples, {bad} failing samples");
}

fn float_text() -> String {
    doc("FLOATS.md")
}

/// Every `float.name` and `math.name` that docs/FLOATS.md gives in code font is declared,
/// and it names every function of `std/math.vow` that C has.
#[test]
fn the_text_on_floating_point_names_what_is_there() {
    let source = |m: &str| std::fs::read_to_string(root().join(format!("std/{m}.vow"))).expect("module");
    let names: std::collections::BTreeSet<String> =
        ["float", "math"].iter().flat_map(|m| declarations(&source(m))).map(|(name, _)| name).collect();
    let text = float_text();
    let mut seen = std::collections::BTreeSet::new();
    let prose: String = text.split("```").step_by(2).collect();
    for code in prose.split('`').skip(1).step_by(2) {
        let name = code.split('(').next().unwrap_or(code);
        if ["float.", "math."].iter().any(|m| name.starts_with(m)) {
            assert!(names.contains(name), "docs/FLOATS.md names `{name}`, which is not declared");
            seen.insert(name.to_string());
        }
    }
    for f in "exp exp2 log log2 log10 pow sin cos tan asin acos atan atan2 sinh cosh tanh hypot cbrt fmod".split(' ') {
        assert!(seen.contains(&format!("math.{f}")), "docs/FLOATS.md does not name math.{f}");
    }
}

#[test]
fn every_sample_of_input_and_output_checks() {
    let text = doc("IO.md");
    let (good, bad) = check_samples("guide-io", &text);
    assert!(good >= 6 && bad >= 1, "{good} samples, {bad} failing samples");
}

/// The samples of docs/TLS.md, and every name of a function that it gives in code font.
#[test]
fn the_text_on_tls_checks_and_names_what_is_there() {
    let text = doc("TLS.md");
    let (good, _) = check_samples("tls-doc", &text);
    assert!(good >= 2, "{good} samples");
    let modules = [
        ("tls", "tls"),
        ("http", "http"),
        ("net", "net"),
        ("ct", "crypto/ct"),
        ("word", "crypto/word"),
        ("x509", "crypto/x509"),
        ("crl", "crypto/crl"),
    ];
    let source = |file: &str| std::fs::read_to_string(root().join(format!("std/{file}.vow"))).expect("module");
    let names: Vec<String> = modules.iter().flat_map(|(_, file)| declarations(&source(file))).map(|(name, _)| name).collect();
    let mut seen = 0;
    let prose: String = text.split("```").step_by(2).collect();
    for code in prose.split('`').skip(1).step_by(2) {
        let name = code.split('(').next().unwrap_or(code);
        let Some((module, rest)) = name.split_once('.') else { continue };
        if modules.iter().any(|(m, _)| *m == module) && !["vow", "rs"].contains(&rest) {
            assert!(names.iter().any(|n| n == name), "docs/TLS.md names `{name}`, which is not declared");
            seen += 1;
        }
    }
    assert!(seen >= 20, "{seen} names");
}

/// The samples of docs/TERMINAL.md, and every name of a function that it gives in code font.
#[test]
fn the_text_on_terminals_checks_and_names_what_is_there() {
    let text = doc("TERMINAL.md");
    let (good, _) = check_samples("terminal-doc", &text);
    assert!(good >= 5, "{good} samples");
    let modules = ["process", "prompt", "term", "tui", "pty", "vt", "cells"];
    let source = |m: &str| std::fs::read_to_string(root().join(format!("std/{m}.vow"))).expect("module");
    let all: String = modules.iter().map(|m| source(m)).collect();
    let mut seen = 0;
    let prose: String = text.split("```").step_by(2).collect();
    for code in prose.split('`').skip(1).step_by(2) {
        let name = code.split('(').next().unwrap_or(code);
        let Some((module, rest)) = name.split_once('.') else { continue };
        if modules.contains(&module) && !["vow", "rs"].contains(&rest) {
            let is = |k: &str| all.match_indices(&format!("\n{k}{name}")).any(|(at, m)| all[at + m.len()..].starts_with(['(', ' ', ':']));
            assert!(["fn ", "proc ", "type ", "const "].into_iter().any(is), "docs/TERMINAL.md names `{name}`, which is not declared");
            seen += 1;
        }
    }
    assert!(seen >= 40, "{seen} names");
}

/// Every `module.name` that docs/IO.md gives in code font is declared, and it says how
/// many declarations are trusted.
#[test]
fn the_text_on_input_and_output_names_what_is_there() {
    let text = doc("IO.md");
    let modules = ["io", "fs", "env", "time", "random", "net", "http", "text"];
    let source = |m: &str| std::fs::read_to_string(root().join(format!("std/{m}.vow"))).expect("module");
    let mut names: std::collections::BTreeSet<String> = std::collections::BTreeSet::new();
    let mut trusted = 0;
    for m in modules {
        let code = source(m);
        names.extend(declarations(&code).into_iter().map(|(name, _)| name));
        trusted += code.lines().filter(|l| l.starts_with("builtin ") && !l.starts_with("builtin type ")).count();
    }
    names.extend(["std", "builtins"].iter().flat_map(|m| declarations(&source(m))).map(|(name, _)| name));
    names.extend(vow_core::builtins::BUILTINS.iter().map(|(name, _)| name.to_string()));
    assert!(text.contains(&format!("There are {trusted} and the type")), "{trusted} builtins");
    let mut seen = 0;
    let prose: String = text.split("```").step_by(2).collect();
    for code in prose.split('`').skip(1).step_by(2) {
        let name = code.split('(').next().unwrap_or(code);
        let Some((module, rest)) = name.split_once('.') else { continue };
        if modules.contains(&module) && !["vow", "rs"].contains(&rest) {
            assert!(names.contains(name), "docs/IO.md names `{name}`, which is not declared");
            seen += 1;
        }
    }
    assert!(seen >= 50, "{seen} names");
}

#[test]
fn the_diagnostic_shown_in_the_guide_is_what_vow_prints() {
    let guide = std::fs::read_to_string(root().join("docs/AGENT_GUIDE.md")).expect("guide");
    let all = blocks(&guide);
    // The first `text` block is the output of the failing sample before it.
    let at = all.iter().position(|(i, _, _)| i == "text").expect("shown output");
    let (info, sample, _) = &all[at - 1];
    assert_eq!(info, "vow-error", "the shown output follows its sample");
    let shown = &all[at].1;
    let dir = TempDir::new("guide-shown");
    let file = dir.path("prog.vow");
    std::fs::write(&file, sample).expect("write");
    let out = vow(&["check", s(&file)]);
    let first = shown.lines().next().expect("first line").replacen("prog.vow", s(&file), 1);
    assert!(out.stderr.starts_with(&first), "{}\nvs\n{first}", out.stderr);
    for note in shown.lines().filter(|l| l.starts_with("  = ")) {
        assert!(out.stderr.contains(note), "missing `{note}` in\n{}", out.stderr);
    }
}

/// The list of declarations at the end of the language reference.
fn reference() -> String {
    let doc = doc("LANGUAGE.md");
    let at = doc.find("\n## Reference: every operator, builtin and form\n").expect("reference section");
    doc[at..].to_string()
}

/// The line without its comment. `//` in a string, such as `"http://"`, does not begin one.
fn uncommented(line: &str) -> &str {
    let bytes = line.as_bytes();
    let (mut i, mut inside) = (0, false);
    while i < bytes.len() {
        match (bytes[i], bytes.get(i + 1)) {
            (b'\\', _) => i += 1,
            // The letter `"`, not a string.
            (b'\'', Some(b'"')) if !inside => i += 2,
            (b'"', _) => inside = !inside,
            (b'/', Some(b'/')) if !inside => return &line[..i],
            _ => {}
        }
        i += 1;
    }
    line
}

/// Every declaration of a standard library file as `(name, header)`: the text up to the
/// body or `;`, without `builtin`, on one line.
fn declarations(source: &str) -> Vec<(String, String)> {
    let code: String = source.lines().map(|l| without_literals(uncommented(l)) + " ").collect();
    let words: Vec<&str> = code.split_whitespace().collect();
    let code = words.join(" ");
    let (mut out, mut depth, mut start, mut body) = (Vec::new(), 0i32, 0, false);
    for (i, c) in code.char_indices() {
        match c {
            '(' => depth += 1,
            ')' => depth -= 1,
            '{' | ';' if depth == 0 => {
                if !body {
                    let head = code[start..i].trim().trim_start_matches("builtin ");
                    let mut parts = head.splitn(2, ' ');
                    let (keyword, rest) = (parts.next().unwrap_or(""), parts.next().unwrap_or(""));
                    if ["fn", "proc", "type", "axiom"].contains(&keyword) {
                        let name = rest.split(['(', ':', ' ']).next().unwrap_or("").to_string();
                        let head = head.replace("( ", "(").replace(", )", ")").replace(" )", ")");
                        out.push((name, head));
                    }
                }
                // A `{` opens a body, which ends at its matching brace.
                body = c == '{';
                if body {
                    depth += 1000;
                }
                start = i + 1;
            }
            '{' => depth += 1,
            '}' if body && depth == 1000 => (depth, body, start) = (0, false, i + 1),
            '}' => depth -= 1,
            _ => {}
        }
    }
    out
}

/// `line` with every string and byte literal empty, for the brackets in them.
fn without_literals(line: &str) -> String {
    let (mut out, mut quote, mut chars) = (String::new(), None, line.chars());
    while let Some(c) = chars.next() {
        match quote {
            Some(_) if c == '\\' => drop(chars.next()),
            Some(q) if c != q => {}
            Some(_) => {
                quote = None;
                out.push(c);
            }
            None => {
                quote = matches!(c, '"' | '\'').then_some(c);
                out.push(c);
            }
        }
    }
    out
}

#[test]
fn the_reference_lists_every_standard_library_declaration_with_its_signature() {
    let reference = reference();
    let lines: Vec<&str> = reference.lines().collect();
    for (file, at_least) in [("std/builtins.vow", 44), ("std/std.vow", 24), ("std/operators.vow", 20)] {
        let source = std::fs::read_to_string(root().join(file)).expect("std file");
        let decls = declarations(&source);
        let keywords = source.lines().filter(|l| ["builtin ", "fn ", "proc ", "type ", "axiom "].iter().any(|k| l.starts_with(k))).count();
        assert!(decls.len() >= at_least && decls.len() == keywords, "{file}: parsed {} of {keywords}", decls.len());
        for (name, head) in decls {
            let found = lines.iter().any(|l| l.split_once("  // ").is_some_and(|(h, m)| h == head && !m.is_empty()));
            assert!(found, "the reference needs the line `{head}  // meaning` for {name} ({file})");
        }
    }
}

#[test]
fn the_reference_names_every_kernel_builtin() {
    let reference = reference();
    let part = |c: char| c.is_ascii_alphanumeric() || c == '_';
    for (name, _) in vow_core::builtins::BUILTINS {
        // The whole name: `i64` is not found inside `i64.add` or `Unit` inside `Unit.unit`.
        let whole = reference.match_indices(name).any(|(i, _)| {
            let before = reference[..i].chars().next_back();
            let mut after = reference[i + name.len()..].chars();
            let (next, then) = (after.next(), after.next());
            !before.is_some_and(|c| part(c) || c == '.') && !next.is_some_and(part) && !(next == Some('.') && then.is_some_and(part))
        });
        assert!(whole, "the reference does not mention the builtin `{name}`");
    }
}

/// The samples of the reference's section on the tools check, their tests pass and they are
/// in the canonical layout.
#[test]
fn the_samples_of_the_package_and_tool_text_pass() {
    let all = doc("LANGUAGE.md");
    let at = all.find("\n## 10. Tools\n").expect("tools section");
    let end = all[at..].find("\n## 11.").expect("next section");
    let text = &all[at..at + end];
    let dir = TempDir::new("guide-d");
    let samples: Vec<_> = blocks(text).into_iter().filter(|(info, _, _)| info == "vow").collect();
    assert!(!samples.is_empty());
    for (n, (_, body, line)) in samples.into_iter().enumerate() {
        let file = dir.path(&format!("sample{n}.vow"));
        std::fs::write(&file, &body).expect("write");
        let out = vow(&["test", s(&file)]);
        assert_eq!(out.status, Some(0), "sample at line {line}:\n{}{}", out.stdout, out.stderr);
        let out = vow(&["fmt", "--check", s(&file)]);
        assert_eq!(out.status, Some(0), "sample at line {line} is not formatted:\n{body}");
    }
}

fn web_text() -> String {
    doc("WEB.md")
}

/// The samples of docs/WEB.md. Each one that is a page is also built as `vow build --target web` does it.
#[test]
fn every_sample_on_the_web_checks() {
    let text = web_text();
    let (good, bad) = check_samples("guide-web", &text);
    assert!(good >= 8 && bad >= 1, "{good} samples, {bad} failing samples");
    let dir = TempDir::new("guide-web-pages");
    let pages: Vec<_> = blocks(&text).into_iter().filter(|(info, body, _)| info == "vow" && body.contains("page.start")).collect();
    assert!(pages.len() >= 2);
    for (n, (_, body, line)) in pages.into_iter().enumerate() {
        let file = dir.path(&format!("page{n}.vow"));
        std::fs::write(&file, &body).expect("write");
        let out = vow(&["build", s(&file), "--target", "web", "-o", s(&dir.path(&format!("page{n}")))]);
        assert_eq!(out.status, Some(0), "sample at line {line} is no page:\n{}", out.stderr);
    }
}

/// The samples of docs/UI.md, of which those that are pages are built; and every `kit.name`, `draw.name` and so on that it gives in code
/// font is declared.
#[test]
fn the_text_on_interfaces_checks() {
    let text = doc("UI.md");
    let (good, bad) = check_samples("guide-ui", &text);
    assert!(good >= 3 && bad >= 4, "{good} samples, {bad} failing samples");
    let dir = TempDir::new("guide-ui-pages");
    for (n, (_, body, line)) in blocks(&text).into_iter().enumerate().filter(|(_, (_, body, _))| body.contains("page.start")) {
        let file = dir.path(&format!("page{n}.vow"));
        std::fs::write(&file, &body).expect("write");
        let out = vow(&["build", s(&file), "--target", "web", "-o", s(&dir.path(&format!("page{n}")))]);
        assert_eq!(out.status, Some(0), "sample at line {line} is no page:\n{}", out.stderr);
    }
    let mut seen = 0;
    let prose: String = text.split("```").step_by(2).collect();
    for code in prose.split('`').skip(1).step_by(2) {
        let name: String = code.chars().take_while(|c| c.is_ascii_alphanumeric() || "._".contains(*c)).collect();
        let Some((module, rest)) = name.split_once('.') else { continue };
        if !["kit", "draw", "look", "motion", "valid", "chart", "stage", "dom"].contains(&module) || rest.is_empty() || rest == "vow" {
            continue;
        }
        // `draw.Role.form` is a constructor of `draw.Role`.
        let declared = name.splitn(3, '.').take(2).collect::<Vec<_>>().join(".");
        let source = std::fs::read_to_string(root().join(format!("std/ui/{module}.vow"))).expect("module");
        let is = |k: &str| {
            source
                .lines()
                .any(|l| l.strip_prefix(k).and_then(|l| l.strip_prefix(declared.as_str())).is_some_and(|l| l.starts_with([' ', '('])))
        };
        assert!(["fn ", "proc ", "type "].into_iter().any(is), "docs/UI.md names `{name}`, which is not declared");
        seen += 1;
    }
    assert!(seen >= 50, "{seen} names");
}

/// Every `html.name`, `ui.name`, `json.name` and `site.name` that docs/WEB.md gives in code font is declared, and
/// every effect and every function that makes an element or adds to it is in it.
#[test]
fn the_text_on_the_web_names_what_is_there() {
    let modules = ["html", "ui", "json", "site"];
    // The header of each declaration, from its keyword to its body. (`declarations` does not know about braces in strings.)
    let heads = |m: &str| -> Vec<String> {
        let source = std::fs::read_to_string(root().join(format!("std/{m}.vow"))).expect("module");
        let starts = source.match_indices('\n').map(|(i, _)| &source[i + 1..]);
        let starts = starts.filter(|s| ["fn ", "proc ", "type "].iter().any(|k| s.starts_with(k)));
        starts.map(|s| s[..s.find('{').unwrap_or(s.len())].split_whitespace().collect::<Vec<_>>().join(" ").replace("( ", "(")).collect()
    };
    let name = |head: &String| head.split(' ').nth(1).unwrap_or("").split('(').next().unwrap_or("").to_string();
    let names: std::collections::BTreeSet<String> = modules.iter().flat_map(|m| heads(m)).map(|h| name(&h)).collect();
    let text = web_text();
    let prose: String = text.split("```").step_by(2).collect();
    let mut seen = std::collections::BTreeSet::new();
    for code in prose.split('`').skip(1).step_by(2) {
        let name = code.split('(').next().unwrap_or(code);
        if modules.iter().any(|m| name.strip_prefix(m).is_some_and(|n| n.starts_with('.') && n != ".vow")) {
            assert!(names.contains(name), "docs/WEB.md names `{name}`, which is not declared");
            seen.insert(name.to_string());
        }
    }
    let effects = heads("ui").into_iter().filter(|h| h.contains("s: ui.Step(S, M), ") && !h.contains("kind: i64"));
    let elements = heads("html").into_iter().filter(|h| h.ends_with("-> html.Node(M)") && h.contains("(ghost M: Type, e: html.Node(M), "));
    let inner = [
        "html.cut_attr",
        "html.put_attr",
        "html.set_attr",
        "html.refuse",
        "html.set_flag",
        "html.first_class",
        "html.more_class",
        "html.handler",
        "html.add_text",
    ];
    let missing: Vec<String> =
        effects.chain(elements).map(|h| name(&h)).filter(|n| !seen.contains(n) && !inner.contains(&n.as_str())).collect();
    assert!(missing.is_empty(), "docs/WEB.md does not name {missing:?}");
    assert!(seen.len() >= 50, "{seen:?}");
}

#[test]
fn every_sample_on_speed_checks() {
    let (good, bad) = check_samples("speed-doc", &doc("internals/speed.md"));
    assert!(good >= 1, "{good} samples, {bad} failing samples");
}

fn vectors_text() -> String {
    doc("VECTORS.md")
}

#[test]
fn every_sample_on_vectors_and_narrow_arrays_checks() {
    let (good, bad) = check_samples("guide-vectors", &vectors_text());
    assert!(good >= 3 && bad >= 1, "{good} samples, {bad} failing samples");
}

/// The example of README.md is refused with the message shown under it, and with the check
/// written as the text says, it runs.
#[test]
fn the_example_of_the_readme_is_what_it_says() {
    let readme = std::fs::read_to_string(root().join("README.md")).expect("readme");
    let all = blocks(&readme);
    let at = all.iter().position(|(i, _, _)| i == "vow").expect("sample");
    let (wrong, shown) = (&all[at].1, &all[at + 1].1);
    let dir = TempDir::new("readme");
    let file = dir.path("window.vow");
    std::fs::write(&file, wrong).expect("write");
    let out = vow(&["check", s(&file)]);
    assert_eq!(out.status, Some(1), "{}", out.stdout);
    let first = shown.lines().next().expect("first line").replacen("window.vow", s(&file), 1);
    assert!(out.stderr.starts_with(&first), "{}\nvs\n{first}", out.stderr);
    for note in shown.lines().filter(|l| l.starts_with("  = ")) {
        assert!(out.stderr.contains(note), "missing `{note}` in\n{}", out.stderr);
    }
    assert!(readme.contains("`len <= n - from`"));
    std::fs::write(&file, wrong.replace("from + len <= n", "len <= n - from")).expect("write");
    let out = vow(&["run", s(&file)]);
    assert_eq!((out.status, out.stdout.as_str()), (Some(0), "30\n-1\n"), "{}", out.stderr);
}

/// `vow guide` prints the guide of this version, whole or in parts.
#[test]
fn the_guide_is_in_the_binary() {
    use vow_cli::commands::guide::{explained, TOPICS};
    let out = |args: &[&str]| {
        let out = vow(&[&["guide"], args].concat());
        assert_eq!(out.status, Some(0), "{args:?}: {}", out.stderr);
        // Links are complete there: `links_lead_somewhere_without_the_repository`.
        out.stdout.replace("](https://github.com/xnetcat/vow/blob/main/docs/", "](")
    };
    let guide = doc("AGENT_GUIDE.md");
    assert_eq!(out(&[]).trim_end(), guide.trim_end());
    let list = out(&["--list"]);
    let mut all = String::new();
    for (name, heading, when) in TOPICS {
        let part = out(&[name]);
        assert!(part.starts_with("## ") && part.lines().next().unwrap()[3..].replace('`', "") == *heading, "{name}: {part}");
        assert!(list.contains(&format!("vow guide {name} ")) && list.contains(when), "{list}");
        all += &part;
        all.push('\n');
    }
    // Together the parts are the guide without its first lines, so nothing is left out and nothing is there twice.
    let start = guide.find("\n## ").expect("a heading") + 1;
    assert_eq!(all.trim_end(), guide[start..].trim_end());
    let codes = explained();
    assert_eq!(codes.len(), 24);
    for (code, part) in codes {
        assert_eq!(out(&[&code.to_lowercase()]).trim_end(), part);
        assert!(list.contains(code), "{list}");
    }
    assert_eq!(out(&["proofs", "E2503"]), format!("{}\n{}", out(&["proofs"]), out(&["E2503"])));
    // A code without a part of its own has its meaning.
    assert!(out(&["E1002"]).contains("`_` referenced"));
    for wrong in ["nope", "E9999", ""] {
        assert_eq!(vow(&["guide", wrong]).status, Some(2), "{wrong}");
    }
}

/// The skill and the site have the parts of the guide under the same names.
#[test]
fn the_parts_of_the_guide_are_those_of_the_site() {
    let pages = std::fs::read_to_string(root().join("site/pages.toml")).expect("the pages");
    let listed: Vec<String> = pages.split("[[topic]]\n").skip(1).map(|t| t.lines().take(3).map(|l| format!("{l}\n")).collect()).collect();
    let here: Vec<String> = vow_cli::commands::guide::TOPICS
        .iter()
        .map(|(name, heading, when)| format!("name = \"{name}\"\nheading = \"{heading}\"\nwhen = \"{when}\"\n"))
        .collect();
    assert_eq!(listed, here);
}

/// Diagnostics end with the command that explains them, if there is one.
#[test]
fn diagnostics_name_the_part_of_the_guide() {
    let dir = TempDir::new("more");
    let file = dir.path("prog.vow");
    let last = |src: &str, args: &[&str]| {
        std::fs::write(&file, src).expect("write");
        let out = vow(&[args, &[s(&file)]].concat());
        assert_ne!(out.status, Some(0));
        (out.stderr.lines().last().unwrap_or("").to_string(), out.stdout)
    };
    let open = "fn f(ref s: Str) -> i64 { Str.byte(s, 0) }\n";
    for command in ["check", "build", "run", "test"] {
        assert_eq!(last(open, &[command]).0, "more: vow guide E2035", "{command}");
    }
    assert_eq!(last("fn f(", &["fmt"]).0, "more: vow guide E0100");
    assert_eq!(last("fn f(", &["expand"]).0, "more: vow guide E0100");
    // Each code once, in the order of the errors, and no more than three.
    let many =
        format!("{open}{}fn a(s: Str) -> i64 {{ 1 }}\nfn b(n: i64) -> Str {{ n }}\nfn c() -> i64 {{ ? }}\n", open.replace("fn f", "fn g"));
    assert_eq!(last(&many, &["check"]).0, "more: vow guide E2035 E2503 E2002");
    // Nothing for a code without a part, and JSON stays JSON.
    assert_eq!(last("type T { a, a }\n", &["check"]).0, "1 error(s)");
    let (err, json) = last(open, &["check", "--json"]);
    assert!(err.is_empty() && json.trim_end().ends_with('}') && !json.contains("vow guide"), "{err}{json}");
}

/// From a terminal nobody can follow a link to a file beside the guide.
#[test]
fn links_lead_somewhere_without_the_repository() {
    let text = vow(&["guide"]).stdout;
    let links: Vec<&str> = text.split("](").skip(1).filter_map(|l| l.split(')').next()).collect();
    assert!(links.iter().any(|l| l.contains(".md#")), "{links:?}");
    for link in links {
        let file = link.strip_prefix("https://github.com/xnetcat/vow/blob/main/").and_then(|l| l.split('#').next());
        assert!(file.is_some_and(|f| root().join(f).is_file()), "{link}");
    }
}
