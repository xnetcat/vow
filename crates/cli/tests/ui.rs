//! The web part of the standard library (`std/html.vow` and what builds on it), driven by the scripts in
//! `tests/browser/` under Node and, where a Chromium is found, in a real browser.
// Not on Windows: this makes symbolic links and changes permissions.
#![cfg(unix)]

mod common;

use common::*;
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Duration;

fn work_dir(name: &str) -> PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("ui-{}-{name}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("create work dir");
    dir
}

/// Runs `tests/browser/NAME.mjs` with `args` and a new directory for its files as the last argument. The
/// script says on its standard error what it leaves out, and why.
fn script(name: &str, args: &[&Path], limit: u64) {
    if !Command::new("node").arg("--version").output().is_ok_and(|o| o.status.success()) {
        eprintln!("skipping: node is not installed");
        return;
    }
    let dir = work_dir(name);
    let path = root().join("crates/cli/tests/browser").join(format!("{name}.mjs"));
    let res = run_cmd(Command::new("node").arg(path).args(args).arg(dir.join("files")), Duration::from_secs(limit));
    let _ = std::fs::remove_dir_all(&dir);
    assert!(res.status == Some(0) && !res.timed_out, "{name}.mjs failed:\n{}{}", res.stdout, res.stderr);
    eprint!("{}", res.stderr);
}

/// Builds `tests/browser/NAME.vow` to WebAssembly.
fn build(name: &str) -> PathBuf {
    let source = root().join("crates/cli/tests/browser").join(format!("{name}.vow"));
    let out = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("ui-{}-{name}.wasm", std::process::id()));
    let res = vow(&["build", source.to_str().unwrap(), "--target", "wasm", "-o", out.to_str().unwrap()]);
    assert_eq!(res.status, Some(0), "vow build {} failed:\n{}{}", source.display(), res.stdout, res.stderr);
    out
}

/// The tests of modules of the library that compute with vectors, as WebAssembly with `simd128`, under Node and in a browser.
#[test]
fn vectors_compute_the_same_in_a_browser() {
    let dir = work_dir("vectors-build");
    let modules: Vec<PathBuf> = ["checksum", "blake3", "search"]
        .iter()
        .map(|name| {
            let tests = std::fs::read_to_string(root().join(format!("crates/cli/tests/std/{name}.vow"))).expect("read");
            let calls: String = tests
                .lines()
                .filter_map(|l| l.strip_prefix("proc ")?.split_once("() -> Bool"))
                .filter(|(t, _)| t.starts_with("test."))
                .map(|(t, _)| format!("  io.print_str(if {t}() {{ \"\\nok {t}\\n\" }} else {{ \"\\nfailed {t}\\n\" }});\n"))
                .collect();
            let source = dir.join(format!("{name}.vow"));
            std::fs::write(&source, format!("{tests}\nproc main() -> i64 {{\n{calls}  0\n}}\n")).expect("write");
            let built = |more: &[&str], out: PathBuf| {
                let mut args = vec!["build", source.to_str().unwrap(), "--target", "wasm", "-o", out.to_str().unwrap()];
                args.extend(more);
                let res = vow(&args);
                assert_eq!(res.status, Some(0), "{name}: {}{}", res.stdout, res.stderr);
                out
            };
            let with = built(&[], dir.join(format!("{name}.wasm")));
            let without = built(&["--no-simd"], dir.join(format!("{name}-scalar.wasm")));
            assert_ne!(std::fs::read(&with).expect("read"), std::fs::read(without).expect("read"), "{name} has no vectors");
            with
        })
        .collect();
    let paths: Vec<&Path> = modules.iter().map(PathBuf::as_path).collect();
    script("vectors", &paths, 300);
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn no_string_can_add_markup() {
    let wasm = build("html");
    script("html", &[&wasm], 300);
    let _ = std::fs::remove_file(wasm);
}

#[test]
fn pages_change_as_told() {
    let (wasm, parts) = (build("ui"), build("ui_parts"));
    script("ui", &[&wasm, &parts], 300);
    let _ = std::fs::remove_file(wasm);
    let _ = std::fs::remove_file(parts);
}

#[test]
fn a_stack_overflow_ends_a_program_as_natively() {
    let wasm = build("stack");
    script("stack", &[&wasm], 120);
    let file = root().join("crates/cli/tests/browser/stack.mjs");
    for (engine, args) in [("bun", &[][..]), ("deno", &["run", "--quiet", "--no-lock", "-A"])] {
        if !Command::new(engine).arg("--version").output().is_ok_and(|o| o.status.success()) {
            eprintln!("skipping: {engine} is not installed");
            continue;
        }
        let res = run_cmd(Command::new(engine).args(args).arg(&file).arg(&wasm), Duration::from_secs(60));
        assert!(res.status == Some(0) && !res.timed_out, "{engine}: {}{}", res.stdout, res.stderr);
    }
    let _ = std::fs::remove_file(wasm);
}

#[test]
fn a_page_that_never_ends_does_not_stop_its_tab() {
    let dir = work_dir("endless-site");
    let (site, module, small) = (dir.join("site"), dir.join("app.wasm"), dir.join("small"));
    let source = root().join("crates/cli/tests/browser/endless.vow");
    for (out, more) in [(&site, &[][..]), (&small, &["--small"])] {
        let res = build_site(&source, out, more);
        assert_eq!(res.status, Some(0), "{}{}", res.stdout, res.stderr);
    }
    let (own, given) = (dir.join("own.js"), dir.join("given"));
    std::fs::write(&own, "export const patience = 400;\n").unwrap();
    let res = build_site(&source, &given, &["--script", own.to_str().unwrap()]);
    assert_eq!(res.status, Some(0), "{}{}", res.stdout, res.stderr);
    let wasm = names(&small).into_iter().find(|n| n.ends_with(".wasm")).expect("a module");
    std::fs::copy(small.join(wasm), &module).unwrap();
    script("endless", &[&site, &module, &given], 120);
    let _ = std::fs::remove_dir_all(&dir);
}

/// Of the browser that these tests drive nothing is left when it was closed.
#[test]
fn a_closed_browser_leaves_no_process() {
    script("close", &[], 120);
}

#[test]
fn json_agrees_with_node() {
    let wasm = build("json");
    script("json", &[&wasm], 300);
    let _ = std::fs::remove_file(wasm);
}

/// `vow build --target web FILE` to the directory `out` with more options.
fn build_site(source: &Path, out: &Path, more: &[&str]) -> Out {
    let mut args = vec!["build", source.to_str().unwrap(), "--target", "web", "-o", out.to_str().unwrap()];
    args.extend(more);
    vow(&args)
}

fn names(dir: &Path) -> Vec<String> {
    let mut v: Vec<String> = std::fs::read_dir(dir).expect("read").map(|e| e.unwrap().file_name().into_string().unwrap()).collect();
    v.sort();
    v
}

/// The directory that `--target web` writes: what is in it, what stays and what goes when it is written again.
#[test]
fn a_page_is_a_directory_of_files_with_hashes_in_their_names() {
    let dir = work_dir("site-build");
    let here = root().join("crates/cli/tests/browser");
    let (source, own, style) = (here.join("site.vow"), here.join("site_own.js"), dir.join("style.css"));
    let out = dir.join("deep/site");
    std::fs::write(&style, "#app button { color: rgb(1, 2, 3); }").unwrap();
    let options = ["--title", "A & B", "--lang", "de", "--style", style.to_str().unwrap(), "--script", own.to_str().unwrap()];
    let res = build_site(&source, &out, &options);
    assert_eq!(res.status, Some(0), "{}{}", res.stdout, res.stderr);
    let first = names(&out);
    let index = std::fs::read_to_string(out.join("index.html")).unwrap();
    assert_eq!(first.len(), 5, "{first:?}");
    let mut kinds: Vec<&str> = first.iter().map(|n| n.rsplit('.').next().unwrap()).collect();
    kinds.sort_unstable();
    assert_eq!(kinds, ["css", "html", "js", "js", "wasm"], "{first:?}");
    // The page names the style sheet, the script and the module; the script names its own part.
    for name in &first {
        let named = index.contains(&format!("\"{name}\"")) || name == "index.html" || name.starts_with("own.");
        assert!(named && res.stdout.contains(name.as_str()), "{name}:\n{index}");
    }
    assert!(index.contains("<html lang=\"de\">") && index.contains("<title>A &amp; B</title>"), "{index}");
    script("site", &[&out], 120);

    // Another build with other files: the names that are not used any more go, everything else stays.
    std::fs::write(out.join("picture.png"), "x").unwrap();
    std::fs::write(out.join("app.js"), "x").unwrap();
    std::fs::write(&style, "#app { color: red }").unwrap();
    let res = build_site(&source, &out, &["--style", style.to_str().unwrap(), "--script", own.to_str().unwrap(), "--base", "/a\"b/"]);
    assert_eq!(res.status, Some(0), "{}{}", res.stdout, res.stderr);
    let second = names(&out);
    assert_eq!(second.len(), 7, "{second:?}");
    assert!(second.contains(&"picture.png".into()) && second.contains(&"app.js".into()));
    let kept: Vec<&String> = first.iter().filter(|n| second.contains(n)).collect();
    assert_eq!(kept.len(), 4, "only the style sheet is another one: {first:?} {second:?}");
    let index = std::fs::read_to_string(out.join("index.html")).unwrap();
    assert!(index.contains("href=\"/a&quot;b/app.") && index.contains("<title>site</title>"), "{index}");

    // The page of someone else is not overwritten, and nothing is written next to it.
    let foreign = dir.join("foreign");
    std::fs::create_dir(&foreign).unwrap();
    std::fs::write(foreign.join("index.html"), "<p>mine</p>").unwrap();
    let res = build_site(&source, &foreign, &options);
    assert_eq!(res.status, Some(2));
    assert!(res.stderr.contains("index.html that `vow build` did not write"), "{}", res.stderr);
    assert_eq!(
        (names(&foreign), std::fs::read_to_string(foreign.join("index.html")).unwrap()),
        (vec!["index.html".to_string()], "<p>mine</p>".to_string())
    );
    // Nor is one that is not UTF-8, that cannot be read, or that is a link, to nothing or to a page of ours: only no file is no page.
    let page = foreign.join("index.html");
    let refused = |what: &str| {
        let res = build_site(&source, &foreign, &options);
        assert!(res.status == Some(2) && res.stderr.contains(what), "{:?} {}", res.status, res.stderr);
        assert_eq!(names(&foreign), ["index.html"]);
    };
    std::fs::write(&page, b"<p>caf\xe9</p>").unwrap();
    refused("index.html that `vow build` did not write");
    assert_eq!(std::fs::read(&page).unwrap(), b"<p>caf\xe9</p>");
    let hidden = std::fs::Permissions::from_mode(0o000);
    std::fs::set_permissions(&page, hidden).unwrap();
    // The administrator reads everything.
    if std::fs::read(&page).is_err() {
        refused("index.html that cannot be read (Permission denied");
    }
    std::fs::remove_file(&page).unwrap();
    std::fs::create_dir(&page).unwrap();
    refused("index.html that cannot be read (Is a directory");
    std::fs::remove_dir(&page).unwrap();
    for to in ["elsewhere".into(), out.join("index.html")] {
        std::os::unix::fs::symlink(to, &page).unwrap();
        refused("index.html that `vow build` did not write");
        std::fs::remove_file(&page).unwrap();
    }
    // The files of another program can have names like ours: only those that the page of the build before names go.
    let other = "app.0123456789abcdef.js";
    std::fs::write(foreign.join(other), "x").unwrap();
    for _ in 0..2 {
        let res = build_site(&source, &foreign, &options);
        assert_eq!(res.status, Some(0), "{}{}", res.stdout, res.stderr);
        assert!(names(&foreign).len() == 6 && names(&foreign).contains(&other.into()), "{:?}", names(&foreign));
    }
    let res = build_site(&source, &foreign, &["--script", own.to_str().unwrap(), "--title", "Another"]);
    assert_eq!(res.status, Some(0), "{}{}", res.stdout, res.stderr);
    assert!(names(&foreign).len() == 5 && names(&foreign).contains(&other.into()), "without the style sheet: {:?}", names(&foreign));

    // An `extern proc` that nothing implements is an error now, not when the page is opened.
    let res = build_site(&source, &dir.join("none"), &[]);
    assert_eq!(res.status, Some(1));
    assert!(res.stderr.contains("E3900") && res.stderr.contains("`shout`") && res.stderr.contains("--script"), "{}", res.stderr);
    assert!(!dir.join("none").exists());
    let res = build_site(&source, &dir.join("none"), &["--style", "no/such/file.css"]);
    assert!(res.status == Some(2) && res.stderr.contains("no/such/file.css"), "{}", res.stderr);
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn a_page_needs_its_three_exports() {
    let dir = work_dir("exports");
    let file = dir.join("p.vow");
    let head = "type S : Own { s(n: i64) }\ntype T : Own { t(n: i64) }\nproc main() -> i64 { 0 }\n";
    let start = "export fn page.start(data: Str, url: Str) -> S { Str.drop(data); Str.drop(url); S.s(0) }\n";
    let step = "export fn page.step(p: S, event: Str) -> S { Str.drop(event); p }\n";
    let stop = "export fn page.stop(p: S) -> Unit { match p { s(n) => Unit.unit } }\n";
    let check = |text: String, want: Option<&str>| {
        std::fs::write(&file, &text).unwrap();
        let res = build_site(&file, &dir.join("out"), &["--json"]);
        match want {
            None => assert_eq!(res.status, Some(0), "{text}{}{}", res.stdout, res.stderr),
            Some(want) => {
                assert_eq!(res.status, Some(1), "{text}");
                assert!(res.stdout.contains("\"E3058\"") && res.stdout.contains(want), "{text}{}", res.stdout);
            }
        }
    };
    check(format!("{head}{start}{step}{stop}"), None);
    check(head.to_string(), Some("does not export `page.start`, `page.step`, `page.stop`"));
    check(format!("{head}{start}{stop}"), Some("does not export `page.step`"));
    let unfit = Some("do not fit together");
    check(format!("{head}{start}{step}{}", stop.replace("p: S", "p: T").replace("s(n)", "t(n)")), unfit);
    check(
        format!("{head}{start}{}{stop}", step.replace("p: S", "ref p: S").replace("Str.drop(event); p", "Str.drop(event); S.s(p.n)")),
        unfit,
    );
    check(format!("{head}{}{step}{stop}", start.replace("url: Str", "url: i64").replace("Str.drop(url); ", "")), unfit);
    check(format!("{head}{}{step}{stop}", start.replace("-> S", "-> i64").replace("S.s(0)", "0")), unfit);
    // `main` is for elsewhere, such as the server in the same file: a page needs none, and has nothing of it.
    let head = head.replace("proc main() -> i64 { 0 }\n", "");
    check(format!("{head}{start}{step}{stop}"), None);
    let size = |dir: &Path| {
        let files = std::fs::read_dir(dir).unwrap().map(|f| f.unwrap());
        files.filter(|f| f.path().extension().is_some_and(|e| e == "wasm")).map(|f| f.metadata().unwrap().len()).sum::<u64>()
    };
    let alone = size(&dir.join("out"));
    let main = "extern proc only(n: i64) -> Unit = \"server\" \"only\";\nproc main() -> i64 { only(1); io.print_i64(2); 0 }\n";
    check(format!("import \"std/io.vow\";\n{head}{start}{step}{stop}{main}"), None);
    assert_eq!(size(&dir.join("out")), alone);
    let res = vow(&["build", file.to_str().unwrap(), "--target", "wasm", "--title", "x"]);
    assert!(res.status == Some(2) && res.stderr.contains("--title is an option of --target web"), "{}", res.stderr);
    let _ = std::fs::remove_dir_all(&dir);
}

/// `examples/webapp`: the server, the page, and both together.
#[test]
fn the_example_application_works_on_both_sides() {
    let dir = work_dir("webapp-build");
    let app = root().join("examples/webapp");
    let (site, server) = (dir.join("site"), dir.join("server"));
    let res = build_site(
        &app.join("browser.vow"),
        &site,
        &["--base", "/", "--title", "Before we launch", "--style", app.join("style.css").to_str().unwrap()],
    );
    assert_eq!(res.status, Some(0), "{}{}", res.stdout, res.stderr);
    let res = vow(&["build", app.join("main.vow").to_str().unwrap(), "--target", native(), "-o", server.to_str().unwrap()]);
    assert_eq!(res.status, Some(0), "{}{}", res.stdout, res.stderr);
    script("webapp", &[&server, &site], 600);
    let _ = std::fs::remove_dir_all(&dir);
}

/// `examples/books`: one type is the API of the server, of the client for a terminal and of the page.
#[test]
fn one_description_of_an_api_works_on_three_sides() {
    let dir = work_dir("books-build");
    let app = root().join("examples/books");
    let (site, server, client) = (dir.join("site"), dir.join("server"), dir.join("client"));
    let res = build_site(&app.join("page.vow"), &site, &["--base", "/", "--title", "Books"]);
    assert_eq!(res.status, Some(0), "{}{}", res.stdout, res.stderr);
    for (name, out) in [("server.vow", &server), ("client.vow", &client)] {
        let res = vow(&["build", app.join(name).to_str().unwrap(), "--target", native(), "-o", out.to_str().unwrap()]);
        assert_eq!(res.status, Some(0), "{}{}", res.stdout, res.stderr);
    }
    script("books", &[&server, &client, &site], 300);
    let _ = std::fs::remove_dir_all(&dir);
}

/// The view of a page from a server has the ids that the page itself uses: from a visitor's name, or a heading in Markdown.
#[test]
fn a_page_is_given_the_data_of_its_server() {
    let dir = work_dir("data-build");
    let source = root().join("crates/cli/tests/browser/data.vow");
    let (site, program) = (dir.join("site"), dir.join("program"));
    let res = build_site(&source, &site, &["--base", "/"]);
    assert_eq!(res.status, Some(0), "{}{}", res.stdout, res.stderr);
    let res = vow(&["build", source.to_str().unwrap(), "--target", native(), "-o", program.to_str().unwrap()]);
    assert_eq!(res.status, Some(0), "{}{}", res.stdout, res.stderr);
    script("data", &[&program, &site], 120);
    let _ = std::fs::remove_dir_all(&dir);
}

/// The complete application in docs/WEB.md: one file, built for the server and as a page.
#[test]
fn the_application_in_the_guide_works() {
    let text = std::fs::read_to_string(root().join("docs/WEB.md")).unwrap();
    let mut samples = text.split("```vow\n").skip(1).map(|b| b.split("```").next().unwrap());
    let source = samples.find(|s| s.contains("page.start") && s.contains("net.listen(")).expect("the complete application");
    let dir = work_dir("guide-build");
    let (file, site, server) = (dir.join("book.vow"), dir.join("site"), dir.join("server"));
    std::fs::write(&file, source).unwrap();
    let res = build_site(&file, &site, &["--base", "/", "--title", "Guest book"]);
    assert_eq!(res.status, Some(0), "{}{}", res.stdout, res.stderr);
    let res = vow(&["build", file.to_str().unwrap(), "--target", native(), "-o", server.to_str().unwrap()]);
    assert_eq!(res.status, Some(0), "{}{}", res.stdout, res.stderr);
    script("guide", &[&server, &site], 200);
    let _ = std::fs::remove_dir_all(&dir);
}

/// `examples/web/queens.vow`: threads behind a page, and the server that it needs.
#[test]
fn the_example_with_threads_behind_a_page() {
    let dir = work_dir("queens-build");
    let (source, site, server) = (root().join("examples/web/queens.vow"), dir.join("site"), dir.join("server"));
    let res = build_site(&source, &site, &["--title", "Queens", "--style", root().join("examples/web/queens.css").to_str().unwrap()]);
    assert_eq!(res.status, Some(0), "{}{}", res.stdout, res.stderr);
    let res = vow(&["build", source.to_str().unwrap(), "--target", native(), "-o", server.to_str().unwrap()]);
    assert_eq!(res.status, Some(0), "{}{}", res.stdout, res.stderr);
    script("queens", &[&server, &site], 300);
    let _ = std::fs::remove_dir_all(&dir);
}

/// `std/ui/parts.vow`: a part that would show something which its value does not say does not check, however it is tried.
#[test]
fn a_part_cannot_show_what_it_does_not_name() {
    let dir = work_dir("parts");
    let file = dir.join("p.vow");
    let program = r#"import "std/hash.vow";
import "std/time.vow";
import "std/ui/parts.vow";
type Row : Own { row(id: i64, label: Str) } derive (free, hash)
type Model : Own { model(rows: vec.Vec(Row), chosen: i64) } derive (free)
type Part : Own { line(r: Row, chosen: Bool) } derive (hash)
type Msg { pick(id: i64) }
fn show_as(ref p: Part, more: i64) -> html.Node(Msg) {
  match p { line(r, chosen) => html.on(html.show(Msg, html.el("li"), r.label), "click", Msg.pick(r.id + more)) }
}
fn show(ref p: Part) -> html.Node(Msg) { show_as(p, 0) }
fn Page() -> Own { parts.Page(Model, Msg, Part, Part.hash, show) }
fn view(ref s: Model, keep: (e: html.Node(Msg), ref p: Part) -> html.Node(Msg)) -> html.Node(Msg) {
  vec.fold(s.rows, html.el(Msg, "ul"), fn(e, ref r) => keep(e, Part.line(r, r.id == s.chosen)))
}
proc init(ref data: Str, ref url: Str) -> ui.Step(Model, Msg) { ui.done(Model.model(vec.new(), 0)) }
proc update(s: Model, m: Msg, ref input: ui.Input) -> ui.Step(Model, Msg) { ui.done(s) }
export proc page.start(data: Str, url: Str) -> Page() { parts.start(data, url, init) }
export proc page.step(p: Page(), event: Str) -> Page() { parts.step(event, Part.hash, show, p, update, view) }
export proc page.stop(p: Page()) { parts.stop(p, fn(s) => Model.free(s)) }
"#;
    let step = "{ parts.step(event, Part.hash, show, p, update, view) }";
    let keep = "keep(e, Part.line(r, r.id == s.chosen))";
    // What is replaced, with what, and the code of the error.
    let tries: &[(&str, &str, &str)] = &[
        ("", "", ""),
        // A number from around the function: from the clock, or from what came with the event.
        (step, "{ let t = time.now(); parts.step(event, Part.hash, fn(ref p) => show_as(p, t), p, update, view) }", "E2002"),
        (step, "{ let n = Str.len(event); parts.step(event, Part.hash, fn(ref p) => show_as(p, n), p, update, view) }", "E2002"),
        // The state, which is what the function is to say that it uses.
        (step, "{ let n = p.page.state.chosen; parts.step(event, Part.hash, fn(ref p) => show_as(p, n), p, update, view) }", "E2002"),
        // Another function than the one that made the parts which are there, or another stamp.
        (step, "{ parts.step(event, Part.hash, fn(ref p) => show_as(p, 1), p, update, view) }", "E2002"),
        (step, "{ parts.step(event, fn(ref q: Part) => 0, show, p, update, view) }", "E2002"),
        // One that asks the clock itself.
        ("ref p: Part) -> html.Node(Msg) { show_as(p, 0) }", "ref p: Part) -> html.Node(Msg) { show_as(p, time.now()) }", "E1010"),
        // The view gives a function, or an element, in place of a value.
        (keep, "keep(e, show(Part.line(r, r.id == s.chosen)))", "E2002"),
        // Something is added to a part from outside: what `keep` gives is the parent, whose type is that of any element, and here `e` is used twice.
        (keep, "html.add(e, html.class(keep(e, Part.line(r, r.id == s.chosen)), \"x\"))", "E2502"),
        // A field whose type says nothing about when two values are the same.
        ("line(r: Row, chosen: Bool) }", "line(r: Row, chosen: Bool, m: map.Map(i64)) }", "E1041"),
    ];
    for (n, (from, to, want)) in tries.iter().enumerate() {
        assert!(program.contains(from), "{from}");
        let text = if from.is_empty() { program.to_string() } else { program.replace(from, to) };
        let text = if to.contains("map.Map") { format!("import \"std/map.vow\";\n{text}") } else { text };
        std::fs::write(&file, &text).unwrap();
        let res = vow(&["check", "--json", file.to_str().unwrap()]);
        if want.is_empty() {
            assert_eq!(res.status, Some(0), "{}{}", res.stdout, res.stderr);
        } else {
            assert!(res.status == Some(1) && res.stdout.contains(&format!("\"{want}\"")), "{n}: {to}\n{}{}", res.stdout, res.stderr);
        }
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// `main` for a page of `examples/ui`: it writes the page that a server answers, with the first picture in it.
const FIRST: &str = r#"proc main() -> i64 {
  let ok(args) = env.args() else { error(code) => code };
  let dir = text.nth(args, 0, "");
  text.drop_list(args);
  let opened = site.open(dir);
  Str.drop(dir);
  let ok(s) = opened else { failed(why) => { Str.drop(why); 1 } };
  let none = "";
  let step(m, effects) = start(none, none);
  Str.drop(none);
  vec.free_all(effects, fn(e) => ui.free_effect(e));
  let first(css, body) = dom.first(m, show, 1000, 800);
  free_model(m);
  let mk(status, headers, body) = site.page_styled(s, "", css, body, "");
  let name = "content-security-policy";
  let policy = http.get(headers, name, "");
  Str.drop(name);
  print_line(policy);
  Str.drop(policy);
  http.drop_headers(headers);
  site.free(s);
  print(body);
  Str.drop(body);
  0
}
"#;

/// The first picture of a page of `std/ui/dom.vow` from a server: every control, texts of others in it, and a program that would show something else.
#[test]
fn a_page_of_controls_comes_from_the_server() {
    let dir = work_dir("first-build");
    let both = |source: &Path, server: &Path, site: &Path| {
        let res = build_site(source, site, &["--base", "/"]);
        assert_eq!(res.status, Some(0), "{}{}", res.stdout, res.stderr);
        let res = vow(&["build", source.to_str().unwrap(), "--target", native(), "-o", server.to_str().unwrap()]);
        assert_eq!(res.status, Some(0), "{}{}", res.stdout, res.stderr);
    };
    let (program, site, examples) = (dir.join("program"), dir.join("site"), dir.join("examples"));
    both(&root().join("crates/cli/tests/browser/first.vow"), &program, &site);
    std::fs::create_dir(&examples).unwrap();
    for name in ["gallery", "settings", "mail", "board"] {
        let text = std::fs::read_to_string(root().join(format!("examples/ui/{name}.vow"))).unwrap();
        assert!(text.contains("proc main() {}\n"), "{name}");
        let text = format!("import \"std/env.vow\";\nimport \"std/site.vow\";\n{}", text.replace("proc main() {}\n", FIRST));
        let source = dir.join(format!("{name}.vow"));
        std::fs::write(&source, text).unwrap();
        both(&source, &examples.join(format!("{name}.server")), &examples.join(format!("{name}.site")));
    }
    script("first", &[&program, &site, &examples], 240);
    let _ = std::fs::remove_dir_all(&dir);
}

/// A menu that has a width and a name is not seen in the first picture: its one `style` hides it. The style sheet has the ends of lines that a browser
/// makes of it before it looks at the hash.
#[test]
fn a_menu_in_the_first_picture_is_hidden() {
    let dir = work_dir("first-menu");
    let file = dir.join("menu.vow");
    let program = r#"import "std/site.vow";
import "std/ui/dom.vow";
import "std/ui/kit.vow";

type None : Own { none }

fn show(d: draw.Draw(Unit), ref s: None) -> draw.Draw(Unit) {
  draw.box(d, look.plain(), fn(d) => {
    let t = draw.beside(draw.open(d, draw.Role.menu, kit.popup_look()), draw.Side.below, 0, 4);
    let t = draw.at(draw.name(t, "More"), draw.Put.width, 120.0);
    draw.within(t, fn(d) => draw.show(d, "Delete"))
  })
}

proc main() {
  let s = None.none;
  let first(css, body) = dom.first(s, show, 1000, 800);
  let none() = s;
  Str.drop(css);
  let page = html.render(body);
  html.free(body);
  print_line(page);
  Str.drop(page);
  let css = site.inline(Str.concat("a{}\r\nb{}\rc{}\r", "\r\n\n</style>"));
  print_line($"{css}|");
  Str.drop(css);
}
"#;
    std::fs::write(&file, program).unwrap();
    let res = vow(&["run", file.to_str().unwrap()]);
    assert_eq!(res.status, Some(0), "{}{}", res.stdout, res.stderr);
    let from = res.stdout.find("role=\"menu\"").unwrap_or_else(|| panic!("{}", res.stdout));
    let from = res.stdout[..from].rfind('<').unwrap();
    let menu = &res.stdout[from..from + res.stdout[from..].find('>').unwrap()];
    assert!(menu.matches("style=").count() == 1 && menu.contains("display:none;") && menu.contains("width:120px"), "{menu}");
    assert!(res.stdout.contains("a{}\nb{}\nc{}\n\n\n<\\/style>|") && !res.stdout.contains('\r'), "{:?}", res.stdout);
    let _ = std::fs::remove_dir_all(&dir);
}

/// `dom.names` of `std/ui/dom.vow` has the same elements and attributes as the tables of `web/vow-ui.js`, in the same order.
#[test]
fn the_server_and_the_browser_make_the_same_elements() {
    let js = std::fs::read_to_string(root().join("web/vow-ui.js")).unwrap();
    let vow = std::fs::read_to_string(root().join("std/ui/dom.vow")).unwrap();
    let names = &vow[vow.find("fn dom.names()").unwrap()..];
    let strings = |s: &str| s.split('"').skip(1).step_by(2).map(String::from).collect::<Vec<_>>();
    let ours = strings(&names[..names.find("\n}\n").unwrap()]);
    for (n, table) in ["const KINDS = (", "const ATTRIBUTES = ("].iter().enumerate() {
        let from = js.find(table).unwrap() + table.len();
        let theirs = strings(&js[from..from + js[from..].find(").split(").unwrap()]).concat();
        assert!(theirs.len() > 300 && ours[n] == theirs, "{table}\n{}\n{theirs}", ours[n]);
    }
}
