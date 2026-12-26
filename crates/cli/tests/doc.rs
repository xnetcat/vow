//! `vow doc` (docs/TOOLS.md): what the pages say about a package, that they load nothing and nothing of a comment becomes HTML, that examples are
//! run and a wrong one is reported where it stands, and that no file of somebody else is overwritten.

mod common;
use common::*;

use std::path::Path;
use std::process::Command;
use std::time::Duration;

use vow_cli::CACHE_DIR_VAR;

fn vow_in(dir: &TempDir, args: &[&str]) -> Out {
    let mut c = Command::new(vow_bin());
    c.args(args).current_dir(&dir.0).env(CACHE_DIR_VAR, dir.path("cache"));
    run_cmd(&mut c, Duration::from_secs(120))
}

fn write(dir: &TempDir, name: &str, text: &str) {
    std::fs::write(dir.path(name), text).expect("write");
}

fn read(dir: &TempDir, name: &str) -> String {
    std::fs::read_to_string(dir.path(name)).unwrap_or_else(|e| panic!("{name}: {e}"))
}

const GEOM: &str = r#"// Lengths <and> areas. More about them.
//
// - `twice` doubles
// - nothing else

import "std/io.vow";
import "helper.vow";

// A side of `geom.area`.
type geom.Side { side(n: i64) } derive (eq)

// Two times `x`. It is `geom.helper.id` of `x + x`.
//
// ```vow
// geom.twice(4) == 8 && geom.twice(0) == 0
// ```
fn geom.twice(x: i64) -> i64 { geom.helper.id(x + x) }

// `</pre><script>alert(1)</script>`
fn geom.area(s: geom.Side) -> i64 { match s { side(n) => n * n } }

// Doubling is adding.
fn geom.twice_add(ghost x: i64) -> Eq(i64, geom.twice(x), x + x) { refl(i64, x + x) }

// Prints what it doubled.
// ```vow
// import "std/io.vow";
// proc main() {
//   geom.show(21);
// }
// ```
// ```text
// 42
// ```
proc geom.show(x: i64) { io.print_i64(geom.twice(x)) }

axiom geom.trusted: (ghost x: i64) -> Eq(i64, geom.twice(x), x + x);

fn geom.trusting(ghost x: i64) -> Eq(i64, geom.twice(x), x + x) { geom.trusted(x) }
"#;

fn package(tag: &str) -> TempDir {
    let dir = TempDir::new(tag);
    write(&dir, "vow.pkg", "package geom\nversion 0.1.0\n");
    write(&dir, "vow.lock", &vow_cli::pkg::manifest::Lock::default().to_text());
    write(&dir, "geom.vow", GEOM);
    write(&dir, "helper.vow", "// The same.\nfn geom.helper.id(x: i64) -> i64 { x }\n");
    write(&dir, "tests.vow", "import \"geom.vow\";\nproc test.a() -> Bool { geom.twice(1) == 2 }\n");
    write(&dir, "main.vow", "proc main() -> i64 { 0 }\n");
    dir
}

/// Constants have their own line in the table of a page and show their value, or how many elements a long table has.
#[test]
fn constants_and_short_forms() {
    let dir = TempDir::new("doc-forms");
    let long: String = (0..40).map(|i| format!("{i}, ")).collect();
    let text = format!(
        "import \"std/vec.vow\";\n\n// The months.\n//\n// ```vow\n// next(12) == 1 && FIRST[1] in 2..=2\n// ```\ntype Month = i64 where 1 <= self && self <= 12;\n\n\
         const LAST: Month = 12;\n\nconst FIRST: vec.Table(i64, _) = [1, 2, 3];\n\nconst MANY: vec.Table(i64, _) = [\n  {long}\n];\n\n\
         fn next(m: Month) -> Month {{ if m == LAST {{ 1 }} else {{ m + 1 }} }}\n"
    );
    write(&dir, "a.vow", &text);
    let out = vow_in(&dir, &["doc", "a.vow"]);
    assert_eq!((out.status, out.stderr.as_str()), (Some(0), ""), "{}", out.stdout);
    let page = read(&dir, "doc/a.html");
    for part in [
        "<dt>Constants</dt>\n<dd><a href=\"#LAST\">LAST</a> <a href=\"#FIRST\">FIRST</a> <a href=\"#MANY\">MANY</a></dd>",
        "<code>type Month = i64 where 1 &lt;= self &amp;&amp; self &lt;= 12</code>",
        "<code>const LAST: <a href=\"a.html#Month\">Month</a> = 12</code>",
        "<code>const FIRST: vec.Table(i64, _) = [1, 2, 3]</code>",
        "<code>const MANY: vec.Table(i64, 40)</code>",
    ] {
        assert!(page.contains(part), "{part:?} is not in {page}");
    }
}

#[test]
fn a_package_has_pages() {
    let dir = package("doc-pages");
    let out = vow_in(&dir, &["doc"]);
    assert_eq!(out.status, Some(0), "{}{}", out.stdout, out.stderr);
    let index = Path::new("doc").join("index.html");
    let said = format!("8 declarations in 2 files, 2 of them without a comment; 2 examples were tried\nwrote {}\n", index.display());
    assert_eq!(out.stdout, said);
    let mut files: Vec<_> =
        std::fs::read_dir(dir.path("doc")).expect("doc").map(|f| f.expect("file").file_name().into_string().expect("name")).collect();
    files.sort();
    assert_eq!(files, ["find.js", "geom.html", "helper.html", "index.html", "names.js", "style.css", "vow-doc.txt"]);
    let index = read(&dir, "doc/index.html");
    assert!(index.contains("Assumed without a proof: <code>geom.trusted</code>. The 2 examples in the comments were run."), "{index}");
    assert!(index.contains("<dd><p>Lengths &lt;and&gt; areas.</p>\n</dd>"), "{index}");
    let page = read(&dir, "doc/geom.html");
    for part in [
        // Links in the signature, from the comment, and to the laws, with what they say.
        "<h3><a href=\"#geom.twice\">geom.twice</a></h3>",
        "fn geom.area(s: <a href=\"geom.html#geom.Side\">geom.Side</a>) -&gt; i64",
        "It is <a href=\"helper.html#geom.helper.id\"><code>geom.helper.id</code></a> of",
        "<li><a href=\"geom.html#geom.twice_add\">geom.twice_add</a> <code>Eq(i64, <a href=\"geom.html#geom.twice\">geom.twice</a>(x), x + x)</code></li>",
        "<li><a href=\"geom.html#geom.twice\"><code>twice</code></a> doubles</li>",
        "<li><code>fn geom.Side.eq(",
        "Assumes without a proof: <code>geom.trusted</code>.",
        "Reaches: output.",
        "geom.vow:17",
    ] {
        assert!(page.contains(part), "{part:?} is not in {page}");
    }
    for file in ["doc/geom.html", "doc/index.html", "doc/find.js", "doc/style.css"] {
        let text = read(&dir, file);
        assert!(!text.contains("<script>alert") && !text.contains("://") && !text.contains("url("), "{file}");
    }
    // The names are what the search looks in.
    let names = read(&dir, "doc/names.js");
    let names = names.strip_prefix("const NAMES = ").and_then(|n| n.strip_suffix(";\n")).expect("an array");
    assert_eq!(
        node_json(names, "j.map(n => n[0] + ':' + n[1]).join() + ' ' + j[1].slice(2).join()"),
        "geom.Side:type,geom.twice:fn,geom.area:fn,geom.twice_add:law,geom.show:proc,geom.trusted:axiom,geom.trusting:law,geom.helper.id:fn \
         geom.html#geom.twice,Two times `x`."
    );
}

#[test]
fn pages_are_replaced_and_other_files_are_not() {
    let dir = package("doc-again");
    assert_eq!(vow_in(&dir, &["doc", "-o", "d"]).status, Some(0));
    // A page of a file that is gone goes, what somebody added stays.
    std::fs::remove_file(dir.path("helper.vow")).expect("remove");
    write(&dir, "geom.vow", "fn geom.one() -> i64 { 1 }\n");
    write(&dir, "d/notes.html", "mine");
    let mut list = read(&dir, "d/vow-doc.txt");
    list.push_str("../geom.vow\n");
    write(&dir, "d/vow-doc.txt", &list);
    let out = vow_in(&dir, &["doc", "-o", "d", "--markdown"]);
    assert_eq!(out.status, Some(0), "{}", out.stderr);
    let mut files: Vec<_> =
        std::fs::read_dir(dir.path("d")).expect("d").map(|f| f.expect("file").file_name().into_string().expect("name")).collect();
    files.sort();
    assert_eq!(files, ["geom.md", "index.md", "notes.html", "vow-doc.txt"]);
    assert_eq!(read(&dir, "geom.vow"), "fn geom.one() -> i64 { 1 }\n");
    assert_eq!(
        read(&dir, "d/geom.md"),
        "# geom\n\n`geom.vow`\n\n<a id=\"geom.one\"></a>\n## geom.one\n\n```vow\nfn geom.one() -> i64\n```\n"
    );
    std::fs::create_dir(dir.path("mine")).expect("mine");
    write(&dir, "mine/index.html", "mine");
    let out = vow_in(&dir, &["doc", "-o", "mine"]);
    assert_eq!(out.status, Some(2));
    assert!(out.stderr.contains("mine has files that are not from `vow doc`"), "{}", out.stderr);
    assert_eq!(read(&dir, "mine/index.html"), "mine");
}

#[test]
fn a_wrong_example_is_reported_where_it_stands() {
    let dir = TempDir::new("doc-examples");
    let refused = |text: &str, code: &str, place: &str, message: &str| {
        write(&dir, "m.vow", text);
        let out = vow_in(&dir, &["doc", "m.vow", "--check"]);
        assert_eq!(out.status, Some(1), "{text}: {}", out.stdout);
        assert!(out.stderr.starts_with(&format!("m.vow:{place}: error[{code}]")) && out.stderr.contains(message), "{text}: {}", out.stderr);
    };
    let f = "fn m.f(x: i64) -> i64 { x + 1 }\n";
    refused(&format!("// ```vow\n// m.f(1) == 3\n// ```\n{f}"), "E5101", "2:4", "this example does not hold: it is false");
    refused(&format!("// One.\n// ```vow\n// let a = m.f(1);\n// a == b\n// ```\n{f}"), "E1001", "4:9", "// a == b");
    refused(&format!("// ```vow\n// m.f(1)\n// ```\n{f}"), "E2002", "2:4", "expected: Bool");
    let main = "// ```vow\n// proc main() { std.print(\"a\\n  b\\n\"); }\n// ```\n//\n// ```text\n// a\n//   c\n// ```\n";
    refused(&format!("{main}{f}"), "E5101", "2:4", "found: \"a\\n  b\\n\"");
    refused(&format!("// ```vow\n// loop (i: i64 = 0) -> Bool {{ continue(i) }}\n// ```\n{f}"), "E5101", "2:4", "it took more than 10 s");
    // The same without the mistake, a block that is no example, and one that only declares something.
    write(
        &dir,
        "m.vow",
        &format!(
            "{}{}{f}",
            main.replace("//   c", "//   b"),
            "// ```\n// no code\n// ```\n// ```vow\n// fn g(x: i64) -> i64 { m.f(x) }\n// ```\n"
        ),
    );
    let out = vow_in(&dir, &["doc", "m.vow", "--check"]);
    assert_eq!(
        (out.status, out.stdout.as_str()),
        (Some(0), "1 declarations in 1 files, 0 of them without a comment; 2 examples were tried\n"),
        "{}",
        out.stderr
    );
    assert!(!dir.path("doc").exists());
    // In JSON the diagnostics are as in `vow check`.
    write(&dir, "m.vow", &format!("// ```vow\n// m.f(1) == 3\n// ```\n{f}"));
    let out = vow_in(&dir, &["doc", "m.vow", "--json"]);
    assert_eq!(
        (out.status, node_json(&out.stdout, "[j.ok, j.diagnostics[0].code, j.diagnostics[0].line].join()")),
        (Some(1), "false,E5101,2".into())
    );
}

#[test]
fn the_library_has_documentation() {
    let dir = TempDir::new("doc-std");
    let out = vow_in(&dir, &["doc", "std/deque.vow", "std/vec.vow", "--json", "-o", "d"]);
    assert_eq!(out.status, Some(0), "{}", out.stderr);
    let seen = node_json(
        &out.stdout,
        "(() => { const at = n => j.modules.flatMap(m => m.declarations).find(d => d.name === n); const p = at('deque.push_back'); \
          return [j.title, j.modules.map(m => m.file).join('+'), p.kind, p.laws.includes('deque.len_push_back'), at('deque.len_push_back').kind, p.axioms.length].join() })()",
    );
    assert_eq!(seen, "std,std/deque.vow+std/vec.vow,fn,true,law,0");
    assert!(read(&dir, "d/deque.html").contains("<a href=\"vec.html#vec.Vec\">vec.Vec</a>"));
}
