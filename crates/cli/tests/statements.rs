//! Statements read a second time (docs/LANGUAGE.md 9.6): in all files of the repository, in what `vow expand`
//! prints, and in what `vow check` says. The comparison itself is tested in `crates/recheck/tests/statement.rs`.

mod common;

use std::path::{Path, PathBuf};

use common::root;
use vow_cache::{Cache, CachedEnv};
use vow_cli::commands::expand::written;
use vow_cli::load::load;
use vow_cli::{parse_loaded, statements::Said, FIRST_USER_FILE};
use vow_recheck::statement::Statements;

fn vow_files(dir: &Path, out: &mut Vec<PathBuf>) {
    for e in std::fs::read_dir(dir).expect("a directory").map(|e| e.expect("an entry").path()) {
        if e.is_dir() && !e.ends_with("target") {
            vow_files(&e, out);
        } else if e.extension().is_some_and(|x| x == "vow") {
            out.push(e);
        }
    }
}

fn files(dirs: &[&str]) -> Vec<PathBuf> {
    let mut out = Vec::new();
    for d in dirs {
        vow_files(&root().join(d), &mut out);
    }
    out.sort();
    out
}

/// A form that the second reader does not know would silently make it look at less.
#[test]
fn every_statement_of_the_repository_is_read() {
    let mut bad = Vec::new();
    let all = files(&["std", "examples", "bench", "site"]);
    assert!(all.len() > 200, "{}", all.len());
    for path in all {
        let text = std::fs::read_to_string(&path).expect("reads");
        let mut s = Statements::default();
        s.read(0, &text);
        bad.extend(s.unread().iter().map(|u| format!("{}: `{}`: {}", path.display(), u.name, u.what)));
    }
    assert!(bad.is_empty(), "{}", bad.join("\n"));
}

/// The statement of each declaration that `vow expand` prints in full, put where the short one is, is the
/// one that was checked.
#[test]
fn what_expand_prints_says_the_same() {
    let all = files(&["std"]);
    let shards = 4;
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("statements-{}", std::process::id()));
    let checker = || CachedEnv::new(Some(Cache::open(&dir).expect("a directory for the cache")));
    let study = |shard: usize| {
        let (mut compared, mut bad) = (0, Vec::new());
        for path in all.iter().skip(shard).step_by(shards) {
            let name = path.to_string_lossy();
            let loaded = load(&name, None, FIRST_USER_FILE).expect("loads");
            let parsed = parse_loaded(&loaded);
            let Ok(expanded) = written(&loaded, &name, || Box::new(checker())) else { continue };
            let text = &parsed.sources[FIRST_USER_FILE as usize].text;
            let (mut short, mut full) = (Statements::default(), Statements::default());
            short.read(0, text);
            full.read(0, &expanded);
            let names: Vec<&str> = parsed.decls.iter().flat_map(|(_, d)| d.names()).map(|n| &**n).collect();
            let places = names.iter().filter_map(|n| Some((short.written(n)?, full.written(n)?)));
            let mut places: Vec<_> = places.map(|(s, f)| (s.start as usize..s.end as usize, f.start as usize..f.end as usize)).collect();
            if places.is_empty() {
                continue;
            }
            compared += places.len();
            places.sort_by_key(|p| std::cmp::Reverse(p.0.start));
            let mut other = text.clone();
            for (s, f) in places {
                other.replace_range(s, &expanded[f]);
            }
            let mut checker = checker();
            if parsed.decls.iter().any(|(_, d)| checker.check_decl(d).is_err()) {
                continue;
            }
            let env = checker.env();
            let mut statements = Statements::default();
            for (i, s) in (0..).zip(&parsed.sources) {
                statements.read(i, if i == FIRST_USER_FILE { &other } else { &s.text });
            }
            for d in &parsed.derived {
                statements.read_derived(d.span, &d.text);
            }
            for (_, d) in parsed.decls.iter().filter(|(_, d)| d.span().file == FIRST_USER_FILE) {
                let Some(d) = env.decl(d.name()) else { continue };
                for e in statements.compare(d, &|n| env.decl(n)).err().into_iter().flatten() {
                    bad.push(format!("{name}: {}: {}", e.code, e.message));
                }
            }
        }
        (compared, bad)
    };
    let found: Vec<_> = std::thread::scope(|s| {
        let threads: Vec<_> = (0..shards).map(|i| s.spawn(move || study(i))).collect();
        threads.into_iter().map(|t| t.join().expect("no panic")).collect()
    });
    let _ = std::fs::remove_dir_all(&dir);
    let compared: usize = found.iter().map(|f| f.0).sum();
    let bad: Vec<&String> = found.iter().flat_map(|f| &f.1).collect();
    assert!(compared > 1000, "{compared}");
    assert!(bad.is_empty(), "{} of {compared}:\n{}", bad.len(), bad.iter().map(|b| b.as_str()).collect::<Vec<_>>().join("\n"));
}

fn said(text: &str, recheck: bool) -> (Said, Vec<String>) {
    let c = vow_cli::check_program(vow_cli::new_checker(true, recheck), "p.vow", text);
    (c.said, c.diags.iter().map(|d| format!("{}: {}", d.code, d.message)).collect())
}

#[test]
fn check_tells_the_exports_in_their_own_words() {
    let text = "// The host calls this.\nexport fn area(w: i64, // in metres\n    h: i64) -> i64 { w * h }\nproc main() { io.print_i64(area(2, 3)); }\n";
    let (with, diags) = said(text, true);
    assert_eq!(diags, Vec::<String>::new());
    assert_eq!(with.exports, [("area".to_string(), "export fn area(w: i64, h: i64) -> i64".to_string())]);
    assert_eq!(with.unread, []);
    assert_eq!(said(text, false), (Said::default(), Vec::new()));
}

/// It is not taken for equal: `vow check` names it.
#[test]
fn a_statement_that_is_not_read_is_named() {
    let text = "fn f(ghost h: Eq(Str, $\"a{1}\", $\"a{1}\")) -> i64 { 1 }\nproc main() { }\n";
    let (said, diags) = said(text, true);
    assert_eq!(diags, Vec::<String>::new());
    assert_eq!(said.unread.iter().map(|u| u.0.as_str()).collect::<Vec<_>>(), ["f"]);
}

/// What a `derive` of the program makes is compared with its text, too, and options do not keep a type from it.
#[test]
fn types_with_options_and_what_a_derive_makes_are_read() {
    let text = "import \"std/cli.vow\";\ntype Way : Own { way(n: i64 @short(\"n\") @default(3), to: Str) where 0 < n } @version(\"1\") derive (free, cli)\nproc main() { }\n";
    let (said, diags) = said(text, true);
    assert_eq!(diags, Vec::<String>::new());
    assert_eq!(said.unread, []);
}

/// A statement can be as long as it likes: only an expression that is too deep is not read.
#[test]
fn a_long_statement_is_compared() {
    let sum = vec!["x"; 900].join(" + ");
    let facts: String = (0..30).map(|i| format!(", p{i}: {sum} <= {i} || {i} < {sum}")).collect();
    let text = format!("fn f(x: i64) -> i64 where {} {{ x }}\nproc main() {{ }}\n", &facts[2..]);
    let (said, diags) = said(&text, true);
    assert_eq!(diags, Vec::<String>::new());
    assert_eq!(said.unread, []);
}
