//! The TextMate grammar in `editors/` has the keywords and the operators of the lexer: the
//! lists are read from `crates/syntax/src/lexer.rs` itself, so that a new token fails here
//! until the grammar has it. And the extension for VS Code starts `vow lsp`.

mod common;
use common::*;

use std::collections::BTreeSet;

fn read(path: &str) -> String {
    std::fs::read_to_string(root().join(path)).unwrap_or_else(|e| panic!("{path}: {e}"))
}

fn lexer() -> String {
    read("crates/syntax/src/lexer.rs")
}

fn grammar() -> String {
    read("editors/vscode/syntaxes/vow.tmLanguage.json")
}

/// The words of `fn keyword`: its arms are `"word" => Tok::Name,`.
fn keywords() -> BTreeSet<String> {
    let lexer = lexer();
    let from = lexer.find("fn keyword(").expect("fn keyword");
    let body = &lexer[from..from + lexer[from..].find("_ => return None").expect("last arm")];
    let words: BTreeSet<String> = body
        .lines()
        .filter_map(|l| l.trim().strip_prefix('"')?.split_once("\" => Tok::"))
        .map(|(word, _)| word.to_string())
        .collect();
    assert!(words.len() >= 26, "{words:?}");
    words
}

/// The punctuation and operators: the arms `Tok::Name => p("text"),` of `describe`.
fn operators() -> BTreeSet<String> {
    let found: BTreeSet<String> =
        lexer().lines().filter_map(|l| l.trim().split_once("=> p(\"")?.1.split_once("\")")).map(|(t, _)| t.to_string()).collect();
    assert!(found.len() >= 34, "{found:?}");
    found
}

/// The `"match"` patterns of one group of the repository, as JSON strings without the escapes.
fn patterns(group: &str) -> Vec<String> {
    let grammar = grammar();
    let from = grammar.find(&format!("\n    \"{group}\": {{")).unwrap_or_else(|| panic!("group {group}"));
    let body = &grammar[from..from + grammar[from..].find("\n    }").expect("end of the group")];
    body.lines()
        .filter_map(|l| l.split_once("\"match\": \""))
        .map(|(_, rest)| {
            let mut out = String::new();
            let mut chars = rest.chars();
            while let Some(c) = chars.next() {
                match c {
                    '"' => break,
                    '\\' => out.extend(chars.next()),
                    c => out.push(c),
                }
            }
            out
        })
        .collect()
}

#[test]
fn the_grammar_has_exactly_the_keywords_of_the_lexer() {
    let mut in_grammar = BTreeSet::new();
    for pattern in patterns("keywords") {
        let words = pattern.strip_prefix(r"\b(").and_then(|p| p.strip_suffix(r")\b"));
        let words = words.unwrap_or_else(|| panic!(r"a keyword pattern is \b(a|b)\b, found {pattern}"));
        for word in words.split('|') {
            assert!(in_grammar.insert(word.to_string()), "`{word}` is twice in the grammar");
        }
    }
    assert_eq!(in_grammar, keywords());
}

/// Splits a pattern at the `|`s that are not escaped, and takes the escapes out.
fn alternatives(pattern: &str) -> Vec<String> {
    let mut out = vec![String::new()];
    let mut chars = pattern.chars();
    while let Some(c) = chars.next() {
        match c {
            '|' => out.push(String::new()),
            '\\' => out.last_mut().expect("one").extend(chars.next()),
            c => out.last_mut().expect("one").push(c),
        }
    }
    out
}

#[test]
fn the_grammar_has_every_operator_of_the_lexer() {
    let mut in_grammar = Vec::new();
    for pattern in patterns("operators") {
        match pattern.strip_prefix('[').and_then(|p| p.strip_suffix(']')) {
            Some(class) => in_grammar.extend(class.chars().map(String::from)),
            None => in_grammar.extend(alternatives(&pattern)),
        }
    }
    let set: BTreeSet<String> = in_grammar.iter().cloned().collect();
    assert_eq!(set, operators());
    // The first alternative that matches wins: a longer operator must come before its start.
    for (i, early) in in_grammar.iter().enumerate() {
        for late in &in_grammar[i + 1..] {
            assert!(!late.starts_with(early.as_str()), "`{early}` hides `{late}`, which comes later");
        }
    }
}

/// `editors/vscode` starts the server and shows what it says: a user's session, with a stand-in
/// for VS Code.
#[test]
fn the_extension_for_vs_code_works() {
    if !std::process::Command::new("node").arg("--version").output().is_ok_and(|o| o.status.success()) {
        eprintln!("skipping: node is not installed");
        return;
    }
    let dir = std::path::Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("vscode-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("a directory");
    let mut node = std::process::Command::new("node");
    node.arg(root().join("crates/cli/tests/vscode/mock.js")).arg(env!("CARGO_BIN_EXE_vow")).arg(&dir);
    let res = run_cmd(&mut node, std::time::Duration::from_secs(120));
    let _ = std::fs::remove_dir_all(&dir);
    assert!(res.status == Some(0) && res.stdout == "done\n", "{}{}", res.stdout, res.stderr);
}
