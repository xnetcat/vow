//! What was checked against what the files say (docs/LANGUAGE.md 9.6), for the editor and the playground.

use vow_core::{Decl, Diag, Overflow};
use vow_recheck::statement::{Declared, Statements};
use vow_syntax::Derived;

/// A file of a program that has no other error.
pub(crate) struct File<'s> {
    pub number: u32,
    pub text: &'s str,
    pub library: bool,
    pub overflow: Overflow,
    /// The files whose names it can use.
    pub visible: &'s [u32],
    pub derived: &'s [Derived],
    /// Its declarations as they were parsed, if they are to be compared. There can be none, though the text has one.
    pub decls: Option<Vec<&'s Decl>>,
}

/// The differences between the declarations and the texts of `files`, which are all files of a program.
pub(crate) fn differences<'d>(files: &[File], declared: Declared<'d>) -> Vec<Diag> {
    let mut texts = Statements::default();
    for f in files {
        texts.overflows(f.number, f.overflow);
        texts.imports(f.number, f.visible.iter().copied());
        if f.library {
            texts.read(f.number, f.text);
        } else {
            texts.read_program(f.number, f.text);
        }
        let mut derived: Vec<&Derived> = f.derived.iter().flat_map(Derived::all).collect();
        derived.sort_by_key(|d| (d.span.start, d.span.end));
        derived.iter().for_each(|d| texts.read_derived(d.span, &d.text));
    }
    let compared = || files.iter().filter_map(|f| Some((f.number, f.decls.as_ref()?)));
    let mut wrong = Vec::new();
    for (_, decls) in compared() {
        texts.start();
        let decls = decls.iter().flat_map(|d| d.names()).filter_map(|n| declared(n));
        wrong.extend(decls.filter_map(|d| texts.compare(d, &|n| declared(n)).err()).flatten());
    }
    wrong.extend(texts.missing_of(declared, |n| compared().any(|(number, _)| number == n)));
    wrong
}

#[cfg(test)]
mod tests {
    use super::*;
    use vow_kernel::Env;
    use vow_syntax::{parse_file_expanding, Globals, ParseOptions};

    /// The codes and the places of the differences between `checked` and `said`.
    fn between(checked: &str, said: &str) -> Vec<(&'static str, String)> {
        let (mut globals, mut env) = (Globals::with_builtins(), Env::new());
        let options = ParseOptions { allow_builtin: false, visible: None };
        let (decls, derived) = parse_file_expanding(&mut globals, 0, checked, &options).expect("parses");
        decls.iter().for_each(|d| drop(env.check_decl(d).expect("checks")));
        let decls = Some(decls.iter().collect());
        let file = File { number: 0, text: said, library: false, overflow: Overflow::Trap, visible: &[], derived: &derived, decls };
        let place = |d: Diag| (d.code, said[d.span.start as usize..d.span.end as usize].to_string());
        differences(&[file], &|n| env.decl(n)).into_iter().map(place).collect()
    }

    #[test]
    fn a_body_and_a_statement_that_say_something_else_are_told_of() {
        let text = "fn first(a: i64, b: i64) -> i64 { a }\nfn second(a: i64) -> i64 { first(a, a) }\n";
        assert_eq!(between(text, text), []);
        assert_eq!(between(text, &text.replace("{ a }", "{ b }")), [("E4109", "b".to_string())]);
        assert_eq!(between(text, &text.replace("fn first(a: i64, b", "fn first(b: i64, a"))[0].0, "E4109");
        let more = format!("{text}fn third(a: i64) -> i64 {{ a }}\n");
        assert_eq!(between(text, &more).iter().map(|d| d.0).collect::<Vec<_>>(), ["E4110"]);
        // The only one of its file.
        let only = "fn lost() -> i64 { 1 }";
        assert_eq!(between("", only), [("E4110", "fn lost() -> i64".to_string())]);
    }
}
