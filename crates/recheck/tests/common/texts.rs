//! What was checked for a text is compared with that text and with others (docs/LANGUAGE.md 9.6).
#![allow(dead_code)]

use super::{read, repo};
use vow_core::Span;
use vow_kernel::Env;
use vow_recheck::statement::Statements;
use vow_syntax::{parse_file_expanding, Globals, ParseOptions};

/// Files that were parsed and checked, with their texts and what `derive` wrote.
#[derive(Clone)]
pub struct Checked {
    pub globals: Globals,
    pub env: Env,
    pub names: Vec<String>,
    /// The members of groups after the first, of which each is a declaration of its own in `env`.
    pub members: Vec<String>,
    pub texts: Vec<String>,
    pub derived: Vec<(Span, String)>,
}

impl Checked {
    pub fn new() -> Checked {
        Checked {
            globals: Globals::with_builtins(),
            env: Env::new(),
            names: Vec::new(),
            members: Vec::new(),
            texts: Vec::new(),
            derived: Vec::new(),
        }
    }

    pub fn add(&mut self, text: &str, library: bool) {
        self.try_add(text, library).unwrap_or_else(|e| panic!("{e}\n{text}"));
    }

    pub fn try_add(&mut self, text: &str, library: bool) -> Result<(), String> {
        let options = ParseOptions { allow_builtin: library, visible: None };
        let file = u32::try_from(self.texts.len()).expect("few files");
        let (decls, derived) = parse_file_expanding(&mut self.globals, file, text, &options).map_err(|e| format!("{e:?}"))?;
        for d in &decls {
            self.env.check_decl(d).map_err(|e| format!("{e:?}"))?;
            self.names.push(d.name().to_string());
            self.members.extend(d.fns().skip(1).map(|f| f.name.to_string()));
        }
        self.texts.push(text.to_string());
        self.derived.extend(derived.into_iter().map(|d| (d.span, d.text)));
        Ok(())
    }

    pub fn library(names: &[&str]) -> Checked {
        let mut c = Checked::new();
        for name in names {
            c.add(&read(&repo().join(format!("std/{name}.vow"))), true);
        }
        c
    }

    /// The differences between what was checked and `texts`, each with its code.
    pub fn against(&self, texts: &[String]) -> Vec<String> {
        let mut s = Statements::default();
        for (file, text) in (0..).zip(texts) {
            s.read(file, text);
        }
        for (span, text) in &self.derived {
            s.read_derived(*span, text);
        }
        let declared = |n: &str| self.env.decl(n);
        let mut out: Vec<String> = s.unread().iter().map(|u| format!("unread `{}`: {}", u.name, u.what)).collect();
        for name in self.names.iter().chain(&self.members) {
            let Some(decl) = self.env.decl(name) else { continue };
            match s.compare(decl, &declared) {
                Ok(unsure) => out.extend(unsure.iter().map(|u| format!("unread `{}`: {}", u.name, u.what))),
                Err(ds) => out.extend(ds.iter().map(|d| format!("{}: {}", d.code, d.message))),
            }
        }
        out.extend(s.missing(&declared).iter().map(|d| format!("{}: {}", d.code, d.message)));
        out
    }
}

/// The library that the programs below use.
pub fn base() -> Checked {
    Checked::library(&["builtins", "std", "operators", "eq", "option", "vec"])
}

/// `text` is equal to what was checked for it, and each text of `changed` is not.
pub fn pairs(cases: &[(&str, &[&str])]) {
    pairs_in(base, cases);
}

/// The same with another library.
pub fn pairs_in(library: fn() -> Checked, cases: &[(&str, &[&str])]) {
    vow_kernel::with_big_stack(|| {
        let base = library();
        let mut bad = Vec::new();
        for (text, changed) in cases {
            let mut c = base.clone();
            c.add(text, false);
            let mut texts = c.texts.clone();
            let same = c.against(&texts);
            if !same.is_empty() {
                bad.push(format!("a difference where there is none:\n{text}\n{same:?}"));
            }
            for other in *changed {
                *texts.last_mut().expect("one") = other.to_string();
                let found = c.against(&texts);
                if !found.iter().any(|d| d.starts_with("E4109") || d.starts_with("E4110")) {
                    bad.push(format!("no difference:\n{text}\n{other}\n{found:?}"));
                }
            }
        }
        assert!(bad.is_empty(), "{}", bad.join("\n\n"));
    });
}
