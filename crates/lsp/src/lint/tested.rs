//! What `vow test` makes of a program. A test with parameters gets a program of its own that calls functions such as `T.gen` for the types
//! of those, and nothing in the text of the file says so. The checkers of the file do not see it either.

use std::collections::HashSet;

use vow_kernel::{decl_hash, sha256};
use vow_syntax::PROPERTY;

use crate::engine::Analysis;
use crate::session::Session;

/// What can be compared of it: the declarations that are made for the tests, with the hashes of what they say, and why a test cannot run.
#[derive(Debug, Default, PartialEq, Eq)]
pub struct Tests {
    made: Vec<(String, [u8; 32])>,
    refused: Vec<(&'static str, String)>,
}

impl Session {
    pub fn tests(&mut self, program: &Analysis) -> Tests {
        let own: HashSet<u32> = super::not_library(program);
        let has_tests = program.loaded.files.iter().any(|f| own.contains(&f.file) && vow_syntax::declares_tests(&f.text));
        if !has_tests {
            return Tests::default();
        }
        let mut out = Tests::default();
        for front in self.engine.front(&program.loaded, true).into_iter().filter(|f| own.contains(&f.file)) {
            out.refused.extend(front.diags.into_iter().map(|d| (d.code, d.message)));
            let made = front.decls.iter().filter(|d| d.name().strip_prefix("test.").is_some_and(|n| n.split('.').any(|p| p == PROPERTY)));
            let named = |n: &str| Some(sha256(n.as_bytes()));
            out.made.extend(made.map(|d| (d.name().to_string(), decl_hash(d, &named))));
        }
        out
    }
}
