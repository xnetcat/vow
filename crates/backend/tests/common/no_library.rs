//! On Windows in the place of `library.rs`: there are no libraries for C, so no program is tried as one.

use super::*;

pub fn emit(_: &Program, _: Options, _: Target) -> Option<Vec<u8>> {
    None
}

pub fn run(_: &[u8]) -> Result<(Vec<u8>, i32), String> {
    unreachable!("`emit` gives none")
}
