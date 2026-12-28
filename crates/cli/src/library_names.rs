//! The names that the library declares, each with its file. The build script finds them with the front end, so nothing of `std/` is read
//! for them when `vow` runs.

use vow_syntax::LibraryNames;

/// One line `NAME FILE` for each, in the order of the bytes of the names.
static NAMES: &str = include_str!(concat!(env!("OUT_DIR"), "/library_names.txt"));

/// What the front end asks for.
pub const LIBRARY_NAMES: LibraryNames =
    LibraryNames { module: module_of, can_import: |module| crate::STD_MODULES.iter().any(|(m, _)| *m == module), is_text };

/// The file of `std/` that declares `name`, like `crypto/sha2.vow`.
pub fn module_of(name: &str) -> Option<&'static str> {
    let text = NAMES.as_bytes();
    // The line, if there is one, starts in this range.
    let (mut from, mut to) = (0, text.len());
    while from < to {
        let middle = from + (to - from) / 2;
        let start = text[from..middle].iter().rposition(|b| *b == b'\n').map_or(from, |at| from + at + 1);
        let end = start + text[start..].iter().position(|b| *b == b'\n')?;
        let (known, file) = NAMES[start..end].split_once(' ')?;
        match known.cmp(name) {
            std::cmp::Ordering::Equal => return Some(file),
            std::cmp::Ordering::Less => from = end + 1,
            std::cmp::Ordering::Greater => to = start,
        }
    }
    None
}

/// All of them.
pub fn all() -> impl Iterator<Item = (&'static str, &'static str)> {
    NAMES.lines().filter_map(|l| l.split_once(' '))
}

/// Whether `text` is that of a file of the library.
fn is_text(text: &str) -> bool {
    texts().any(|(_, t)| t == text)
}

fn texts() -> impl Iterator<Item = (&'static str, &'static str)> {
    let always = crate::STD_FILES.iter().map(|(path, text)| (path.strip_prefix("<std>/").unwrap_or(path), *text));
    always.chain(crate::STD_MODULES.iter().chain(crate::WINDOW_MODULES).copied())
}

/// The file of the library that is kept at `path`, if it is one that has another text here.
pub fn edited(path: &std::path::Path, text: &str) -> Option<&'static str> {
    // Most paths end the check here.
    let within = path.parent()?.components().any(|c| c.as_os_str() == "std");
    let at = |module: &str| path.ends_with(std::path::Path::new("std").join(module));
    texts().filter(|_| within).find(|(module, t)| at(module) && *t != text).map(|(module, _)| module)
}
