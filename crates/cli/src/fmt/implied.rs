//! The rule of `vow fmt` for what the text could leave out (LANGUAGE.md 3.6 and 10): a final
//! argument `auto` of a call, a final `Unit.unit` of a block and an `else {}` are dropped.
//! Which `auto`s these are depends on the declarations the file uses, so this looks at the
//! imports and the standard library. A file whose names do not resolve keeps all of them.

use std::collections::HashSet;

use vow_core::{Decl, Span};
use vow_syntax::{parse_file, parse_file_noting, Globals, ParseOptions};

use super::FormatError;
use crate::library_names::LIBRARY_NAMES;
use crate::{derives, disk_cache, load, FIRST_USER_FILE, STD_FILES, STD_PREFIX};

/// `src`, the text of the file `path`, without what it could leave out. One with a comment inside stays.
pub fn shorten(path: &str, src: &str, open: load::Open) -> Result<String, FormatError> {
    let Some((before, mut written)) = resolve(path, src, open) else { return Ok(src.to_string()) };
    written.sort_by_key(|s| s.start);
    let mut out = String::with_capacity(src.len());
    let mut from = 0;
    for s in written {
        let (start, end) = (s.start as usize, s.end as usize);
        // One inside the last one that was dropped has gone with it.
        if start >= from && !src[start..end].contains("//") {
            out.push_str(&src[from..start]);
            from = end;
        }
    }
    out.push_str(&src[from..]);
    if out != src && resolve(path, &out, open).map(|(after, _)| after) != Some(before) {
        return Err(FormatError::Unfaithful("leaving out `auto`, `Unit.unit` or `else {}` changes the program".into()));
    }
    Ok(out)
}

/// The hashes of the declarations of `src`, which do not depend on positions, and where it
/// writes what it could leave out. `None` when it, or a file it imports, has
/// errors.
fn resolve(path: &str, src: &str, open: load::Open) -> Option<(Vec<[u8; 32]>, Vec<Span>)> {
    let loaded = load::load_open(path, Some(src.to_string()), FIRST_USER_FILE, open).ok().filter(|l| l.diags.is_empty())?;
    let mut globals = Globals::with_builtins();
    globals.run_derives_with(derives::Runner::of(&loaded, disk_cache));
    for (i, (_, text)) in STD_FILES.iter().enumerate() {
        let options = ParseOptions { allow_builtin: true, visible: None };
        parse_file(&mut globals, i as u32, text, &options).ok()?;
    }
    globals.reserve_prefix(STD_PREFIX);
    globals.reserve_names(LIBRARY_NAMES);
    let mut own: Vec<Decl> = Vec::new();
    let mut written = Vec::new();
    for &file in &loaded.order {
        let f = loaded.file(file)?;
        let visible: HashSet<u32> = (0..STD_FILES.len() as u32).chain(loaded.transitive_imports(file)).collect();
        let options = ParseOptions { allow_builtin: f.library, visible: Some(&visible) };
        written.clear();
        own = parse_file_noting(&mut globals, file, &f.text, &options, &mut written).ok()?;
    }
    // The last file is the root.
    Some((own.iter().map(|d| vow_kernel::decl_hash(d, &|_| None)).collect(), written))
}
