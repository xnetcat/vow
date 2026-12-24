//! The scopes that the server reads from the tokens are those of the compiler.

mod support;

use std::collections::{HashMap, HashSet};
use std::path::{Path, PathBuf};
use std::rc::Rc;

use support::{at_once, repository};
use vow_cli::{load, FIRST_USER_FILE, STD_FILES};
use vow_core::Decl;
use vow_lsp::names::{Names, Role, UseKind};
use vow_syntax::{parse_file, Globals, ParseOptions};

/// All programs of the repository, those of the library included.
fn programs() -> Vec<PathBuf> {
    let mut out = Vec::new();
    let mut dirs = vec![repository().join("std"), repository().join("examples")];
    while let Some(dir) = dirs.pop() {
        for e in std::fs::read_dir(dir).expect("a directory") {
            let path = e.expect("an entry").path();
            if path.is_dir() {
                dirs.push(path);
            } else if path.extension().is_some_and(|x| x == "vow") {
                out.push(path);
            }
        }
    }
    out.sort();
    out
}

/// The declarations of the last file, and all names that are declared.
fn front(path: &Path, text: &str) -> Result<(Vec<Decl>, Globals), String> {
    let mut globals = Globals::with_builtins();
    fn options(visible: Option<&HashSet<u32>>) -> ParseOptions<'_> {
        ParseOptions { allow_builtin: true, visible }
    }
    let name = path.file_name().and_then(|n| n.to_str()).unwrap_or_default();
    for (i, (p, t)) in STD_FILES.iter().enumerate() {
        let own = p.ends_with(&format!("/{name}")) && path.ends_with(format!("std/{name}"));
        let decls = parse_file(&mut globals, i as u32, if own { text } else { t }, &options(None)).map_err(|e| format!("{e:?}"))?;
        if own {
            return Ok((decls, globals));
        }
    }
    let loaded = load::load(&path.to_string_lossy(), Some(text.into()), FIRST_USER_FILE).expect("the text is given");
    assert!(loaded.diags.is_empty(), "{:?}", loaded.diags);
    let mut decls = Vec::new();
    for n in &loaded.order {
        let visible = (0..FIRST_USER_FILE).chain(loaded.transitive_imports(*n)).collect();
        let file = loaded.file(*n).expect("a file");
        decls = parse_file(&mut globals, *n, &file.text, &options(Some(&visible))).map_err(|e| format!("{e:?}"))?;
    }
    Ok((decls, globals))
}

fn hashes(decls: &[Decl]) -> HashMap<String, [u8; 32]> {
    decls.iter().map(|d| (d.name().to_string(), vow_kernel::decl_hash(d, &|n| Some(vow_kernel::sha256(n.as_bytes()))))).collect()
}

/// Every variable gets a name that nothing else has. The program must stay the same.
#[test]
fn variables_have_the_scopes_of_the_compiler() {
    let programs = programs();
    assert!(programs.len() > 60, "{}", programs.len());
    let parts: Vec<&[PathBuf]> = programs.chunks(programs.len().div_ceil(4)).collect();
    at_once(&parts, |_, part| {
        for path in *part {
            let text = std::fs::read_to_string(path).expect("a file");
            let (before, globals) = front(path, &text).expect("it parses");
            let names = Names::of(Rc::from(text.as_str()));
            let mut edits: Vec<(usize, usize, String)> = Vec::new();
            for (i, b) in names.binders.iter().enumerate() {
                if !matches!(b.role, Role::Field(_)) {
                    edits.push((b.at.start, b.at.end, format!("zz{i}")));
                }
            }
            for u in &names.uses {
                let UseKind::Path { variable: Some(v) } = u.kind else { continue };
                if u.path.contains('.') && globals.kind(&u.path).is_some() {
                    continue;
                }
                let new = match names.binders[v].role {
                    // A field is in scope in the fields after it, and keeps its name here.
                    Role::Field(_) => continue,
                    _ => format!("zz{v}"),
                };
                edits.push((u.parts[0].start, u.parts[0].end, new));
            }
            edits.sort();
            let mut new = text.clone();
            for (start, end, by) in edits.iter().rev() {
                new.replace_range(*start..*end, by);
            }
            let (after, _) = front(path, &new).unwrap_or_else(|e| panic!("{}: {e}\n{new}", path.display()));
            let (before, after) = (hashes(&before), hashes(&after));
            for (name, hash) in &before {
                assert_eq!(after.get(name), Some(hash), "{}: {name}", path.display());
            }
            // What is no variable is a global.
            for u in names.uses.iter().filter(|u| matches!(u.kind, UseKind::Path { variable: None })) {
                let special = ["Eq", "refl", "Eq.elim"].contains(&&*u.path);
                assert!(special || globals.kind(&u.path).is_some(), "{}: `{}` is unknown", path.display(), u.path);
            }
        }
    });
}

/// Whatever the text is, there are names, and all places are in it.
#[test]
fn places_are_in_the_text_whatever_it_is() {
    let all = programs();
    at_once(&[0, 1, 2, 3], |_, part| {
        let mut r = support::Random::new(*part as u64 + 11);
        for path in all.iter().skip(*part).step_by(4) {
            let start = std::fs::read_to_string(path).expect("a file");
            let mut text = start.clone();
            for step in 0..12 {
                // A piece of it, with mistakes.
                if step % 4 == 0 {
                    let mut ends = [r.below(start.len() + 1), r.below(start.len() + 1)];
                    ends.sort();
                    let ends = ends.map(|e| (0..=e).rev().find(|e| start.is_char_boundary(*e)).unwrap_or(0));
                    text = start[ends[0]..ends[1]].to_string();
                }
                text = support::edit(&text, &mut r).apply(&text);
                let names = Names::of(text.as_str().into());
                let inside = |r: &std::ops::Range<usize>| assert!(text.get(r.clone()).is_some(), "{r:?} in {text}");
                for s in &names.sites {
                    inside(&s.at);
                    inside(&s.whole);
                    names.comment_above(names.items[s.item].span.start);
                    names.signature(s.item);
                }
                for b in &names.binders {
                    inside(&b.at);
                    inside(&b.scope);
                    assert_eq!(text[b.at.clone()], b.name);
                }
                for u in &names.uses {
                    inside(&u.at());
                    assert!(u.parts.windows(2).all(|w| w[0].end < w[1].start));
                }
                for m in &names.matches {
                    inside(&m.value);
                    inside(&m.arms);
                }
                let at = (0..=r.below(text.len() + 1)).rev().find(|e| text.is_char_boundary(*e)).unwrap_or(0);
                names.variables_at(at);
                inside(&(0..vow_lsp::complete::closed(&text, at).len().min(at)));
            }
        }
    });
}
