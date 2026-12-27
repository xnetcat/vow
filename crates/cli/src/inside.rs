//! Diagnostics about a part of a string: they point into the literal that the program gave.

use vow_core::Diag;
use vow_syntax::{Literals, Named};

use crate::render::{bounded, position};

/// A file, as the functions here see it.
#[derive(Clone, Copy)]
pub struct Source<'a> {
    pub path: &'a str,
    pub text: &'a str,
}

/// Moves `d` into the literal that it is about: one in the argument that has this text, or the one behind the name that is the argument.
/// When there is none, as for a string that is computed, `d` points at the argument, and a note shows the line.
pub fn point(d: &mut Diag, sources: &[Source<'_>]) {
    let Some(inside) = d.inside.take() else { return };
    let part = (inside.from, inside.to);
    let of = |file: usize| Some(Literals::new(u32::try_from(file).ok()?, sources.get(file)?.text));
    let argument = inside.argument.and_then(|a| Some((a, of(a.file as usize)?)));
    if let Some((at, own)) = &argument {
        if let Some(found) = own.within(*at, &inside.text, part) {
            d.span = found;
            return;
        }
        if let Some(name) = own.name(*at) {
            // The first file that declares the name, and no other: it can have the same text elsewhere.
            let mut found = own.of_name(&name, Some(*at), &inside.text, part);
            for f in (0..sources.len()).filter(|f| *f != at.file as usize) {
                if !matches!(found, Named::Nothing) {
                    break;
                }
                found = of(f).map_or(Named::Nothing, |o| o.of_name(&name, None, &inside.text, part));
            }
            if let Named::At(found) = found {
                let source = &sources[at.file as usize];
                let p = position(source.text, at.start as usize);
                d.notes.push(format!("used at {}:{}:{}", source.path, p.line, p.col));
                d.span = found;
                return;
            }
        }
        d.span = *at;
    }
    let text = String::from_utf8_lossy(&inside.text);
    let p = position(&text, inside.from);
    let line = vow_core::lines::line(&text, p.line).map_or("", |(_, line)| line);
    d.notes.push(bounded(format!("in line {} of the text, at column {}: {line}", p.line, p.col)));
}
