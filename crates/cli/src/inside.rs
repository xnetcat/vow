//! Diagnostics about a part of a string: they point into the literal that the program gave.

use vow_core::Diag;

use crate::render::{bounded, position};

/// A file, as the functions here see it.
#[derive(Clone, Copy)]
pub struct Source<'a> {
    pub path: &'a str,
    pub text: &'a str,
}

/// Moves `d` into the literal of the string that it is about. It looks in the file of `d` first, where the last one before the end of
/// what `d` points at is taken, and then in the others. When there is none, as for a string that is computed, a note shows the line.
pub fn point(d: &mut Diag, sources: &[Source<'_>]) {
    let Some(inside) = d.inside.take() else { return };
    let own = d.span.file as usize;
    let part = (inside.from, inside.to);
    let look = |file: usize| {
        let near = if file == own { d.span.end as usize } else { usize::MAX };
        vow_syntax::place_in_literal(u32::try_from(file).ok()?, sources.get(file)?.text, &inside.text, part, near)
    };
    let others = (0..sources.len()).filter(|f| *f != own);
    let Some(at) = look(own).or_else(|| others.into_iter().find_map(look)) else {
        let text = String::from_utf8_lossy(&inside.text);
        let p = position(&text, inside.from);
        let line = text.lines().nth(p.line - 1).unwrap_or("");
        d.notes.push(bounded(format!("in line {} of the text, at column {}: {line}", p.line, p.col)));
        return;
    };
    if at.file != d.span.file || at.end < d.span.start {
        if let Some(source) = sources.get(own) {
            let p = position(source.text, d.span.start as usize);
            d.notes.push(format!("used at {}:{}:{}", source.path, p.line, p.col));
        }
    }
    d.span = at;
}
