//! Changes to the text that fix a diagnostic for certain.

use std::cmp::Reverse;
use std::collections::HashMap;
use std::ops::Range;
use std::path::Path;

use vow_syntax::comments::keeps_comments;
use vow_syntax::{codes, Tok};

use crate::complete::constructors;
use crate::names::{Match, Names};
use crate::outline::{self, range};
use crate::program::View;
use crate::session::{Session, Stop, Stopped};

/// Pieces of a text and what replaces them, in the order of the text.
pub type Edits = Vec<(Range<usize>, String)>;

/// `edits` as one change of one text: in the order of the text, and none overlaps another, as the protocol of the editors wants it. What
/// another one takes away needs no change of its own. Of two removals that overlap one is made, and of two other changes the
/// first in the text: whoever asks looks at what comes out.
pub fn merged(edits: &[(Range<usize>, String)]) -> Edits {
    // Whatever holds a piece comes before it. There can be very many: the fix of each unused declaration takes away all that use it.
    let mut all: Vec<&(Range<usize>, String)> = edits.iter().collect();
    all.sort_by_key(|(r, _)| (r.start, Reverse(r.end)));
    // Where the pieces before this one end at the latest, and those of them that begin before `at`.
    let (mut far, mut at, mut around) = (0, 0, 0);
    let mut sorted: Vec<&(Range<usize>, String)> = Vec::new();
    for same in all.chunk_by(|(x, _), (y, _)| x == y) {
        let r = &same[0].0;
        if r.start != at {
            (at, around) = (r.start, far);
        }
        // What is put in at the edge of a piece is not in it.
        let held = if r.is_empty() { r.end < around } else { r.end <= far };
        if !held {
            sorted.extend(same);
        }
        far = far.max(r.end);
    }
    sorted.sort_by_key(|(r, _)| (r.start, r.end));
    let mut out = Edits::new();
    for (r, new) in sorted.into_iter().cloned() {
        match out.last_mut() {
            Some((last, by)) if r.start < last.end => {
                if new.is_empty() && by.is_empty() {
                    last.end = last.end.max(r.end);
                }
            }
            _ => out.push((r, new)),
        }
    }
    out
}

/// `text` with the changes, as [`merged`] makes one of them.
pub fn apply(text: &str, edits: &[(Range<usize>, String)]) -> String {
    let (mut out, mut done) = (String::with_capacity(text.len()), 0);
    for (r, new) in merged(edits) {
        out.push_str(text.get(done..r.start).unwrap_or_default());
        out.push_str(&new);
        done = r.end;
    }
    out.push_str(text.get(done..).unwrap_or_default());
    out
}

/// A change that fixes a diagnostic.
pub struct Action {
    pub title: String,
    /// The diagnostic, by its index in the analysis.
    pub diag: usize,
    pub edits: Edits,
}

impl Session {
    /// The changes that are certain to fix a diagnostic of the open file `path` in `at`.
    pub fn actions(&mut self, path: &Path, at: Range<usize>, stop: Stop) -> Result<Vec<Action>, Stopped> {
        let analysis = self.engine.complete(path, stop).ok_or(Stopped)?;
        let Some(view) = self.view(path) else { return Ok(Vec::new()) };
        let (own, names) = (view.root().file, view.root().names.clone());
        let mut out: Vec<Action> = Vec::new();
        for (i, d) in analysis.diags.iter().enumerate() {
            let place = d.span.start as usize..d.span.end as usize;
            if d.span.file != own || place.end < at.start || at.end < place.start {
                continue;
            }
            let action = if d.code == vow_kernel::codes::E_MISSING_ARM {
                let found = names.matches.iter().find(|m| m.head.start == place.start);
                match found {
                    Some(m) => self.missing_arms(path, &view, m, stop)?,
                    None => None,
                }
            } else if [codes::UNKNOWN_NAME, codes::NOT_VISIBLE, codes::DERIVE_FUNCTION].contains(&d.code) {
                let told = d.notes.iter().find_map(|n| Some(n.split_once("add `import \"")?.1.split_once('"')?.0.to_string()));
                let import = match told {
                    Some(i) => Some(i),
                    // The place is a field, and not the name in question.
                    None if d.code == codes::DERIVE_FUNCTION => None,
                    None => self.import_of(path, &names.text[place.clone()], stop)?,
                };
                import.map(|i| (format!("Import {i}"), vec![new_import(&names, &i)]))
            } else if [codes::PATTERN_PATH, codes::EMPTY_ARGS, codes::ZERO_PARAM_CALL].contains(&d.code) {
                respelled(&d.message, &names.text[place.clone()]).map(|new| (format!("Write `{new}`"), vec![(place, new.to_string())]))
            } else {
                None
            };
            let kept = |edits: &Edits| keeps_comments(&names.text, &apply(&names.text, edits), &[]);
            if let Some((title, edits)) = action.filter(|(_, edits)| kept(edits)) {
                if out.iter().all(|a| a.edits != edits) {
                    out.push(Action { title, diag: i, edits });
                }
            }
        }
        Ok(out)
    }

    /// The arms that `m` lacks, each with a hole.
    fn missing_arms(&mut self, path: &Path, view: &View, m: &Match, stop: Stop) -> Result<Option<(String, Edits)>, Stopped> {
        let look = self.look(path, m.value.clone(), stop)?;
        let Some(data) = look.and_then(|l| l.types.last().and_then(|t| t.data.clone())) else { return Ok(None) };
        let missing = constructors(view, &data).into_iter().filter(|(name, _)| !m.covered.contains(name));
        let missing: Vec<String> = missing.map(|(_, c)| format!("{} => ?", c.label)).collect();
        // What is missing can also be the constructor of a field.
        if missing.is_empty() || m.covered.iter().any(|c| c == "_") {
            return Ok(None);
        }
        let title = if missing.len() == 1 { "Add the missing arm" } else { "Add the missing arms" };
        let text = &*view.root().names.text;
        let edits = if m.arms.is_empty() {
            vec![(m.arms.clone(), format!(" else {{ {} }}", missing.join(", ")))]
        } else {
            let inside = &text[m.arms.start + 1..m.arms.end - 1];
            let tokens = vow_syntax::tokens(inside);
            let last = tokens.iter().rev().find(|t| t.tok != Tok::Eof);
            let end = m.arms.start + 1 + last.map_or(0, |t| range(t).end);
            let comma = if last.is_none_or(|t| t.tok == Tok::Comma) { "" } else { "," };
            let indent = |at: usize| {
                let line = &text[text[..at].rfind('\n').map_or(0, |i| i + 1)..];
                &line[..line.len() - line.trim_start_matches([' ', '\t']).len()]
            };
            if inside.contains('\n') || last.is_none() {
                let own = match tokens.first().filter(|t| t.tok != Tok::Eof) {
                    Some(t) => indent(m.arms.start + 1 + range(t).start).to_string(),
                    None => format!("{}  ", indent(m.arms.start)),
                };
                let arms: String = missing.iter().map(|a| format!("\n{own}{a},")).collect();
                let close = if text[end..m.arms.end].contains('\n') { String::new() } else { format!("\n{}", indent(m.arms.start)) };
                match behind_comment(text, end) {
                    at if at == end => vec![(end..end, format!("{comma}{arms}{close}"))],
                    at if comma.is_empty() => vec![(at..at, format!("{arms}{close}"))],
                    at => vec![(end..end, comma.to_string()), (at..at, format!("{arms}{close}"))],
                }
            } else {
                vec![(end..end, format!("{comma} {}", missing.join(", ")))]
            }
        };
        Ok(Some((title.to_string(), edits)))
    }

    /// How the file `path` imports the only other file of the workspace that declares `name`.
    fn import_of(&mut self, path: &Path, name: &str, stop: Stop) -> Result<Option<String>, Stopped> {
        let mut found = None;
        let last = name.rsplit('.').next().unwrap_or(name);
        for file in self.workspace() {
            if stop() {
                return Err(Stopped);
            }
            let Some(text) = self.text(&file).filter(|t| file != path && t.contains(last)) else { continue };
            if outline::names(&text).iter().all(|n| n != name) {
                continue;
            }
            // Two of them, or one that imports this file, are no certain answer; nor is one of
            // another package.
            let loaded = self.engine.read(&file.to_string_lossy(), &text, &HashMap::new());
            let circle = loaded.files.iter().any(|f| self.engine.path(f.file) == Some(path));
            if found.is_some() || circle || package(&file) != package(path) {
                return Ok(None);
            }
            found = Some(file);
        }
        Ok(found.and_then(|f| relative(path.parent()?, &f)))
    }
}

/// The directory of the package that `file` belongs to.
fn package(file: &Path) -> Option<&Path> {
    file.ancestors().skip(1).find(|d| d.join("vow.pkg").is_file())
}

/// The path from `dir` to `file` with `/` between its parts.
fn relative(dir: &Path, file: &Path) -> Option<String> {
    let (mut a, mut b) = (dir.components().peekable(), file.components().peekable());
    while a.peek().is_some() && a.peek() == b.peek() {
        a.next();
        b.next();
    }
    let up = a.map(|_| Some(".."));
    let parts: Option<Vec<&str>> = up.chain(b.map(|c| c.as_os_str().to_str())).collect();
    Some(parts?.join("/"))
}

/// The correct spelling, when `message` says `` expected `A`, found `B` `` and `found` is `B`.
fn respelled<'m>(message: &'m str, found: &str) -> Option<&'m str> {
    let rest = message.split_once("expected `")?.1;
    let (new, rest) = rest.split_once('`')?;
    let old = rest.strip_prefix(", found `")?.strip_suffix('`')?;
    (old == found).then_some(new)
}

/// Where the comment ends that stands behind `at` on its line, or `at`: it is about what is before it.
fn behind_comment(text: &str, at: usize) -> usize {
    let line = &text[at..text[at..].find('\n').map_or(text.len(), |i| at + i)];
    if line.trim_start().starts_with("//") {
        at + line.trim_end().len()
    } else {
        at
    }
}

/// The change that adds `import`: after the other imports, or before the first declaration.
fn new_import(names: &Names, import: &str) -> (Range<usize>, String) {
    let text = &*names.text;
    let newline = if text.contains("\r\n") { "\r\n" } else { "\n" };
    let line = format!("import \"{import}\";");
    if let Some((_, last)) = names.imports.last() {
        let end = names.tokens.iter().find(|t| range(t).start >= last.end && t.tok == Tok::Semi).map_or(last.end, |t| range(t).end);
        let end = behind_comment(text, end);
        return (end..end, format!("{newline}{line}"));
    }
    let Some(first) = names.items.first() else { return (0..0, format!("{line}{newline}")) };
    // Above the comment of the declaration, and below that of the file.
    let mut at = text[..first.span.start].rfind('\n').map_or(0, |i| i + 1);
    while let Some(before) = text[..at].strip_suffix('\n') {
        let start = before.rfind('\n').map_or(0, |i| i + 1);
        if !before[start..].trim_start().starts_with("//") {
            break;
        }
        at = start;
    }
    (at..at, format!("{line}{newline}{newline}"))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// What `merged` says of which pieces are left, looked up for each pair.
    fn by_pairs(edits: &[(Range<usize>, String)]) -> Edits {
        let within = |x: &Range<usize>, y: &Range<usize>| {
            let edge = x.is_empty() && (x.start == y.start || x.end == y.end);
            y.start <= x.start && x.end <= y.end && x != y && !edge
        };
        let mut left: Edits = edits.iter().filter(|(x, _)| !edits.iter().any(|(y, _)| within(x, y))).cloned().collect();
        left.sort_by_key(|(r, _)| (r.start, r.end));
        let mut out = Edits::new();
        for (r, new) in left {
            match out.last_mut() {
                Some((last, by)) if r.start < last.end => {
                    if new.is_empty() && by.is_empty() {
                        last.end = last.end.max(r.end);
                    }
                }
                _ => out.push((r, new)),
            }
        }
        out
    }

    #[test]
    fn merged_leaves_out_what_another_takes_away() {
        let mut seed = 7u64;
        let mut next = |n: u64| {
            seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            (seed >> 33) % n
        };
        for _ in 0..200_000 {
            let edits: Edits = (0..next(7))
                .map(|_| {
                    let (start, len) = (next(8) as usize, next(5) as usize);
                    (start..start + len, ["", "", "a", "b"][next(4) as usize].to_string())
                })
                .collect();
            assert_eq!(merged(&edits), by_pairs(&edits), "{edits:?}");
        }
    }

    /// A chain of 1,000 unused functions: the fix of each takes away all behind it. Compared in pairs, they take minutes.
    #[test]
    fn merged_of_very_many() {
        let edits: Edits = (0..1000).flat_map(|i| (i..1000).map(|k| (10 * k..10 * k + 9, String::new()))).collect();
        assert_eq!(merged(&edits), (0..1000).map(|k| (10 * k..10 * k + 9, String::new())).collect::<Edits>());
    }
}
