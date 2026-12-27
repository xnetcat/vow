//! Diagnostics as text (`FILE:LINE:COL: error[CODE]: message`, the source line with a
//! caret range, then the notes) and as JSON.
//!
//! Every diagnostic is shown by this module, so this is where its size is bounded: a
//! message or a note may quote a term or a literal of any size, and a source line may have
//! any length. Texts are cut by [`bounded`] and source lines by [`excerpt`].

use vow_core::shown::{conditions, visible, visible_name};
use vow_core::Diag;

use crate::json::Json;
use crate::Source;

/// The longest message or note shown, in characters.
pub const MAX_TEXT: usize = 2000;
/// The longest part of a source line shown, in characters.
pub const MAX_LINE: usize = 200;

/// `text`, cut after [`MAX_TEXT`] characters with a note of its full length.
pub fn bounded(text: String) -> String {
    match text.char_indices().nth(MAX_TEXT) {
        Some((cut, _)) => format!("{}... ({} characters in all)", &text[..cut], text.chars().count()),
        None => text,
    }
}

/// The part of `line` to show for the columns `first..last` (1-based), and the same columns
/// in it. A line over [`MAX_LINE`] characters is cut to that many, starting a little before
/// `first`, with `...` where something is left out and its full length at the end.
fn excerpt(line: &str, first: usize, last: usize) -> (String, usize, usize) {
    const BEFORE: usize = 40;
    let width = line.chars().count();
    if width <= MAX_LINE {
        return (line.to_string(), first, last);
    }
    let skip = first.saturating_sub(BEFORE + 1).min(width - MAX_LINE);
    let shown: String = line.chars().skip(skip).take(MAX_LINE).collect();
    let lead = if skip > 0 { "..." } else { "" };
    let trail = if skip + MAX_LINE < width { "..." } else { "" };
    let col = |c: usize| c.clamp(skip + 1, skip + MAX_LINE + 1) - skip + lead.len();
    (format!("{lead}{shown}{trail} (a line of {width} characters)"), col(first), col(last))
}

/// A resolved position: 1-based line and column (in characters).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Pos {
    pub line: usize,
    pub col: usize,
}

/// The line and column of byte offset `at` in `text`. Offsets past the end, or inside a
/// UTF-8 sequence, are clamped.
pub fn position(text: &str, at: usize) -> Pos {
    let mut at = at.min(text.len());
    while !text.is_char_boundary(at) {
        at -= 1;
    }
    let before = &text[..at];
    let line = before.matches('\n').count() + 1;
    let start = before.rfind('\n').map_or(0, |i| i + 1);
    let col = text[start..at].chars().count() + 1;
    Pos { line, col }
}

/// Where a diagnostic points: file path, start and end positions, if the span is known.
pub fn locate<'a>(d: &Diag, sources: &'a [Source], fallback: &'a str) -> (&'a str, Option<(Pos, Pos)>) {
    match sources.get(d.span.file as usize) {
        Some(src) => {
            let start = position(&src.text, d.span.start as usize);
            let end = position(&src.text, (d.span.end.max(d.span.start)) as usize);
            (&src.path, Some((start, end)))
        }
        None => (fallback, None),
    }
}

/// The notes of `d` as shown. The ownership checker (`E25xx`) names related places, such
/// as where a variable was first consumed, by byte range (`217..218`) in the file of the
/// diagnostic, because it does not see the source text; each such range is shown as
/// the `LINE:COL` where it starts. Each note is [`bounded`].
pub fn notes(d: &Diag, sources: &[Source]) -> Vec<String> {
    notes_in(d, sources.get(d.span.file as usize).map(|s| s.text.as_str()))
}

/// [`notes`], with the text of the file that `d` points into.
pub fn notes_in(d: &Diag, text: Option<&str>) -> Vec<String> {
    notes_with(d, text, |n| n)
}

/// [`notes_in`], each changed by `change` before it is cut.
fn notes_with(d: &Diag, text: Option<&str>, change: impl Fn(String) -> String) -> Vec<String> {
    let text = text.filter(|_| d.code.starts_with("E25"));
    let place = |n: &String| text.map_or_else(|| n.clone(), |text| ranges_to_positions(n, text));
    d.notes.iter().map(|n| bounded(change(place(n)))).collect()
}

/// The message and the notes of `d` for people: with conditions in place of the equations that
/// they stand for ([`conditions`]). `text` is that of the file that `d` points into.
pub fn readable(d: &Diag, text: Option<&str>) -> (String, Vec<String>) {
    (bounded(conditions(&d.message)), notes_with(d, text, |n| conditions(&n)))
}

/// Replaces every `START..END` (two decimal numbers, not part of a longer word) with the
/// line and column of `START` in `text`.
fn ranges_to_positions(note: &str, text: &str) -> String {
    let b = note.as_bytes();
    let word = |i: usize| b.get(i).is_some_and(|c| c.is_ascii_alphanumeric() || *c == b'_' || *c == b'.');
    let digits = |from: usize| (from..b.len()).take_while(|&i| b[i].is_ascii_digit()).count();
    let mut out = String::new();
    let mut i = 0;
    while i < b.len() {
        let n1 = if i == 0 || !word(i - 1) { digits(i) } else { 0 };
        let dots = i + n1;
        if n1 > 0 && b.get(dots) == Some(&b'.') && b.get(dots + 1) == Some(&b'.') {
            let n2 = digits(dots + 2);
            let end = dots + 2 + n2;
            if n2 > 0 && !word(end) {
                if let Ok(start) = note[i..dots].parse::<usize>() {
                    let p = position(text, start);
                    out.push_str(&format!("{}:{}", p.line, p.col));
                    i = end;
                    continue;
                }
            }
        }
        let len = note[i..].chars().next().map_or(1, char::len_utf8);
        out.push_str(&note[i..i + len]);
        i += len;
    }
    out
}

/// The human-readable form of one diagnostic, ending with a newline. Unlike [`json`] it shows
/// `Eq(Bool, e, true)` as `e` and `Eq(Bool, e, false)` as `not e`.
pub fn human(d: &Diag, sources: &[Source], fallback: &str) -> String {
    labelled("error", d, sources, fallback)
}

/// [`human`], with another word in the place of `error`.
pub fn labelled(word: &str, d: &Diag, sources: &[Source], fallback: &str) -> String {
    let (path, pos) = locate(d, sources, fallback);
    let path = visible_name(path);
    let (message, notes) = readable(d, sources.get(d.span.file as usize).map(|s| s.text.as_str()));
    let mut out = String::new();
    match pos {
        Some((start, end)) => {
            out.push_str(&format!("{path}:{}:{}: {word}[{}]: {}\n", start.line, start.col, d.code, message));
            let text = &sources[d.span.file as usize].text;
            if let Some(line) = text.lines().nth(start.line - 1) {
                let line = &*visible(line.trim_end_matches('\r'));
                let width = line.chars().count();
                let first = start.col.min(width + 1);
                let last = if end.line == start.line { end.col.max(first + 1) } else { width + 1 };
                let (line, first, last) = excerpt(line, first, last);
                let carets = last.saturating_sub(first).max(1);
                let gutter = format!("{}", start.line);
                out.push_str(&format!("{} |\n", " ".repeat(gutter.len())));
                out.push_str(&format!("{gutter} | {line}\n"));
                out.push_str(&format!("{} | {}{}\n", " ".repeat(gutter.len()), " ".repeat(first - 1), "^".repeat(carets)));
            }
        }
        None => out.push_str(&format!("{path}: {word}[{}]: {}\n", d.code, message)),
    }
    for n in notes {
        out.push_str(&format!("  = {n}\n"));
    }
    out
}

/// The JSON object for one diagnostic.
pub fn json(d: &Diag, sources: &[Source], fallback: &str) -> Json {
    let (path, pos) = locate(d, sources, fallback);
    let (start, end) = pos.unwrap_or((Pos { line: 1, col: 1 }, Pos { line: 1, col: 1 }));
    let num = |n: usize| Json::Num(i64::try_from(n).unwrap_or(i64::MAX));
    Json::Obj(vec![
        ("code", Json::str(d.code)),
        ("message", Json::str(bounded(d.message.clone()))),
        ("file", Json::str(path)),
        ("line", num(start.line)),
        ("col", num(start.col)),
        ("end_line", num(end.line)),
        ("end_col", num(end.col)),
        ("notes", Json::Arr(notes(d, sources).into_iter().map(Json::str).collect())),
    ])
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn ownership_notes_show_byte_ranges_as_positions() {
        let text = "proc f() -> i64 {\n  let s = 1;\n  s\n}\n";
        assert_eq!(ranges_to_positions("first consumed here: 24..25", text), "first consumed here: 2:7");
        assert_eq!(ranges_to_positions("arm `true` (20..30) consumes it here: 0..1", text), "arm `true` (2:3) consumes it here: 1:1");
        // Not a range: part of a word, one number only, or a third dot.
        for keep in ["x1..2", "0..x", "3..", "a 1..2.5", "1...2", "v1.0..2"] {
            assert_eq!(ranges_to_positions(keep, text), keep);
        }
        let d = Diag::new("E2501", vow_core::Span { file: 0, start: 0, end: 1 }, "m").note("first consumed here: 24..25");
        let sources = [Source { path: "p.vow".into(), text: text.into() }];
        assert_eq!(notes(&d, &sources), vec!["first consumed here: 2:7".to_string()]);
        // Other diagnostics keep their notes as they are.
        let k = Diag::new("E2002", vow_core::Span { file: 0, start: 0, end: 1 }, "m").note("expected: 0..255");
        assert_eq!(notes(&k, &sources), vec!["expected: 0..255".to_string()]);
    }

    #[test]
    fn long_lines_and_texts_are_cut() {
        // A literal far longer than what is shown, after and before other code.
        let big = "ç".repeat(1_000_000);
        let text = format!("let s = \"{big}\"; tail\n");
        let sources = [Source { path: "p.vow".into(), text: text.clone() }];
        let at = |a: usize, b: usize| vow_core::Span { file: 0, start: a as u32, end: b as u32 };
        let close = text.find("; tail").unwrap();
        let d = Diag::new("E3012", at(8, close), format!("m {big}")).note(format!("actual: {big}"));
        let shown = human(&d, &sources, "p.vow");
        assert!(shown.chars().count() < 5_500, "{}", shown.len());
        assert!(shown.contains("... (1000002 characters in all)") && shown.contains("... (1000008 characters in all)"));
        assert!(shown.contains("... (a line of 1000016 characters)\n"), "{shown}");
        let js = json(&d, &sources, "p.vow").encode();
        assert!(js.chars().count() < 5_500);
        assert!(js.contains(r#""end_col":1000011"#), "positions are exact: {}", &js[js.len() - 200..]);

        // The caret stays under the text it points at when the start of the line is cut.
        let d = Diag::new("E1001", at(close + 2, close + 6), "m");
        let shown = human(&d, &sources, "p.vow");
        let lines: Vec<Vec<char>> = shown.lines().map(|l| l.chars().collect()).collect();
        let caret = lines[3].iter().position(|c| *c == '^').unwrap();
        assert_eq!(lines[2][caret..caret + 4], ['t', 'a', 'i', 'l'], "{shown}");
        assert_eq!(lines[3].iter().filter(|c| **c == '^').count(), 4);
        assert!(lines[2].iter().collect::<String>().starts_with("1 | ...ç"));

        // Nothing changes at the limit.
        let full = "x".repeat(MAX_TEXT);
        assert_eq!(bounded(full.clone()), full);
        assert_eq!(excerpt(&full[..MAX_LINE], 3, 5), (full[..MAX_LINE].to_string(), 3, 5));
        // Every column of a long line maps inside what is shown, or just past it.
        let line = "y".repeat(500);
        for first in 1..=501 {
            let (s, a, b) = excerpt(&line, first, 502);
            assert!(1 <= a && a <= b && b <= s.chars().count() + 1, "{first} {a} {b}");
        }
    }

    #[test]
    fn positions_count_characters() {
        let t = "ab\nçd\n";
        assert_eq!(position(t, 0), Pos { line: 1, col: 1 });
        assert_eq!(position(t, 3), Pos { line: 2, col: 1 });
        assert_eq!(position(t, 5), Pos { line: 2, col: 2 });
        // Inside the two-byte `ç`, and past the end.
        assert_eq!(position(t, 4), Pos { line: 2, col: 1 });
        assert_eq!(position(t, 99), Pos { line: 3, col: 1 });
    }
}
