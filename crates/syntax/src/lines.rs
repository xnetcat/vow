//! Strings over several lines, `"""`, and raw ones, `r".."` (docs/LANGUAGE.md 2).
//!
//! The lines of a `"""` string stand between two lines of the source, and what the closing quotes
//! are indented by is taken off each of them. So the end is looked for first: it is the first line
//! that starts with the closing quotes. The value of a text `$"""` cannot span lines, so such a
//! line is never inside of one.

use vow_core::{Diag, Span};

use crate::codes;
use crate::lexer::Tok;

const QUOTES: &[u8] = b"\"\"\"";

/// Where the lines of a string stand, as positions in the source.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Lines {
    /// The line feed after the opening quotes.
    open: usize,
    /// The line feed before the line of the closing quotes, which is no part of the string.
    pub end: usize,
    /// Just after the closing quotes.
    pub close: usize,
    /// The closing line starts here, up to its quotes with what is taken off each line.
    indent: (usize, usize),
}

fn pos(i: usize) -> u32 {
    u32::try_from(i).unwrap_or(u32::MAX)
}

/// Whether a string over several lines starts at `i`.
pub(crate) fn starts(bytes: &[u8], i: usize) -> bool {
    bytes.get(i..).is_some_and(|b| b.starts_with(QUOTES))
}

/// The number of `#` between an `r` and the quote at or after `i`, if what is there starts a raw string.
pub(crate) fn hashes(bytes: &[u8], i: usize) -> Option<usize> {
    let n = bytes.get(i..)?.iter().take_while(|b| **b == b'#').count();
    (bytes.get(i + n) == Some(&b'"')).then_some(n)
}

/// The line feed from `i` on, or the end of the source.
fn line_end(bytes: &[u8], i: usize) -> usize {
    i + bytes.get(i..).unwrap_or(&[]).iter().take_while(|b| **b != b'\n').count()
}

/// Just after the string whose text starts at `i`, or the end of the line. `text`: it has values.
fn string_end(line: &[u8], mut i: usize, text: bool) -> usize {
    while let Some(b) = line.get(i) {
        match b {
            b'\\' => i += 2,
            b'"' => return i + 1,
            b'{' if text && line.get(i + 1) == Some(&b'{') => i += 2,
            b'{' if text => i = value_end(line, i + 1),
            _ => i += 1,
        }
    }
    line.len()
}

/// Just after the `}` of the value of a text that starts at `i`, or the end of the line. Quotes and braces in
/// the strings of the value are none of its own.
fn value_end(line: &[u8], mut i: usize) -> usize {
    let mut open = 0usize;
    while let Some(b) = line.get(i) {
        let word = i > 0 && (line[i - 1].is_ascii_alphanumeric() || line[i - 1] == b'_');
        match b {
            b'}' if open == 0 => return i + 1,
            b'}' => open -= 1,
            b'{' => open += 1,
            b'/' if line.get(i + 1) == Some(&b'/') => break,
            b'"' => {
                i = string_end(line, i + 1, i > 0 && line[i - 1] == b'$');
                continue;
            }
            b'\'' => {
                i += if line.get(i + 1) == Some(&b'\\') { 3 } else { 2 };
                i += line.get(i..).unwrap_or(&[]).iter().take_while(|b| **b != b'\'').count();
            }
            b'r' if !word => {
                if let Some(n) = hashes(line, i + 1) {
                    let closer: Vec<u8> = std::iter::once(b'"').chain(std::iter::repeat_n(b'#', n)).collect();
                    let from = i + 1 + closer.len();
                    let end = inline(line.get(from..).unwrap_or(&[]), &closer, (true, false));
                    i = end.map_or(line.len(), |at| from + at + closer.len());
                    continue;
                }
            }
            _ => {}
        }
        i += 1;
    }
    line.len()
}

/// The first closing quotes in the `line`, which are not after a `\` unless `raw`, and not in a value when
/// it is a `text`.
fn inline(line: &[u8], closer: &[u8], (raw, text): (bool, bool)) -> Option<usize> {
    let mut i = 0;
    while i < line.len() {
        if line[i] == b'\\' && !raw {
            i += 2;
        } else if text && line[i] == b'{' {
            i = if line.get(i + 1) == Some(&b'{') { i + 2 } else { value_end(line, i + 1) };
        } else if line[i..].starts_with(closer) {
            return Some(i);
        } else {
            i += 1;
        }
    }
    None
}

impl Lines {
    /// Finds the lines of the string whose opening quotes are from `start` to `after`. `kind` says whether it is
    /// raw and whether it is a text with values. Every problem
    /// is reported; then the result is where the string is taken to end.
    pub fn find(
        file: u32,
        src: &str,
        (start, after): (usize, usize),
        hashes: usize,
        kind: (bool, bool),
        diags: &mut Vec<Diag>,
    ) -> Result<Lines, usize> {
        let bytes = src.as_bytes();
        let closer: Vec<u8> = QUOTES.iter().copied().chain(std::iter::repeat_n(b'#', hashes)).collect();
        let shown = String::from_utf8_lossy(&closer).into_owned();
        let mut bad =
            |from: usize, to: usize, what: String| diags.push(Diag::new(codes::TEXT_LINES, Span::new(file, pos(from), pos(to)), what));
        let open = line_end(bytes, after);
        let first = &bytes[after..open];
        if !first.iter().all(u8::is_ascii_whitespace) {
            bad(
                start,
                after,
                "the text of a `\"\"\"` string starts on the next line: expected a line break after the quotes, found more on the line"
                    .into(),
            );
            // The end that was meant.
            return Err(inline(first, &closer, kind).map_or(open, |i| after + i + closer.len()));
        }
        let mut end = open;
        while end < bytes.len() {
            let line = end + 1;
            let next = line_end(bytes, line);
            let text = bytes.get(line..next).unwrap_or(&[]);
            let indent = text.iter().take_while(|b| matches!(b, b' ' | b'\t')).count();
            match inline(text, &closer, kind) {
                Some(i) if i == indent => {
                    return Ok(Lines { open, end, close: line + i + closer.len(), indent: (line, line + indent) });
                }
                Some(i) => {
                    let at = line + i;
                    bad(at, at + closer.len(), format!("the closing `{shown}` stands on a line of its own: expected a line break before it, found it at the end of a line"));
                    return Err(at + closer.len());
                }
                None => end = next,
            }
        }
        diags.push(Diag::new(
            codes::UNTERMINATED_STRING,
            Span::new(file, pos(start), pos(bytes.len())),
            format!("unterminated string literal: expected a closing `{shown}` on a line of its own, found end of file"),
        ));
        Err(bytes.len())
    }

    /// The first byte of the text, after the indentation of its first line.
    pub fn first(&self, file: u32, src: &str, diags: &mut Vec<Diag>) -> (usize, bool) {
        self.after(file, src, self.open, diags)
    }

    /// The first byte of the line after the line feed at `at` that belongs to the string, and
    /// whether the line is indented as it must be; if not, that is reported. The end of the string if there is
    /// no such line.
    pub fn after(&self, file: u32, src: &str, at: usize, diags: &mut Vec<Diag>) -> (usize, bool) {
        if at >= self.end {
            return (self.end, true);
        }
        let bytes = src.as_bytes();
        let line = at + 1;
        let next = line_end(bytes, line);
        let text = &bytes[line..next];
        let indent = &bytes[self.indent.0..self.indent.1];
        if text.starts_with(indent) {
            return (line + indent.len(), true);
        }
        let own = text.iter().take_while(|b| b.is_ascii_whitespace()).count();
        if own == text.len() {
            return (if text.ends_with(b"\r") { next - 1 } else { next }, true);
        }
        let shown = |b: &[u8]| match (b.iter().filter(|b| **b == b' ').count(), b.contains(&b'\t')) {
            (n, false) => format!("{n} spaces"),
            (0, true) => format!("{} tabs", b.len()),
            _ => "tabs and spaces".to_string(),
        };
        diags.push(
            Diag::new(
                codes::TEXT_LINES,
                Span::new(file, pos(line), pos(line + own + 1)),
                format!(
                    "a line of a `\"\"\"` string is indented less than its closing quotes: expected {}, found {}",
                    shown(indent),
                    shown(&text[..own])
                ),
            )
            .note("the indentation of the closing quotes is taken off each line"),
        );
        (line + own, false)
    }

    /// If a line ends at `i`, the place of its line feed.
    pub fn line_feed(&self, bytes: &[u8], i: usize) -> Option<usize> {
        match bytes.get(i) {
            Some(b'\n') => Some(i),
            Some(b'\r') if bytes.get(i + 1) == Some(&b'\n') => Some(i + 1),
            _ => None,
        }
    }
}

/// The raw string at `start`, `r`, `hashes` times `#` and a quote, and the position after it. `places` gets where its bytes stand, as
/// `lexer::places` gives them.
pub(crate) fn raw(
    file: u32,
    src: &str,
    start: usize,
    hashes: usize,
    mut places: Option<&mut Vec<(usize, usize)>>,
    diags: &mut Vec<Diag>,
) -> (Tok, usize) {
    let mut goes_on = |len: usize, at: usize| {
        if let Some(places) = &mut places {
            places.push((len, at));
        }
    };
    let bytes = src.as_bytes();
    let quote = start + 1 + hashes;
    let mut out = Vec::new();
    if starts(bytes, quote) {
        let lines = match Lines::find(file, src, (start, quote + QUOTES.len()), hashes, (true, false), diags) {
            Ok(l) => l,
            Err(end) => return (Tok::Error, end),
        };
        let (mut i, mut ok) = lines.first(file, src, diags);
        while i < lines.end {
            goes_on(out.len(), i);
            if let Some(at) = lines.line_feed(bytes, i) {
                if at >= lines.end {
                    break;
                }
                out.push(b'\n');
                let (next, good) = lines.after(file, src, at, diags);
                (i, ok) = (next, ok && good);
            } else {
                out.push(bytes[i]);
                i += 1;
            }
        }
        goes_on(out.len(), i);
        return (if ok { Tok::Str(out) } else { Tok::Error }, lines.close);
    }
    let closer: Vec<u8> = std::iter::once(b'"').chain(std::iter::repeat_n(b'#', hashes)).collect();
    let line = line_end(bytes, quote);
    match inline(&bytes[quote + 1..line], &closer, (true, false)) {
        Some(n) => {
            let end = quote + 1 + n;
            goes_on(0, quote + 1);
            (Tok::Str(bytes[quote + 1..end].to_vec()), end + closer.len())
        }
        None => {
            let shown = String::from_utf8_lossy(&closer).into_owned();
            let (code, what) = if line == bytes.len() {
                (codes::UNTERMINATED_STRING, format!("unterminated string literal: expected a closing `{shown}`, found end of file"))
            } else {
                (
                    codes::NEWLINE_IN_STRING,
                    format!("line break in string literal: expected a closing `{shown}` on the same line, found a line break (a string over several lines starts with `r\"\"\"`)"),
                )
            };
            diags.push(Diag::new(code, Span::new(file, pos(start), pos(line)), what));
            (Tok::Error, line)
        }
    }
}
