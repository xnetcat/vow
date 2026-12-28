//! Where a line of a source text ends (docs/LANGUAGE.md 2). The lexer, the messages and the editor count lines with
//! the rule of this module; `vow-recheck` has it a second time.

/// Whether a line ends with the byte at `i`: a line feed, or a carriage return without one behind it, which most editors
/// show as the end of a line. That second one is an error in a source file, but its lines are counted like this, too.
pub fn ends(text: &[u8], i: usize) -> bool {
    match text.get(i) {
        Some(b'\n') => true,
        Some(b'\r') => text.get(i + 1) != Some(&b'\n'),
        _ => false,
    }
}

/// The byte from `i` on that ends the line, or the end of the text. The carriage return of a CR LF is before it.
pub fn end(text: &[u8], i: usize) -> usize {
    (i..text.len()).find(|i| ends(text, *i)).unwrap_or(text.len())
}

/// The line, from 1, that has the byte `at`, and where it starts.
pub fn line_of(text: &str, at: usize) -> (usize, usize) {
    let b = text.as_bytes();
    let at = at.min(b.len());
    // Line feeds are counted many at a time: this is asked for thousands of places in a file.
    let feeds = b[..at].iter().filter(|c| **c == b'\n').count();
    let returns = if b[..at].contains(&b'\r') { (0..at).filter(|i| b[*i] == b'\r' && ends(b, *i)).count() } else { 0 };
    (feeds + returns + 1, (0..at).rfind(|i| ends(b, *i)).map_or(0, |i| i + 1))
}

/// The line and the column, both from 1 and the column in characters, of byte `at`. A place past the end, inside of
/// a character or inside of CR LF is moved back.
pub fn position(text: &str, at: usize) -> (usize, usize) {
    let mut at = at.min(text.len());
    while !text.is_char_boundary(at) {
        at -= 1;
    }
    let (line, start) = line_of(text, at);
    let before = &text[start..at];
    let inside = text[at..].starts_with('\n') && before.ends_with('\r');
    (line, before.chars().count() + usize::from(!inside))
}

/// The line number `n`, from 1, without what ends it, and where it starts.
pub fn line(text: &str, n: usize) -> Option<(usize, &str)> {
    let b = text.as_bytes();
    let start = match n.checked_sub(2) {
        None => (n == 1).then_some(0),
        Some(k) => (0..b.len()).filter(|i| ends(b, *i)).nth(k).map(|i| i + 1),
    }?;
    let line = &text[start..end(b, start)];
    Some((start, line.strip_suffix('\r').unwrap_or(line)))
}

/// Whether `c` makes an editor or a terminal show a text in another order than the compiler reads it, on other lines, or not at
/// all: the controls of the direction of writing, the line and paragraph separators of Unicode, and every control character but
/// a tab and what ends a line. They are errors in a source file.
pub fn hides(c: char) -> bool {
    matches!(c, '\u{2028}'..='\u{202e}' | '\u{2066}'..='\u{2069}') || c.is_control() && !matches!(c, '\t' | '\n' | '\r')
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn lines_end_at_a_line_feed_or_a_lone_carriage_return() {
        let text = "a\nb\r\nc\rd\r\r\ne\n";
        let lines: Vec<_> = (1..).map_while(|n| line(text, n)).collect();
        assert_eq!(lines, [(0, "a"), (2, "b"), (5, "c"), (7, "d"), (9, ""), (11, "e"), (13, "")]);
        assert_eq!(line(text, 0), None);
        for (at, want) in [(0, (1, 1)), (1, (1, 2)), (2, (2, 1)), (3, (2, 2)), (4, (2, 2)), (5, (3, 1)), (7, (4, 1)), (99, (7, 1))] {
            assert_eq!(position(text, at), want, "{at}");
        }
        assert_eq!(position("aé", 2), (1, 2));
    }
}
