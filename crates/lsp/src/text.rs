//! Texts and positions in them. The compiler counts bytes; an editor counts lines and, in a
//! line, the units of an encoding; `vow check` counts lines and characters.

/// The unit of a character position, which client and server agree on at the start.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Encoding {
    Utf8,
    Utf16,
    Utf32,
}

impl Encoding {
    pub fn name(self) -> &'static str {
        match self {
            Encoding::Utf8 => "utf-8",
            Encoding::Utf16 => "utf-16",
            Encoding::Utf32 => "utf-32",
        }
    }

    fn units(self, c: char) -> usize {
        match self {
            Encoding::Utf8 => c.len_utf8(),
            Encoding::Utf16 => c.len_utf16(),
            Encoding::Utf32 => 1,
        }
    }
}

/// A position as an editor counts it: line and unit in the line, both from 0.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Place {
    pub line: usize,
    pub unit: usize,
}

/// Where the lines of a text start. The protocol ends a line at `\n`, `\r\n` or `\r`.
pub struct Lines {
    starts: Vec<usize>,
    /// Whether each line has only characters of one byte, which are one unit in every encoding.
    /// Counting the others for each place of a long line takes time.
    plain: Vec<bool>,
}

impl Lines {
    pub fn new(text: &str) -> Lines {
        let b = text.as_bytes();
        let mut starts = vec![0];
        for (i, c) in b.iter().enumerate() {
            if *c == b'\n' || (*c == b'\r' && b.get(i + 1) != Some(&b'\n')) {
                starts.push(i + 1);
            }
        }
        let ends = starts.iter().skip(1).copied().chain([text.len()]);
        let plain = starts.iter().zip(ends).map(|(s, e)| b[*s..e].is_ascii()).collect();
        Lines { starts, plain }
    }

    /// The bytes of `line` without what ends it.
    fn line(&self, text: &str, line: usize) -> std::ops::Range<usize> {
        let start = self.starts[line];
        let end = self.starts.get(line + 1).copied().unwrap_or(text.len());
        start..start + text[start..end].trim_end_matches(['\r', '\n']).len()
    }

    /// The place of byte `at`. One past the end, inside a character or inside `\r\n` is
    /// moved back.
    pub fn place(&self, text: &str, at: usize, encoding: Encoding) -> Place {
        let mut at = at.min(text.len());
        while !text.is_char_boundary(at) {
            at -= 1;
        }
        let line = self.starts.partition_point(|s| *s <= at) - 1;
        let range = self.line(text, line);
        let before = &text[range.start..at.min(range.end)];
        let unit = if self.plain[line] { before.len() } else { before.chars().map(|c| encoding.units(c)).sum() };
        Place { line, unit }
    }

    /// The byte at `place`. As the protocol wants it, a unit past the end of the line means
    /// its end, and a line past the last one the end of the text.
    pub fn offset(&self, text: &str, place: Place, encoding: Encoding) -> usize {
        if place.line >= self.starts.len() {
            return text.len();
        }
        let range = self.line(text, place.line);
        if self.plain[place.line] {
            return range.start + place.unit.min(range.len());
        }
        let mut units = 0;
        for (i, c) in text[range.clone()].char_indices() {
            units += encoding.units(c);
            if units > place.unit {
                return range.start + i;
            }
        }
        range.end
    }
}

/// The byte at `line` and `col`, both from 1 and counted as `vow check` prints them: lines end at
/// `\n`, columns are characters. `None` when the text has no such line, or the line no such
/// column (one past its end is there).
pub fn offset_of(text: &str, line: usize, col: usize) -> Option<usize> {
    let mut start = 0;
    for _ in 1..line {
        start += text[start..].find('\n')? + 1;
    }
    let len = text[start..].find('\n').unwrap_or(text.len() - start);
    let line_text = &text[start..start + len];
    let ends = line_text.char_indices().map(|(i, _)| i).chain([len]);
    ends.into_iter().nth(col.checked_sub(1)?).map(|i| start + i)
}

/// Line and column of byte `at`, as `vow check` prints them.
pub fn line_and_column(text: &str, at: usize) -> (usize, usize) {
    let mut at = at.min(text.len());
    while !text.is_char_boundary(at) {
        at -= 1;
    }
    let start = text[..at].rfind('\n').map_or(0, |i| i + 1);
    (text[..at].matches('\n').count() + 1, text[start..at].chars().count() + 1)
}

#[cfg(test)]
mod tests {
    use super::*;

    const TEXT: &str = "a😀b\r\nçd\n\rx\n";

    #[test]
    fn places_and_offsets_agree() {
        let lines = Lines::new(TEXT);
        // `a😀b`, `çd`, an empty line that `\r` ends, `x`, and what follows the last `\n`.
        assert_eq!(lines.starts, [0, 8, 12, 13, 15]);
        let place = |at, e| {
            let p = lines.place(TEXT, at, e);
            (p.line, p.unit)
        };
        assert_eq!(place(5, Encoding::Utf16), (0, 3));
        assert_eq!(place(5, Encoding::Utf8), (0, 5));
        assert_eq!(place(5, Encoding::Utf32), (0, 2));
        // Inside the smile, inside `\r\n`, and past the end.
        assert_eq!(place(3, Encoding::Utf16), (0, 1));
        assert_eq!(place(7, Encoding::Utf16), (0, 4));
        assert_eq!(place(99, Encoding::Utf16), (4, 0));
        for e in [Encoding::Utf8, Encoding::Utf16, Encoding::Utf32] {
            for (at, _) in TEXT.char_indices().filter(|(i, _)| *i != 7) {
                assert_eq!(lines.offset(TEXT, lines.place(TEXT, at, e), e), at, "{at} {e:?}");
            }
        }
        let offset = |line, unit| lines.offset(TEXT, Place { line, unit }, Encoding::Utf16);
        // Between the halves of the surrogate pair, past the end of a line, and of the text.
        assert_eq!((offset(0, 2), offset(0, 99), offset(1, 99), offset(9, 0)), (1, 6, 11, TEXT.len()));
    }

    #[test]
    fn columns_are_characters() {
        assert_eq!(offset_of(TEXT, 1, 3), Some(5));
        assert_eq!(offset_of(TEXT, 2, 3), Some(11));
        assert_eq!((offset_of(TEXT, 2, 4), offset_of(TEXT, 9, 1), offset_of(TEXT, 1, 0)), (None, None, None));
        for (at, _) in TEXT.char_indices() {
            let (line, col) = line_and_column(TEXT, at);
            assert_eq!(offset_of(TEXT, line, col), Some(at));
        }
    }
}
