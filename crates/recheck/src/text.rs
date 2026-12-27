//! The strings of docs/LANGUAGE.md 2 as [`crate::read`] reads them: `".."`, `r#".."#`, and those of several lines.

/// Whether the line ends with the byte at `i`: LF, or CR that has no LF behind it.
pub(crate) fn ends_line(src: &[u8], i: usize) -> bool {
    match src[i] {
        b'\n' => true,
        b'\r' => src.get(i + 1).is_none_or(|next| *next != b'\n'),
        _ => false,
    }
}

/// The first character of a file that LANGUAGE.md 2 forbids everywhere, because an editor shows the text with it
/// in another way than it is read here: where it is, and what it is.
pub(crate) fn not_as_shown(text: &str) -> Option<(usize, &'static str)> {
    if text.starts_with('\u{feff}') {
        return Some((0, "a byte order mark"));
    }
    let src = text.as_bytes();
    // The characters are E2 80 A8 to E2 80 AE and E2 81 A6 to E2 81 A9.
    (0..src.len()).find_map(|i| match src[i] {
        b'\r' if ends_line(src, i) => Some((i, "a carriage return without a line feed")),
        0xe2 => match src.get(i + 1..i + 3)? {
            [0x80, 0xa8..=0xa9] => Some((i, "a line separator of Unicode")),
            [0x80, 0xaa..=0xae] | [0x81, 0xa6..=0xa9] => Some((i, "a control of the direction of writing")),
            _ => None,
        },
        _ => None,
    })
}

/// What the escape after the `\` at `at` stands for, and where it ends.
fn escape(text: &str, at: usize) -> Option<(Vec<u8>, usize)> {
    let i = at + 2;
    let one = |b: u8| Some((vec![b], i));
    match *text.as_bytes().get(at + 1)? {
        b'n' => one(b'\n'),
        b't' => one(b'\t'),
        b'r' => one(b'\r'),
        b'0' => one(0),
        c @ (b'\\' | b'"' | b'\'') => one(c),
        b'x' => Some((vec![u8::from_str_radix(text.get(i..i + 2)?, 16).ok()?], i + 2)),
        b'u' => {
            let rest = text.get(i..)?.strip_prefix('{')?;
            let digits = &rest[..rest.find('}')?];
            let c = char::from_u32(u32::from_str_radix(digits, 16).ok()?)?;
            Some((c.encode_utf8(&mut [0; 4]).as_bytes().to_vec(), i + digits.len() + 2))
        }
        _ => None,
    }
}

/// The bytes of the literal on one line whose first `"` or `'` is at `at`, and where it ends.
pub(crate) fn literal(text: &str, at: usize) -> Option<(Vec<u8>, usize)> {
    let src = text.as_bytes();
    let mut out = Vec::new();
    let mut i = at + 1;
    loop {
        match *src.get(i)? {
            _ if ends_line(src, i) => return None,
            c if c == src[at] => return Some((out, i + 1)),
            b'\\' => {
                let (bytes, end) = escape(text, i)?;
                out.extend(bytes);
                i = end;
            }
            c => {
                out.push(c);
                i += 1;
            }
        }
    }
}

/// Whether the quotes at `at` open a string of several lines.
pub(crate) fn has_lines(src: &[u8], at: usize) -> bool {
    src.get(at..).is_some_and(|s| s.starts_with(b"\"\"\""))
}

/// The number of `#` from `at` on, if a quote is behind them: an `r` before them starts a string without escapes.
pub(crate) fn hashes(src: &[u8], at: usize) -> Option<usize> {
    let n = src.get(at..)?.iter().take_while(|c| **c == b'#').count();
    (src.get(at + n) == Some(&b'"')).then_some(n)
}

/// The string without escapes whose `r` is at `at` and has `n` times `#` behind it, and where it ends.
pub(crate) fn raw(text: &str, at: usize, n: usize) -> Option<(Vec<u8>, usize)> {
    let quote = at + 1 + n;
    if has_lines(text.as_bytes(), quote) {
        return lines(text, quote, n, true);
    }
    let rest = text.get(quote + 1..)?;
    let close = format!("\"{}", "#".repeat(n));
    let len = rest[..rest.find('\n').unwrap_or(rest.len())].find(&close)?;
    Some((rest.as_bytes()[..len].to_vec(), quote + 1 + len + close.len()))
}

/// The string of several lines whose first quotes are at `at`, and where it ends. Its lines are those up to one that
/// starts with the closing quotes, each without what is before these. Without `is_raw`, a `\` at the end of a line joins it with the
/// next one.
pub(crate) fn lines(text: &str, at: usize, hashes: usize, is_raw: bool) -> Option<(Vec<u8>, usize)> {
    let close = format!("\"\"\"{}", "#".repeat(hashes));
    let mut end = at + 3 + text.get(at + 3..)?.find('\n')? + 1;
    let mut all = Vec::new();
    let indent = loop {
        let line = text.get(end..)?.split('\n').next()?;
        let inner = line.trim_start_matches([' ', '\t']);
        if inner.starts_with(&close) {
            let indent = &line[..line.len() - inner.len()];
            end += indent.len() + close.len();
            break indent;
        }
        all.push(line);
        end += line.len() + 1;
    };
    let mut out = Vec::new();
    for (i, line) in all.iter().enumerate() {
        let line = line.strip_suffix('\r').unwrap_or(line);
        let line = match line.strip_prefix(indent) {
            Some(line) => line,
            None if line.trim().is_empty() => "",
            None => return None,
        };
        let mut joined = false;
        let mut at = 0;
        while let Some(c) = line.as_bytes().get(at) {
            if *c != b'\\' || is_raw {
                out.push(*c);
                at += 1;
            } else if at + 1 == line.len() {
                joined = true;
                at += 1;
            } else {
                let (bytes, end) = escape(line, at)?;
                out.extend(bytes);
                at = end;
            }
        }
        if !joined && i + 1 < all.len() {
            out.push(b'\n');
        }
    }
    Some((out, end))
}

/// The end of the text with values whose first `"` is at `at`: a brace in it opens an expression, in which there
/// can be texts again.
pub(crate) fn end_of_values(text: &str, at: usize) -> Option<usize> {
    let src = text.as_bytes();
    if has_lines(src, at) {
        // A value is on one line and does not start it, so it has no part in finding the end.
        return lines(text, at, 0, true).map(|(_, end)| end);
    }
    // `true` for a text, `false` for an expression in braces.
    let mut inside = vec![true];
    let mut i = at + 1;
    while let Some(is_text) = inside.last().copied() {
        let c = *src.get(i)?;
        let after_word = src[i - 1] == b'_' || src[i - 1].is_ascii_alphanumeric();
        i += 1;
        match (is_text, c) {
            (_, b'\n') => return None,
            (true, b'\\') => i += 1,
            (true, b'"') => {
                inside.pop();
            }
            (true, b'{') if src.get(i) == Some(&b'{') => i += 1,
            (_, b'{') => inside.push(false),
            (false, b'}') => {
                inside.pop();
            }
            (false, b'$') if src.get(i) == Some(&b'"') => {
                i += 1;
                inside.push(true);
            }
            (false, b'r') if !after_word && hashes(src, i).is_some() => i = raw(text, i - 1, hashes(src, i)?)?.1,
            (false, b'"' | b'\'') => i = literal(text, i - 1)?.1,
            _ => {}
        }
    }
    Some(i)
}
