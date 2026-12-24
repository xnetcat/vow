//! Offsets as JavaScript counts them: in units of UTF-16 from the start of the text.

pub struct Units {
    /// The unit of each byte, and of the end. Empty when both are the same.
    of_byte: Vec<u32>,
    length: usize,
}

impl Units {
    pub fn new(text: &str) -> Units {
        let mut of_byte = Vec::new();
        if !text.is_ascii() {
            of_byte.reserve(text.len() + 1);
            let mut unit = 0;
            for c in text.chars() {
                of_byte.extend(std::iter::repeat_n(unit, c.len_utf8()));
                unit += c.len_utf16() as u32;
            }
            of_byte.push(unit);
        }
        Units { of_byte, length: text.len() }
    }

    /// The unit of byte `at`: that of the character around it, and the end for one behind it.
    pub fn unit(&self, at: usize) -> usize {
        let at = at.min(self.length);
        self.of_byte.get(at).map_or(at, |u| *u as usize)
    }

    /// The byte where the character starts that unit `at` is in, and the end for one behind it.
    pub fn byte(&self, at: usize) -> usize {
        if self.of_byte.is_empty() {
            return at.min(self.length);
        }
        let last = self.of_byte.partition_point(|u| *u as usize <= at).saturating_sub(1);
        let unit = self.of_byte[last];
        self.of_byte.partition_point(|u| *u < unit)
    }
}

#[cfg(test)]
mod tests {
    use super::Units;

    #[test]
    fn units_and_bytes_agree_with_utf16() {
        for text in ["", "abc", "aç😀b\r\n", "😀", "é"] {
            let u = Units::new(text);
            for (byte, c) in text.char_indices() {
                let unit = text[..byte].encode_utf16().count();
                assert_eq!((u.unit(byte), u.byte(unit)), (byte.min(unit), byte), "{text} {byte}");
                for inside in 1..c.len_utf8() {
                    assert_eq!(u.unit(byte + inside), unit);
                }
                if c.len_utf16() == 2 {
                    assert_eq!(u.byte(unit + 1), byte, "between two halves");
                }
            }
            let end = text.encode_utf16().count();
            assert_eq!((u.unit(text.len()), u.unit(99), u.byte(end), u.byte(99)), (end, end, text.len(), text.len()));
        }
    }
}
