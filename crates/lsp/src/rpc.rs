//! Messages as the protocol frames them: a header with the length, an empty line, and JSON.

use std::io::{self, BufRead, Read, Write};

use crate::json::{parse, Json, Value};

/// The longest message that is read. A longer one is stepped over.
pub const MAX_MESSAGE: usize = 32 << 20;
/// The longest line of a header that is looked at.
const MAX_LINE: u64 = 8 << 10;

/// What came in.
#[derive(Debug, PartialEq)]
pub enum Incoming {
    Message(Value, usize),
    /// Not JSON; why.
    Broken(String),
    /// Longer than [`MAX_MESSAGE`]: this many bytes.
    TooLong(u64),
}

/// Reads up to the end of a line. `None` at the end of the input. Of a very long line, only
/// pieces come.
fn line(input: &mut impl BufRead) -> io::Result<Option<Vec<u8>>> {
    let mut out = Vec::new();
    let n = input.by_ref().take(MAX_LINE).read_until(b'\n', &mut out)?;
    Ok((n > 0).then_some(out))
}

/// Reads one message. `None` at the end of the input. Lines that are no header are ignored.
pub fn read(input: &mut impl BufRead) -> io::Result<Option<Incoming>> {
    let mut length: Option<u64> = None;
    loop {
        let Some(line) = line(input)? else { return Ok(None) };
        let line = String::from_utf8_lossy(&line);
        let line = line.trim();
        if line.is_empty() {
            if length.is_some() {
                break;
            }
            continue;
        }
        if let Some((name, value)) = line.split_once(':') {
            if name.eq_ignore_ascii_case("content-length") {
                length = value.trim().parse().ok();
            }
        }
    }
    let length = length.unwrap_or_default();
    if length > MAX_MESSAGE as u64 {
        let skipped = io::copy(&mut input.by_ref().take(length), &mut io::sink())?;
        return Ok((skipped == length).then_some(Incoming::TooLong(length)));
    }
    let mut body = Vec::new();
    if input.by_ref().take(length).read_to_end(&mut body)? as u64 != length {
        return Ok(None);
    }
    let value = std::str::from_utf8(&body).map_err(|e| e.to_string()).and_then(parse);
    Ok(Some(match value {
        Ok(v) => Incoming::Message(v, body.len()),
        Err(e) => Incoming::Broken(e),
    }))
}

pub fn write(output: &mut impl Write, message: &Json) -> io::Result<()> {
    let body = message.encode();
    write!(output, "Content-Length: {}\r\n\r\n{body}", body.len())?;
    output.flush()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn messages_are_found_between_other_things() {
        let long = "x".repeat(20_000);
        let text = format!(
            "\r\nhello\r\ncontent-LENGTH: 4\r\nContent-Type: a\r\n\r\ntrueContent-Length: 1\r\n\r\n{{Content-Length: 2\n\n\"é{long}\nContent-Length: x\r\n\r\nContent-Length: 2\r\n\r\n12Content-Length: 9\r\n\r\n1"
        );
        let mut input = text.as_bytes();
        let mut next = || read(&mut input).expect("no error");
        assert_eq!(next(), Some(Incoming::Message(Value::Bool(true), 4)));
        assert!(matches!(next(), Some(Incoming::Broken(_))));
        // Two of the three bytes: not even UTF-8.
        assert!(matches!(next(), Some(Incoming::Broken(_))));
        assert_eq!(next(), Some(Incoming::Message(Value::Int(12), 2)));
        // It ends in the middle.
        assert_eq!(next(), None);
    }
}
