//! JSON: a writer for what `vow` prints, with strings fully escaped, and a reader for the messages
//! of an editor. There are no external crates in the workspace.
//!
//! The reader takes untrusted text: it never panics, refuses values nested deeper than
//! [`MAX_DEPTH`] and builds nothing larger than its input.

use std::fmt::Write;

/// A JSON value.
#[derive(Clone)]
pub enum Json {
    Null,
    Bool(bool),
    Num(i64),
    /// `null` when it is no number.
    Float(f64),
    Str(String),
    Arr(Vec<Json>),
    Obj(Vec<(&'static str, Json)>),
    /// An object whose keys are data.
    Map(Vec<(String, Json)>),
}

impl Json {
    pub fn str(s: impl Into<String>) -> Json {
        Json::Str(s.into())
    }

    pub fn encode(&self) -> String {
        let mut out = String::new();
        self.write(&mut out);
        out
    }

    fn write(&self, out: &mut String) {
        match self {
            Json::Null => out.push_str("null"),
            Json::Bool(b) => out.push_str(if *b { "true" } else { "false" }),
            Json::Num(n) => {
                let _ = write!(out, "{n}");
            }
            Json::Float(n) if n.is_finite() => {
                let _ = write!(out, "{n}");
            }
            Json::Float(_) => out.push_str("null"),
            Json::Str(s) => escape(s, out),
            Json::Arr(items) => {
                out.push('[');
                for (i, v) in items.iter().enumerate() {
                    if i > 0 {
                        out.push(',');
                    }
                    v.write(out);
                }
                out.push(']');
            }
            Json::Obj(fields) => write_object(fields, out),
            Json::Map(fields) => write_object(fields, out),
        }
    }
}

fn write_object<K: AsRef<str>>(fields: &[(K, Json)], out: &mut String) {
    out.push('{');
    for (i, (k, v)) in fields.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        escape(k.as_ref(), out);
        out.push(':');
        v.write(out);
    }
    out.push('}');
}

/// Writes `s` as a JSON string literal.
pub fn escape(s: &str, out: &mut String) {
    out.push('"');
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            '\u{08}' => out.push_str("\\b"),
            '\u{0C}' => out.push_str("\\f"),
            // Control characters, and the line separators that some JavaScript parsers
            // reject inside string literals.
            c if (c as u32) < 0x20 || c == '\u{2028}' || c == '\u{2029}' || vow_core::shown::is_command(c) => {
                let _ = write!(out, "\\u{:04x}", c as u32);
            }
            c => out.push(c),
        }
    }
    out.push('"');
}

/// The deepest nesting that the reader accepts.
pub const MAX_DEPTH: usize = 128;

/// A JSON value that was read.
#[derive(Clone, Debug, PartialEq)]
pub enum Value {
    Null,
    Bool(bool),
    /// A number written without fraction and exponent that fits.
    Int(i64),
    Float(f64),
    Str(String),
    Arr(Vec<Value>),
    Obj(Vec<(String, Value)>),
}

impl Value {
    /// The field `key` of an object; `Null` when there is none, or this is no object.
    pub fn get(&self, key: &str) -> &Value {
        match self {
            // The last one counts when a key occurs twice, as in JavaScript.
            Value::Obj(fields) => fields.iter().rev().find(|(k, _)| k == key).map_or(&Value::Null, |(_, v)| v),
            _ => &Value::Null,
        }
    }

    /// `get` along a path of keys.
    pub fn at(&self, path: &[&str]) -> &Value {
        path.iter().fold(self, |v, k| v.get(k))
    }

    pub fn as_str(&self) -> Option<&str> {
        match self {
            Value::Str(s) => Some(s),
            _ => None,
        }
    }

    pub fn as_int(&self) -> Option<i64> {
        match self {
            Value::Int(n) => Some(*n),
            _ => None,
        }
    }

    pub fn as_bool(&self) -> Option<bool> {
        match self {
            Value::Bool(b) => Some(*b),
            _ => None,
        }
    }

    /// The elements of an array; none when this is no array.
    pub fn items(&self) -> &[Value] {
        match self {
            Value::Arr(items) => items,
            _ => &[],
        }
    }

    pub fn is_null(&self) -> bool {
        matches!(self, Value::Null)
    }
}

/// Reads one JSON value, which has to be all of `text`. The error says what is wrong and where.
pub fn parse(text: &str) -> Result<Value, String> {
    let mut r = Reader { text, at: 0 };
    let v = r.value(0)?;
    r.space();
    if r.at < text.len() {
        return Err(r.wrong("nothing after the value"));
    }
    Ok(v)
}

struct Reader<'a> {
    text: &'a str,
    at: usize,
}

impl Reader<'_> {
    fn peek(&self) -> Option<u8> {
        self.text.as_bytes().get(self.at).copied()
    }

    fn wrong(&self, expected: &str) -> String {
        format!("expected {expected} at byte {}", self.at)
    }

    fn space(&mut self) {
        while matches!(self.peek(), Some(b' ' | b'\t' | b'\n' | b'\r')) {
            self.at += 1;
        }
    }

    /// Whether `c` is next, after space. It is taken.
    fn eat(&mut self, c: u8) -> bool {
        self.space();
        let is = self.peek() == Some(c);
        self.at += usize::from(is);
        is
    }

    fn value(&mut self, depth: usize) -> Result<Value, String> {
        if depth > MAX_DEPTH {
            return Err(format!("nested more than {MAX_DEPTH} deep at byte {}", self.at));
        }
        self.space();
        match self.peek() {
            Some(b'{') => {
                self.at += 1;
                let mut fields = Vec::new();
                if self.eat(b'}') {
                    return Ok(Value::Obj(fields));
                }
                loop {
                    self.space();
                    let key = self.string()?;
                    if !self.eat(b':') {
                        return Err(self.wrong("`:`"));
                    }
                    fields.push((key, self.value(depth + 1)?));
                    if self.eat(b'}') {
                        return Ok(Value::Obj(fields));
                    }
                    if !self.eat(b',') {
                        return Err(self.wrong("`,` or `}`"));
                    }
                }
            }
            Some(b'[') => {
                self.at += 1;
                let mut items = Vec::new();
                if self.eat(b']') {
                    return Ok(Value::Arr(items));
                }
                loop {
                    items.push(self.value(depth + 1)?);
                    if self.eat(b']') {
                        return Ok(Value::Arr(items));
                    }
                    if !self.eat(b',') {
                        return Err(self.wrong("`,` or `]`"));
                    }
                }
            }
            Some(b'"') => Ok(Value::Str(self.string()?)),
            Some(b'-' | b'0'..=b'9') => self.number(),
            _ => {
                for (word, v) in [("null", Value::Null), ("true", Value::Bool(true)), ("false", Value::Bool(false))] {
                    if self.text[self.at..].starts_with(word) {
                        self.at += word.len();
                        return Ok(v);
                    }
                }
                Err(self.wrong("a value"))
            }
        }
    }

    fn digits(&mut self) -> Result<(), String> {
        let from = self.at;
        while matches!(self.peek(), Some(b'0'..=b'9')) {
            self.at += 1;
        }
        if self.at == from {
            Err(self.wrong("a digit"))
        } else {
            Ok(())
        }
    }

    fn number(&mut self) -> Result<Value, String> {
        let from = self.at;
        self.at += usize::from(self.peek() == Some(b'-'));
        if self.peek() == Some(b'0') {
            self.at += 1;
        } else {
            self.digits()?;
        }
        let whole = self.at;
        if self.peek() == Some(b'.') {
            self.at += 1;
            self.digits()?;
        }
        if matches!(self.peek(), Some(b'e' | b'E')) {
            self.at += 1;
            self.at += usize::from(matches!(self.peek(), Some(b'+' | b'-')));
            self.digits()?;
        }
        let text = &self.text[from..self.at];
        if let (true, Ok(n)) = (self.at == whole, text.parse()) {
            return Ok(Value::Int(n));
        }
        text.parse().map(Value::Float).map_err(|_| self.wrong("a number"))
    }

    fn string(&mut self) -> Result<String, String> {
        if self.peek() != Some(b'"') {
            return Err(self.wrong("a string"));
        }
        self.at += 1;
        let mut out = String::new();
        loop {
            let from = self.at;
            while self.peek().is_some_and(|c| c >= 0x20 && c != b'"' && c != b'\\') {
                self.at += 1;
            }
            // What stops the loop above is ASCII, so both ends are between characters.
            out.push_str(&self.text[from..self.at]);
            match self.peek() {
                Some(b'"') => {
                    self.at += 1;
                    return Ok(out);
                }
                Some(b'\\') => {
                    self.at += 1;
                    let c = self.peek();
                    self.at += 1;
                    out.push(match c {
                        Some(b'"') => '"',
                        Some(b'\\') => '\\',
                        Some(b'/') => '/',
                        Some(b'b') => '\u{08}',
                        Some(b'f') => '\u{0C}',
                        Some(b'n') => '\n',
                        Some(b'r') => '\r',
                        Some(b't') => '\t',
                        Some(b'u') => self.unicode()?,
                        _ => {
                            self.at -= 1;
                            return Err(self.wrong("an escape"));
                        }
                    });
                }
                _ => return Err(self.wrong("the end of the string")),
            }
        }
    }

    fn hex(&mut self) -> Result<u32, String> {
        let text = self.text.as_bytes().get(self.at..self.at + 4).filter(|h| h.iter().all(u8::is_ascii_hexdigit));
        let n = text.and_then(|h| std::str::from_utf8(h).ok()).and_then(|h| u32::from_str_radix(h, 16).ok());
        let n = n.ok_or_else(|| self.wrong("four hexadecimal digits"))?;
        self.at += 4;
        Ok(n)
    }

    /// The character after `\\u`. Half of a surrogate pair is no character: it becomes the
    /// replacement character, as in every reader that keeps going.
    fn unicode(&mut self) -> Result<char, String> {
        let first = self.hex()?;
        if (0xD800..0xDC00).contains(&first) && self.text[self.at..].starts_with("\\u") {
            let back = self.at;
            self.at += 2;
            let second = self.hex()?;
            if (0xDC00..0xE000).contains(&second) {
                let c = 0x10000 + ((first - 0xD800) << 10) + (second - 0xDC00);
                return Ok(char::from_u32(c).unwrap_or(char::REPLACEMENT_CHARACTER));
            }
            self.at = back;
        }
        Ok(char::from_u32(first).unwrap_or(char::REPLACEMENT_CHARACTER))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The text of `v` as [`Json`] writes it.
    fn written(v: &Value) -> Json {
        match v {
            Value::Null => Json::Null,
            Value::Bool(b) => Json::Bool(*b),
            Value::Int(n) => Json::Num(*n),
            Value::Float(_) => Json::Null,
            Value::Str(s) => Json::str(s.as_str()),
            Value::Arr(items) => Json::Arr(items.iter().map(written).collect()),
            Value::Obj(fields) => Json::Map(fields.iter().map(|(k, v)| (k.clone(), written(v))).collect()),
        }
    }

    #[test]
    fn reads_what_is_written() {
        let text = r#"{"a":[1,-2,{"b":null}],"é\n\u001f":"x\"\\ 😀\u2028","t":true,"f":false,"":{},"e":[]}"#;
        let v = parse(text).unwrap();
        assert_eq!(parse(&written(&v).encode()).unwrap(), v);
        assert_eq!(v.at(&["a"]).items()[2].get("b"), &Value::Null);
        assert_eq!(v.get("é\n\u{1f}").as_str(), Some("x\"\\ 😀\u{2028}"));
        assert_eq!((v.get("t").as_bool(), v.get("nothing").is_null()), (Some(true), true));
    }

    #[test]
    fn reads_every_form() {
        let one = |t: &str| parse(t).unwrap();
        assert_eq!(one(" 9223372036854775807 "), Value::Int(i64::MAX));
        assert_eq!(one("9223372036854775808"), Value::Float(9.223_372_036_854_776e18));
        assert_eq!((one("-0.5e+1"), one("1E2")), (Value::Float(-5.0), Value::Float(100.0)));
        assert_eq!(one(r#""\ud83d\ude00\/\b\f\r\t""#), Value::Str("😀/\u{8}\u{c}\r\t".into()));
        assert_eq!(one(r#""\ud83d\u0041\ud83d""#), Value::Str("\u{FFFD}A\u{FFFD}".into()));
        assert_eq!(one(r#"{"a":1,"a":2}"#).get("a"), &Value::Int(2));
    }

    #[test]
    fn refuses_what_is_no_json() {
        let bad = [
            "",
            " ",
            "{",
            "[",
            "[1",
            "[1,",
            "[1,]",
            "{\"a\"}",
            "{\"a\":}",
            "{\"a\":1,}",
            "{a:1}",
            "nul",
            "01",
            "-",
            "1.",
            "1e",
            "+1",
            "\"",
            "\"\\",
            "\"\\x\"",
            "\"\\u12\"",
            "\"\\u12é\"",
            "\"\\ud83d\\u\"",
            "\"\n\"",
            "1 2",
            "'a'",
            "NaN",
            "\u{feff}1",
        ];
        for t in bad {
            assert!(parse(t).is_err(), "{t:?}");
        }
        let deep = |n: usize| format!("{}{}", "[".repeat(n), "]".repeat(n));
        assert!(parse(&deep(MAX_DEPTH)).is_ok());
        assert!(parse(&deep(1_000_000)).is_err());
    }

    #[test]
    fn escapes_every_special_character() {
        let s = "a\"b\\c\nd\re\tf\u{0}g\u{1f}h\u{2028}i\u{7f}é😀";
        let mut out = String::new();
        escape(s, &mut out);
        assert_eq!(out, "\"a\\\"b\\\\c\\nd\\re\\tf\\u0000g\\u001fh\\u2028i\\u007fé😀\"");
    }

    #[test]
    fn encodes_nested_values() {
        let v = Json::Obj(vec![
            ("ok", Json::Bool(false)),
            ("n", Json::Num(-3)),
            ("xs", Json::Arr(vec![Json::str("a"), Json::Null])),
            ("o", Json::Obj(vec![])),
        ]);
        assert_eq!(v.encode(), r#"{"ok":false,"n":-3,"xs":["a",null],"o":{}}"#);
    }
}
