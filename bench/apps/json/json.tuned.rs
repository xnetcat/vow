// Generates a JSON document of about 5 MB in memory, then 30 times validates it with a
// hand-written recursive parser that counts the values of every kind, the deepest nesting,
// the bytes in strings and the sum of the numbers in hundredths (an exponent is checked
// but not applied). Prints the length and the statistics summed over the thirty passes
// (tuned port).
//
// Tuned: strings are scanned eight bytes at a time, and zero bytes behind the text end every
// loop.

use std::io::Write;

// The zero bytes behind the text.
const PAD: usize = 8;

fn next(x: i64) -> i64 {
    (x * 1366 + 150889) % 714025
}

// 4 to 11 letters, sometimes with escapes.
fn name(s: &mut Vec<u8>, x: i64) {
    let mut y = x;
    for _ in 0..4 + x % 8 {
        s.push(97 + (y % 26) as u8);
        y /= 3;
    }
    if x % 16 == 3 {
        s.extend_from_slice(br#"\n\"\u00e9"#);
    }
}

fn lit(s: &mut Vec<u8>, t: &str) {
    s.extend_from_slice(t.as_bytes());
}

fn push_i64(s: &mut Vec<u8>, v: i64) {
    write!(s, "{v}").expect("writing to a Vec");
}

fn record(s: &mut Vec<u8>, id: i64, x: i64, y: i64) {
    lit(s, "{\"id\": ");
    push_i64(s, id);
    lit(s, ", \"name\": \"");
    name(s, x);
    lit(s, "\", \"score\": ");
    if x % 3 == 0 {
        lit(s, "-");
    }
    push_i64(s, x % 1000);
    lit(s, ".");
    s.push(48 + (y / 10 % 10) as u8);
    s.push(48 + (y % 10) as u8);
    lit(s, ", \"tags\": [\"");
    name(s, y);
    lit(s, "\", \"");
    name(s, x / 2);
    lit(s, "\"], \"active\": ");
    lit(s, if y % 2 == 0 { "true" } else { "false" });
    lit(s, ", \"parent\": null, \"pos\": {\"x\": ");
    push_i64(s, x % 640);
    lit(s, ", \"y\": ");
    push_i64(s, 0 - y % 480);
    let depth = (y / 7 % 9) as usize;
    lit(s, "}, \"path\": [");
    s.resize(s.len() + depth, b'[');
    push_i64(s, depth as i64);
    s.resize(s.len() + depth, b']');
    lit(s, "]}");
}

fn document(records: i64) -> Vec<u8> {
    let mut s = Vec::new();
    lit(&mut s, "[\n");
    let mut x = 9;
    for i in 0..records {
        let y = next(x);
        x = next(y);
        if i > 0 {
            lit(&mut s, ",\n");
        }
        record(&mut s, i, y, x);
    }
    lit(&mut s, "\n]\n");
    s.extend_from_slice(&[0; PAD]);
    s
}

const fn each(b: u8) -> u64 {
    u64::from_ne_bytes([b; 8])
}

// The statistics: 0 objects, 1 arrays, 2 strings, 3 keys, 4 numbers, 5 true, 6 false,
// 7 null, 8 deepest nesting, 9 sum of the numbers, 10 bytes in strings and keys.
struct Parser<'a> {
    s: &'a [u8],
    stats: [i64; 11],
}

// The parsing functions return the position after what they read, or `None` on a syntax
// error. No rule accepts the zero bytes at the end, so they stop there.
impl Parser<'_> {
    #[inline(always)]
    fn blanks(&self, mut i: usize) -> usize {
        while self.s[i] <= b' ' && matches!(self.s[i], b' ' | b'\n' | b'\r' | b'\t') {
            i += 1;
        }
        i
    }

    // An escape sequence: `i` is the position of its backslash.
    fn escape(&self, i: usize) -> Option<usize> {
        match self.s[i + 1] {
            b'u' => self.s.get(i + 2..i + 6)?.iter().all(u8::is_ascii_hexdigit).then_some(i + 6),
            b'n' | b'"' | b'\\' | b'/' | b't' | b'r' | b'b' | b'f' => Some(i + 2),
            _ => None,
        }
    }

    // A string after its opening quote; its length in the source is added to stats[10].
    #[inline(always)]
    fn string(&mut self, from: usize) -> Option<usize> {
        let mut i = from;
        loop {
            // The first quote, backslash or control character among eight bytes: a borrow
            // can only mark a wrong byte behind a right one.
            let w = u64::from_le_bytes(*self.s.get(i..)?.first_chunk()?);
            let (quote, slash) = (w ^ each(b'"'), w ^ each(b'\\'));
            let hit = (quote.wrapping_sub(each(1)) & !quote
                | slash.wrapping_sub(each(1)) & !slash
                | w.wrapping_sub(each(32)) & !w)
                & each(128);
            if hit == 0 {
                i += 8;
                continue;
            }
            i += hit.trailing_zeros() as usize / 8;
            match self.s[i] {
                b'"' => {
                    self.stats[10] += (i - from) as i64;
                    return Some(i + 1);
                }
                b'\\' => i = self.escape(i)?,
                _ => return None,
            }
        }
    }

    // Digits, at least one, as a number.
    #[inline(always)]
    fn digits(&self, from: usize) -> Option<(usize, i64)> {
        let (mut i, mut v) = (from, 0i64);
        while self.s[i].is_ascii_digit() {
            v = v.wrapping_mul(10).wrapping_add(i64::from(self.s[i] - b'0'));
            i += 1;
        }
        (i != from).then_some((i, v))
    }

    // The digits after a point, at least one, in hundredths.
    #[inline(always)]
    fn fraction(&self, from: usize) -> Option<(usize, i64)> {
        let (mut i, mut v, mut unit) = (from, 0i64, 10i64);
        while self.s[i].is_ascii_digit() {
            v += unit * i64::from(self.s[i] - b'0');
            unit /= 10;
            i += 1;
        }
        (i != from).then_some((i, v))
    }

    // A number without its sign, in hundredths; an exponent is checked, not applied.
    #[inline(always)]
    fn number(&self, from: usize) -> Option<(usize, i64)> {
        let (mut i, mut v) = self.digits(from)?;
        // A leading zero stands alone.
        if self.s[from] == b'0' && from + 1 < i {
            return None;
        }
        v = v.wrapping_mul(100);
        if self.s[i] == b'.' {
            let (j, f) = self.fraction(i + 1)?;
            i = j;
            v += f;
        }
        if matches!(self.s[i], b'e' | b'E') {
            let sign = matches!(self.s[i + 1], b'+' | b'-');
            i = self.digits(i + 1 + usize::from(sign))?.0;
        }
        Some((i, v))
    }

    #[inline(always)]
    fn keyword(&self, from: usize, w: &[u8]) -> Option<usize> {
        self.s[from..].starts_with(w).then_some(from + w.len())
    }

    // The value at `from`, which is `depth` levels deep. Nesting is limited to 1,000
    // levels.
    fn value(&mut self, from: usize, depth: i64) -> Option<usize> {
        match self.s[from] {
            b'"' => {
                self.stats[2] += 1;
                self.string(from + 1)
            }
            c @ (b'{' | b'[') => {
                if depth >= 1000 {
                    return None;
                }
                let object = c == b'{';
                let close = if object { b'}' } else { b']' };
                self.stats[usize::from(!object)] += 1;
                self.stats[8] = self.stats[8].max(depth + 1);
                let mut i = self.blanks(from + 1);
                if self.s[i] == close {
                    return Some(i + 1);
                }
                loop {
                    if object {
                        if self.s[i] != b'"' {
                            return None;
                        }
                        i = self.string(i + 1)?;
                        i = self.blanks(i);
                        if self.s[i] != b':' {
                            return None;
                        }
                        i = self.blanks(i + 1);
                        self.stats[3] += 1;
                    }
                    i = self.value(i, depth + 1)?;
                    i = self.blanks(i);
                    if self.s[i] != b',' {
                        return (self.s[i] == close).then_some(i + 1);
                    }
                    i = self.blanks(i + 1);
                }
            }
            b't' => {
                self.stats[5] += 1;
                self.keyword(from, b"true")
            }
            b'f' => {
                self.stats[6] += 1;
                self.keyword(from, b"false")
            }
            b'n' => {
                self.stats[7] += 1;
                self.keyword(from, b"null")
            }
            c => {
                let (i, v) = self.number(from + usize::from(c == b'-'))?;
                self.stats[4] += 1;
                self.stats[9] += if c == b'-' { -v } else { v };
                Some(i)
            }
        }
    }

    // The whole document: one value and nothing after it.
    fn parse(&mut self) -> bool {
        match self.value(self.blanks(0), 0) {
            Some(i) => self.blanks(i) == self.s.len() - PAD,
            None => false,
        }
    }
}

fn main() {
    let t = document(20000);
    println!("{}", t.len() - PAD);
    let mut p = Parser { s: &t, stats: [0; 11] };
    for _ in 0..30 {
        if !p.parse() {
            println!("syntax error");
            break;
        }
    }
    for s in p.stats {
        println!("{s}");
    }
}
