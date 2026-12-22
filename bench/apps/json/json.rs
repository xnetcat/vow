// Generates a JSON document of about 5 MB in memory, then 30 times validates it with a
// hand-written recursive parser that counts the values of every kind, the deepest nesting,
// the bytes in strings and the sum of the numbers in hundredths (an exponent is checked
// but not applied). Prints the length and the statistics summed over the ten passes.

use std::io::Write;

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
    s
}

// The statistics: 0 objects, 1 arrays, 2 strings, 3 keys, 4 numbers, 5 true, 6 false,
// 7 null, 8 deepest nesting, 9 sum of the numbers, 10 bytes in strings and keys.
struct Parser<'a> {
    s: &'a [u8],
    stats: [i64; 11],
}

// The parsing functions return the position after what they read, or `None` on a syntax
// error.
impl Parser<'_> {
    fn blanks(&self, mut i: usize) -> usize {
        while let Some(b' ' | b'\n' | b'\r' | b'\t') = self.s.get(i) {
            i += 1;
        }
        i
    }

    // A string after its opening quote; also its length in the source.
    fn string(&self, from: usize) -> Option<(usize, i64)> {
        let mut i = from;
        loop {
            match *self.s.get(i)? {
                b'"' => return Some((i + 1, (i - from) as i64)),
                b'\\' => match *self.s.get(i + 1)? {
                    b'u' => {
                        let hex = self.s.get(i + 2..i + 6)?;
                        if !hex.iter().all(u8::is_ascii_hexdigit) {
                            return None;
                        }
                        i += 6;
                    }
                    b'n' | b'"' | b'\\' | b'/' | b't' | b'r' | b'b' | b'f' => i += 2,
                    _ => return None,
                },
                c if c < 32 => return None,
                _ => i += 1,
            }
        }
    }

    // Digits, at least one, as a number.
    fn digits(&self, from: usize) -> Option<(usize, i64)> {
        let (mut i, mut v) = (from, 0i64);
        while let Some(c) = self.s.get(i).filter(|c| c.is_ascii_digit()) {
            v = v.wrapping_mul(10).wrapping_add(i64::from(c - b'0'));
            i += 1;
        }
        (i != from).then_some((i, v))
    }

    // The digits after a point, at least one, in hundredths.
    fn fraction(&self, from: usize) -> Option<(usize, i64)> {
        let (mut i, mut v, mut unit) = (from, 0i64, 10i64);
        while let Some(c) = self.s.get(i).filter(|c| c.is_ascii_digit()) {
            v += unit * i64::from(c - b'0');
            unit /= 10;
            i += 1;
        }
        (i != from).then_some((i, v))
    }

    // An optional exponent: checked, not applied.
    fn exponent(&self, from: usize) -> Option<usize> {
        if !matches!(self.s.get(from), Some(b'e' | b'E')) {
            return Some(from);
        }
        let sign = matches!(*self.s.get(from + 1)?, b'+' | b'-');
        Some(self.digits(from + 1 + usize::from(sign))?.0)
    }

    // A number without its sign, in hundredths.
    fn number(&self, from: usize) -> Option<(usize, i64)> {
        let (mut i, mut v) = self.digits(from)?;
        // A leading zero stands alone.
        if self.s[from] == b'0' && from + 1 < i {
            return None;
        }
        v = v.wrapping_mul(100);
        if self.s.get(i) == Some(&b'.') {
            let (j, f) = self.fraction(i + 1)?;
            i = j;
            v += f;
        }
        Some((self.exponent(i)?, v))
    }

    fn keyword(&self, from: usize, w: &[u8]) -> Option<usize> {
        self.s[from..].starts_with(w).then_some(from + w.len())
    }

    // A key, its colon and the blanks around it; also the length of the key.
    fn key(&self, from: usize) -> Option<(usize, i64)> {
        if self.s.get(from) != Some(&b'"') {
            return None;
        }
        let (i, n) = self.string(from + 1)?;
        let i = self.blanks(i);
        (self.s.get(i) == Some(&b':')).then(|| (self.blanks(i + 1), n))
    }

    // What follows an element: a comma (`false` and the position of the next element) or
    // the closing byte (`true`).
    fn separator(&self, from: usize, closing: u8) -> Option<(usize, bool)> {
        let i = self.blanks(from);
        match *self.s.get(i)? {
            b',' => Some((self.blanks(i + 1), false)),
            c if c == closing => Some((i + 1, true)),
            _ => None,
        }
    }

    // The value at `from`, which is `depth` levels deep. Nesting is limited to 1,000
    // levels.
    fn value(&mut self, from: usize, depth: i64) -> Option<usize> {
        match *self.s.get(from)? {
            b'"' => {
                let (i, n) = self.string(from + 1)?;
                self.stats[2] += 1;
                self.stats[10] += n;
                Some(i)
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
                if self.s.get(i) == Some(&close) {
                    return Some(i + 1);
                }
                loop {
                    if object {
                        let (j, n) = self.key(i)?;
                        i = j;
                        self.stats[3] += 1;
                        self.stats[10] += n;
                    }
                    i = self.value(i, depth + 1)?;
                    let (j, end) = self.separator(i, close)?;
                    if end {
                        return Some(j);
                    }
                    i = j;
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
            Some(i) => self.blanks(i) == self.s.len(),
            None => false,
        }
    }
}

fn main() {
    let t = document(20000);
    println!("{}", t.len());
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
