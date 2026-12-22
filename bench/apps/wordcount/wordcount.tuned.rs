// Word frequencies: generates about 12 MB of text, counts its words in an open-addressing
// hash table with linear probing, and prints the ten most frequent (tuned port).
//
// Tuned: a slot holds the first eight letters of its word instead of the hash and the
// length, so that a lookup reads one slot of 16 bytes (the plain port: 32 bytes, then the
// text where the word was first seen). The text is allocated once and written a word at a
// time, and zero bytes end it.

const WORDS: usize = 2_000_000;
const SLOTS: usize = 65536;
// The zero bytes behind the text.
const PAD: usize = 8;

fn next(x: u32) -> u32 {
    (x * 1366 + 150889) % 714025
}

// A consonant-like letter b..u and one of a..e, for 0 <= k < 100.
fn syllable(k: u32) -> [u8; 2] {
    [98 + (k / 5) as u8, 97 + (k % 5) as u8]
}

// Half of the words are among 100, three in ten among 3,000, the rest among 30,000. A word
// is two syllables, or three from 10,000 on.
fn text(words: usize) -> Vec<u8> {
    let mut x = 5;
    let mut s = Vec::with_capacity(7 * words + PAD);
    for i in 0..words {
        let y = next(x);
        x = next(y);
        let among = match y % 10 {
            0..5 => 100,
            5..8 => 3000,
            _ => 30000,
        };
        let id = x % among;
        let end = if i % 12 == 11 { b'\n' } else { b' ' };
        let ([a, b], [c, d]) = (syllable(id % 100), syllable(id / 100 % 100));
        if id >= 10000 {
            let [e, f] = syllable(id / 10000);
            s.extend_from_slice(&[a, b, c, d, e, f, end]);
        } else {
            s.extend_from_slice(&[a, b, c, d, end]);
        }
    }
    s.extend_from_slice(&[0; PAD]);
    s
}

// A word of the text (by position), its first eight letters (zero after its end) and its
// count; a count of 0 is an empty slot.
#[derive(Clone, Copy, Default)]
struct Slot {
    head: u64,
    start: u32,
    count: u32,
}

// The letters from `start` on.
fn word_at(t: &[u8], start: u32) -> &[u8] {
    let t = &t[start as usize..];
    &t[..t.iter().take_while(|c| c.is_ascii_lowercase()).count()]
}

fn add(t: &[u8], table: &mut [Slot; SLOTS], start: usize, len: usize, hash: u32) {
    let bytes = t[start..].first_chunk().expect("the text is padded");
    let mut head = u64::from_le_bytes(*bytes);
    if len < 8 {
        head &= !(!0 << (8 * len));
    }
    let mut i = hash as usize % SLOTS;
    loop {
        let s = &mut table[i];
        if s.head == head && (len < 8 || word_at(t, s.start) == &t[start..start + len]) {
            s.count += 1;
            return;
        }
        if s.count == 0 {
            *s = Slot { head, start: start as u32, count: 1 };
            return;
        }
        i = (i + 1) % SLOTS;
    }
}

fn count_words(t: &[u8], table: &mut [Slot; SLOTS]) {
    let mut i = 0;
    while i < t.len() {
        if !t[i].is_ascii_lowercase() {
            i += 1;
            continue;
        }
        let start = i;
        let mut h = u32::from(t[i]);
        i += 1;
        while t[i].is_ascii_lowercase() {
            h = h.wrapping_mul(31).wrapping_add(u32::from(t[i]));
            i += 1;
        }
        add(t, table, start, i - start, h);
    }
}

// Prints the ten most frequent words (earlier words first among equals).
fn top(t: &[u8], table: &[Slot], left: usize) {
    let (mut limit, mut after) = (1_000_000_000, None);
    for _ in 0..left {
        let best = table
            .iter()
            .filter(|s| s.count != 0)
            .filter(|s| if s.count == limit { after < Some(s.start) } else { s.count < limit })
            .max_by(|a, b| a.count.cmp(&b.count).then(b.start.cmp(&a.start)));
        let Some(s) = best else { break };
        println!("{} {}", String::from_utf8_lossy(word_at(t, s.start)), s.count);
        limit = s.count;
        after = Some(s.start);
    }
}

fn main() {
    let t = text(WORDS);
    println!("{}", t.len() - PAD);
    let mut table = Box::new([Slot::default(); SLOTS]);
    count_words(&t, &mut table);
    let words: u32 = table.iter().map(|s| s.count).sum();
    let distinct = table.iter().filter(|s| s.count != 0).count();
    println!("{words}\n{distinct}");
    top(&t, &table[..], 10);
}
