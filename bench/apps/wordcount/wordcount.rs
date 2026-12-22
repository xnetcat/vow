// Word frequencies: generates about 12 MB of text, counts its words in an open-addressing
// hash table with linear probing, and prints the ten most frequent.

const WORDS: usize = 2_000_000;
const SLOTS: usize = 65536;

fn next(x: i64) -> i64 {
    (x * 1366 + 150889) % 714025
}

// A consonant-like letter b..u and one of a..e, for 0 <= k < 100.
fn syllable(s: &mut Vec<u8>, k: i64) {
    s.push(98 + (k / 5) as u8);
    s.push(97 + (k % 5) as u8);
}

// Word number `id` (below 30,000): two syllables, or three from 10,000 on.
fn word(s: &mut Vec<u8>, id: i64) {
    syllable(s, id % 100);
    let rest = id / 100;
    syllable(s, rest % 100);
    if id >= 10000 {
        syllable(s, rest / 100);
    }
}

// Half of the words are among 100, three in ten among 3,000, the rest among 30,000.
fn text(words: usize) -> Vec<u8> {
    let mut x = 5;
    let mut s = Vec::new();
    for i in 0..words {
        let y = next(x);
        x = next(y);
        let among = match y % 10 {
            0..5 => 100,
            5..8 => 3000,
            _ => 30000,
        };
        word(&mut s, x % among);
        s.push(if i % 12 == 11 { b'\n' } else { b' ' });
    }
    s
}

// A word of the text (by position), its hash and its count; a count of 0 is an empty slot.
#[derive(Clone, Copy, Default)]
struct Slot {
    start: usize,
    len: usize,
    hash: i64,
    count: i64,
}

fn add(t: &[u8], table: &mut [Slot; SLOTS], start: usize, len: usize, hash: i64) {
    let mut i = hash as usize % SLOTS;
    loop {
        let s = &mut table[i];
        if s.count == 0 {
            *s = Slot { start, len, hash, count: 1 };
            return;
        }
        if s.hash == hash && s.len == len && t[start..start + len] == t[s.start..s.start + len] {
            s.count += 1;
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
        let mut h = i64::from(t[i]);
        i += 1;
        while i < t.len() && t[i].is_ascii_lowercase() {
            h = h.wrapping_mul(31).wrapping_add(i64::from(t[i]));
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
        println!("{} {}", String::from_utf8_lossy(&t[s.start..s.start + s.len]), s.count);
        limit = s.count;
        after = Some(s.start);
    }
}

fn main() {
    let t = text(WORDS);
    println!("{}", t.len());
    let mut table = Box::new([Slot::default(); SLOTS]);
    count_words(&t, &mut table);
    let words: i64 = table.iter().map(|s| s.count).sum();
    let distinct = table.iter().filter(|s| s.count != 0).count();
    println!("{words}\n{distinct}");
    top(&t, &table[..], 10);
}
