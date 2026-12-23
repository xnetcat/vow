// Sorts 300,000 records by two keys: the score, highest first, and then the name.
struct Person {
    name: String,
    score: i64,
}

fn next(x: i64) -> i64 {
    (x * 1366 + 150889) % 714025
}

// A consonant-like letter b..u and one of a..e, for 0 <= k < 100.
fn syllable(s: &mut String, k: i64) {
    s.push((b'b' + (k / 5) as u8) as char);
    s.push((b'a' + (k % 5) as u8) as char);
}

fn name(x: i64) -> String {
    let mut s = String::with_capacity(6);
    let rest = x / 100;
    syllable(&mut s, x % 100);
    syllable(&mut s, rest % 100);
    syllable(&mut s, rest / 100);
    s
}

fn mix(h: i64, x: i64) -> i64 {
    (h * 31 + x) & 0x7fffffff
}

fn main() {
    let mut x = 5;
    let mut v = Vec::new();
    for _ in 0..300000 {
        let y = next(x);
        x = next(y);
        v.push(Person { name: name(y), score: x % 1000 });
    }
    v.sort_unstable_by(|a, b| b.score.cmp(&a.score).then_with(|| a.name.cmp(&b.name)));
    for p in [&v[0], &v[v.len() - 1]] {
        println!("{} {}", p.name, p.score);
    }
    let h = v.iter().fold(0, |h, p| p.name.bytes().fold(mix(h, p.score), |h, b| mix(h, b as i64)));
    println!("{h}");
}
