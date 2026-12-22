// Levenshtein distance of two strings of about 10,000 bytes, with a two-row table.
// The second string is the first with random substitutions, deletions and insertions.
// A row holds columns 1..m; column 0 is the row number and lives in a variable.
// Prints both lengths, the distance after every 2,500 rows, and the distance.

const N: usize = 10_000;

fn next(x: i64) -> i64 {
    (x * 1366 + 150889) % 714025
}

fn letter(x: i64) -> u8 {
    97 + (x / 7 % 4) as u8
}

fn original(n: usize) -> Vec<u8> {
    let mut x = 1;
    (0..n)
        .map(|_| {
            x = next(x);
            letter(x)
        })
        .collect()
}

// The same letters, but of 20 one is dropped, one is replaced and one gets a new letter
// behind it.
fn mutated(n: usize) -> Vec<u8> {
    let (mut x, mut y) = (1, 2);
    let mut s = Vec::new();
    for _ in 0..n {
        x = next(x);
        y = next(y);
        match y % 20 {
            0 => {}
            1 => s.push(letter(y)),
            kind => {
                s.push(letter(x));
                if kind == 2 {
                    s.push(letter(y));
                }
            }
        }
    }
    s
}

fn distance(a: &[u8], b: &[u8]) -> i64 {
    let m = b.len();
    let mut prev: Vec<i64> = (1..=m as i64).collect();
    let mut cur = vec![0i64; m];
    let mut last = m as i64;
    for (i, &c) in a.iter().enumerate() {
        let mut diag = i as i64;
        let mut left = diag + 1;
        for ((out, &up), &bj) in cur.iter_mut().zip(&prev).zip(b) {
            let change = if bj == c { diag } else { diag + 1 };
            let v = change.min(up.min(left) + 1);
            *out = v;
            diag = up;
            left = v;
        }
        last = left;
        if (i + 1) % 2500 == 0 {
            println!("{last}");
        }
        std::mem::swap(&mut prev, &mut cur);
    }
    last
}

fn main() {
    let a = original(N);
    let b = mutated(N);
    println!("{}\n{}", a.len(), b.len());
    println!("{}", distance(&a, &b));
}
