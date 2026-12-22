// Levenshtein distance of two strings of about 10,000 bytes (tuned port).
// The second string is the first with random substitutions, deletions and insertions.
// Prints both lengths, the distance after every 2,500 rows, and the distance.
//
// Tuned: the same cells of the same table, by anti-diagonals instead of rows. A cell depends
// on the two diagonals before its own and on none of its own, so the loop has no chain of
// dependent minima and vectorises; the distances fit in 16 bits.

const N: usize = 10_000;

fn next(x: u32) -> u32 {
    (x * 1366 + 150889) % 714025
}

fn letter(x: u32) -> u8 {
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

// The new diagonal `d0` from the last one (`d1`, whose elements i and i + 1 are the cells to
// the left and above) and the one before it (`d2`); `a` and `r` are the letters.
fn diagonal(d0: &mut [i16], d1: &[i16], d2: &[i16], a: &[u8], r: &[u8]) {
    let n = d0.len();
    let (left, above, d2, a, r) = (&d1[..n], &d1[1..n + 1], &d2[..n], &a[..n], &r[..n]);
    for i in 0..n {
        let change = d2[i] + i16::from(a[i] != r[i]);
        d0[i] = change.min(left[i].min(above[i]) + 1);
    }
}

fn distance(a: &[u8], b: &[u8]) -> i16 {
    let (n, m) = (a.len(), b.len());
    // Reversed, so that the letters of a diagonal are at rising positions in both strings.
    let r: Vec<u8> = b.iter().rev().copied().collect();
    let (mut d0, mut d1, mut d2) = (vec![0i16; n + 1], vec![0i16; n + 1], vec![0i16; n + 1]);
    for k in 1..=n + m {
        // The cells of the diagonal that are in rows and columns from 1 on.
        let (from, to) = (k.saturating_sub(m).max(1), n.min(k - 1));
        if from <= to {
            let (up, len) = (from - 1, to + 1 - from);
            diagonal(&mut d0[from..=to], &d1[up..=to], &d2[up..to], &a[up..to], &r[m + from - k..][..len]);
        }
        if k <= m {
            d0[0] = k as i16;
        }
        if k <= n {
            d0[k] = k as i16;
        }
        if k > m && (k - m) % 2500 == 0 {
            println!("{}", d0[k - m]);
        }
        (d0, d1, d2) = (d2, d0, d1);
    }
    d1[n]
}

fn main() {
    let a = original(N);
    let b = mutated(N);
    println!("{}\n{}", a.len(), b.len());
    println!("{}", distance(&a, &b));
}
