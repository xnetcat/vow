// y = a x + y on vectors of 4,000 binary32 numbers, 200,000 times, with a small `a` that changes.
// Prints a checksum of y after every 50,000 rounds.

const N: usize = 4000;
const ROUNDS: i32 = 200_000;

fn random(mut x: i64) -> Vec<f32> {
    (0..N)
        .map(|_| {
            x = (x * 1366 + 150889) % 714025;
            (x % 2001 - 1000) as f32 / 8.0
        })
        .collect()
}

fn saxpy(y: &mut [f32], x: &[f32], a: f32) {
    for (y, x) in y.iter_mut().zip(x) {
        *y += a * x;
    }
}

fn main() {
    let x = random(1);
    let mut y = random(2);
    for round in 0..ROUNDS {
        saxpy(&mut y, &x, (round % 7 - 3) as f32 * 0.1);
        if round % 50_000 == 49_999 {
            let h = y.iter().fold(7, |h, &y| (h * 31 + (f64::from(y) * 64.0) as i64 + 1_000_000) % 1_000_003);
            println!("{h}");
        }
    }
}
