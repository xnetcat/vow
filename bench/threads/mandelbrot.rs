// The Mandelbrot set on 1600x4000 points, with at most 200 iterations, on all processors.
// Rows in the middle take many times as long as those at the edge.
// Prints how many points are in the set, the sum of all iteration counts, and the sum of a
// checksum of each row.

use std::sync::atomic::{AtomicUsize, Ordering};
use std::thread;

const WIDTH: usize = 1600;
const HEIGHT: usize = 4000;
const LIMIT: i64 = 200;
const GRAIN: usize = 16;

/// How many steps of z = z^2 + c stay within a distance of 2, at most LIMIT.
fn iterations(cx: f64, cy: f64) -> i64 {
    let (mut x, mut y, mut xx, mut yy) = (0.0, 0.0, 0.0, 0.0);
    for n in 0..LIMIT {
        y = 2.0 * x * y + cy;
        x = xx - yy + cx;
        xx = x * x;
        yy = y * y;
        if !(xx + yy <= 4.0) {
            return n;
        }
    }
    LIMIT
}

/// Takes the next rows until there are none.
fn rows(next: &AtomicUsize) -> [i64; 3] {
    let (mut inside, mut sum, mut hashes) = (0, 0, 0);
    loop {
        let start = next.fetch_add(GRAIN, Ordering::Relaxed);
        if start >= HEIGHT {
            return [inside, sum, hashes];
        }
        for row in start..start + GRAIN {
            let cy = row as f64 / 1600.0 - 1.25;
            let mut hash = 7;
            for col in 0..WIDTH {
                let n = iterations(col as f64 / 500.0 - 2.2, cy);
                inside += (n == LIMIT) as i64;
                sum += n;
                hash = (hash * 31 + n) % 1_000_003;
            }
            hashes += hash;
        }
    }
}

fn main() {
    let threads = thread::available_parallelism().map_or(1, |n| n.get());
    let next = AtomicUsize::new(0);
    let all = thread::scope(|s| {
        let others: Vec<_> = (1..threads).map(|_| s.spawn(|| rows(&next))).collect();
        let mut all = rows(&next);
        for other in others {
            for (a, b) in all.iter_mut().zip(other.join().unwrap()) {
                *a += b;
            }
        }
        all
    });
    println!("{}\n{}\n{}", all[0], all[1], all[2]);
}
