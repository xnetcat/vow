// The Mandelbrot set on 1600x1000 points, with at most 200 iterations.
// Prints how many points are in the set, the sum of all iteration counts, and a checksum
// of them.

const WIDTH: i32 = 1600;
const HEIGHT: i32 = 1000;
const LIMIT: i64 = 200;

/// How many steps of z = z^2 + c stay within a distance of 2, at most LIMIT.
fn iterations(cx: f64, cy: f64) -> i64 {
    let (mut x, mut y, mut xx, mut yy) = (0.0, 0.0, 0.0, 0.0);
    for n in 0..LIMIT {
        y = 2.0 * x * y + cy;
        x = xx - yy + cx;
        xx = x * x;
        yy = y * y;
        if xx + yy > 4.0 {
            return n;
        }
    }
    LIMIT
}

fn main() {
    let (mut inside, mut sum, mut hash) = (0, 0, 7);
    for row in 0..HEIGHT {
        let cy = f64::from(row) / 400.0 - 1.25;
        for col in 0..WIDTH {
            let n = iterations(f64::from(col) / 500.0 - 2.2, cy);
            inside += i64::from(n == LIMIT);
            sum += n;
            hash = (hash * 31 + n) % 1000003;
        }
    }
    println!("{inside}\n{sum}\n{hash}");
}
