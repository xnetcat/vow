// The Mandelbrot set on 1600x1000 points, with at most 200 iterations.
// Prints how many points are in the set, the sum of all iteration counts, and a checksum
// of them.
//
// Tuned: sixteen points at a time in arrays, so that the compiler makes vectors of them. A
// point that has left stays in the loop, no longer counted, until all sixteen have.

const WIDTH: usize = 1600;
const HEIGHT: u32 = 1000;
const LIMIT: i64 = 200;
const LANES: usize = 16;

fn iterations(cx: &[f64; LANES], cy: f64) -> [f64; LANES] {
    let (mut x, mut y, mut xx, mut yy) = ([0.0; LANES], [0.0; LANES], [0.0; LANES], [0.0; LANES]);
    let (mut inside, mut count) = ([1.0f64; LANES], [0.0; LANES]);
    for _ in 0..LIMIT / 4 {
        for _ in 0..4 {
            for k in 0..LANES {
                y[k] = 2.0 * x[k] * y[k] + cy;
                x[k] = xx[k] - yy[k] + cx[k];
                xx[k] = x[k] * x[k];
                yy[k] = y[k] * y[k];
                inside[k] = if xx[k] + yy[k] <= 4.0 { inside[k] } else { 0.0 };
                count[k] += inside[k];
            }
        }
        if inside.iter().all(|i| *i == 0.0) {
            break;
        }
    }
    count
}

fn main() {
    let cx: Vec<f64> = (0..WIDTH).map(|col| col as f64 / 500.0 - 2.2).collect();
    let (mut inside, mut sum, mut hash) = (0, 0, 7);
    for row in 0..HEIGHT {
        let cy = f64::from(row) / 400.0 - 1.25;
        for part in cx.chunks_exact(LANES) {
            for n in iterations(part.try_into().expect("sixteen points"), cy) {
                let n = n as i64;
                inside += i64::from(n == LIMIT);
                sum += n;
                hash = (hash * 31 + n) % 1000003;
            }
        }
    }
    println!("{inside}\n{sum}\n{hash}");
}
