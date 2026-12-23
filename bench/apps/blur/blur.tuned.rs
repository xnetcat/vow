// A gray picture of 640x480 bytes, squares with noise, blurred 400 times: each point becomes the
// mean of the nine around it, weighted 1 2 1, 2 4 2, 1 2 1. The points at the edges stay as they are
// (tuned port).
// Prints the sum of all points every 100 rounds, and a checksum of the last picture.
//
// Tuned: the sums have 16 bits, and those of the columns are shared between neighbouring points.

const W: usize = 640;
const H: usize = 480;

fn row(up: &[u8], mid: &[u8], down: &[u8], to: &mut [u8]) {
    let mut sums = [0u16; W]; // of the columns
    for (((s, &u), &m), &d) in sums.iter_mut().zip(up).zip(mid).zip(down) {
        *s = u16::from(u) + 2 * u16::from(m) + u16::from(d);
    }
    for (to, s) in to[1..W - 1].iter_mut().zip(sums.windows(3)) {
        *to = ((s[0] + 2 * s[1] + s[2] + 8) >> 4) as u8;
    }
}

fn blur(from: &[u8], to: &mut [u8]) {
    for (rows, to) in from.windows(3 * W).step_by(W).zip(to.chunks_exact_mut(W).skip(1)) {
        row(&rows[..W], &rows[W..2 * W], &rows[2 * W..], to);
    }
}

fn main() {
    let mut x = 42i64;
    let mut a: Vec<u8> = (0..W * H)
        .map(|i| {
            x = (x * 1366 + 150889) % 714025;
            ((i % W / 80 + i / W / 80) % 2 * 160) as u8 + (x % 64) as u8
        })
        .collect();
    let mut b = a.clone();
    for round in 1..=400 {
        blur(&a, &mut b);
        std::mem::swap(&mut a, &mut b);
        if round % 100 == 0 {
            println!("{}", a.iter().map(|&x| i64::from(x)).sum::<i64>());
        }
    }
    let h = a.iter().fold(7i64, |h, &x| (h * 31 + i64::from(x)) % 1000003);
    println!("{h}");
}
