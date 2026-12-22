// Game of Life on a 512x512 grid that wraps around, for 200 generations (tuned port).
// Prints the population every 40 generations and a checksum of the last grid.
//
// Tuned: a row is computed by loops over bytes without a branch, which vectorise. The sums
// of the columns of three are shared by neighbouring cells. A cell is alive when its 3x3
// block has 3 cells, or has 4 and it is one of them.

const N: usize = 512;

type Row = [u8; N];

// The new row `out` from the row `mid` and the rows above and below it.
fn row(up: &Row, mid: &Row, down: &Row, out: &mut Row) {
    let mut sums = [0u8; N + 2]; // of the columns -1..=N
    for x in 0..N {
        sums[x + 1] = up[x] + mid[x] + down[x];
    }
    sums[0] = sums[N];
    sums[N + 1] = sums[1];
    for x in 0..N {
        let n = sums[x] + sums[x + 1] + sums[x + 2];
        out[x] = u8::from(n == 3) | (u8::from(n == 4) & mid[x]);
    }
}

fn step(g: &[Row], h: &mut [Row]) {
    for (y, out) in h.iter_mut().enumerate() {
        row(&g[(y + N - 1) % N], &g[y], &g[(y + 1) % N], out);
    }
}

fn main() {
    let mut x = 42u32;
    let mut g = vec![[0u8; N]; N];
    let mut h = vec![[0u8; N]; N];
    for c in g.as_flattened_mut() {
        x = (x * 1366 + 150889) % 714025;
        *c = u8::from(x < 200000);
    }
    for t in 1..=200 {
        step(&g, &mut h);
        std::mem::swap(&mut g, &mut h);
        if t % 40 == 0 {
            let n: u32 = g.as_flattened().iter().map(|&c| u32::from(c)).sum();
            println!("{n}");
        }
    }
    let sum = g.as_flattened().iter().fold(7u32, |s, &c| (s * 31 + u32::from(c)) % 1000003);
    println!("{sum}");
}
