// Game of Life on a 512x512 grid that wraps around, for 200 generations.
// Prints the population every 40 generations and a checksum of the last grid.

const N: usize = 512;

// The new row `out` from the row `mid` and the rows above and below it.
fn row(up: &[u8; N], mid: &[u8; N], down: &[u8; N], out: &mut [u8; N]) {
    let cell = |l: usize, x: usize, r: usize| -> u8 {
        let n = up[l] + up[x] + up[r] + mid[l] + mid[r] + down[l] + down[x] + down[r];
        match n {
            3 => 1,
            2 => mid[x],
            _ => 0,
        }
    };
    out[0] = cell(N - 1, 0, 1);
    out[N - 1] = cell(N - 2, N - 1, 0);
    for x in 1..N - 1 {
        out[x] = cell(x - 1, x, x + 1);
    }
}

fn step(g: &[[u8; N]], h: &mut [[u8; N]]) {
    for y in 0..N {
        let up = &g[(y + N - 1) % N];
        let down = &g[(y + 1) % N];
        row(up, &g[y], down, &mut h[y]);
    }
}

fn main() {
    let mut x = 42i64;
    let mut g = vec![[0u8; N]; N];
    let mut h = vec![[0u8; N]; N];
    for c in g.iter_mut().flatten() {
        x = (x * 1366 + 150889) % 714025;
        *c = u8::from(x < 200000);
    }
    for t in 1..=200 {
        step(&g, &mut h);
        std::mem::swap(&mut g, &mut h);
        if t % 40 == 0 {
            let n: i64 = g.iter().flatten().map(|&c| i64::from(c)).sum();
            println!("{n}");
        }
    }
    let sum = g.iter().flatten().fold(7i64, |s, &c| (s * 31 + i64::from(c)) % 1000003);
    println!("{sum}");
}
