// 400x400 integer matrices in flat arrays: a = (a * b) mod 1009, eight times.
// Prints the trace after every multiplication and a checksum of the final matrix.

const N: usize = 400;

fn random(mut x: i64) -> Vec<i64> {
    (0..N * N)
        .map(|_| {
            x = (x * 1366 + 150889) % 714025;
            x % 1009
        })
        .collect()
}

fn multiply(a: &[i64], b: &[i64]) -> Vec<i64> {
    let mut c = vec![0i64; N * N];
    for (row, a_row) in c.chunks_exact_mut(N).zip(a.chunks_exact(N)) {
        for (&f, b_row) in a_row.iter().zip(b.chunks_exact(N)) {
            for (y, &x) in row.iter_mut().zip(b_row) {
                *y += f * x;
            }
        }
    }
    c
}

fn main() {
    let b = random(2);
    let mut a = random(1);
    for _ in 0..8 {
        let mut c = multiply(&a, &b);
        for x in &mut c {
            *x %= 1009;
        }
        a = c;
        let trace: i64 = (0..N).map(|i| a[i * (N + 1)]).sum();
        println!("{trace}");
    }
    let h = a.iter().fold(7i64, |h, &x| (h * 31 + x) % 1000003);
    println!("{h}");
}
