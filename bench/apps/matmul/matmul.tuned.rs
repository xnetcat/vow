// 400x400 integer matrices in flat arrays: a = (a * b) mod 1009, eight times (tuned port).
// Prints the trace after every multiplication and a checksum of the final matrix.
//
// Tuned: elements are below 1009, so they have 16 bits and a sum of 400 products has 32. The
// innermost loop is a dot product with a column of b (b is transposed once), which compiles
// to the instruction that multiplies and adds eight pairs of 16-bit numbers. SSE2 has no
// product of 64-bit numbers, which the plain port needs.

const N: usize = 400;

fn random(mut x: u32) -> Vec<i16> {
    (0..N * N)
        .map(|_| {
            x = (x * 1366 + 150889) % 714025;
            (x % 1009) as i16
        })
        .collect()
}

fn transpose(b: &[i16]) -> Vec<i16> {
    (0..N * N).map(|i| b[i % N * N + i / N]).collect()
}

fn sum_of_products(x: &[i16], y: &[i16]) -> i32 {
    x.iter().zip(y).map(|(&x, &y)| i32::from(x) * i32::from(y)).sum()
}

// By parts of a fixed length, for which rustc uses whole registers.
fn dot(x: &[i16], y: &[i16]) -> i32 {
    let ((x, x_rest), (y, y_rest)) = (x.as_chunks::<32>(), y.as_chunks::<32>());
    let parts: i32 = x.iter().zip(y).map(|(x, y)| sum_of_products(x, y)).sum();
    parts + sum_of_products(x_rest, y_rest)
}

// c = a * b mod 1009, where `t` is b transposed.
fn multiply(c: &mut [i16], a: &[i16], t: &[i16]) {
    for (c_row, a_row) in c.chunks_exact_mut(N).zip(a.chunks_exact(N)) {
        for (c, column) in c_row.iter_mut().zip(t.chunks_exact(N)) {
            *c = (dot(a_row, column) as u32 % 1009) as i16;
        }
    }
}

fn main() {
    let t = transpose(&random(2));
    let mut a = random(1);
    let mut c = vec![0; N * N];
    for _ in 0..8 {
        multiply(&mut c, &a, &t);
        std::mem::swap(&mut a, &mut c);
        let trace: i32 = (0..N).map(|i| i32::from(a[i * (N + 1)])).sum();
        println!("{trace}");
    }
    let h = a.iter().fold(7, |h, &x| (h * 31 + x as u32) % 1000003);
    println!("{h}");
}
