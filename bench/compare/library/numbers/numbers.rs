// The same with `sort_unstable`.
fn main() {
    for k in 1..=3 {
        let mut x: i64 = k;
        let mut v: Vec<i64> = (0..5000000)
            .map(|_| {
                x = x.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
                (x as u64 >> 20) as i64
            })
            .collect();
        v.sort_unstable();
        println!("{}", v.iter().fold(0i64, |h, &x| h.wrapping_mul(31).wrapping_add(x)));
    }
}
