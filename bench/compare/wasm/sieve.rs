// The sum of the primes below 1,000,000.
#[no_mangle]
pub extern "C" fn compute() -> i64 {
    let n = 1_000_000;
    let mut a = vec![false; n];
    let mut p = 2;
    while p * p < n {
        if !a[p] {
            for j in (p * p..n).step_by(p) {
                a[j] = true;
            }
        }
        p += 1;
    }
    (2..n).filter(|&i| !a[i]).map(|i| i as i64).sum()
}
