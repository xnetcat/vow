// Sieve of Eratosthenes: the primes below 20,000,000.
// Prints how many there are, the largest, and their sum modulo 1,000,000,007.

const N: usize = 20_000_000;

fn main() {
    let mut composite = vec![false; N];
    let (mut p, mut sq) = (2usize, 4usize);
    while sq < N {
        if !composite[p] {
            for j in (sq..N).step_by(p) {
                composite[j] = true;
            }
        }
        sq += p + p + 1;
        p += 1;
    }
    let (mut count, mut last, mut sum) = (0i64, 0i64, 0i64);
    for (i, &c) in composite.iter().enumerate().skip(2) {
        if !c {
            count += 1;
            last = i as i64;
            sum += i as i64;
        }
    }
    println!("{count}\n{last}\n{}", sum % 1_000_000_007);
}
