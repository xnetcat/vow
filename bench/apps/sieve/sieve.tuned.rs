// Sieve of Eratosthenes: the primes below 20,000,000 (tuned port).
// Prints how many there are, the largest, and their sum modulo 1,000,000,007.
//
// Tuned: the same multiples are crossed out, but one block of 32 KiB (the L1 data cache) at
// a time, so that the array does not travel through the caches once per prime. A block is
// counted while it is still there, by a loop that vectorises.

const N: usize = 20_000_000;
const BLOCK: usize = 32 * 1024;

#[derive(Default)]
struct Tally {
    count: u64,
    last: u64,
    sum: u64,
}

// Adds the primes of the block `c`, which starts at the number `base`.
fn tally(c: &[u8], base: usize, t: &mut Tally) {
    // 128 numbers at a time: their count and the sum of their offsets fit in 16 bits.
    for (k, chunk) in c.chunks(128).enumerate() {
        let (mut n, mut offsets) = (0u16, 0u16);
        for (j, &composite) in chunk.iter().enumerate() {
            let prime = composite ^ 1;
            n += u16::from(prime);
            offsets += u16::from(prime.wrapping_neg() & j as u8);
        }
        t.count += u64::from(n);
        t.sum += u64::from(n) * (base + 128 * k) as u64 + u64::from(offsets);
    }
    if let Some(i) = c.iter().rposition(|&composite| composite == 0) {
        t.last = (base + i) as u64;
    }
}

// Crosses out every `p`th number of the block from `j` on; returns the first one behind it.
fn cross(c: &mut [u8], mut j: usize, p: usize) -> usize {
    while j + 3 * p < c.len() {
        c[j] = 1;
        c[j + p] = 1;
        c[j + 2 * p] = 1;
        c[j + 3 * p] = 1;
        j += 4 * p;
    }
    while j < c.len() {
        c[j] = 1;
        j += p;
    }
    j - c.len()
}

fn main() {
    let mut composite = vec![0u8; N];
    composite[..2].fill(1);
    let mut t = Tally::default();
    // The primes whose square has been reached, each with its next multiple, counted from
    // the start of the block.
    let mut primes: Vec<(u32, u32)> = Vec::new();
    let mut p = 2;
    for lo in (0..N).step_by(BLOCK) {
        let hi = (lo + BLOCK).min(N);
        for (q, at) in &mut primes {
            *at = cross(&mut composite[lo..hi], *at as usize, *q as usize) as u32;
        }
        while p * p < hi {
            if composite[p] == 0 {
                let at = cross(&mut composite[lo..hi], p * p - lo, p);
                primes.push((p as u32, at as u32));
            }
            p += 1;
        }
        tally(&composite[lo..hi], lo, &mut t);
    }
    println!("{}\n{}\n{}", t.count, t.last, t.sum % 1_000_000_007);
}
