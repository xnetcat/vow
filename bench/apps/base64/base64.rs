// The same with the crate `base64` 0.22, which `run.py` does not fetch.
use base64::{engine::general_purpose::STANDARD, Engine};

fn sum(s: &[u8], h: i64) -> i64 {
    s.chunks_exact(8).fold(h, |h, c| h.wrapping_add(i64::from_le_bytes(c.try_into().unwrap())).wrapping_mul(31))
}

fn main() {
    let mut x: i64 = 1;
    let s: Vec<u8> = (0..1048573)
        .map(|_| {
            x = x.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            (x as u64 >> 40) as u8
        })
        .collect();
    let mut h = 0;
    for _ in 0..200 {
        let b = STANDARD.encode(&s);
        h = sum(&STANDARD.decode(&b).unwrap(), sum(b.as_bytes(), h));
    }
    println!("{h}");
}
