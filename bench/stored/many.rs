// Eight boxed closures in a vector.
use std::num::Wrapping as W;
type Fun = Box<dyn Fn(W<u64>) -> W<u64>>;
fn main() {
    let k: Vec<W<u64>> = (0..8).map(|k| W(std::hint::black_box(3 + 2 * k))).collect();
    let (k0, k1, k2, k3, k4, k5, k6, k7) = (k[0], k[1], k[2], k[3], k[4], k[5], k[6], k[7]);
    let t: Vec<Fun> = vec![
        Box::new(move |a| a + k0),
        Box::new(move |a| a ^ k1),
        Box::new(move |a| a * k2),
        Box::new(move |a| a - k3),
        Box::new(move |a| a * W(2) + k4),
        Box::new(move |a| (a >> 1) ^ k5),
        Box::new(move |a| a * W(3) + k6),
        Box::new(move |a| (a & k7) + a),
    ];
    let (mut x, mut s) = (W(1u64), W(0u64));
    for i in 0..100_000_000u64 {
        x = x * W(6364136223846793005) + W(1442695040888963407);
        s += t[(x.0 >> 61) as usize](s ^ W(i));
    }
    println!("{}", s.0 as i64);
}
