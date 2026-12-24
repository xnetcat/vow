// Eight boxed closures with one body.
use std::num::Wrapping as W;
type Fun = Box<dyn Fn(W<u64>) -> W<u64>>;
fn main() {
    let t: Vec<Fun> = (0..8).map(|k: u64| W(3 + 2 * k)).map(|k| Box::new(move |a| a ^ k) as Fun).collect();
    let (mut x, mut s) = (W(1u64), W(0u64));
    for i in 0..100_000_000u64 {
        x = x * W(6364136223846793005) + W(1442695040888963407);
        s += t[(x.0 >> 61) as usize](s ^ W(i));
    }
    println!("{}", s.0 as i64);
}
