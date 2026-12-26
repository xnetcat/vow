// The same with the crate `sha2`.
use sha2::{Digest, Sha256};

fn main() {
    let s = "0123456789abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ+/".repeat(1048576);
    let mut h: Vec<u8> = Vec::new();
    for _ in 0..8 {
        let mut k = Sha256::new();
        k.update(&h);
        k.update(s.as_bytes());
        h = k.finalize().to_vec();
    }
    println!("{}", h.iter().map(|b| format!("{b:02x}")).collect::<String>());
}
