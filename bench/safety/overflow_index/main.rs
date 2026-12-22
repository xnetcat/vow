fn main() {
    let table = vec![5i64; 8];
    let key = std::env::args().count() as i64 * 400_000_000_000_000_000 + 1;
    let bucket = (key * 31) % 8;
    println!("{}", table[bucket as usize]);
}
