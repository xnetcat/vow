fn main() {
    let n = std::env::args().count() as i64;
    let price = n * 3_000_000_000 + 1;
    let quantity = n * 4_000_000_000 + 1;
    println!("{}", price * quantity);
}
