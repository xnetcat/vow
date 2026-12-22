fn main() {
    let count = std::env::args().count() as i64 - 1;
    println!("{}", 100 / count);
}
