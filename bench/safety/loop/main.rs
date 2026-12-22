fn main() {
    let n = std::env::args().count() as i64 * 5;
    let mut i = 0i64;
    while i != n {
        i += 2;
    }
    println!("{i}");
}
