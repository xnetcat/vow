fn main() {
    let a: i64;
    if std::env::args().count() > 1 {
        a = 1;
    }
    println!("{a}");
}
