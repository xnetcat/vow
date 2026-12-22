fn main() {
    let a = vec![7i64; 4];
    let i = std::env::args().count() * 4;
    println!("{}", a[i]);
}
