fn sum(n: i64) -> i64 {
    if n == 0 { 0 } else { n + sum(n - 1) }
}
fn main() {
    println!("{}", sum(-(std::env::args().count() as i64)));
}
