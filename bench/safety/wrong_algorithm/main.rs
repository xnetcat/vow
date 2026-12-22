fn clamp(n: i64, x: i64) -> i64 {
    let r = if x < 0 { 0 } else if x < n { x } else { n };
    assert!(0 <= r && r < n); // specification
    r
}
fn main() {
    println!("{}", clamp(4, std::env::args().count() as i64 + 8));
}
