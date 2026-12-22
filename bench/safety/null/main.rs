fn age_of(id: usize) -> Option<i64> {
    if id == 1 { Some(30) } else { None }
}
fn main() {
    let age = age_of(std::env::args().count() + 1).unwrap();
    println!("{}", age + 1);
}
