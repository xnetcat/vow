fn name<'a>(n: usize) -> &'a str {
    let s = format!("user{n}");
    &s
}
fn main() {
    println!("{}", name(std::env::args().count()));
}
