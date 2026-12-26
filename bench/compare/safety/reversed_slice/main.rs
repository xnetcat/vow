fn main() {
    let s = "name:value";
    let n = std::env::args().count();
    println!("{}", &s[n + 5..n + 2]);
}
