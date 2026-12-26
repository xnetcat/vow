fn main() {
    let s = "café";
    println!("{}", &s[..std::env::args().count() + 3]);
}
