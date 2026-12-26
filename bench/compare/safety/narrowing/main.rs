fn main() {
    let length = std::env::args().count() + 299;
    let header = length as u8;
    println!("{header}");
}
