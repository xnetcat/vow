fn main() {
    let name = String::from("alice");
    drop(name);
    println!("{name}");
}
