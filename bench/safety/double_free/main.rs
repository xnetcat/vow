fn main() {
    let name = String::from("alice");
    drop(name);
    drop(name);
}
