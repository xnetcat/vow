use std::io::Write;

fn main() {
    let mut f = std::fs::File::create("/dev/null").unwrap();
    drop(f);
    f.write_all(b"late\n").unwrap();
    println!("written");
}
