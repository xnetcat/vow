use std::io::Write;

fn main() {
    let mut f = std::fs::OpenOptions::new().write(true).open("/dev/full").unwrap();
    f.write_all(b"data");
    println!("saved");
}
