// Counts the lines, words and bytes of the file named in the first argument. A word is a
// longest run of bytes that are not spaces. The file is read in pieces of 64 KiB.

use std::fs::File;
use std::io::{ErrorKind, Read};

fn is_space(b: u8) -> bool {
    matches!(b, b' ' | 9..=13)
}

fn main() -> std::io::Result<()> {
    let path = std::env::args_os().nth(1).ok_or(ErrorKind::InvalidInput)?;
    let mut file = File::open(path)?;
    let mut buffer = vec![0u8; 65536];
    let (mut lines, mut words, mut bytes) = (0i64, 0i64, 0i64);
    let mut inside = false;
    loop {
        let count = match file.read(&mut buffer) {
            Ok(0) => break,
            Ok(count) => count,
            Err(e) if e.kind() == ErrorKind::Interrupted => continue,
            Err(e) => return Err(e),
        };
        for &b in &buffer[..count] {
            if is_space(b) {
                lines += (b == b'\n') as i64;
                inside = false;
            } else {
                words += !inside as i64;
                inside = true;
            }
        }
        bytes += count as i64;
    }
    println!("{lines}\n{words}\n{bytes}");
    Ok(())
}
