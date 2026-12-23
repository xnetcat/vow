// wc.rs with two loops that vectorise: one marks the spaces, the other compares each mark
// with the one before. The counts of a block fit a byte.

use std::fs::File;
use std::io::{ErrorKind, Read};

const BLOCK: usize = 128;

fn main() -> std::io::Result<()> {
    let path = std::env::args_os().nth(1).ok_or(ErrorKind::InvalidInput)?;
    let mut file = File::open(path)?;
    let mut buffer = vec![0u8; 65536 + BLOCK];
    let (mut lines, mut words, mut bytes) = (0i64, 0i64, 0i64);
    // The mark of the byte before, and then those of a block.
    let mut marks = [1u8; BLOCK + 1];
    loop {
        let count = match file.read(&mut buffer[..65536]) {
            Ok(0) => break,
            Ok(count) => count,
            Err(e) if e.kind() == ErrorKind::Interrupted => continue,
            Err(e) => return Err(e),
        };
        // What follows the piece in its last block is space, which starts no word.
        buffer[count..count + BLOCK].fill(b' ');
        for block in buffer[..count.next_multiple_of(BLOCK)].chunks_exact(BLOCK) {
            let block: &[u8; BLOCK] = block.try_into().unwrap();
            let (mut l, mut w) = (0u8, 0u8);
            for i in 0..BLOCK {
                marks[i + 1] = (block[i] == b' ') as u8 | (block[i].wrapping_sub(9) < 5) as u8;
                l += (block[i] == b'\n') as u8;
            }
            for i in 0..BLOCK {
                w += marks[i] & (marks[i + 1] ^ 1);
            }
            lines += l as i64;
            words += w as i64;
            marks[0] = marks[BLOCK];
        }
        // The last block may be longer than the piece.
        let last = buffer[count - 1];
        marks[0] = (last == b' ' || (9..14).contains(&last)) as u8;
        bytes += count as i64;
    }
    println!("{lines}\n{words}\n{bytes}");
    Ok(())
}
