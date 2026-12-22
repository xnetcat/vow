// The number of ways to place n queens on an n x n board, by backtracking (tuned port).
// Prints the count for every size from 4 to 13.
//
// Tuned: the occupied columns and diagonals are bits of three numbers that are passed on, so
// nothing has to be put back. As in the plain port every column of a row is tested, but
// without a branch, into a list of the free ones; the plain port mispredicts that test
// several times per queen placed.

// The ways to fill the last `left` rows; bit c of `up` and `down` is the diagonal through
// column c of the next row.
fn place(n: u32, left: u32, cols: u32, up: u32, down: u32) -> u32 {
    if left == 0 {
        return 1;
    }
    let free = !(cols | up | down);
    let mut list = [0u8; 16];
    let mut k = 0;
    for c in 0..n {
        list[k & 15] = c as u8;
        k += (free >> c & 1) as usize;
    }
    let mut count = 0;
    for &c in &list[..k & 15] {
        let q = 1 << c;
        count += place(n, left - 1, cols | q, (up | q) << 1, (down | q) >> 1);
    }
    count
}

fn main() {
    for n in 4..=13 {
        println!("{}", place(n, n, 0, 0, 0));
    }
}
