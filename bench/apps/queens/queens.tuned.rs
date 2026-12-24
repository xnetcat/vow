// The number of ways to place n queens on an n x n board, by backtracking (tuned port).
// Prints the count for every size from 4 to 13.
//
// Tuned: the occupied columns and diagonals are bits of three numbers that are passed on, so
// nothing has to be put back. The free columns of a row are the set bits of one number, and
// the lowest one is taken until none is left (open & -open, open & (open - 1)): no column is
// tested that is not free. The plain port tests every column of a row and mispredicts that
// test several times per queen placed.

// The ways to fill the rows that are left, when the columns `cols` of `all` are taken; bit c
// of `up` and `down` is the diagonal through column c of the next row.
fn place(all: u32, cols: u32, up: u32, down: u32) -> u32 {
    if cols == all {
        return 1;
    }
    let mut open = all & !(cols | up | down);
    let mut count = 0;
    while open != 0 {
        let q = open & open.wrapping_neg();
        count += place(all, cols | q, (up | q) << 1, (down | q) >> 1);
        open &= open - 1;
    }
    count
}

fn main() {
    for n in 4..=13 {
        println!("{}", place((1 << n) - 1, 0, 0, 0));
    }
}
