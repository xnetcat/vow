// The number of ways to place n queens on an n x n board, by backtracking.
// Prints the count for every size from 4 to 13.

#[derive(Default)]
struct Board {
    cols: [bool; 13],
    up: [bool; 25],
    down: [bool; 25],
}

fn place(b: &mut Board, n: usize, row: usize, mut count: i64) -> i64 {
    if row == n {
        return count + 1;
    }
    for c in 0..n {
        if b.cols[c] || b.up[row + c] || b.down[row + 12 - c] {
            continue;
        }
        b.cols[c] = true;
        b.up[row + c] = true;
        b.down[row + 12 - c] = true;
        count = place(b, n, row + 1, count);
        b.cols[c] = false;
        b.up[row + c] = false;
        b.down[row + 12 - c] = false;
    }
    count
}

fn main() {
    for n in 4..=13 {
        println!("{}", place(&mut Board::default(), n, 0, 0));
    }
}
