enum List {
    End,
    More(i64, Box<List>),
}
fn sum(l: &List) -> i64 {
    match l {
        List::End => 0,
        List::More(x, rest) => x ^ sum(rest).wrapping_mul(3),
    }
}
fn main() {
    let mut l = List::End;
    for i in 0..std::env::args().count() as i64 * 3000000 {
        l = List::More(i, Box::new(l));
    }
    println!("{}", sum(&l));
}
