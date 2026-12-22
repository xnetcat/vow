struct Account {
    scores: [i64; 4],
    balance: i64,
}
fn main() {
    let mut acc = Account { scores: [0; 4], balance: 100 };
    let i = std::env::args().count() * 4;
    acc.scores[i] = 999;
    println!("balance {} {}", acc.balance, acc.scores[0]);
}
