// A hash map from numbers to numbers: three million updates, three million lookups of which
// half find nothing, half a million removals and a million more updates.
use std::collections::HashMap;

fn next(x: i64) -> i64 {
    (x * 1366 + 150889) % 714025
}

fn count(m: &mut HashMap<i64, i64>, mut x: i64, n: i64) -> i64 {
    for i in 0..n {
        x = next(x);
        *m.entry(x % 250000).or_insert(0) += i % 7;
    }
    x
}

fn report(m: &HashMap<i64, i64>, sum: i64) {
    let all: i64 = m.iter().map(|(k, c)| k * c).sum();
    println!("{sum}\n{}\n{all}", m.len());
}

fn main() {
    let mut m = HashMap::new();
    let mut x = count(&mut m, 5, 3000000);
    let mut sum = 0;
    for _ in 0..3000000 {
        x = next(x);
        if let Some(c) = m.get(&(x % 500000)) {
            sum += c;
        }
    }
    report(&m, sum);
    sum = 0;
    for _ in 0..500000 {
        x = next(x);
        if let Some(c) = m.remove(&(x % 250000)) {
            sum += c;
        }
    }
    report(&m, sum);
    count(&mut m, x, 1000000);
    report(&m, 0);
}
