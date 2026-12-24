use std::collections::BTreeMap;

fn next(x: i64) -> i64 {
    (x.wrapping_mul(1103515245) + 12345) & 2147483647
}

fn main() {
    let mut m: BTreeMap<i64, i64> = BTreeMap::new();
    let (mut x, mut sum) = (5i64, 0i64);
    for i in 0..1_000_000 {
        m.insert(x >> 8, i);
        x = next(x);
    }
    for _ in 0..1_000_000 {
        let k = x >> 8;
        let a = m.get(&k).copied().unwrap_or(0);
        let b = m.range(k + 1..).next().map_or(0, |(k, _)| *k);
        sum = sum.wrapping_mul(3) ^ (a + b);
        x = next(x);
    }
    for _ in 0..100_000 {
        let k = x >> 8;
        let a: i64 = m.range(k..k + 1000).map(|(k, v)| k + v).sum();
        sum = sum.wrapping_mul(3) ^ a;
        x = next(x);
    }
    x = 5;
    for _ in 0..500_000 {
        if let Some(v) = m.remove(&(x >> 8)) {
            sum = sum.wrapping_add(v);
        }
        x = next(x);
    }
    println!("{sum}");
    println!("{}", m.len());
    println!("{}", m.iter().fold(0i64, |a, (k, v)| a.wrapping_mul(3) ^ (k + v)));
}
