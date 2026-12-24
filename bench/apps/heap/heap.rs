use std::collections::BinaryHeap;

fn next(x: i64) -> i64 {
    (x.wrapping_mul(1103515245) + 12345) & 2147483647
}

fn drain(n: i64) -> i64 {
    let mut v = Vec::new();
    let mut x = 5;
    for _ in 0..n {
        v.push(x);
        x = next(x);
    }
    let mut h = BinaryHeap::from(v);
    let mut sum = 0i64;
    while let Some(x) = h.pop() {
        sum = sum.wrapping_mul(3) ^ x;
    }
    sum
}

fn events(n: i64, size: i64) -> i64 {
    let mut h = BinaryHeap::new();
    for i in 0..size {
        h.push(-i);
    }
    let (mut x, mut sum) = (5, 0i64);
    for _ in 0..n {
        let Some(t) = h.pop() else { break };
        x = next(x);
        sum = sum.wrapping_mul(3) ^ t;
        h.push(t - (x >> 14));
    }
    sum
}

fn main() {
    println!("{}", drain(3_000_000));
    println!("{}", events(5_000_000, 100_000));
}
