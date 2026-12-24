use std::collections::VecDeque;

fn next(x: i64) -> i64 {
    (x * 1366 + 150889) % 714025
}

fn sliding(n: i64, width: i64) -> i64 {
    let mut d: VecDeque<(i64, i64)> = VecDeque::new();
    let (mut x, mut sum) = (5, 0);
    for i in 0..n {
        x = next(x);
        while let Some(&(_, y)) = d.back() {
            if y > x {
                break;
            }
            d.pop_back();
        }
        d.push_back((i, x));
        let first = d[0];
        if first.0 <= i - width {
            d.pop_front();
        }
        sum += first.1;
    }
    sum
}

fn walk(steps: i64, size: i64) -> i64 {
    let mut d: VecDeque<i64> = (0..size).collect();
    let mut sum = 0i64;
    for i in 0..steps {
        let Some(x) = d.pop_front() else { break };
        sum = sum.wrapping_mul(3) ^ x;
        d.push_back(x.wrapping_add(i));
    }
    sum
}

fn main() {
    println!("{}", sliding(20_000_000, 1000));
    println!("{}", walk(50_000_000, 1000));
    println!("{}", walk(20_000_000, 1_000_000));
}
