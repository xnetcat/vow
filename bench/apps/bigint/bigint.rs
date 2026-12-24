use num_bigint::BigUint;
use num_integer::Integer;

fn power(x: u32, n: u32, more: u32) -> BigUint {
    BigUint::from(x).pow(n) + more
}

fn show(a: &BigUint, sum: u64) {
    let s = a.to_string();
    println!("{} {sum}", &s[..s.len().min(40)]);
}

fn repeat(times: u32, x: &BigUint, y: &BigUint, f: impl Fn(&BigUint, &BigUint) -> BigUint) {
    let mut sum = 0;
    for _ in 0..times {
        sum += f(x, y).bits();
    }
    show(&f(x, y), sum);
}

fn main() {
    let which = std::env::args().nth(1).unwrap_or("mul long div text parse powmod gcd".to_string());
    let on = |s: &str| which.contains(s);
    let (x, y) = (power(3, 2000, 1), power(7, 1100, 2));
    if on("mul") {
        repeat(20000, &x, &y, |x, y| x * y);
    }
    if on("long") {
        repeat(4, &power(3, 200000, 1), &power(7, 100000, 2), |x, y| x * y);
    }
    if on("div") {
        repeat(20000, &(&x * &y), &y, |x, y| x / y);
    }
    if on("text") {
        let a = power(3, 20000, 1);
        let sum = (0..100).map(|i| a.to_string().as_bytes()[50 * i] as u64).sum();
        show(&a, sum);
    }
    if on("parse") {
        let s = power(3, 20000, 1).to_string();
        let sum: u64 = (0..100).map(|_| s.parse::<BigUint>().unwrap().bits()).sum();
        show(&BigUint::from(sum), sum);
    }
    if on("powmod") {
        let (m, e) = (power(3, 1291, 2), power(5, 880, 0));
        let sum = (0..10).map(|_| y.modpow(&e, &m).bits()).sum();
        show(&y.modpow(&e, &m), sum);
    }
    if on("gcd") {
        let z = power(5, 300, 4);
        repeat(1000, &(&x * &z), &(&y * &z), |x, y| x.gcd(y));
    }
}
