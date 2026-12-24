// The same with the crate `regex` 1.13, which `run.py` does not fetch. `\w` and `\b` are those of ASCII here too.
fn next(x: i64) -> i64 {
    (x * 1366 + 150889) % 714025
}

fn main() {
    let mut s = String::new();
    let mut x = 1;
    for _ in 0..80000 {
        s += &format!("2026-{:02}-{:02} ", 1 + x % 12, 1 + x % 28);
        s += if x % 50 == 0 { "ERROR" } else if x % 5 == 0 { "WARN" } else { "INFO" };
        let mut y = x;
        for _ in 0..6 {
            s += " ";
            s += ["request", "running", "timeout", "user", "sending", "cache", "42", "café"][(y % 8) as usize];
            y = next(y);
        }
        if x % 7 == 0 {
            s += &format!(" from user{x}@example.com");
        }
        s += "\n";
        x = next(x);
    }
    let which = std::env::args().nth(1).unwrap_or("dates words mail errors ending names".into());
    for (name, p) in [
        ("dates", r"([0-9]{4})-([0-9]{2})-([0-9]{2})"),
        ("words", r"[0-9A-Za-z_]+"),
        ("mail", r"[a-z0-9.]+@[a-z0-9]+\.(com|org)"),
        ("errors", r"(?m)^.*ERROR.*$"),
        ("ending", r"[a-z]+ing(?-u:\b)"),
        ("names", r"timeout|cache|request [a-z]+"),
    ] {
        if which.contains(name) {
            let r = regex::Regex::new(p).unwrap();
            let mut sum = 0i64;
            for _ in 0..5 {
                let v: Vec<(i64, i64)> = r.find_iter(&s).map(|m| (m.start() as i64, m.end() as i64)).collect();
                sum = v.iter().fold(sum.wrapping_add(v.len() as i64), |n, m| n.wrapping_mul(31).wrapping_add(m.0 + m.1));
            }
            println!("{sum}");
        }
    }
}
