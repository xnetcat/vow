// The same with the crate `serde_json`.
use serde_json::Value;

fn main() {
    let s = std::fs::read_to_string(std::env::args().nth(1).unwrap()).unwrap();
    let mut sum = 0;
    for _ in 0..5 {
        let v: Value = serde_json::from_str(&s).unwrap();
        sum += v.as_array().unwrap().iter().map(|r| r["id"].as_i64().unwrap()).sum::<i64>();
    }
    println!("{sum}");
}
