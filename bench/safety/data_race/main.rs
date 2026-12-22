fn main() {
    let buckets = std::env::args().count() * 4;
    let mut counts = vec![0u64; buckets];
    std::thread::scope(|s| {
        for _ in 0..2 {
            s.spawn(|| {
                for i in 0..20_000_000 {
                    counts[i % buckets] += 1;
                }
            });
        }
    });
    println!("{}", counts.iter().sum::<u64>());
}
