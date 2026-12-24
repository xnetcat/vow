// The same as `gzip.vow` with the crate `flate2` (and `miniz_oxide` behind it).
use std::io::{Read, Write};

const LIST: &str = "the of and a to in is you that it he was for on are as with his they I at be this have from or one had by word but not what all were we when your can said there use an each which she do how their if will up other about out many then them these so some her would make like him into time has look two more write go see number no way could people my than first water been call who oil its now find long down day did get come made may part";

fn main() {
    let part = std::env::args().nth(1).unwrap_or("all".into());
    let list: Vec<&str> = LIST.split(' ').collect();
    let (mut x, mut s) = (7u64, String::new());
    for _ in 0..1200000 {
        x = (x * 1103515245 + 12345) & 2147483647;
        let y = x >> 8;
        let i = (y & 1023) * (y >> 10 & 1023) % 97;
        match list.get(i as usize) {
            Some(w) => s.push_str(w),
            None => s.push_str(&y.to_string()),
        }
        s.push(if y & 15 == 0 { '\n' } else { ' ' });
    }
    let pack = || {
        let mut e = flate2::write::GzEncoder::new(Vec::new(), flate2::Compression::new(6));
        e.write_all(s.as_bytes()).unwrap();
        e.finish().unwrap()
    };
    let mut g = pack();
    for _ in 1..if part == "all" || part == "pack" { 3 } else { 1 } {
        g = pack();
    }
    let mut sum = 0;
    for i in 0..if part == "all" || part == "unpack" { 10 } else { 1 } {
        let mut v = Vec::new();
        flate2::read::GzDecoder::new(&g[..]).read_to_end(&mut v).unwrap();
        sum += v.len() as u64;
        if i == 0 {
            sum += crc32fast::hash(&v) as u64;
        }
    }
    println!("{}", sum);
}
