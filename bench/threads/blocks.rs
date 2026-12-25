// Buffers of 1 to 32 KB, as a server has one for each request: 64 jobs on all processors, each with a
// table of 64 buffers, 40000 times a new one in the place of one of them.

use std::sync::atomic::{AtomicI64, AtomicU64, Ordering};
use std::thread;

fn next(x: u64) -> u64 {
    let x = x ^ x << 13;
    let x = x ^ x >> 7;
    x ^ x << 17
}

/// A buffer with room for 128 to 4095 numbers that holds two.
fn buffer(x: u64) -> Vec<u64> {
    let room = 128 + (x >> 20) % 3968;
    let mut b = Vec::with_capacity(room as usize);
    b.push(x);
    b.push(room);
    b
}

fn job(k: u64) -> i64 {
    let mut table: Vec<Vec<u64>> = (0..64).map(|i| buffer(k + i)).collect();
    let (mut x, mut s) = (88172645463325252 + k, 0i64);
    for _ in 0..40000 {
        x = next(x);
        let old = std::mem::replace(&mut table[(x & 63) as usize], buffer(x));
        s = s.wrapping_add(old[0] as i64).wrapping_add(old[1] as i64);
    }
    s
}

fn main() {
    let threads = thread::available_parallelism().map_or(1, |n| n.get());
    let (taken, sum) = (AtomicU64::new(0), AtomicI64::new(0));
    let work = || loop {
        let k = taken.fetch_add(1, Ordering::Relaxed);
        if k >= 64 {
            break;
        }
        sum.fetch_add(job(k), Ordering::Relaxed);
    };
    thread::scope(|s| {
        for _ in 1..threads {
            s.spawn(work);
        }
        work();
    });
    println!("{}", sum.into_inner());
}
