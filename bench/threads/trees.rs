// The binary trees of `bench/apps/trees`, four times as many, on all processors: one large
// tree is made, walked and freed by several threads, and many smaller ones are, each by one.

use std::sync::atomic::{AtomicI64, AtomicUsize, Ordering};
use std::thread;

enum Tree {
    Leaf,
    Node(Box<Tree>, Box<Tree>),
}

fn make(depth: u32) -> Tree {
    if depth == 0 {
        Tree::Leaf
    } else {
        Tree::Node(Box::new(make(depth - 1)), Box::new(make(depth - 1)))
    }
}

fn check(t: &Tree) -> i64 {
    match t {
        Tree::Leaf => 1,
        Tree::Node(l, r) => check(l) + check(r) + 1,
    }
}

/// Two calls at the same time.
fn both<A: Send, B: Send>(a: impl FnOnce() -> A + Send, b: impl FnOnce() -> B) -> (A, B) {
    thread::scope(|s| {
        let a = s.spawn(a);
        let b = b();
        (a.join().unwrap(), b)
    })
}

// The same as above, with the two halves at the same time on the first `forks` levels.

fn make_par(depth: u32, forks: u32) -> Tree {
    if forks == 0 {
        return make(depth);
    }
    let half = || Box::new(make_par(depth - 1, forks - 1));
    let (l, r) = both(half, half);
    Tree::Node(l, r)
}

fn check_par(t: &Tree, forks: u32) -> i64 {
    match t {
        Tree::Node(l, r) if forks > 0 => {
            let (a, b) = both(|| check_par(l, forks - 1), || check_par(r, forks - 1));
            a + b + 1
        }
        _ => check(t),
    }
}

fn drop_par(t: Tree, forks: u32) {
    match t {
        Tree::Node(l, r) if forks > 0 => {
            both(|| drop_par(*l, forks - 1), || drop_par(*r, forks - 1));
        }
        _ => drop(t),
    }
}

/// Many trees of each depth: every thread takes the next 64th of them until there are none.
fn rounds(max: u32, threads: usize) {
    let mut iterations = 262144;
    for depth in (4..=max).step_by(2) {
        let grain = (iterations / 64).max(1);
        let (next, sum) = (AtomicUsize::new(0), AtomicI64::new(0));
        let work = || {
            let mut nodes = 0;
            loop {
                let i = next.fetch_add(grain, Ordering::Relaxed);
                if i >= iterations {
                    break;
                }
                for _ in 0..grain {
                    let t = make(depth);
                    nodes += check(&t);
                }
            }
            sum.fetch_add(nodes, Ordering::Relaxed);
        };
        thread::scope(|s| {
            for _ in 1..threads {
                s.spawn(work);
            }
            work();
        });
        println!("trees of depth {depth} {}", sum.into_inner());
        iterations /= 4;
    }
}

fn main() {
    let threads = thread::available_parallelism().map_or(1, |n| n.get());
    let forks = threads.next_power_of_two().trailing_zeros();
    let stretch = make_par(17, forks);
    println!("stretch tree of depth 17 {}", check_par(&stretch, forks));
    drop_par(stretch, forks);
    let long_lived = make_par(16, forks);
    rounds(16, threads);
    println!("long lived tree of depth 16 {}", check_par(&long_lived, forks));
    drop_par(long_lived, forks);
}
