// Binary trees: allocate, walk and free, over and over.
// A leaf stored in a parent is a heap block of its own.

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

fn rounds(max: u32) {
    let mut iterations = 65536;
    for depth in (4..=max).step_by(2) {
        let mut sum = 0;
        for _ in 0..iterations {
            let t = make(depth);
            sum += check(&t);
        }
        println!("trees of depth {depth} {sum}");
        iterations /= 4;
    }
}

fn main() {
    let stretch = make(17);
    println!("stretch tree of depth 17 {}", check(&stretch));
    drop(stretch);
    let long_lived = make(16);
    rounds(16);
    println!("long lived tree of depth 16 {}", check(&long_lived));
}
