use std::cell::RefCell;
use std::rc::Rc;
struct Node {
    data: Vec<u8>,
    next: RefCell<Option<Rc<Node>>>,
}
fn main() {
    let mut sum = 0u64;
    for _ in 0..200 {
        let a = Rc::new(Node { data: vec![1; 1 << 20], next: RefCell::new(None) });
        *a.next.borrow_mut() = Some(a.clone()); // a reference cycle
        sum += u64::from(a.data[0]);
    }
    println!("{sum}");
}
