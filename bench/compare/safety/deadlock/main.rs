use std::sync::Mutex;
use std::time::Duration;

fn both(x: &Mutex<i64>, y: &Mutex<i64>) {
    let _x = x.lock().unwrap();
    std::thread::sleep(Duration::from_millis(100));
    let _y = y.lock().unwrap();
}
fn main() {
    let (a, b) = (Mutex::new(0), Mutex::new(0));
    std::thread::scope(|s| {
        s.spawn(|| both(&a, &b));
        s.spawn(|| both(&b, &a));
    });
    println!("done");
}
