enum Shape {
    Square(i64),
    Rect(i64, i64),
    Triangle(i64, i64),
}
fn area(s: Shape) -> i64 {
    match s {
        Shape::Square(a) => a * a,
        Shape::Rect(w, h) => w * h,
    }
}
fn main() {
    println!("{}", area(Shape::Triangle(4, 6)));
}
