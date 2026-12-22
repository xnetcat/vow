function area(shape) {
  switch (shape.kind) {
    case "square": return shape.a * shape.a;
    case "rect": return shape.a * shape.b;
  }
}
console.log(area({ kind: "triangle", a: 4, b: 6 }));
