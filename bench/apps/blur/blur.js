// A gray picture of 640x480 bytes, squares with noise, blurred 400 times: each point becomes the
// mean of the nine around it, weighted 1 2 1, 2 4 2, 1 2 1. The points at the edges stay as they are.
// Prints the sum of all points after every quarter of the rounds, and a checksum of the last picture.
// The optional argument is the number of rounds (the harness uses it to check the reduced
// Python run).
"use strict";
const W = 640, H = 480, SIZE = W * H;

function blur(from, to) {
  for (let y = 1; y < H - 1; y++) {
    const up = (y - 1) * W, mid = y * W, down = (y + 1) * W;
    for (let x = 1; x < W - 1; x++) {
      const sum = from[up + x - 1] + 2 * from[up + x] + from[up + x + 1] + 2 * from[mid + x - 1] + 4 * from[mid + x] +
        2 * from[mid + x + 1] + from[down + x - 1] + 2 * from[down + x] + from[down + x + 1];
      to[mid + x] = (sum + 8) >> 4;
    }
  }
}

function main() {
  let a = new Uint8Array(SIZE), x = 42;
  for (let i = 0; i < SIZE; i++) {
    x = (x * 1366 + 150889) % 714025;
    a[i] = ((Math.floor((i % W) / 80) + Math.floor(i / W / 80)) % 2) * 160 + (x % 64);
  }
  let b = a.slice();
  const rounds = Number(process.argv[2] ?? 400);
  for (let round = 1; round <= rounds; round++) {
    blur(a, b);
    [a, b] = [b, a];
    if (round % (rounds / 4) === 0) {
      let sum = 0;
      for (let i = 0; i < SIZE; i++) sum += a[i];
      console.log(String(sum));
    }
  }
  let h = 7;
  for (let i = 0; i < SIZE; i++) h = (h * 31 + a[i]) % 1000003;
  console.log(String(h));
}
main();
