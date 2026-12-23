// y = a x + y on vectors of 4,000 binary32 numbers, 200,000 times, with a small `a` that changes.
// Prints a checksum of y after every 50,000 rounds.
// The optional argument is the number of rounds (the harness uses it to check the reduced
// Python run); the checksum is printed after every quarter of them.
"use strict";
const N = 4000;

function random(x) {
  const v = new Float32Array(N);
  for (let i = 0; i < N; i++) {
    x = (x * 1366 + 150889) % 714025;
    v[i] = ((x % 2001) - 1000) / 8;
  }
  return v;
}

function saxpy(y, x, a) {
  a = Math.fround(a);
  for (let i = 0; i < N; i++) y[i] = Math.fround(Math.fround(a * x[i]) + y[i]);
}

function main() {
  const x = random(1), y = random(2);
  const rounds = Number(process.argv[2] ?? 200000), part = rounds / 4;
  for (let round = 0; round < rounds; round++) {
    saxpy(y, x, Math.fround((round % 7) - 3) * Math.fround(0.1));
    if (round % part === part - 1) {
      let h = 7;
      for (let i = 0; i < N; i++) h = (h * 31 + Math.trunc(y[i] * 64) + 1000000) % 1000003;
      console.log(String(h));
    }
  }
}
main();
