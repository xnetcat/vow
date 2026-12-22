// 400x400 integer matrices in flat arrays: a = (a * b) mod 1009, eight times.
// Prints the trace after every multiplication and a checksum of the final matrix.
// Every value stays below 2^31 (400 * 1008 * 1008), so Int32Array is exact.
// The optional argument is the number of multiplications (the harness uses it to check
// the reduced Python run).
"use strict";
const N = 400, CELLS = N * N;

function random(x) {
  const a = new Int32Array(CELLS);
  for (let i = 0; i < CELLS; i++) {
    x = (x * 1366 + 150889) % 714025;
    a[i] = x % 1009;
  }
  return a;
}

function multiply(a, b) {
  const c = new Int32Array(CELLS);
  for (let i = 0; i < N; i++) {
    const row = i * N;
    for (let k = 0; k < N; k++) {
      const f = a[row + k], brow = k * N;
      for (let j = 0; j < N; j++) c[row + j] = (c[row + j] + Math.imul(f, b[brow + j])) | 0;
    }
  }
  return c;
}

function main() {
  const b = random(2);
  let a = random(1);
  for (let round = 0, rounds = Number(process.argv[2] ?? 8); round < rounds; round++) {
    const c = multiply(a, b);
    for (let i = 0; i < CELLS; i++) c[i] %= 1009;
    a = c;
    let trace = 0;
    for (let i = 0; i < N; i++) trace += a[i * (N + 1)];
    console.log(String(trace));
  }
  let h = 7;
  for (let i = 0; i < CELLS; i++) h = (h * 31 + a[i]) % 1000003;
  console.log(String(h));
}
main();
