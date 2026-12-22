// Sieve of Eratosthenes: the primes below 20,000,000.
// Prints how many there are, the largest, and their sum modulo 1,000,000,007.
"use strict";
const N = 20000000;

function main() {
  const composite = new Uint8Array(N);
  for (let p = 2, sq = 4; sq < N; sq += p + p + 1, p++) {
    if (composite[p] === 0) {
      for (let j = sq; j < N; j += p) composite[j] = 1;
    }
  }
  let count = 0, last = 0, sum = 0;
  for (let i = 2; i < N; i++) {
    if (composite[i] === 0) {
      count++;
      last = i;
      sum += i;
    }
  }
  console.log(`${count}\n${last}\n${sum % 1000000007}`);
}
main();
