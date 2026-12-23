// A hash map from numbers to numbers: three million updates, three million lookups of which
// half find nothing, half a million removals and a million more updates.
"use strict";

const next = (x) => (x * 1366 + 150889) % 714025;

function count(m, x, n) {
  for (let i = 0; i < n; i++) {
    x = next(x);
    const k = x % 250000;
    m.set(k, (m.get(k) ?? 0) + (i % 7));
  }
  return x;
}

function report(m, sum) {
  let all = 0;
  for (const [k, c] of m) all += k * c;
  console.log(`${sum}\n${m.size}\n${all}`);
}

function main() {
  const m = new Map();
  let x = count(m, 5, 3000000), sum = 0;
  for (let i = 0; i < 3000000; i++) {
    x = next(x);
    const c = m.get(x % 500000);
    if (c !== undefined) sum += c;
  }
  report(m, sum);
  sum = 0;
  for (let i = 0; i < 500000; i++) {
    x = next(x);
    const k = x % 250000, c = m.get(k);
    if (c !== undefined) {
      sum += c;
      m.delete(k);
    }
  }
  report(m, sum);
  count(m, x, 1000000);
  report(m, 0);
}
main();
