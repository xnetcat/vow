// Levenshtein distance of two strings of about 10,000 bytes, with a two-row table.
// The second string is the first with random substitutions, deletions and insertions.
// A row holds columns 1..m; column 0 is the row number and lives in a variable.
// Prints both lengths, the distance after every 2,500 rows, and the distance.
// The optional argument is the length of the first string (the harness uses it to check
// the reduced Python run).
"use strict";
const N = Number(process.argv[2] ?? 10000);

const next = (x) => (x * 1366 + 150889) % 714025;
const letter = (x) => 97 + (Math.trunc(x / 7) % 4);

function original(n) {
  const s = new Uint8Array(n);
  let x = 1;
  for (let i = 0; i < n; i++) {
    x = next(x);
    s[i] = letter(x);
  }
  return s;
}

// The same letters, but of 20 one is dropped, one is replaced and one gets a new letter
// behind it.
function mutated(n) {
  const s = new Uint8Array(2 * n);
  let len = 0, x = 1, y = 2;
  for (let i = 0; i < n; i++) {
    x = next(x);
    y = next(y);
    const kind = y % 20;
    if (kind === 0) continue;
    if (kind === 1) {
      s[len++] = letter(y);
    } else {
      s[len++] = letter(x);
      if (kind === 2) s[len++] = letter(y);
    }
  }
  return s.subarray(0, len);
}

function distance(a, b) {
  const m = b.length;
  let prev = new Int32Array(m), cur = new Int32Array(m);
  for (let j = 0; j < m; j++) prev[j] = j + 1;
  let last = m;
  for (let i = 0; i < a.length; i++) {
    const c = a[i];
    let diag = i, left = i + 1;
    for (let j = 0; j < m; j++) {
      const up = prev[j];
      const change = b[j] === c ? diag : diag + 1;
      const v = Math.min(change, Math.min(up, left) + 1);
      cur[j] = v;
      diag = up;
      left = v;
    }
    last = left;
    if ((i + 1) % 2500 === 0) console.log(String(last));
    [prev, cur] = [cur, prev];
  }
  return last;
}

function main() {
  const a = original(N), b = mutated(N);
  console.log(`${a.length}\n${b.length}`);
  console.log(String(distance(a, b)));
}
main();
