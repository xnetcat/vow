// Sorts 300,000 records by two keys: the score, highest first, and then the name.
"use strict";

const next = (x) => (x * 1366 + 150889) % 714025;

// A consonant-like letter b..u and one of a..e, for 0 <= k < 100.
const syllables = Array.from({ length: 100 }, (_, k) => String.fromCharCode(98 + ((k / 5) | 0), 97 + (k % 5)));

function name(x) {
  const rest = (x / 100) | 0;
  return syllables[x % 100] + syllables[rest % 100] + syllables[(rest / 100) | 0];
}

const mix = (h, x) => (h * 31 + x) % 2147483648;

function main() {
  const v = [];
  let x = 5;
  for (let i = 0; i < 300000; i++) {
    const y = next(x);
    x = next(y);
    v.push({ name: name(y), score: x % 1000 });
  }
  v.sort((a, b) => b.score - a.score || (a.name < b.name ? -1 : a.name > b.name ? 1 : 0));
  for (const p of [v[0], v[v.length - 1]]) console.log(`${p.name} ${p.score}`);
  let h = 0;
  for (const { name, score } of v) {
    h = mix(h, score);
    for (let i = 0; i < name.length; i++) h = mix(h, name.charCodeAt(i));
  }
  console.log(String(h));
}
main();
