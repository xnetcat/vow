// Word frequencies: generates about 12 MB of text, counts its words in an open-addressing
// hash table with linear probing, and prints the ten most frequent.
"use strict";
const WORDS = 2000000, SLOTS = 65536;

// A growable byte buffer.
let text = new Uint8Array(64), length = 0;

function push(c) {
  if (length === text.length) {
    const bigger = new Uint8Array(2 * length);
    bigger.set(text);
    text = bigger;
  }
  text[length++] = c;
}

const next = (x) => (x * 1366 + 150889) % 714025;

// A consonant-like letter b..u and one of a..e, for 0 <= k < 100.
function syllable(k) {
  push(98 + ((k / 5) | 0));
  push(97 + (k % 5));
}

// Word number id (below 30,000): two syllables, or three from 10,000 on.
function word(id) {
  syllable(id % 100);
  const rest = (id / 100) | 0;
  syllable(rest % 100);
  if (id >= 10000) syllable((rest / 100) | 0);
}

// Half of the words are among 100, three in ten among 3,000, the rest among 30,000.
function generate(words) {
  let x = 5;
  for (let i = 0; i < words; i++) {
    const y = next(x);
    x = next(y);
    const kind = y % 10;
    word(x % (kind < 5 ? 100 : kind < 8 ? 3000 : 30000));
    push(i % 12 === 11 ? 10 : 32);
  }
}

// A slot is a word of the text (by position), its hash and its count; the columns are
// separate typed arrays, and a count of 0 is an empty slot. Hashes are below 2^53.
const starts = new Int32Array(SLOTS), lens = new Int32Array(SLOTS);
const hashes = new Float64Array(SLOTS), counts = new Int32Array(SLOTS);

function same(a, b, len) {
  for (let k = 0; k < len; k++) if (text[a + k] !== text[b + k]) return false;
  return true;
}

function add(start, len, hash) {
  for (let i = hash % SLOTS; ; i = (i + 1) % SLOTS) {
    if (counts[i] === 0) {
      starts[i] = start;
      lens[i] = len;
      hashes[i] = hash;
      counts[i] = 1;
      return;
    }
    if (hashes[i] === hash && lens[i] === len && same(start, starts[i], len)) {
      counts[i]++;
      return;
    }
  }
}

const isLetter = (c) => c >= 97 && c <= 122;

function countWords() {
  let i = 0;
  while (i < length) {
    if (!isLetter(text[i])) {
      i++;
      continue;
    }
    const start = i;
    let h = text[i++];
    while (i < length && isLetter(text[i])) h = h * 31 + text[i++];
    add(start, i - start, h);
  }
}

// Prints the ten most frequent words (earlier words first among equals).
function top(left) {
  let limit = 1000000000, after = -1;
  for (; left > 0; left--) {
    let best = -1;
    for (let i = 0; i < SLOTS; i++) {
      const c = counts[i];
      if (c === 0) continue;
      if (!(c === limit ? after < starts[i] : c < limit)) continue;
      if (best < 0 || (c === counts[best] ? starts[i] < starts[best] : counts[best] < c)) best = i;
    }
    if (best < 0) break;
    const s = starts[best];
    const line = String.fromCharCode(...text.subarray(s, s + lens[best]));
    console.log(`${line} ${counts[best]}`);
    limit = counts[best];
    after = s;
  }
}

function main() {
  generate(WORDS);
  console.log(String(length));
  countWords();
  let words = 0, distinct = 0;
  for (let i = 0; i < SLOTS; i++) {
    words += counts[i];
    if (counts[i] !== 0) distinct++;
  }
  console.log(`${words}\n${distinct}`);
  top(10);
}
main();
