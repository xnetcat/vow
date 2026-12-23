// Counts the lines, words and bytes of the file named in the first argument. A word is a
// longest run of bytes that are not spaces. The file is read in pieces of 64 KiB.

import { closeSync, openSync, readSync } from "node:fs";

function piece(buffer, count, state) {
  let { lines, words, inside } = state;
  for (let i = 0; i < count; i++) {
    const b = buffer[i];
    if (b === 32 || (b >= 9 && b < 14)) {
      if (b === 10) lines++;
      inside = false;
    } else {
      if (!inside) words++;
      inside = true;
    }
  }
  state.lines = lines;
  state.words = words;
  state.inside = inside;
}

const fd = openSync(process.argv[2], "r");
const buffer = new Uint8Array(65536);
const state = { lines: 0, words: 0, inside: false };
let bytes = 0;
for (;;) {
  const count = readSync(fd, buffer, 0, buffer.length, null);
  if (count === 0) break;
  piece(buffer, count, state);
  bytes += count;
}
closeSync(fd);
console.log(`${state.lines}\n${state.words}\n${bytes}`);
