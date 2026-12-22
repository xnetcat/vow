// Generates a JSON document of about 5 MB in memory, then 30 times validates it with a
// hand-written recursive parser that counts the values of every kind, the deepest nesting,
// the bytes in strings and the sum of the numbers in hundredths (an exponent is checked
// but not applied). Prints the length and the statistics summed over the passes.
// Every number stays below 2^53, so doubles are exact.
// The optional argument is the number of passes (the harness uses it to check a reduced
// Python run).
"use strict";

// The document: a growable byte buffer.
let text = new Uint8Array(64), length = 0;

function push(c) {
  if (length === text.length) {
    const bigger = new Uint8Array(2 * length);
    bigger.set(text);
    text = bigger;
  }
  text[length++] = c;
}

function lit(s) {
  for (let i = 0; i < s.length; i++) push(s.charCodeAt(i));
}

const next = (x) => (x * 1366 + 150889) % 714025;

// 4 to 11 letters, sometimes with escapes.
function name(x) {
  const n = 4 + (x % 8);
  for (let i = 0, y = x; i < n; i++) {
    push(97 + (y % 26));
    y = Math.trunc(y / 3);
  }
  if (x % 16 === 3) lit('\\n\\"\\u00e9');
}

function repeat(b, n) {
  for (let i = 0; i < n; i++) push(b);
}

function record(id, x, y) {
  lit('{"id": ');
  lit(String(id));
  lit(', "name": "');
  name(x);
  lit('", "score": ');
  if (x % 3 === 0) lit("-");
  lit(String(x % 1000));
  lit(".");
  push(48 + (Math.trunc(y / 10) % 10));
  push(48 + (y % 10));
  lit(', "tags": ["');
  name(y);
  lit('", "');
  name(Math.trunc(x / 2));
  lit('"], "active": ');
  lit(y % 2 === 0 ? "true" : "false");
  lit(', "parent": null, "pos": {"x": ');
  lit(String(x % 640));
  lit(', "y": ');
  lit(String(0 - (y % 480)));
  const depth = Math.trunc(y / 7) % 9;
  lit('}, "path": [');
  repeat(91, depth);
  lit(String(depth));
  repeat(93, depth);
  lit("]}");
}

function document(records) {
  lit("[\n");
  let x = 9;
  for (let i = 0; i < records; i++) {
    const y = next(x);
    x = next(y);
    if (i > 0) lit(",\n");
    record(i, y, x);
  }
  lit("\n]\n");
}

// The statistics: 0 objects, 1 arrays, 2 strings, 3 keys, 4 numbers, 5 true, 6 false,
// 7 null, 8 deepest nesting, 9 sum of the numbers, 10 bytes in strings and keys.
const stats = new Float64Array(11);
let s; // the finished document
let n = 0; // its length
let out = 0; // the second result of string, digits, fraction and number
let closed = false; // the second result of separator

// The parsing functions return the position after what they read, or -1 on a syntax error.

function blanks(i) {
  while (i < n) {
    const c = s[i];
    if (c > 32 || !(c === 32 || c === 10 || c === 13 || c === 9)) break;
    i++;
  }
  return i;
}

const isDigit = (c) => c >= 48 && c <= 57;
const isHex = (c) => (c >= 48 && c <= 57) || (c >= 65 && c <= 70) || (c >= 97 && c <= 102);
const isEscape = (c) =>
  c === 110 || c === 34 || c === 92 || c === 47 || c === 116 || c === 114 || c === 98 || c === 102;

// A string after its opening quote; out is its length in the source.
function string(from) {
  let i = from;
  while (i < n) {
    const c = s[i];
    if (c === 34) {
      out = i - from;
      return i + 1;
    }
    if (c === 92) {
      if (i + 1 >= n) return -1;
      const e = s[i + 1];
      if (e === 117) {
        i += 2;
        for (let k = 0; k < 4; k++, i++) if (i >= n || !isHex(s[i])) return -1;
      } else if (isEscape(e)) {
        i += 2;
      } else {
        return -1;
      }
    } else if (c < 32) {
      return -1;
    } else {
      i++;
    }
  }
  return -1;
}

// Digits, at least one, as a number.
function digits(from) {
  let i = from, v = 0;
  while (i < n && isDigit(s[i])) v = v * 10 + (s[i++] - 48);
  out = v;
  return i === from ? -1 : i;
}

// The digits after a point, at least one, in hundredths.
function fraction(from) {
  let i = from, v = 0, unit = 10;
  while (i < n && isDigit(s[i])) {
    v += unit * (s[i++] - 48);
    unit = (unit / 10) | 0;
  }
  out = v;
  return i === from ? -1 : i;
}

// An optional exponent: checked, not applied.
function exponent(from) {
  if (from >= n || (s[from] !== 101 && s[from] !== 69)) return from;
  if (from + 1 >= n) return -1;
  const e = s[from + 1];
  return digits(from + (e === 43 || e === 45 ? 2 : 1));
}

// A number without its sign, in hundredths.
function number(from) {
  let i = digits(from);
  if (i < 0) return -1;
  let v = out;
  // A leading zero stands alone.
  if (s[from] === 48 && from + 1 < i) return -1;
  v *= 100;
  if (i < n && s[i] === 46) {
    i = fraction(i + 1);
    if (i < 0) return -1;
    v += out;
  }
  const end = exponent(i);
  out = v;
  return end;
}

function keyword(from, w) {
  if (n - from < w.length) return -1;
  for (let k = 0; k < w.length; k++) if (s[from + k] !== w.charCodeAt(k)) return -1;
  return from + w.length;
}

// A key, its colon and the blanks around it; out is the length of the key.
function key(from) {
  if (from >= n || s[from] !== 34) return -1;
  let i = string(from + 1);
  if (i < 0) return -1;
  i = blanks(i);
  if (i >= n || s[i] !== 58) return -1;
  return blanks(i + 1);
}

// What follows an element: a comma (closed is false and the result is the position of the
// next element) or the closing byte (closed is true).
function separator(from, closing) {
  const i = blanks(from);
  if (i >= n) return -1;
  const c = s[i];
  if (c === 44) {
    closed = false;
    return blanks(i + 1);
  }
  if (c !== closing) return -1;
  closed = true;
  return i + 1;
}

// The value at `from`, which is `depth` levels deep. Nesting is limited to 1,000 levels.
function value(from, depth) {
  if (from >= n) return -1;
  const c = s[from];
  if (c === 34) {
    const i = string(from + 1);
    if (i < 0) return -1;
    stats[2]++;
    stats[10] += out;
    return i;
  }
  if (c === 123 || c === 91) {
    if (depth >= 1000) return -1;
    const object = c === 123;
    const close = object ? 125 : 93;
    stats[object ? 0 : 1]++;
    if (stats[8] < depth + 1) stats[8] = depth + 1;
    let i = blanks(from + 1);
    if (i < n && s[i] === close) return i + 1;
    for (;;) {
      if (object) {
        i = key(i);
        if (i < 0) return -1;
        stats[3]++;
        stats[10] += out;
      }
      i = value(i, depth + 1);
      if (i < 0) return -1;
      i = separator(i, close);
      if (i < 0 || closed) return i;
    }
  }
  if (c === 116) {
    stats[5]++;
    return keyword(from, "true");
  }
  if (c === 102) {
    stats[6]++;
    return keyword(from, "false");
  }
  if (c === 110) {
    stats[7]++;
    return keyword(from, "null");
  }
  const i = number(c === 45 ? from + 1 : from);
  if (i < 0) return -1;
  stats[4]++;
  stats[9] += c === 45 ? -out : out;
  return i;
}

// The whole document: one value and nothing after it.
function parse() {
  const i = value(blanks(0), 0);
  return i >= 0 && blanks(i) === n;
}

function main() {
  document(20000);
  s = text.subarray(0, length);
  n = length;
  console.log(String(n));
  for (let pass = 0, passes = Number(process.argv[2] ?? 30); pass < passes; pass++) {
    if (!parse()) {
      console.log("syntax error");
      break;
    }
  }
  for (const x of stats) console.log(String(x));
}
main();
