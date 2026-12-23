// std/json.vow against the parser and writer of Node.
//   node json.mjs json.wasm
import { loadVow } from "../../../../web/vow.js";
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";

const app = await loadVow(readFileSync(process.argv[2]));
const { again, deep, points, put_on, number, quote } = app.exports;
let seed = 99;
const random = (n) => { seed = (Math.imul(seed, 1103515245) + 12345) >>> 0; return Math.floor((seed / 4294967296) * n); };
const pick = (l) => l[random(l.length)];
const bytes = (...b) => new Uint8Array(b.flatMap((x) => (typeof x === "string" ? [...new TextEncoder().encode(x)] : [x])));

// ----- Valid documents, with what they are written as -----

for (const [s, want = s] of [
  ["[]"], ["{}"], ["null"], ["true"], ["false"], ["0"], ['""'], ['"a"'], [" [ ] ", "[]"], ["\t\r\n {\n} \n", "{}"], ["[1,2]"], ["[[],{}]"],
  ["-0", "-0.0"], ["-1"], ["9223372036854775807"], ["-9223372036854775808"], ["9223372036854775808", "9.223372036854776e18"], ["-9223372036854775809", "-9.223372036854776e18"],
  ["9007199254740993"], ["1.0"], ["1.5"], ["0.1"], ["1e3", "1000.0"], ["1E+3", "1000.0"], ["1e-3", "0.001"], ["0e1", "0.0"], ["-0.0", "-0.0"], ["0.0"], ["123.456e78", "1.23456e80"],
  ["1e400", "!"], ["-1e400", "!"], ["1e-400", "0.0"], ["1.7976931348623157e308"], ["1.7976931348623159e308", "!"], ["0.4e00669999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999969999999006", "!"],
  ["100000000000000000000", "1.0e20"], ["5e-324", "5.0e-324"], ["2.5e-324", null], ["-1e-999", "-0.0"],
  ['"\\"\\\\\\/\\b\\f\\n\\r\\t"', '"\\"\\\\/\\u0008\\u000c\\n\\r\\t"'], ['"\\u0041\\u00e9\\u20ac\\uD83D\\uDE00"', '"Aé€😀"'], ['"\\u0000"', '"\\u0000"'], ['"\\u000a"', '"\\n"'],
  ['"\\ud83d\\ude00x"', '"😀x"'], ['"\\uDBFF\\uDFFF"', '"\u{10ffff}"'], ['"\\uffff"', '"\uffff"'], ['"\u2028\u2029\u007f"'], ['"é€😀"'],
  ['{"a":1,"a":2}'], ['{"":0}'], ['{"a":{"b":[{"c":null}]}}'], ['{"a\\u0062":1}', '{"ab":1}'], ['"\\u0022"', '"\\""'], ['["a","b"]'],
]) {
  const got = again(s);
  if (want === null) continue;
  if (want === "!") assert.ok(got.startsWith("!"), `${s} gave ${got}`); else assert.equal(got, want, s);
  if (want !== "!") assert.deepEqual(JSON.parse(got), JSON.parse(s), s);
}

// ----- Not JSON -----

const wrong = [
  "", " ", "[", "]", "{", "}", "[1,]", "[,1]", "[1,,2]", "[,]", "{,}", '{"a"}', '{"a":}', '{"a":1,}', '{"a" 1}', '{"a"::1}', "{a:1}", "{'a':1}", '{1:1}', '{null:1}', '{"a":1 "b":2}', '{"a":1,,"b":2}',
  "[1 2]", "[1", '["a"', '{"a":1', "nul", "nulll", "tru", "truee", "falsey", "True", "NULL", "NaN", "Infinity", "-Infinity", "-", "+1", "01", "-01", "00", "1.", ".1", "-.1", "1.e1", "1e", "1e+", "1e-", "1ee1", "1e1.5", "0x10", "1_000", "1,2", "1a", "- 1", "1 .5", "--1", "0.1.2", "1e1e1", "[-]", "[1.]", "\u06611",
  '"', '"a', '"\\', '"\\"', '"\\x41"', '"\\a"', '"\\u"', '"\\u12"', '"\\u123"', '"\\u123g"', '"\\u 123"', '"\\U0041"', '"\\u+123"', "'a'", '"a\nb"', '"a\tb"', '"\0"', '"\x1f"', '"\r"', "abc", "\\u0022a\\u0022",
  '"\\ud800"', '"\\udc00"', '"\\ud800\\u0041"', '"\\ud800x"', '"\\udc00\\ud800"', '"\\ud800\\ud800\\udc00"', '"\\ud800\\', '"\\ud800\\u"', '"\\uD800\\uDBFF"',
  "[] []", "[]x", "{}{}", "1 2", "null null", "[]]", "{}}", "// c\n1", "/* c */1", "1 // c", "[1]#", "\ufeff[]", "\u00a01", "[\u00a01]", "\u20281", "\x0c1", "\x0b[]", "\x00", "[]\x00", "<html>", "*", "&", "[*]", ";", "[1;2]", '{"a":1;}', "(1)", "[a", "{[]:1}", '[{"a":[}]', "[}", "{]", '["a":1]', '{"a",1}',
  bytes('"', 0x80, '"'), bytes('"', 0xc3, '"'), bytes('"', 0xc0, 0xaf, '"'), bytes('"', 0xe0, 0x80, 0xaf, '"'), bytes('"', 0xed, 0xa0, 0x80, '"'), bytes('"', 0xf4, 0x90, 0x80, 0x80, '"'), bytes('"', 0xf0, 0x9f, 0x98), bytes('"', 0xff, '"'), bytes(0xe9), bytes("[", 0xff, "]"), bytes('"', 0xe2, 0x82), bytes(0xef, 0xbb, 0xbf, "1"), bytes('"\\', 0xe5, '"'), bytes('"\\u', 0xe5, '"'),
];
for (const s of wrong) assert.match(again(s), /^!line \d+, column \d+: /, JSON.stringify(typeof s === "string" ? s : [...s]));
for (const [s, message] of [
  ["", "line 1, column 1: the text ends too early"], ["[1,\n  2,\n]", "line 3, column 1: a value is expected here"], ['{"a":1,\n "b" 2}', "line 2, column 6: a `:` is expected here"], ["[1 2]", "line 1, column 4: a `,` or `]` is expected here"],
  ['{"a":1 2}', "line 1, column 8: a `,` or `}` is expected here"], ["{1}", "line 1, column 2: a name in quotes is expected here"], ["1 2", "line 1, column 3: nothing but white space may follow the value"], ['"a\nb"', "line 1, column 3: a control character in a string has to be written as an escape"],
  ['"\\q"', "line 1, column 2: there is no such escape"], ['["\\ud800"]', "line 1, column 3: half of a surrogate pair"], ["-x", "line 1, column 2: a digit is expected here"], ["012", "line 1, column 1: a number cannot begin with 0 and another digit"], ["[1e999]", "line 1, column 2: this number is too large"],
  [bytes('"a', 0xff, '"'), "line 1, column 3: this is not UTF-8"], ['["abc', "line 1, column 6: the text ends too early"], ["[1", "line 1, column 3: the text ends too early"],
]) assert.equal(again(s), `!${message}`);

// ----- Levels -----

const nest = (n, a = "[", b = "]") => a.repeat(n) + b.repeat(n);
assert.equal(again(nest(256)), nest(256));
assert.equal(again(nest(257)), "!line 1, column 257: too many lists and objects inside each other");
assert.ok(again("[".repeat(1000000)).startsWith("!line 1, column 257"));
assert.ok(again('{"a":'.repeat(1000000)).startsWith("!line 1, column"));
assert.deepEqual([deep("1", 0), deep("[]", 0), deep("[]", 1), deep("[[]]", 1), deep('[{"a":[]}]', 3), deep('[{"a":[]}]', 2), deep(nest(600), 600)], [true, false, true, false, true, false, true]);

// ----- Random documents and what mutations make of them, against Node -----

const LETTERS = ["a", "B", " ", '"', "\\", "/", "\n", "\t", "\0", "\x1f", "\x7f", "é", "€", "😀", "\u2028", "\uffff", "{", "}", "[", "]", ",", ":", "u", "\b", "\f"];
const string = () => Array.from({ length: random(8) }, () => pick(LETTERS)).join("");
const floats = new Float64Array(1), bits = new BigUint64Array(floats.buffer);
const num = () => {
  switch (random(5)) {
    case 0: return random(1000) - 500;
    case 1: return (random(4294967296) - 2147483648) * random(2097152);
    case 2: return (random(2000000) - 1000000) / 10 ** random(12);
    case 3: return random(1000) * 10 ** (random(40) - 20);
    default: bits[0] = (BigInt(random(4294967296)) << 32n) | BigInt(random(4294967296)); return Number.isFinite(floats[0]) ? floats[0] : 0;
  }
};
const value = (d) => {
  switch (random(d > 0 ? 8 : 5)) {
    case 0: return null; case 1: return random(2) === 0; case 2: return string(); case 3: case 4: return num();
    case 5: case 6: return Array.from({ length: random(5) }, () => value(d - 1));
    default: return Object.fromEntries(Array.from({ length: random(5) }, () => [string(), value(d - 1)]));
  }
};
/** Written with white space and escapes where they are allowed. */
const write = (v) => {
  const s = () => pick(["", "", "", " ", "\n", "\t ", "\r\n"]);
  const str = (t) => `"${[...t].map((c) => (random(4) === 0 ? [...Array(c.length).keys()].map((i) => { const h = c.charCodeAt(i).toString(16).padStart(4, "0"); return `\\u${random(2) ? h : h.toUpperCase()}`; }).join("") : JSON.stringify(c).slice(1, -1))).join("")}"`;
  if (typeof v === "string") return str(v);
  if (Array.isArray(v)) return `[${s()}${v.map((x) => `${s()}${write(x)}${s()}`).join(",")}]`;
  if (v && typeof v === "object") return `{${s()}${Object.entries(v).map(([k, x]) => `${s()}${str(k)}${s()}:${s()}${write(x)}${s()}`).join(",")}}`;
  return JSON.stringify(v);
};
const parse = (s) => { try { return { v: JSON.parse(s) }; } catch { return null; } };
let good = 0, bad = 0;
for (let i = 0; i < 20000; i++) {
  const v = value(4), s = write(v), got = again(s);
  assert.deepEqual(JSON.parse(got), JSON.parse(s), s);
  assert.equal(again(got), got); // written once, it stays as it is
  // One or two changes: both parsers have to agree whether it still is JSON, and on what it says.
  let m = s;
  for (let n = 1 + random(2); n > 0; n--) {
    const at = random(m.length + 1), len = random(3);
    m = m.slice(0, at) + pick(["", "", ",", ":", '"', "\\", "0", "1", "-", ".", "e", "[", "]", "{", "}", " ", "\n", "\x01", "null", "u", "\\ud83d", "\ufeff"]) + m.slice(at + len);
  }
  m = m.toWellFormed();
  const theirs = parse(m), ours = again(m);
  if (ours[0] === "!") {
    bad++;
    // What is refused although Node takes it: half pairs and what is too large.
    if (theirs) assert.match(ours, /half of a surrogate pair|this number is too large/, m);
  } else { good++; assert.ok(theirs, m); assert.deepEqual(JSON.parse(ours), theirs.v, m); }
}
assert.ok(good > 2000 && bad > 2000, `${good} ${bad}`);
for (let i = 0; i < 20000; i++) {
  const x = num();
  assert.ok(Object.is(JSON.parse(number(x)), x), String(x));
  const t = string();
  assert.equal(JSON.parse(quote(t)), t);
}
assert.deepEqual([number(NaN), number(Infinity), number(-Infinity)], ["null", "null", "null"]);
assert.equal(quote(bytes("a", 0xff, "b", 0xe2, 0x82)), '"a\ufffdb\ufffd"');

// ----- Looking and building -----

assert.equal(points('{"points":[{"x":1,"y":2,"name":"a","on":false},{"x":1.5,"y":"2","name":3,"on":0},{"x":9007199254740993,"name":null},7,null,{"x":1,"x":2}]}'),
  '{"points":[{"x":1,"y":2.0,"name":"a","on":false},{"x":-1,"y":0.5,"name":"none","on":true},{"x":9007199254740993,"y":0.5,"name":"none","on":true},{"x":-1,"y":0.5,"name":"none","on":true},{"x":-1,"y":0.5,"name":"none","on":true},{"x":2,"y":0.5,"name":"none","on":true}],"more":[]}');
assert.equal(points('{"points":7}'), '{"points":[],"more":[]}');
for (const [s, want] of [["{}", '{"new":1}'], ['{"a":1}', '{"a":1,"new":1}'], ["[1,[2]]", '{"new":1}'], ['"s"', '{"new":1}'], ["null", '{"new":1}'], ["1.5", '{"new":1}'], ["true", '{"new":1}'], ["3", '{"new":1}']]) assert.equal(put_on(s), want);
assert.deepEqual(app.live(), { blocks: 0, bytes: 0 });

if (process.argv.includes("--time")) {
  const doc = JSON.stringify(Array.from({ length: 5000 }, (_, i) => ({ id: i, name: `Name ${i}`, score: i / 7, tags: ["a", "b"], ok: true })));
  for (const [n, f] of [["vow, read and write", again], ["node, read and write", (s) => JSON.stringify(JSON.parse(s))]]) for (let i = 0; i < 4; i++) { const t = performance.now(); f(doc); console.log(n, doc.length, (performance.now() - t).toFixed(2), "ms"); }
}
