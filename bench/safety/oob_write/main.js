const scores = new Int32Array(4);
const i = (process.argv.length - 1) * 4;
scores[i] = 999; // a typed array drops the write
console.log("stored", scores[i]);
