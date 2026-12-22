const table = [5, 5, 5, 5, 5, 5, 5, 5];
const key = (process.argv.length - 1) * 400000000 + 1;
const bucket = Math.imul(key, 31) % 8; // 32-bit integer hash
console.log(table[bucket]);
