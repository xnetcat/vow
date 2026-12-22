const cache = new Map(); // entries are never removed
let sum = 0;
for (let request = 0; request < 200; request++) {
  const buf = new Uint8Array(1 << 20).fill(1);
  cache.set(request, buf);
  sum += buf[0];
}
console.log(sum);
