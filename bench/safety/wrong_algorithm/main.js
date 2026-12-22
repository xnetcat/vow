const assert = require("node:assert");
function clamp(n, x) {
  const r = x < 0 ? 0 : x < n ? x : n;
  assert(0 <= r && r < n); // specification
  return r;
}
console.log(clamp(4, process.argv.length + 7));
