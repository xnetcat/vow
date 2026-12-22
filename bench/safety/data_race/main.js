const { Worker, isMainThread, workerData } = require("node:worker_threads");
const N = 20000000;
if (isMainThread) {
  const shared = new SharedArrayBuffer(5 * 4); // 4 buckets and a start counter
  const workers = [0, 1].map(() => new Worker(__filename, { workerData: shared }));
  Promise.all(workers.map((w) => new Promise((done) => w.on("exit", done)))).then(() => {
    console.log(new Int32Array(shared, 0, 4).reduce((a, b) => a + b));
  });
} else {
  const counts = new Int32Array(workerData);
  Atomics.add(counts, 4, 1);
  while (Atomics.load(counts, 4) < 2);
  for (let i = 0; i < N; i++) counts[i % 4]++;
}
