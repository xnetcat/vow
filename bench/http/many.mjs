// The same server in Node: `node many.mjs PORT PROCESSES`.
import cluster from "node:cluster";
import http from "node:http";

const [port, processes] = process.argv.slice(2).map(Number);
if (processes > 1 && cluster.isPrimary) {
  let ready = 0;
  cluster.on("listening", () => { if (++ready === processes) console.log("ready"); });
  for (let i = 0; i < processes; i++) cluster.fork();
  process.on("SIGTERM", () => { for (const w of Object.values(cluster.workers)) w.kill(); process.exit(0); });
} else {
  const headers = { "content-type": "text/plain; charset=utf-8", "content-length": 13 };
  http.createServer((q, r) => { r.writeHead(200, headers); r.end("Hello, world\n"); }).listen(port, "127.0.0.1", () => { if (processes === 1) console.log("ready"); });
}
