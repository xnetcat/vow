// An HTTP server in Node that answers with the export `quote` of main.vow: node node.mjs PORT.
// First: vow build main.vow --target wasm --loader -o shop.wasm
import { readFile } from "node:fs/promises";
import { createServer } from "node:http";
import { loadVow } from "./vow.js";

const module = await WebAssembly.compile(await readFile(new URL("shop.wasm", import.meta.url)));
let shop = await loadVow(module);

createServer(async (request, response) => {
  const pieces = [];
  let size = 0;
  for await (const piece of request) {
    size += piece.length;
    if (size > 100_000) return response.writeHead(413).end();
    pieces.push(piece);
  }
  if (request.method !== "POST") return response.writeHead(405, { allow: "POST" }).end();
  try {
    response.writeHead(200, { "content-type": "application/json" }).end(shop.exports.quote(Buffer.concat(pieces)));
  } catch (error) {
    // A program that ended itself, for want of memory, cannot be called again.
    console.error(error);
    shop = await loadVow(module);
    response.writeHead(500).end();
  }
}).listen(Number(process.argv[2] ?? 8080), "127.0.0.1", function () {
  console.log(`http://127.0.0.1:${this.address().port}`);
});
