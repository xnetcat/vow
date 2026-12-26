// An HTTP server in Node that answers with the export `quote` of main.vow: node node.mjs PORT.
// First: vow build main.vow --target wasm --loader -o shop.wasm
import { readFile } from "node:fs/promises";
import { createServer } from "node:http";
import { loadVow } from "./vow.js";

const MOST = 100_000;
const module = await WebAssembly.compile(await readFile(new URL("shop.wasm", import.meta.url)));
let shop = loadVow(module);

/** Answers the order `body`. */
async function answer(body, response) {
  const mine = (shop ??= loadVow(module));
  try {
    const { exports } = await mine;
    // First the answer, and then its head: this may throw.
    const text = exports.quote(body);
    response.writeHead(200, { "content-type": "application/json" }).end(text);
  } catch (error) {
    // A program that ended itself, for want of memory, cannot be called again.
    if (shop === mine) shop = undefined;
    console.error(error);
    response.writeHead(500).end();
  }
}

createServer((request, response) => {
  // Without this a connection that breaks in the middle ends the server.
  request.on("error", () => {});
  response.on("error", () => {});
  if (request.method !== "POST") return response.writeHead(405, { allow: "POST" }).end();
  const pieces = [];
  let size = 0;
  request.on("data", (piece) => {
    if (size > MOST) return; // it is answered already, and what still comes is not kept
    size += piece.length;
    if (size > MOST) response.writeHead(413).end(); else pieces.push(piece);
  });
  request.on("end", () => { if (size <= MOST) answer(Buffer.concat(pieces), response); });
}).listen(Number(process.argv[2] ?? 8080), "127.0.0.1", function () {
  console.log(`http://127.0.0.1:${this.address().port}`);
});
