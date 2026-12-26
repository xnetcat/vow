// A Cloudflare Worker that answers with the export `quote` of main.vow; wrangler.toml belongs to it.
// First: vow build main.vow --target wasm --loader -o shop.wasm
import { loadVow } from "./vow.js";
// Workers compile no modules while they run: this is one that is compiled already.
import module from "./shop.wasm";

const MOST = 100_000;
let shop;

/** The body of the request, or null as soon as it is longer than `MOST`. */
async function read(request) {
  const pieces = [];
  let size = 0;
  for await (const piece of request.body ?? []) {
    size += piece.length;
    if (size > MOST) return null; // this cancels the rest
    pieces.push(piece);
  }
  const all = new Uint8Array(size);
  let at = 0;
  for (const piece of pieces) { all.set(piece, at); at += piece.length; }
  return all;
}

export default {
  async fetch(request) {
    if (request.method !== "POST") return new Response(null, { status: 405, headers: { allow: "POST" } });
    let order;
    try { order = await read(request); } catch { return new Response(null, { status: 400 }); }
    if (!order) return new Response(null, { status: 413 });
    // One program serves all requests of this instance of the worker.
    const mine = (shop ??= loadVow(module));
    try {
      const { exports } = await mine;
      return new Response(exports.quote(order), { headers: { "content-type": "application/json" } });
    } catch (error) {
      // A program that ended itself, for want of memory, cannot be called again.
      if (shop === mine) shop = undefined;
      console.error(error);
      return new Response(null, { status: 500 });
    }
  },
};
