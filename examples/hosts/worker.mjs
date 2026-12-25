// A Cloudflare Worker that answers with the export `quote` of main.vow; wrangler.toml belongs to it.
// First: vow build main.vow --target wasm --loader -o shop.wasm
import { loadVow } from "./vow.js";
// Workers compile no modules while they run: this is one that is compiled already.
import module from "./shop.wasm";

let shop;

export default {
  async fetch(request) {
    if (request.method !== "POST") return new Response(null, { status: 405, headers: { allow: "POST" } });
    const order = new Uint8Array(await request.arrayBuffer());
    if (order.length > 100_000) return new Response(null, { status: 413 });
    // One program serves all requests of this instance of the worker.
    const { exports } = await (shop ??= loadVow(module));
    try {
      return new Response(exports.quote(order), { headers: { "content-type": "application/json" } });
    } catch (error) {
      // A program that ended itself, for want of memory, cannot be called again.
      shop = undefined;
      console.error(error);
      return new Response(null, { status: 500 });
    }
  },
};
