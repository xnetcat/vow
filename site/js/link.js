// A program in the address of the playground: packed, so that a link is a program and no server has it. SPDX-License-Identifier: 0BSD
export async function pack(s) {
  const z = new Response(new Blob([s]).stream().pipeThrough(new CompressionStream("deflate-raw"))), all = new Uint8Array(await z.arrayBuffer());
  let bytes = "";
  for (let i = 0; i < all.length; i += 8192) bytes += String.fromCharCode(...all.subarray(i, i + 8192));
  return btoa(bytes).replace(/\+/g, "-").replace(/\//g, "_").replace(/=+$/, "");
}
export async function unpack(s) {
  const b = Uint8Array.from(atob(s.replace(/-/g, "+").replace(/_/g, "/")), (c) => c.charCodeAt(0));
  // A short link can unpack to very much: no program has more than this.
  let room = 1 << 20;
  const most = new TransformStream({ transform(part, to) { if ((room -= part.length) < 0) throw new Error("the program in the link is too long"); to.enqueue(part); } });
  return await new Response(new Blob([b]).stream().pipeThrough(new DecompressionStream("deflate-raw")).pipeThrough(most)).text();
}
/** The hash for a program: its text, or an object of files whose first one is the main one. */
export const hash = async (files) => `#p=${await pack(typeof files === "string" ? files : Object.keys(files).length === 1 && files["main.vow"] !== undefined ? files["main.vow"] : `{"files":${JSON.stringify(Object.entries(files))}}`)}`;
/** The files of a hash, or null. */
export async function files(h) {
  const given = /^#p=(.+)$/.exec(h)?.[1];
  if (!given) return null;
  const s = await unpack(given);
  if (!s.startsWith('{"files":')) return { "main.vow": s };
  const all = JSON.parse(s).files;
  if (!Array.isArray(all) || !all.length || !all.every((f) => Array.isArray(f) && /^[\w-]+(\/[\w-]+)*\.vow$/.test(f[0]) && typeof f[1] === "string")) throw new Error("the link has no program");
  return Object.fromEntries(all);
}
