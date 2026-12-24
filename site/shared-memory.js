// A service worker for the playground, for hosts that cannot send headers of their own, such as GitHub Pages. Threads share
// memory, and browsers allow that only on pages that came with these two headers. It keeps and changes nothing else.
// The playground registers it with the first program that needs threads. SPDX-License-Identifier: 0BSD
addEventListener("install", () => skipWaiting());
addEventListener("activate", (e) => e.waitUntil(clients.claim()));
addEventListener("fetch", (e) => {
  if (new URL(e.request.url).origin !== location.origin) return;
  e.respondWith(fetch(e.request).then((r) => {
    const headers = new Headers(r.headers);
    headers.set("Cross-Origin-Opener-Policy", "same-origin");
    headers.set("Cross-Origin-Embedder-Policy", "require-corp");
    const empty = [101, 204, 205, 304].includes(r.status);
    return new Response(empty ? null : r.body, { status: r.status, statusText: r.statusText, headers });
  }));
});
