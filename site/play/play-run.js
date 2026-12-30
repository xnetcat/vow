/**
 * play-run.js: runs one program for play.js, in a worker of its own, or in the page when the program has threads.
 *
 * It takes `{ wasm, input, args, env }`, and sends `{ began }` when the program starts, `{ stream, text }` for what it
 * writes and `{ end }` when it has ended. While a program without threads runs nothing else happens here, so there is no later moment for what was
 * kept back: a piece is sent when it is written, except when there are so many that the page could not follow.
 *
 * You may use, copy and change this file for any purpose, without conditions: web/LICENSE.
 * SPDX-License-Identifier: 0BSD
 */

import { loadVow } from "./vow.js";

const SPAN = 100, FREE = 40, FULL = 1 << 15; // in SPAN milliseconds FREE pieces go as they are, then only when there are FULL characters

/** Runs a program, and gives what ends it. `post` gets the messages. */
export function runProgram({ wasm, input, args, env }, post) {
  const decoders = [1, 2].map(() => new TextDecoder());
  const kept = ["", ""];
  let since = 0, sent = 0;
  let app = null, stopped = false;

  function flush() {
    for (const i of [0, 1]) {
      if (kept[i]) post({ stream: i + 1, text: kept[i] });
      kept[i] = "";
    }
  }

  function output(stream, bytes) {
    const i = stream - 1;
    if (kept[1 - i]) flush(); // the two streams stay in order
    kept[i] += decoders[i].decode(bytes, { stream: true });
    const now = performance.now();
    if (now - since > SPAN) [since, sent] = [now, 0];
    if (sent < FREE || kept[i].length >= FULL) {
      sent++;
      flush();
    }
  }

  async function run() {
    let end;
    try {
      app = await loadVow(wasm, { output, stdin: input, args, env });
      if (stopped) return app.stop();
      post({ began: true });
      if (app.instance.exports.main) end = { code: await app.main() };
      else end = { code: 126, errors: "the program has no `main` to run\n" };
    } catch (error) {
      end = { code: 126, errors: `${error?.message ?? error}\n` };
    }
    for (const i of [0, 1]) kept[i] += decoders[i].decode();
    flush();
    post({ end });
  }

  run();
  return () => {
    stopped = true;
    app?.stop();
  };
}

const node = globalThis.process?.getBuiltinModule?.("node:worker_threads").parentPort;
if (node || globalThis.WorkerGlobalScope) {
  // A program that waits uses shared memory of its own for that, which a page has only under this name when it is
  // isolated. This worker is allowed to wait in any case.
  globalThis.SharedArrayBuffer ??= new WebAssembly.Memory({ initial: 0, maximum: 0, shared: true }).buffer.constructor;
  if (node) node.once("message", (m) => runProgram(m, (said) => node.postMessage(said)));
  else globalThis.onmessage = ({ data }) => runProgram(data, (said) => globalThis.postMessage(said));
}
