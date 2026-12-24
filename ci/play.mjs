#!/usr/bin/env node
// Says whether the compiler in a page (site/play) gives the same answers as `vow`: every program below examples/ and
// those of the tests that are wrong on purpose go through both. Compared are what `check` says (codes, places, texts,
// declarations, laws, axioms), the WebAssembly module, byte by byte, and what the programs with an expected output write.
//
//   cargo build --release -p vow-cli && site/play/build.py && node ci/play.mjs
//   node ci/play.mjs bank.vow rejected/          only programs with this in their names
//
// VOW=/path/to/vow and PLAY=/path/to/dist name other builds. Node 22, nothing else.

import { execFile } from "node:child_process";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { pathToFileURL } from "node:url";

const ROOT = path.dirname(import.meta.dirname);
const VOW = path.resolve(process.env.VOW ?? path.join(ROOT, "target/release/vow"));
const PLAY = path.resolve(process.env.PLAY ?? path.join(ROOT, "site/play/dist"));
const { startPlay } = await import(pathToFileURL(path.join(PLAY, "play.js")));
const wanted = process.argv.slice(2);
const AT_ONCE = Math.max(1, Math.min(4, Math.floor(os.availableParallelism() / 2)));

/** What belongs to a program: `dir`, in which both see it, the file it starts with, and the texts of all files. */
function program(file) {
  // A directory of the examples is one program, with its packages.
  const single = !fs.existsSync(path.join(path.dirname(file), "main.vow"));
  const dir = path.dirname(file), files = {};
  const add = (at) => {
    for (const e of fs.readdirSync(path.join(dir, at), { withFileTypes: true })) {
      const name = path.join(at, e.name);
      if (e.isDirectory()) add(name);
      else if (/\.vow$|^vow\.(pkg|lock)$/.test(e.name)) files[name] = fs.readFileSync(path.join(dir, name), "utf8");
    }
  };
  const root = path.basename(file);
  // A file alone brings the ones beside it that it imports.
  const follow = (name) => {
    if (files[name] !== undefined || !fs.existsSync(path.join(dir, name))) return;
    files[name] = fs.readFileSync(path.join(dir, name), "utf8");
    for (const [, other] of files[name].matchAll(/^import "([\w/.-]+\.vow)"/gm)) if (!other.startsWith("std/")) follow(path.join(path.dirname(name), other));
  };
  if (single) follow(root);
  else add("");
  // `play.js` starts with main.vow, else with the first file.
  return { name: path.relative(ROOT, file), dir, root, files: { [root]: files[root], ...files } };
}

function programs() {
  const found = [];
  const add = (dir, deep) => {
    for (const e of fs.readdirSync(dir, { withFileTypes: true })) {
      const at = path.join(dir, e.name);
      if (e.isDirectory() && deep) {
        if (fs.existsSync(path.join(at, "main.vow"))) found.push(path.join(at, "main.vow"));
        else add(at, true);
      } else if (e.name.endsWith(".vow")) found.push(at);
    }
  };
  add(path.join(ROOT, "examples"), true);
  add(path.join(ROOT, "crates/cli/tests/rejected"), true);
  return found.filter((f) => wanted.length === 0 || wanted.some((w) => f.includes(w))).sort().map(program);
}

const native = (args, cwd, input) => new Promise((resolve) => {
  const child = execFile(VOW, args, { cwd, encoding: "buffer", maxBuffer: 1 << 28, timeout: 120_000, env: { ...process.env, VOW_CACHE_DIR: cache } }, (error, stdout, stderr) => {
    resolve({ code: error ? error.code : 0, stdout, stderr });
  });
  child.stdin.end(input);
});

/** Line and column of the unit `at`, as `vow check` counts them. */
function place(text, at) {
  const before = text.slice(0, at), line = before.split("\n").length;
  return [line, [...before.slice(before.lastIndexOf("\n") + 1)].length + 1];
}

const failures = [];
function same(name, what, ours, theirs) {
  const [a, b] = [ours, theirs].map((x) => (typeof x === "string" ? x : JSON.stringify(x, null, 1)));
  if (a === b) return true;
  const [la, lb] = [a.split("\n"), b.split("\n")], i = la.findIndex((l, k) => l !== lb[k]);
  failures.push(`${name}: ${what}`);
  console.log(`DIFFERENT ${name}: ${what}, from line ${i + 1}\n  here:   ${la.slice(i, i + 3).join("\n          ").slice(0, 600)}\n  native: ${lb.slice(i, i + 3).join("\n          ").slice(0, 600)}`);
  return false;
}

let checked = 0, rejected = 0, built = 0, ran = 0;
async function compare(play, p) {
  const { name, dir, root, files } = p;
  const said = await play.check(files);
  const theirs = JSON.parse((await native(["check", root, "--json"], dir)).stdout);
  const text = (file) => files[file] ?? "";
  // A dependency has its whole path, and the directory of the program is `/` here.
  const local = (s) => s.replaceAll(`${fs.realpathSync(dir)}/`, "/");
  const ours = said.diagnostics.map((d) => {
    const [[line, col], [endLine, endCol]] = [place(text(d.file), d.from), place(text(d.file), d.to)];
    return { code: d.code, message: d.message, file: d.file, line, col, end_line: endLine, end_col: endCol, notes: d.notes };
  });
  const sum = (x, diagnostics) => ({ ok: x.ok, diagnostics, declarations: x.declarations, axioms: x.axioms, laws: x.laws });
  same(name, "check", sum(said, ours), sum(theirs, theirs.diagnostics.map((d) => ({ ...d, message: local(d.message), file: local(d.file), notes: d.notes.map(local) }))));
  checked++;
  if (!said.ok) {
    rejected++;
    const { stderr } = await native(["check", root], dir);
    same(name, "the text of the diagnostics", said.diagnostics.map((d) => d.text).join(""), local(stderr.toString()).replace(/\d+ error\(s\)\n(more: vow guide [E\d ]+\n)?$/, ""));
    return;
  }

  const page = path.join(tmp, `${name.replaceAll("/", "-")}.wasm`);
  const made = await native(["build", root, "--target", "wasm", "-o", page], dir);
  const module = await play.build(files, { megabytes: null });
  if (!same(name, "whether it can be built", module.ok, made.code === 0) || !module.ok) return;
  built++;
  if (!Buffer.from(module.wasm).equals(fs.readFileSync(page))) same(name, "the module", `${module.wasm.length} bytes`, `${fs.statSync(page).size} other bytes`);
  fs.rmSync(page);

  const expected = path.join(dir, root.replace(/\.vow$/, ".expected"));
  if (!fs.existsSync(expected)) return;
  let streamed = "";
  const done = await play.run(files, { seconds: 60, onOutput: (t, stream) => { if (stream === 1) streamed += t; } });
  const run = await native(["run", root], dir);
  same(name, "the output", { code: done.code, output: done.output }, { code: run.code, output: run.stdout.toString() });
  same(name, "the output in pieces", streamed, done.output);
  ran++;
}

fs.mkdirSync(path.join(ROOT, "target/tmp"), { recursive: true });
const tmp = fs.mkdtempSync(path.join(ROOT, "target/tmp/play-"));
const cache = path.join(tmp, "cache");
const start = performance.now(), todo = programs();
try {
  await Promise.all(Array.from({ length: AT_ONCE }, async () => {
    const play = startPlay({ patience: 120 });
    await play.ready;
    for (let p; (p = todo.shift());) {
      try { await compare(play, p); } catch (error) { failures.push(p.name); console.log(`FAILED ${p.name}: ${error.stack}`); }
    }
    play.stop();
  }));
} finally {
  fs.rmSync(tmp, { recursive: true, force: true });
}
console.log(`${checked} programs checked, ${rejected} of them rejected; ${built} built, ${ran} ran; ${((performance.now() - start) / 1000).toFixed(0)} s`);
if (failures.length > 0) {
  console.log(`${failures.length} differences:\n  ${failures.join("\n  ")}`);
  process.exit(1);
}
if (checked === 0) process.exit(2);
console.log("the page gives the same answers as vow");
