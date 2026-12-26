// `std/path.vow` against `path.posix` of Node, and `is_local` against `path.win32`, too.
import { posix, win32 } from "node:path";
import { finish, pick, random, same } from "./peer.mjs";

const list = ["a", "b", "a", "b", "/", "/", "/", "/", ".", ".", "..", "...", ".a", "a.b", "- ", "\\", "C:", "c:", "1:"];
const some = () => Array.from({ length: random(9) }, () => pick(list)).join("");
// Node keeps a `/` at the end, and counts more than one of them before a name as part of its parent.
const bare = (p) => p.replace(/(.)\/+$/, "$1");
const climbs = (p) => /^\.\.(\/|$)/.test(p);

for (let i = 0; i < 15_000; i++) {
  const a = some(), b = some(), clean = bare(posix.normalize(a)), other = bare(posix.normalize(b));
  same("normal", a, "", clean);
  same("join", a, b, bare(posix.join(a, b === "" ? "" : a === "" ? b : "/" + b)));
  same("resolve", a, b, b.startsWith("/") ? other : bare(posix.join(a, b)));
  same("name", a, "", posix.basename(a));
  same("parent", a, "", posix.dirname(a).replace(/(.)\/+$/, "$1").replace(/^\/+$/, "/"));
  same("extension", a, "", posix.extname(a));
  same("stem", a, "", posix.basename(a).slice(0, posix.basename(a).length - posix.extname(a).length));
  const disk = /^[a-z]:/i.test(a) || /^[a-z]:/i.test(clean);
  const local = a !== "" && !a.startsWith("/") && !climbs(clean) && !disk && !a.includes("\\");
  same("local", a, "", local ? "yes" : "no");
  // What it lets through stays in a directory on Windows, too, joined to it or opened there.
  const root = "Q:\\r\\s";
  for (const there of [win32.resolve(root, a), win32.resolve(root, clean), win32.join(root, a)]) {
    if (local && there !== root && !there.startsWith(root + "\\")) throw new Error(`${JSON.stringify(a)} is ${there} on Windows`);
  }
  // Node takes the directory it runs in for the start of a relative path: here a deep one, whose names appear nowhere else.
  const cwd = "/x1/x2/x3/x4/x5/x6/x7/x8/x9", way = posix.relative(posix.join(cwd, a), posix.join(cwd, b)) || ".";
  if (a.startsWith("/") && b.startsWith("/")) same("relative", a, b, posix.relative(a, b) || ".");
  else if (a.startsWith("/") !== b.startsWith("/")) same("relative", a, b, "none");
  else same("relative", a, b, /x\d/.test(way) ? "none" : way);
}
finish();
