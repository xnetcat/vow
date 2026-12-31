// `std/winpath.vow` against `path.win32` of Node.
import { win32 } from "node:path";
import { finish, pick, random, same } from "./peer.mjs";

const list = ["a", "b", "A", "B", "/", "\\", "/", "\\", ".", "..", "...", ".a", "a.b", "- ", "C:"];
const starts = ["", "", "", "C:", "c:", "C:\\", "d:/", "D:", "\\\\s\\t", "//s/t/", "\\\\S\\T\\", "\\\\s//u\\", "\\\\s\\\\\\t", "/\\s\\t/", "\\", "/"];
const some = () => pick(starts) + Array.from({ length: random(8) }, () => pick(list)).join("");
// A machine has a share of its own.
const plain = (p) => !/^\\\\[^\\/]/.test(p) || /^\\\\[sS][\\/]+[tTuU]([\\/]|$)/.test(p);
// Only two `\` begin a machine here, and for Node a `/` does so, too.
const local = (p) => /^\\\\[^\\/]/.test(p) ? p : p.replace(/^[\\/]+/, "/");
const machine = /^\\\\[^/]+\/[^/]+/;
const ours = (p) => {
  let q = p.replace(/^[\\/]{2}(?=[^\\/])/, "\0").replaceAll("\\", "/").replace("\0", "\\\\").replace(/^(\\\\[^/]+)\/+/, "$1/");
  // Node puts it in front of every name with a `:`, also where that is no disk.
  if (/^\.\/(?![A-Za-z]:)./.test(q)) q = q.slice(2).replace(/^\/+/, "");
  // Node keeps a `/` at the end. The one behind a disk or a machine is the root.
  const root = /^(\\\\[^/]+\/[^/]+\/|[A-Za-z]:\/|\/|)/.exec(q)[0];
  return root + q.slice(root.length).replace(/\/+$/, "");
};
const disk = (p) => /^[A-Za-z]:/.exec(p)?.[0].toLowerCase() ?? /^\\\\[^/]+\/[^/]+/.exec(ours(win32.normalize(p)))?.[0].toLowerCase() ?? "";
const rooted = (p) => win32.isAbsolute(p);

let made = 0;
while (made < 15_000) {
  const given = some(), other = some();
  if (!plain(given) || !plain(other)) continue;
  const a = local(given), b = local(other);
  made++;
  const clean = ours(win32.normalize(a));
  same("normal", given, "", clean);
  // For Node `\a` is absolute, although it does not say on which disk.
  same("absolute", given, "", rooted(a) && disk(a) !== "" ? "yes" : "no");
  // Node takes the place of a machine for a name in it.
  const bare = machine.test(ours(a)) ? ours(a).replace(machine, "") : a;
  same("name", given, "", win32.basename(bare));
  const above = ours(win32.dirname(a).replace(/(.)[\\/]+$/, (all, c) => c === ":" || machine.test(ours(all)) ? c + "/" : c));
  const parent = above.replace(/^([A-Za-z]:)$/, "$1.").replace(/^(\\\\[^/]+\/[^/]+)$/, "$1/");
  // The text of the parent is not clean, so it is compared by what it means.
  same("above", given, "", ours(win32.normalize(parent)));
  if (a !== "") {
    // `C:` and a name are for Node a name at the root of the disk, and `\` and a name one of a machine.
    const from = /^[A-Za-z]:$/.test(a) ? a + ".\\" : /[\\/]$/.test(a) ? a : a + "\\";
    same("join", given, other, ours(win32.normalize(from + b.replace(/^[\\/]+/, ""))));
  }
  // Node asks the system for the directory of a disk: here one whose names appear nowhere else.
  if (rooted(a) && disk(a) !== "") {
    const far = disk(b) !== "" && !rooted(b) && disk(b) !== disk(a);
    if (!far) {
      const there = ours(win32.resolve(a, b));
      // The disk has the letter of `a`, large or small.
      const own = disk(b) !== "" && rooted(b) ? ours(win32.normalize(b)) : there.replace(/^[A-Za-z]:/, a.slice(0, 2));
      same("resolve", given, other, own);
    }
    if (rooted(b) && disk(b) === disk(a)) {
      const way = ours(win32.relative(a, b)) || ".";
      same("relative", given, other, /^[A-Za-z]:/.test(way) ? "./" + way : way);
    }
    else if (rooted(b) && disk(b) !== "") same("relative", given, other, "none");
  }
}
finish();
