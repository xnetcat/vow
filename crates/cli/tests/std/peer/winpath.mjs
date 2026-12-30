// `std/winpath.vow` against `path.win32` of Node.
import { win32 } from "node:path";
import { finish, pick, random, same } from "./peer.mjs";

const list = ["a", "b", "A", "B", "/", "\\", "/", "\\", ".", "..", "...", ".a", "a.b", "- ", "C:"];
const starts = ["", "", "", "C:", "c:", "C:\\", "d:/", "D:", "\\\\s\\t", "//s/t/", "\\\\S\\T\\", "\\\\s\\u\\", "\\", "/"];
const some = () => pick(starts) + Array.from({ length: random(8) }, () => pick(list)).join("");
// `//a` and `\\s\t`, of which Windows makes more than the text says, are only in front, and with a machine of their own.
const plain = (p) => !/^[\\/]{2}/.test(p) || /^[\\/]{2}[sS][\\/][tTuU]([\\/]|$)/.test(p);
const machine = /^\\\\[^/]+\/[^/]+/;
const ours = (p) => {
  let q = p.replace(/^[\\/]{2}(?=[^\\/])/, "\0").replaceAll("\\", "/").replace("\0", "\\\\");
  // Node puts it in front of every name with a `:`, also where that is no disk.
  if (/^\.\/(?![A-Za-z]:)./.test(q)) q = q.slice(2);
  // Node keeps a `/` at the end. The one behind a disk or a machine is the root.
  const root = /^(\\\\[^/]+\/[^/]+\/|[A-Za-z]:\/|\/|)/.exec(q)[0];
  return root + q.slice(root.length).replace(/\/+$/, "");
};
const disk = (p) => /^[A-Za-z]:/.exec(p)?.[0].toLowerCase() ?? /^\\\\[^/]+\/[^/]+/.exec(ours(win32.normalize(p)))?.[0].toLowerCase() ?? "";
const rooted = (p) => win32.isAbsolute(p);

let made = 0;
while (made < 15_000) {
  const a = some(), b = some();
  if (!plain(a) || !plain(b)) continue;
  made++;
  const clean = ours(win32.normalize(a));
  same("normal", a, "", clean);
  // For Node `\a` is absolute, although it does not say on which disk.
  same("absolute", a, "", rooted(a) && disk(a) !== "" ? "yes" : "no");
  // Node takes the place of a machine for a name in it.
  const bare = machine.test(ours(a)) ? ours(a).replace(machine, "") : a;
  same("name", a, "", win32.basename(bare));
  const above = ours(win32.dirname(a).replace(/(.)[\\/]+$/, (all, c) => c === ":" || machine.test(ours(all)) ? c + "/" : c));
  const parent = above.replace(/^([A-Za-z]:)$/, "$1.").replace(/^(\\\\[^/]+\/[^/]+)$/, "$1/");
  // The text of the parent is not clean, so it is compared by what it means.
  same("normal", parent, "", ours(win32.normalize(parent)));
  if (a !== "") {
    // `C:` and a name are for Node a name at the root of the disk, and `\` and a name one of a machine.
    const from = /^[A-Za-z]:$/.test(a) ? a + ".\\" : /[\\/]$/.test(a) ? a : a + "\\";
    same("join", a, b, ours(win32.normalize(from + b.replace(/^[\\/]+/, ""))));
  }
  // Node asks the system for the directory of a disk: here one whose names appear nowhere else.
  if (rooted(a) && disk(a) !== "") {
    const far = disk(b) !== "" && !rooted(b) && disk(b) !== disk(a);
    if (!far) {
      const there = ours(win32.resolve(a, b));
      // The disk has the letter of `a`, large or small.
      const own = disk(b) !== "" && rooted(b) ? ours(win32.normalize(b)) : there.replace(/^[A-Za-z]:/, a.slice(0, 2));
      same("resolve", a, b, own);
    }
    if (rooted(b) && disk(b) === disk(a)) {
      const way = ours(win32.relative(a, b)) || ".";
      same("relative", a, b, /^[A-Za-z]:/.test(way) ? "./" + way : way);
    }
    else if (rooted(b) && disk(b) !== "") same("relative", a, b, "none");
  }
}
finish();
