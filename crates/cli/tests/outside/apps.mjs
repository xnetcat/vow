// `node apps.mjs MODULE CASE`: several programs of `tasks.vow` in one process, and what is left when one has ended. See `tasks.rs`.
import { readFileSync, readdirSync, writeSync } from "node:fs";
import net from "node:net";
import dgram from "node:dgram";
import { loadVow } from "../../../../web/vow.js";

const [path, what] = process.argv.slice(2);
const bytes = readFileSync(path);
const say = (text) => writeSync(1, `${text}\n`);
const load = (args, stdout = (text) => writeSync(1, text)) => loadVow(bytes, { args, stdout });
const until = async (f) => { while (!f()) await new Promise((r) => setTimeout(r, 2)); };
const listeners = () => process.listenerCount("SIGINT") + process.listenerCount("SIGTERM");

/** Runs the program with `args`, and stops it when it has asked `from[name]` for a socket, which does not listen then. */
async function stopped(from, name, args) {
  const make = from[name];
  let closed = false;
  const app = await load(args, () => {});
  from[name] = (...of) => { const made = make(...of); made.on("close", () => { closed = true; }); queueMicrotask(() => app.stop()); from[name] = make; return made; };
  await app.main().then(() => { throw new Error("it has ended"); }, () => {});
  say("stopped");
  // The process ends when nothing is open any more, and closing is told.
  await until(() => closed);
  say("free");
}

const cases = {
  // The same where a connection hears that it is open only after a while. One that was refused by then hears that first.
  "flood-late"() {
    const { on } = net.Socket.prototype;
    net.Socket.prototype.on = function (name, hear) {
      // Node itself listens with `once`, and begins to read then.
      if (name !== "connect" || hear.listener) return on.call(this, name, hear);
      return on.call(this, name, () => setTimeout(() => { if (!this.destroyed) hear(); }, 2));
    };
    return cases.flood();
  },
  // How many files and sockets the process has open at most.
  async flood() {
    let most = 0;
    // Windows has no list of them, and FreeBSD one of the first three, but Node knows its sockets.
    const sockets = () => process.getActiveResourcesInfo().filter((name) => name.startsWith("TCP")).length;
    const open = ["win32", "freebsd"].includes(process.platform) || process.env.VOW_COUNT ? sockets : () => readdirSync("/dev/fd").length;
    const before = open(), look = setInterval(() => { most = Math.max(most, open() - before); }, 5);
    const status = await (await load(["flood"])).main();
    clearInterval(look);
    say(`${status} ${most > 1000 && most < 1200 ? "bounded" : most}`);
  },
  server: () => stopped(net, "createServer", ["serve", "0"]),
  datagrams: () => stopped(dgram, "createSocket", ["binds"]),
  async signals() {
    for (const app of [await load(["signal"]), await load(["signal"])]) app.main();
    await until(() => listeners() === 4);
    await until(() => listeners() === 0);
    say("no listener");
  },
  async "one-ends"() {
    const [a, b] = [await load(["signal"], () => {}), await load(["signal"], (text) => { if (text !== "ready\n") writeSync(1, text); })];
    a.main().catch(() => {});
    b.main();
    await until(() => listeners() === 4);
    await a.stop();
    if (listeners() === 2) say("one is left");
    await until(() => listeners() === 0);
    say("no listener");
  },
  // The second signal comes when the first one was heard, and the program is about to give up listening.
  async "two-at-once"() {
    const remove = process.removeListener;
    process.removeListener = (name, hear) => {
      if (name === "SIGINT") hear();
      return remove.call(process, name, hear);
    };
    (await load(["signal"])).main();
  },
};
await cases[what]();
