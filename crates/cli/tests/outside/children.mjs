// The programs that a script starts. They end with the script, however it ends, and the script ends after `LIMIT_MS`: a peer that
// waits for ever would otherwise hold the test. Then, and after an exception, it says what each program had said.
import { execFileSync, spawn as start } from "node:child_process";
import net from "node:net";
import readline from "node:readline";

/** The memory that a program has now, in KB. Linux and macOS have the same `ps`; only Linux has `/proc`. */
export const memory = (p) => {
  if (process.platform !== "win32") return Number(execFileSync("ps", ["-o", "rss=", "-p", String(p.pid)], { encoding: "latin1" }));
  // "peer.exe","4711","Console","1","12,345 K"
  const line = execFileSync("tasklist", ["/FI", `PID eq ${p.pid}`, "/FO", "CSV", "/NH"], { encoding: "latin1" });
  return Number(line.trim().split('","')[4].replace(/\D/g, ""));
};

const LAST = 4000;
const all = [];

export const spawn = (command, args = [], options = {}) => {
  const p = start(command, args, options);
  const one = { p, what: [command, ...args].join(" ").slice(0, 300), said: { stdout: "", stderr: "" }, over: "still running" };
  all.push(one);
  // Listens to what others read, and does not begin to read itself.
  for (const name of ["stdout", "stderr"]) {
    const s = p[name];
    if (!s) continue;
    const emit = s.emit;
    s.emit = function (event, ...rest) {
      if (event === "data") one.said[name] = (one.said[name] + String(rest[0].slice(-LAST))).slice(-LAST);
      return emit.call(this, event, ...rest);
    };
  }
  p.on("exit", (code, signal) => {
    one.over = `ended with ${signal ?? code}`;
    // Of those that have ended the last ones are enough.
    const ended = all.filter((o) => o.over !== "still running");
    if (ended.length > 4) all.splice(all.indexOf(ended[0]), 1);
  });
  p.on("error", (e) => (one.over = String(e)));
  return p;
};

const tell = () => {
  for (const { what, said, over } of all) {
    console.log(`--- ${what}: ${over}`);
    for (const [name, text] of Object.entries(said)) if (text) console.log(`${name}: ${JSON.stringify(text)}`);
  }
};

// 13: Node has nothing left to do, and the script still waits for something.
process.on("exit", (code) => { if (code === 13) tell(); for (const { p, over } of all) if (over === "still running") p.kill("SIGKILL"); });
process.on("uncaughtException", (e) => { console.log(e); tell(); process.exit(1); });
const limit = Number(process.env.LIMIT_MS ?? 0);
if (limit) setTimeout(() => {
  console.log(`not done after ${limit / 1000} s; open: ${process.getActiveResourcesInfo().join(" ")}`);
  tell();
  process.exit(1);
}, limit).unref();

export const freePort = () => new Promise((r) => { const s = net.createServer().listen(0, "127.0.0.1", () => { const { port } = s.address(); s.close(() => r(port)); }); });

// `start` gets a port and starts a program that opens it and then prints a line; `said` has its lines. Something else can take the port after it
// was found free. The program ends then, and gets another one.
export async function begin(start, tries = 10) {
  const port = await freePort();
  const p = start(port), said = [];
  const up = await new Promise((r) => {
    readline.createInterface({ input: p.stdout }).on("line", (l) => { said.push(l); r(true); });
    p.on("close", () => r(false));
  });
  if (up) return { p, port, said };
  if (tries <= 1) throw new Error("the server ended before it said that it is there");
  return begin(start, tries - 1);
}
