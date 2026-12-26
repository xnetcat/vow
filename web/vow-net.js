/**
 * vow-net.js: sockets, pipes and signals for a program with threads, in Node, Bun and Deno. vow-threads.js loads it.
 *
 * It runs on the thread that loaded the program and uses `node:net` and `node:dgram`. A thread of the program asks for an
 * operation and sleeps until it has the result, so an operation that waits is a promise here.
 *
 * You may use, copy and change this file for any purpose, without conditions: web/LICENSE.
 * SPDX-License-Identifier: 0BSD
 */

const { process } = globalThis;
const net = process.getBuiltinModule("node:net"), dgram = process.getBuiltinModule("node:dgram");

const IN = 1, OUT = 4, ERROR = 8, HANGUP = 16, INVALID = 32; // what `poll` asks and tells
const SIGNALS = { 1: "SIGHUP", 2: "SIGINT", 3: "SIGQUIT", 10: "SIGUSR1", 12: "SIGUSR2", 15: "SIGTERM" };
const PIPE = 1 << 16; // the bytes that a pipe holds, and the most that one operation gives to a connection
const QUEUE = 4096; // the most connections that wait to be accepted, as in Linux
const DATAGRAMS = 1 << 20; // the bytes of datagrams that wait to be received; more are lost, as they are in a system
const cost = (data) => data.length + 512; // an empty one takes room, too

/**
 * The operations by their numbers on Linux, and what `systemCalls` in vow.js does with a file whose kind is `socket` or
 * `pipe`. `file` gives the file of a handle, `add` makes a handle, `at` and `words` are the memory, and `oserr` makes an error.
 */
export function sockets({ file, add, at, words, oserr }) {
  const all = new Set(); // files that have to be closed at the end
  const pending = new Set(); // how to give up what waits
  const leaving = new Set(); // connections that the program has closed, and that still send

  const make = (f) => {
    Object.assign(f, { users: 1, waiting: new Set(), nonblock: false });
    all.add(f);
    return f;
  };
  const wake = (f) => { for (const look of [...f.waiting]) look(); };

  /**
   * What `test` gives, as soon as that is not `undefined`; it is asked again whenever something happened to one of `files`.
   * After `ms` milliseconds, or never if that is negative, it is what `late` gives.
   */
  function when(files, test, ms, late) {
    const now = test();
    if (now !== undefined) return now;
    if (ms === 0) return late();
    return new Promise((resolve, reject) => {
      let timer;
      const stop = () => {
        clearTimeout(timer);
        pending.delete(stop);
        for (const f of files) f.waiting.delete(look);
      };
      const settle = (f) => {
        let value;
        try { value = f(); } catch (error) { stop(); reject(error); return; }
        if (value !== undefined) { stop(); resolve(value); }
      };
      const look = () => settle(test);
      for (const f of files) f.waiting.add(look);
      pending.add(stop);
      if (ms > 0 && ms < 2 ** 31) timer = setTimeout(() => settle(late), ms);
    });
  }
  const fails = (code) => () => { throw oserr(code); };
  /** For reading (`IN`) or writing (`OUT`): with the limit that the program set. */
  const soon = (f, what, test, late = "EAGAIN") => when([f], test, f.nonblock ? 0 : (what === IN ? f.reading : f.writing) || -1, fails(late));

  // ----- Addresses -----

  /** The `sockaddr` of `len` bytes at `addr`. */
  function address(addr, len) {
    if (len < 16n) throw oserr("EINVAL");
    const w = words(addr, len), family = w.getUint16(0, true), port = w.getUint16(2);
    if (family === 2) return { family: 4, port, host: [4, 5, 6, 7].map((i) => w.getUint8(i)).join(".") };
    if (family !== 10) throw oserr("EAFNOSUPPORT");
    if (len < 28n) throw oserr("EINVAL");
    return { family: 6, port, host: [8, 10, 12, 14, 16, 18, 20, 22].map((i) => w.getUint16(i).toString(16)).join(":") };
  }
  /** Writes one, and its length at `size`, which holds how much room there is. */
  function named(addr, size, { family, host, port }) {
    const bytes = new Uint8Array(28), w = new DataView(bytes.buffer), six = family === 6 || family === "IPv6";
    w.setUint16(0, six ? 10 : 2, true);
    w.setUint16(2, port);
    if (six) groups(host).forEach((x, i) => w.setUint16(8 + 2 * i, x));
    else host.split(".").forEach((x, i) => w.setUint8(4 + i, Number(x)));
    const length = six ? 28 : 16, room = words(size, 4), n = Math.min(room.getUint32(0, true), length);
    at(addr, n).set(bytes.subarray(0, n));
    room.setUint32(0, length, true);
    return 0;
  }
  /** The eight numbers of an IPv6 address as text. */
  function groups(text) {
    const part = (s) => s.split(":").filter((x) => x !== "").flatMap((x) => {
      if (!x.includes(".")) return [Number.parseInt(x, 16)];
      const [a, b, c, d] = x.split(".").map(Number);
      return [a * 256 + b, c * 256 + d];
    });
    const [head, tail] = text.replace(/%.*/, "").split("::").map(part);
    return tail === undefined ? head : [...head, ...Array(8 - head.length - tail.length).fill(0), ...tail];
  }

  // ----- Sockets -----

  const socketOf = (h) => {
    const f = file(h);
    if (f.kind !== "socket") throw oserr("ENOTSOCK");
    return f;
  };
  const socket = (family, stream, more = {}) => make({ kind: "socket", family, stream, reading: 0, writing: 0, error: null, ...more });

  /** Has the connection `s` tell `f` what happens to it. */
  function attach(f, s) {
    f.socket = s;
    s.on("readable", () => wake(f));
    s.on("drain", () => wake(f));
    s.on("end", () => { f.ended = true; wake(f); });
    s.on("error", (e) => { f.error ??= e.code ?? "EIO"; wake(f); });
    s.on("close", () => { f.closed = true; wake(f); });
    return f;
  }
  /** What happened to a connection, told once. */
  const broken = (f) => {
    const code = f.error;
    f.error = null;
    if (code !== null) throw oserr(code);
  };
  /** What has arrived, if anything has. */
  const arrived = (f) => {
    if (!f.rest?.length && !f.deaf) f.rest = f.socket?.read();
    return f.rest?.length ? f.rest : null;
  };

  function receive(f, to) {
    if (!f.socket || f.connecting) throw oserr("ENOTCONN");
    return soon(f, IN, () => {
      const data = arrived(f);
      if (data && to.length > 0) {
        const n = Math.min(data.length, to.length);
        to.fresh().set(data.subarray(0, n));
        f.rest = data.subarray(n);
        return n;
      }
      if (to.length === 0) return 0;
      if (f.ended || f.deaf) return 0;
      broken(f);
      return f.closed ? 0 : undefined;
    });
  }
  function send(f, bytes) {
    if (!f.socket || f.connecting) throw oserr(f.stream ? "EPIPE" : "EDESTADDRREQ");
    return soon(f, OUT, () => {
      broken(f);
      if (f.mute || f.closed || f.socket.destroyed) throw oserr("EPIPE");
      if (f.socket.writableNeedDrain) return undefined;
      const n = Math.min(bytes.length, PIPE);
      f.socket.write(bytes.subarray(0, n));
      return n;
    });
  }

  /** Waits until `f.done` says how it went to start something: true, or the name of an error. */
  const started = (f) => when([f], () => {
    if (f.done === undefined) return undefined;
    if (f.done !== true) throw oserr(f.done);
    return 0;
  }, -1);

  function bind(h, addr, len) {
    const f = socketOf(h), { host, port, family } = address(addr, len);
    if (f.bound || f.socket) throw oserr("EINVAL");
    if (family !== f.family) throw oserr("EAFNOSUPPORT");
    return f.stream ? listenAt(f, host, port) : bindAt(f, host, port);
  }
  function listenAt(f, host, port) {
    f.bound = { host, port };
    f.queue = [];
    f.room = 0;
    f.done = undefined;
    const server = f.server = net.createServer({ allowHalfOpen: true }, (s) => {
      // These engines take every connection at once, whatever `listen` says, and before it.
      if (f.queue.length >= f.room || f.gone) { s.on("error", () => {}); s.resetAndDestroy(); return; }
      f.queue.push(attach(socket(f.family, true), s));
      wake(f);
    });
    server.on("error", (e) => { f.done ??= e.code ?? "EIO"; wake(f); });
    server.on("listening", () => {
      f.done = true;
      if (f.gone) server.close(); // before that there was nothing to close
      wake(f);
    });
    server.listen({ host, port, exclusive: true, ipv6Only: f.only6 ?? false });
    return started(f);
  }
  function bindAt(f, host, port) {
    f.bound = { host, port };
    f.queue = [];
    f.size = 0;
    f.done = undefined;
    const u = f.datagrams = dgram.createSocket({ type: f.family === 6 ? "udp6" : "udp4", ipv6Only: f.only6 ?? false, reuseAddr: f.reuse ?? false });
    u.on("message", (data, from) => {
      if (f.peer && !same(f.peer, from)) return;
      if (f.size + cost(data) > DATAGRAMS) return;
      f.size += cost(data);
      f.queue.push({ data, from: { family: from.family, host: from.address, port: from.port } });
      wake(f);
    });
    u.on("error", (e) => { if (f.done === undefined) f.done = e.code ?? "EIO"; else f.error ??= e.code ?? "EIO"; wake(f); });
    u.on("listening", () => {
      if (f.broadcast && !f.gone) u.setBroadcast(true);
      f.done = true;
      if (f.gone) u.close();
      wake(f);
    });
    u.bind({ address: host, port, exclusive: true });
    return started(f);
  }

  function connect(h, addr, len) {
    const f = socketOf(h);
    if (!f.stream) return peerOf(f, address(addr, len));
    if (f.socket && !f.connecting) {
      broken(f);
      throw oserr("EISCONN");
    }
    if (f.server?.listening && f.listens) throw oserr("EISCONN");
    if (!f.connecting) {
      const { host, port, family } = address(addr, len);
      if (family !== f.family) throw oserr("EAFNOSUPPORT");
      // 0.0.0.0 and :: are this machine, as they are for the system.
      const here = family === 6 ? "::1" : "127.0.0.1", any = groups2(host).every((x) => x === 0);
      const from = f.server ? { localAddress: f.bound.host, localPort: f.server.address()?.port } : {};
      f.server?.close();
      f.server = undefined;
      f.connecting = true;
      const s = net.connect({ host: any ? here : host, port, allowHalfOpen: true, ...from });
      s.on("connect", () => { f.connecting = false; wake(f); });
      attach(f, s);
      if (f.noDelay) s.setNoDelay(true);
      if (f.alive) s.setKeepAlive(true);
      if (f.nonblock) throw oserr("EINPROGRESS");
    } else if (f.nonblock && f.error === null) throw oserr("EALREADY");
    return soon(f, OUT, () => {
      if (f.error !== null) {
        f.socket = undefined;
        f.connecting = false;
      }
      broken(f);
      return f.connecting ? undefined : 0;
    }, "EINPROGRESS");
  }
  /** A socket for datagrams that is connected takes them from there alone, and what is written to it goes there. */
  async function peerOf(f, to) {
    if (to.family !== f.family) throw oserr("EAFNOSUPPORT");
    if (!f.datagrams) await bindAt(f, f.family === 6 ? "::" : "0.0.0.0", 0);
    f.peer = to;
    return 0;
  }
  const same = (a, b) => a.port === b.port && groups2(a.host).join() === groups2(b.address).join();
  const groups2 = (host) => (host.includes(":") ? groups(host) : host.split(".").map(Number));

  function accept(h) {
    const f = socketOf(h);
    if (!f.listens) throw oserr("EINVAL");
    return soon(f, IN, () => {
      if (f.stopped) throw oserr("EINVAL");
      const next = f.queue.shift();
      return next && add(next);
    });
  }

  function shutdown(h, how) {
    const f = socketOf(h);
    if (f.listens) { // whoever waits in `accept` comes back
      f.stopped = true;
      stopServer(f);
      wake(f);
      return 0;
    }
    if (!f.socket || f.connecting || f.closed) throw oserr("ENOTCONN");
    if (how !== 1n) f.deaf = true;
    if (how !== 0n) {
      f.mute = true;
      f.socket.end();
    }
    wake(f);
    return 0;
  }

  function option(h, level, name, addr) {
    const f = socketOf(h), w = words(addr, 16), on = w.getInt32(0, true) !== 0;
    switch (`${level}/${name}`) {
      case "1/2": f.reuse = on; break;
      case "1/6": if (f.done === true) f.datagrams?.setBroadcast(on); f.broadcast = on; break;
      case "1/9": f.alive = on; f.socket?.setKeepAlive(on); break;
      case "1/13": f.resets = on && w.getInt32(4, true) === 0; break;
      case "1/20": case "1/21": {
        const ms = Number(w.getBigInt64(0, true)) * 1000 + Math.ceil(Number(w.getBigInt64(8, true)) / 1000);
        if (ms < 0) throw oserr("EDOM");
        f[name === 20n ? "reading" : "writing"] = ms;
        break;
      }
      case "6/1": f.noDelay = on; f.socket?.setNoDelay(on); break;
      case "41/26": f.only6 = on; break;
      default: throw oserr("ENOPROTOOPT");
    }
    return 0;
  }

  function near(h, addr, size) {
    const f = socketOf(h), zero = { family: f.family, host: f.family === 6 ? "::" : "0.0.0.0", port: 0 };
    if (f.socket) return named(addr, size, f.socket.localAddress ? { family: f.family, host: f.socket.localAddress, port: f.socket.localPort } : zero);
    const a = (f.done === true ? (f.server ?? f.datagrams)?.address() : null) ?? null;
    return named(addr, size, a ? { family: f.family, host: a.address, port: a.port } : zero);
  }
  function far(h, addr, size) {
    const s = socketOf(h).socket;
    if (!s?.remoteAddress) throw oserr("ENOTCONN");
    return named(addr, size, { family: s.remoteFamily, host: s.remoteAddress, port: s.remotePort });
  }

  async function sendTo(h, addr, len, flags, to, size) {
    const f = socketOf(h), bytes = at(addr, len).slice();
    if (f.stream) return send(f, bytes);
    if (size === 0n) throw oserr("EDESTADDRREQ");
    const { host, port, family } = address(to, size);
    if (family !== f.family) throw oserr("EAFNOSUPPORT");
    if (port === 0) throw oserr("EINVAL");
    if (!f.datagrams) await bindAt(f, family === 6 ? "::" : "0.0.0.0", 0);
    return datagram(f, bytes, { host, port });
  }
  const datagram = (f, bytes, { host, port }) => new Promise((resolve, reject) => {
    f.datagrams.send(bytes, port, host, (e) => (e ? reject(oserr(e.code ?? "EIO")) : resolve(bytes.length)));
  });
  async function receiveFrom(h, addr, len, flags, from, size) {
    const f = socketOf(h);
    if (f.stream) return receive(f, target(addr, len));
    if (!f.datagrams) await bindAt(f, f.family === 6 ? "::" : "0.0.0.0", 0);
    return next(f, target(addr, len), (x) => named(from, size, x));
  }
  /** Takes the next datagram, and tells `from` who sent it. */
  const next = (f, to, from) => soon(f, IN, () => {
    broken(f);
    const first = f.queue.shift();
    if (!first) return undefined;
    f.size -= cost(first.data);
    const n = Math.min(first.data.length, to.length);
    to.fresh().set(first.data.subarray(0, n));
    from(first.from);
    return n;
  });
  /** Where to read to. The memory may have grown before something arrives. */
  const target = (addr, len) => ({ length: Number(len), fresh: () => at(addr, len) });

  function stopServer(f) {
    f.server?.close();
    for (const waiting of f.queue.splice(0)) close(waiting);
  }
  function close(f) {
    all.delete(f);
    f.gone = true;
    if (f.kind === "pipe") {
      f.pipe[f.end] = false;
      wake(f.other);
    } else if (f.socket) {
      if (f.connecting) f.socket.destroy();
      else if (f.resets) f.socket.resetAndDestroy();
      else {
        const s = f.socket;
        leaving.add(s);
        s.on("close", () => leaving.delete(s));
        s.destroySoon();
      }
    } else if (f.server) stopServer(f);
    else if (f.done === true) f.datagrams?.close();
    wake(f);
  }

  // ----- Pipes -----

  function pipe(addr) {
    const both = { IN: true, OUT: true, parts: [], size: 0 };
    const [r, w] = ["IN", "OUT"].map((end) => make({ kind: "pipe", pipe: both, end }));
    r.other = w;
    w.other = r;
    const to = words(addr, 8);
    to.setInt32(0, add(r), true);
    to.setInt32(4, add(w), true);
    return 0;
  }
  function fromPipe(f, to) {
    if (f.end !== "IN") throw oserr("EBADF");
    const p = f.pipe;
    return soon(f, IN, () => {
      if (p.size === 0) return p.OUT && to.length > 0 ? undefined : 0;
      const n = Math.min(p.parts[0].length, to.length);
      to.fresh().set(p.parts[0].subarray(0, n));
      if (n === p.parts[0].length) p.parts.shift(); else p.parts[0] = p.parts[0].subarray(n);
      p.size -= n;
      wake(f.other);
      return n;
    });
  }
  function toPipe(f, bytes) {
    if (f.end !== "OUT") throw oserr("EBADF");
    const p = f.pipe;
    return soon(f, OUT, () => {
      if (!p.IN) throw oserr("EPIPE");
      if (bytes.length === 0) return 0;
      if (p.size >= PIPE) return undefined;
      const n = Math.min(bytes.length, PIPE - p.size);
      p.parts.push(bytes.subarray(0, n));
      p.size += n;
      wake(f.other);
      return n;
    });
  }

  // ----- Waiting for one of several -----

  /** What of `asked` is so for the file `f`. */
  function ready(f, asked) {
    if (f.kind === "stdin") throw oserr("ENOSYS"); // Node cannot tell without taking it
    let is = IN | OUT;
    if (f.kind === "pipe") {
      const p = f.pipe;
      if (f.end === "IN") is = (p.size > 0 ? IN : 0) | (p.OUT ? 0 : HANGUP);
      else is = (p.size < PIPE ? OUT : 0) | (p.IN ? 0 : ERROR);
    } else if (f.kind === "socket") {
      if (f.listens) is = (f.queue.length > 0 ? IN : 0) | (f.stopped ? IN | HANGUP : 0);
      else if (!f.stream) is = OUT | (f.queue?.length > 0 ? IN : 0);
      else if (!f.socket) is = OUT | HANGUP;
      else if (f.error !== null) is = IN | OUT | ERROR | HANGUP;
      else if (f.connecting) is = 0;
      else {
        is = (arrived(f) || f.ended || f.deaf || f.closed ? IN : 0) | (f.closed || f.mute || !f.socket.writableNeedDrain ? OUT : 0) | (f.closed ? HANGUP : 0);
      }
    }
    return is & (asked | ERROR | HANGUP);
  }
  /** `poll` of the `n` entries at `addr`: a handle that is less than 0 is none. */
  function poll(addr, n, ms) {
    const w = words(addr, 8 * n), entries = [];
    for (let i = 0; i < n; i++) {
      const h = w.getInt32(8 * i, true);
      if (h < 0) continue;
      let f = null;
      try { f = file(h); } catch { /* INVALID */ }
      entries.push({ i, f, asked: w.getInt16(8 * i + 4, true) });
    }
    const test = (always) => () => {
      const found = entries.map(({ f, asked }) => (f ? ready(f, asked) : INVALID)), count = found.filter((x) => x !== 0).length;
      if (count === 0 && !always) return undefined;
      const to = words(addr, 8 * n);
      for (let i = 0; i < n; i++) to.setInt16(8 * i + 6, 0, true);
      entries.forEach(({ i }, k) => to.setInt16(8 * i + 6, found[k], true));
      return count;
    };
    return when(entries.map((e) => e.f).filter((f) => f?.waiting), test(false), ms, test(true));
  }

  // ----- Signals -----

  const signals = { waiting: new Set() }, came = new Set(), heard = new Map();
  const setOf = (addr) => {
    const bits = words(addr, 8).getBigUint64(0, true);
    return Array.from({ length: 64 }, (_, i) => i + 1).filter((n) => (bits >> BigInt(n - 1)) & 1n);
  };
  function mask(how, addr) {
    const set = setOf(addr);
    if (how !== 0n && how !== 1n) throw oserr("EINVAL");
    if (set.some((n) => !SIGNALS[n])) throw oserr("EINVAL");
    for (const n of set) {
      if (how === 0n && !heard.has(n)) {
        const hear = () => { came.add(n); wake(signals); };
        heard.set(n, hear);
        process.on(SIGNALS[n], hear);
      } else if (how === 1n && heard.has(n)) {
        process.removeListener(SIGNALS[n], heard.get(n));
        heard.delete(n);
        // One that came and that nobody took does now what it does without a listener.
        if (came.delete(n) && process.listenerCount(SIGNALS[n]) === 0) process.kill(process.pid, SIGNALS[n]);
      }
    }
    return 0;
  }
  function signal(addr) {
    const set = setOf(addr);
    return when([signals], () => {
      const n = set.find((x) => came.has(x));
      came.delete(n);
      return n;
    }, -1);
  }

  return {
    operations: {
      7: (addr, n, ms) => poll(addr, 2, Number(ms)),
      271: (addr, size, time) => {
        const w = words(time, 16), ms = Number(w.getBigInt64(0, true)) * 1000 + Math.ceil(Number(w.getBigInt64(8, true)) / 1e6);
        if (ms < 0) throw oserr("EINVAL");
        return poll(addr, Number(size) / 8, Math.min(ms, 2 ** 31 - 1));
      },
      14: mask,
      16: (h, what, addr) => {
        const f = file(h);
        if (!f.waiting) throw oserr("EINVAL");
        f.nonblock = words(addr, 4).getInt32(0, true) !== 0;
        return 0;
      },
      41: (family, kind) => {
        const type = Number(kind) & 15;
        if (family !== 2n && family !== 10n) throw oserr("EAFNOSUPPORT");
        if (type !== 1 && type !== 2) throw oserr("EPROTONOSUPPORT");
        return add(socket(family === 10n ? 6 : 4, type === 1));
      },
      42: connect,
      44: sendTo,
      45: receiveFrom,
      48: shutdown,
      49: bind,
      50: async (h, room) => {
        const f = socketOf(h);
        if (!f.stream) throw oserr("EOPNOTSUPP");
        if (f.socket) throw oserr("EINVAL");
        if (!f.server) await listenAt(f, f.family === 6 ? "::" : "0.0.0.0", 0);
        f.room = Math.min(Math.max(Number(BigInt.asIntN(32, room)), 1), QUEUE);
        f.listens = true;
        return 0;
      },
      51: near,
      52: far,
      54: option,
      128: signal,
      288: accept,
      293: pipe,
    },
    read: (f, addr, len) => {
      const to = target(addr, len);
      if (f.kind === "pipe") return fromPipe(f, to);
      if (!f.stream && !f.peer) throw oserr("EINVAL");
      return f.stream ? receive(f, to) : next(f, to, () => {});
    },
    write: (f, addr, len) => {
      const bytes = at(addr, len).slice();
      if (f.kind === "pipe") return toPipe(f, bytes);
      return f.peer ? datagram(f, bytes, f.peer) : send(f, bytes);
    },
    close,
    /** The program has ended: nothing waits any more, and what was sent goes out. */
    over() {
      for (const stop of [...pending]) stop();
      for (const f of [...all]) close(f);
      // The process ends when all of that is sent, but not later for a side that does not take it.
      if (leaving.size > 0) setTimeout(() => { for (const s of leaving) s.destroy(); }, 2000).unref();
      for (const [n, hear] of heard) process.removeListener(SIGNALS[n], hear);
      heard.clear();
    },
  };
}
