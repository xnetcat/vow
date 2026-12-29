// Drives a headless Chromium over its debugging protocol from Node, without dependencies. For the tests
// and the benchmark. The browser is found in the cache of Playwright; the variable VOW_BROWSER names another.
// If that is a Firefox, it is driven over WebDriver BiDi (bidi.mjs): the same `Browser` and `Page` for the tests.
import { spawn } from "node:child_process";
import { existsSync, mkdirSync, readdirSync, rmSync } from "node:fs";
import { homedir } from "node:os";
import { basename, join } from "node:path";

/** The path of a browser, or null. */
export function findBrowser() {
  if (process.env.VOW_BROWSER) return existsSync(process.env.VOW_BROWSER) ? process.env.VOW_BROWSER : null;
  const cache = join(homedir(), ".cache", "ms-playwright");
  if (!existsSync(cache)) return null;
  const versions = (prefix) =>
    readdirSync(cache)
      .filter((d) => d.startsWith(prefix) && /^\d+$/.test(d.slice(prefix.length)))
      .sort((a, b) => Number(b.slice(prefix.length)) - Number(a.slice(prefix.length)));
  const candidates = [
    ...versions("chromium_headless_shell-").flatMap((d) => [
      join(cache, d, "chrome-headless-shell-linux64", "chrome-headless-shell"),
      join(cache, d, "chrome-linux", "headless_shell"),
    ]),
    ...versions("chromium-").flatMap((d) => [join(cache, d, "chrome-linux64", "chrome"), join(cache, d, "chrome-linux", "chrome")]),
  ];
  return candidates.find((p) => existsSync(p)) ?? null;
}

const KEYS = {
  Enter: { code: "Enter", keyCode: 13, text: "\r" },
  Tab: { code: "Tab", keyCode: 9 },
  Escape: { code: "Escape", keyCode: 27 },
  Backspace: { code: "Backspace", keyCode: 8 },
  Delete: { code: "Delete", keyCode: 46 },
  ArrowUp: { code: "ArrowUp", keyCode: 38 },
  ArrowDown: { code: "ArrowDown", keyCode: 40 },
  ArrowLeft: { code: "ArrowLeft", keyCode: 37 },
  ArrowRight: { code: "ArrowRight", keyCode: 39 },
  Home: { code: "Home", keyCode: 36 },
  End: { code: "End", keyCode: 35 },
  PageUp: { code: "PageUp", keyCode: 33 },
  PageDown: { code: "PageDown", keyCode: 34 },
  " ": { code: "Space", keyCode: 32, text: " " },
};
const MODIFIERS = { Alt: 1, Ctrl: 2, Meta: 4, Shift: 8 };

export class Browser {
  /** Starts a browser whose profile is in the new directory `dir`. `args`: more command line arguments, for a Chromium. */
  static async start(dir, args = []) {
    const path = findBrowser();
    if (!path) throw new Error("no browser found");
    if (/firefox/i.test(basename(path))) return (await import("./bidi.mjs")).Firefox.start(path, dir);
    const b = new Browser();
    b.name = "chromium";
    b.sessions = new Map();
    const address = await b.launch(path, [
      "--headless", "--no-sandbox", "--disable-gpu", "--disable-dev-shm-usage", "--no-first-run", "--no-default-browser-check",
      "--disable-background-networking", "--disable-component-update", "--disable-sync", "--disable-extensions", "--mute-audio",
      "--hide-scrollbars", "--remote-debugging-address=127.0.0.1", "--remote-debugging-port=0", `--user-data-dir=${dir}`,
      ...args, "about:blank",
    ], dir, /DevTools listening on (ws:\S+)/);
    await b.connect(address);
    return b;
  }

  /** Runs the program at `path` and gives the address that it writes to its standard error, found by `said`. */
  async launch(path, args, dir, said) {
    mkdirSync(dir, { recursive: true });
    const child = spawn(path, args, { stdio: ["ignore", "ignore", "pipe"], env: { ...process.env, MOZ_CRASHREPORTER_DISABLE: "1" } });
    Object.assign(this, { child, dir, waiting: new Map(), next: 1 });
    this.kill = () => { try { child.kill("SIGKILL"); } catch {} };
    process.on("exit", this.kill);
    const address = await new Promise((resolve, reject) => {
      let log = "";
      const timer = setTimeout(() => reject(new Error(`the browser did not start:\n${log}`)), 60000);
      child.stderr.on("data", (d) => {
        log += d;
        const m = said.exec(log);
        if (m) { clearTimeout(timer); resolve(m[1]); }
      });
      child.on("error", reject);
      child.on("exit", (code) => reject(new Error(`the browser ended with ${code}:\n${log}`)));
    });
    child.on("exit", (code, signal) => { for (const w of [...this.waiting.values()]) w.reject(new Error(`the browser ended with ${code ?? signal} before it answered ${w.method}`)); });
    return address;
  }

  async connect(address) {
    this.socket = new WebSocket(address);
    await new Promise((resolve, reject) => { this.socket.onopen = resolve; this.socket.onerror = () => reject(new Error("no connection to the browser")); });
    this.socket.onmessage = (e) => this.received(JSON.parse(e.data));
  }

  received(m) {
    if (m.id) {
      const w = this.waiting.get(m.id);
      this.waiting.delete(m.id);
      if (m.error) w?.reject(new Error(`${w.method}: ${m.error.message}`)); else w?.resolve(m.result);
    } else this.sessions.get(m.sessionId)?.event(m.method, m.params);
  }

  /** Rejects when no answer comes: a check that waits for ever says nothing about where it stands. */
  send(method, params = {}, sessionId, ms = 180000) {
    const id = this.next++;
    return new Promise((resolve, reject) => {
      const timer = setTimeout(() => {
        this.waiting.delete(id);
        reject(new Error(`no answer to ${method} within ${ms} ms: ${JSON.stringify(params).slice(0, 300)}`));
      }, ms);
      const done = (then) => (value) => { clearTimeout(timer); then(value); };
      this.waiting.set(id, { resolve: done(resolve), reject: done(reject), method, timer });
      this.socket.send(JSON.stringify({ id, method, params, sessionId }));
    });
  }

  /** A new page. `media`: what it is to prefer, as `{ "prefers-color-scheme": "dark" }`; `scripts: false`: it runs none of its own. */
  async page({ scripts = true, ...media } = {}) {
    const { browserContextId } = await this.send("Target.createBrowserContext");
    const { targetId } = await this.send("Target.createTarget", { url: "about:blank", browserContextId });
    const { sessionId } = await this.send("Target.attachToTarget", { targetId, flatten: true });
    const page = new Page(this, sessionId, targetId);
    this.sessions.set(sessionId, page);
    await page.send("Page.enable");
    await page.send("Runtime.enable");
    await page.send("Network.enable");
    await page.send("Log.enable");
    await page.send("Emulation.setEmulatedMedia", { features: Object.entries(media).map(([name, value]) => ({ name, value })) });
    if (!scripts) await page.send("Emulation.setScriptExecutionDisabled", { value: true });
    await page.send("Page.setInterceptFileChooserDialog", { enabled: true });
    return page;
  }

  async close() {
    // `exit` comes when the first process ends. Those that it started end a little later and may write into the directory until then,
    // even make it again. They hold the other end of stderr, so `close` comes after the last of them.
    const gone = new Promise((resolve) => this.child.on("close", resolve));
    let timer;
    const late = new Promise((resolve) => { timer = setTimeout(resolve, 10000); });
    // What nobody has waited for is not answered any more.
    for (const w of this.waiting.values()) clearTimeout(w.timer);
    this.waiting.clear();
    this.kill();
    await Promise.race([gone, late]);
    clearTimeout(timer);
    process.off("exit", this.kill);
    rmSync(this.dir, { recursive: true, force: true, maxRetries: 20, retryDelay: 50 });
  }
}

/** Whether a question to a page has no answer because the page went away meanwhile. The browser has more than one way to say so. */
const isGone = (e) => /Inspected target navigated|context was destroyed|Cannot find (default execution )?context|Promise was collected|no such (frame|realm)|destroyed before|DiscardedBrowsingContext/.test(e.message);

export class Page {
  constructor(browser, session, target) {
    Object.assign(this, { browser, session, target, listeners: [], errors: [], console: [], requests: [] });
  }

  send(method, params = {}) { return this.browser.send(method, params, this.session); }

  close() { return this.browser.send("Target.closeTarget", { targetId: this.target }); }

  event(method, params) {
    if (method === "Target.attachedToTarget" && params.targetInfo.type === "worker" && this.workers) { this.workers.now++; this.workers.ever++; }
    if (method === "Target.detachedFromTarget" && this.workers) this.workers.now--;
    if (method === "Runtime.exceptionThrown") {
      const d = params.exceptionDetails;
      this.errors.push(d.exception?.description ?? d.text);
    }
    if (method === "Runtime.consoleAPICalled") this.console.push(params.args.map((a) => a.value ?? a.description).join(" "));
    if (method === "Log.entryAdded" && params.entry.level === "error") this.errors.push(`${params.entry.text} ${params.entry.url ?? ""}`);
    if (method === "Network.requestWillBeSent") this.requests.push(params.request.url);
    this.heard(method, params);
  }

  heard(method, params) {
    this.listeners = this.listeners.filter((l) => !(l.method === method && l.test(params) && (l.resolve(params), true)));
  }

  /** Resolves with the next event `method` for which `test` holds. */
  once(method, test = () => true, ms = 30000) {
    return new Promise((resolve, reject) => {
      const timer = setTimeout(() => reject(new Error(`no ${method} within ${ms} ms`)), ms);
      this.listeners.push({ method, test, resolve: (p) => { clearTimeout(timer); resolve(p); } });
    });
  }

  async goto(url) {
    const loaded = this.once("Page.loadEventFired");
    const { errorText } = await this.send("Page.navigate", { url });
    if (errorText) { loaded.catch(() => {}); throw new Error(`${url}: ${errorText}`); }
    await loaded;
  }

  /** Begins to load the page, and does not wait for what it loads. */
  begin(url) { return this.send("Page.navigate", { url }); }

  /** The value of the expression (promises are awaited), which must be JSON. `pressed`: for the page the user has just pressed something. */
  async eval(expression, pressed = true) {
    const r = await this.send("Runtime.evaluate", { expression, awaitPromise: true, returnByValue: true, userGesture: pressed });
    if (r.exceptionDetails) throw new Error(`${r.exceptionDetails.exception?.description ?? r.exceptionDetails.text}\n in ${expression.slice(0, 300)}`);
    return r.result.value;
  }

  /** Calls the function `f` in the page. */
  call(f, ...args) { return this.eval(`(${f})(...${JSON.stringify(args)})`); }

  /** Waits until the expression is true, in this page or in the one that comes after it. */
  async until(expression, ms = 15000) {
    const end = Date.now() + ms;
    for (;;) {
      if (await this.eval(expression).catch((e) => { if (!isGone(e)) throw e; })) return;
      if (Date.now() > end) throw new Error(`not true within ${ms} ms: ${expression}`);
      await new Promise((r) => setTimeout(r, 20));
    }
  }

  /** Waits until a program takes what the form of the page sends: a submit that it prevents says that it runs. A Firefox sends
   * a form for an event that a script made, too, so the event is prevented here as well, after the program has had it. */
  submitTaken() {
    return this.until(`(() => {
      let prevented;
      addEventListener("submit", (e) => { prevented = e.defaultPrevented; e.preventDefault(); }, { once: true });
      document.querySelector("form").dispatchEvent(new SubmitEvent("submit", { bubbles: true, cancelable: true }));
      return prevented;
    })()`);
  }

  /** Two animation frames: everything that an event started is on the page. A page that the event left has none. */
  async frame() {
    await this.eval("new Promise((r) => requestAnimationFrame(() => requestAnimationFrame(() => r(0))))").catch((e) => { if (!isGone(e)) throw e; });
  }

  /** Presses a key: "Enter", "a", "Alt+ArrowUp". */
  async key(name) {
    const parts = name.length > 1 ? name.split("+") : [name];
    const key = parts.pop();
    let modifiers = 0;
    for (const m of parts) modifiers |= MODIFIERS[m];
    const k = KEYS[key] ?? { code: /[a-z]/i.test(key) ? `Key${key.toUpperCase()}` : "", keyCode: /[a-z0-9]/i.test(key) ? key.toUpperCase().charCodeAt(0) : 0, text: key };
    const text = modifiers & ~MODIFIERS.Shift ? undefined : k.text;
    const base = { key, code: k.code, windowsVirtualKeyCode: k.keyCode, modifiers };
    await this.send("Input.dispatchKeyEvent", { type: text ? "keyDown" : "rawKeyDown", text, ...base });
    await this.send("Input.dispatchKeyEvent", { type: "keyUp", ...base });
    await this.frame();
  }

  /** Types a text into the element with the focus, as key presses. */
  async type(text) { for (const c of text) await this.key(c); }

  /** The middle of the element, scrolled into view. */
  async middle(selector) {
    const r = await this.call((s) => {
      const e = document.querySelector(s);
      if (!e) return null;
      e.scrollIntoView({ block: "nearest", behavior: "instant" });
      const b = e.getBoundingClientRect();
      return { x: b.x + b.width / 2, y: b.y + b.height / 2 };
    }, selector);
    if (!r) throw new Error(`no element ${selector}`);
    return r;
  }

  /** Clicks with the mouse on the middle of the element. */
  async click(selector, { modifiers = 0, button = "left" } = {}) {
    const { x, y } = await this.middle(selector);
    await this.mouse("mouseMoved", x, y);
    for (const type of ["mousePressed", "mouseReleased"]) await this.mouse(type, x, y, { button, modifiers });
    await this.frame();
  }

  /** One step of the mouse: "mouseMoved", "mousePressed" or "mouseReleased". */
  mouse(type, x, y, { button = type === "mouseMoved" ? undefined : "left", buttons, modifiers } = {}) {
    return this.send("Input.dispatchMouseEvent", { type, x, y, button, buttons, clickCount: 1, modifiers });
  }

  size(width, height, scale = 1) {
    return this.send("Emulation.setDeviceMetricsOverride", { width, height, deviceScaleFactor: scale, mobile: width < 600 });
  }

  /** Runs the script `source` in every document before its own. */
  beforeLoad(source) { return this.send("Page.addScriptToEvaluateOnNewDocument", { source }); }

  /** Resolves when the next document is loaded. */
  loaded(ms) { return this.once("Page.loadEventFired", () => true, ms); }

  /** Resolves when the frame has gone to another address. */
  navigated() { return this.once("Page.frameNavigated"); }

  /** Writes `text` where the focus is, as pasting does. */
  insertText(text) { return this.send("Input.insertText", { text }); }

  /** Requests for addresses like these, with `*`, fail from now on; none of them with `[]`. */
  block(urls) { return this.send("Network.setBlockedURLs", { urls }); }

  /** The workers that the page has and has had, `{ now, ever }`, from the next document on. */
  async countWorkers() {
    this.workers = { now: 0, ever: 0 };
    await this.send("Target.setAutoAttach", { autoAttach: true, waitForDebuggerOnStart: false, flatten: true });
    return this.workers;
  }

  /** Resolves when the page opens a dialog for files, which is not shown. `many`: it takes more than one, `take(paths)` chooses these, and `leave()` closes it without any. */
  async fileDialog() {
    const { mode, backendNodeId } = await this.once("Page.fileChooserOpened");
    return {
      many: mode === "selectMultiple",
      take: (files) => this.send("DOM.setFileInputFiles", { files, backendNodeId }),
      leave: async () => {
        const { object } = await this.send("DOM.resolveNode", { backendNodeId });
        await this.send("Runtime.callFunctionOn", { objectId: object.objectId, functionDeclaration: "function () { this.dispatchEvent(new Event('cancel')); }" });
      },
    };
  }

  /** What is used with a screen reader, `[{ role, name, description, level }]`, or null where the protocol cannot tell. */
  async roles() {
    const { nodes } = await this.send("Accessibility.getFullAXTree");
    return nodes.filter((n) => !n.ignored).map((n) => ({ role: n.role?.value, name: n.name?.value ?? "", description: n.description?.value ?? "", level: n.properties?.find((p) => p.name === "level")?.value.value }));
  }

  async screenshot(full = false) {
    const { data } = await this.send("Page.captureScreenshot", { format: "png", captureBeyondViewport: full });
    return Buffer.from(data, "base64");
  }
}
