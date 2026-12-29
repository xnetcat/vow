// Drives a headless Firefox over WebDriver BiDi, which it speaks itself, with no program in between: the `Browser` and
// `Page` of cdp.mjs for it. VOW_BROWSER=/usr/bin/firefox chooses it.
import assert from "node:assert/strict";
import { mkdirSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import { Browser, Page } from "./cdp.mjs";

/** The keys that are not their own character, as WebDriver numbers them. */
const KEYS = {
  Alt: "\uE00A", Ctrl: "\uE009", Meta: "\uE03D", Shift: "\uE008", Enter: "\uE006", Tab: "\uE004", Escape: "\uE00C",
  Backspace: "\uE003", Delete: "\uE017", ArrowUp: "\uE013", ArrowDown: "\uE015", ArrowLeft: "\uE012", ArrowRight: "\uE014",
  Home: "\uE011", End: "\uE010", PageUp: "\uE00E", PageDown: "\uE00F",
};
/** As cdp.mjs takes them. */
const MODIFIERS = [[1, "Alt"], [2, "Ctrl"], [4, "Meta"], [8, "Shift"]];

/** Settings of a profile. What `Browser.page` takes can only be said for all of a browser here. */
function prefs(options) {
  return {
    "javascript.enabled": options.scripts !== false,
    // Scroll bars that take no room and are not seen, as in the Chromium of the tests: they fade, and then two pictures of one page differ.
    "ui.useOverlayScrollbars": 1,
    "layout.testing.scrollbars.always-hidden": true,
    "layout.css.prefers-color-scheme.content-override": options["prefers-color-scheme"] === "dark" ? 0 : 1,
    "ui.prefersReducedMotion": options["prefers-reduced-motion"] === "reduce" ? 1 : 0,
    // Nothing of its own goes to the network.
    "app.update.disabledForTesting": true,
    "datareporting.policy.dataSubmissionEnabled": false,
    "browser.shell.checkDefaultBrowser": false,
    "browser.startup.homepage_override.mstone": "ignore",
    "network.captive-portal-service.enabled": false,
    "network.connectivity-service.enabled": false,
  };
}

/** A value of the protocol as the JSON of it; what has no JSON, such as an element, is an empty object. An object that comes again has only its number, under which it is in `seen`. */
function value(v, seen = new Map()) {
  switch (v.type) {
    case "undefined": return undefined;
    case "null": return null;
    case "string": case "boolean": return v.value;
    case "number": return Number(v.value);
    case "array": case "object": {
      if (!v.value) {
        assert.ok(seen.has(v.internalId), `an ${v.type} without what is in it`);
        return seen.get(v.internalId);
      }
      const made = v.type === "array" ? [] : {};
      if (v.internalId) seen.set(v.internalId, made);
      if (v.type === "array") for (const x of v.value) made.push(value(x, seen));
      else for (const [k, x] of v.value) {
        const inner = value(x, seen), key = typeof k === "string" ? k : value(k, seen);
        // Not by `=`, which takes `__proto__` for something else.
        if (inner !== undefined) Object.defineProperty(made, key, { value: inner, enumerable: true, configurable: true, writable: true });
      }
      return made;
    }
    default: return {};
  }
}

export class Firefox extends Browser {
  /** `options`: what `page` takes, for every page of this browser. */
  static async start(path, dir, options = {}) {
    const b = new Firefox();
    Object.assign(b, { name: "firefox", path, options, pages: new Map(), parents: new Map(), realms: new Map(), others: new Map() });
    mkdirSync(dir, { recursive: true });
    writeFileSync(join(dir, "user.js"), Object.entries(prefs(options)).map(([name, v]) => `user_pref(${JSON.stringify(name)}, ${JSON.stringify(v)});\n`).join(""));
    const address = await b.launch(path, ["--headless", "--no-remote", "--remote-debugging-port=0", "--profile", dir, "about:blank"], dir, /WebDriver BiDi listening on (ws:\S+)/);
    await b.connect(`${address}/session`);
    await b.send("session.new", { capabilities: {} });
    await b.send("session.subscribe", {
      events: ["log.entryAdded", "network.beforeRequestSent", "network.responseCompleted", "network.fetchError",
        "browsingContext.contextCreated", "browsingContext.load", "script.realmCreated", "script.realmDestroyed", "input.fileDialogOpened"],
    });
    return b;
  }

  async page(options = this.options) {
    // Another browser for what is to be otherwise.
    const key = JSON.stringify(prefs(options));
    if (key !== JSON.stringify(prefs(this.options))) {
      if (!this.others.has(key)) this.others.set(key, Firefox.start(this.path, `${this.dir}-${this.others.size + 1}`, options));
      return (await this.others.get(key)).page(options);
    }
    const { userContext } = await this.send("browser.createUserContext");
    // A window of its own: a tab that is not in front draws no frames.
    const { context } = await this.send("browsingContext.create", { type: "window", userContext });
    const page = new FirefoxPage(this, undefined, context);
    this.pages.set(context, page);
    return page;
  }

  received(m) {
    if (m.type === "event") return this.event(m.method, m.params);
    const w = this.waiting.get(m.id);
    this.waiting.delete(m.id);
    if (m.type === "error") w?.reject(new Error(`${w.method}: ${m.error}: ${m.message}`)); else w?.resolve(m.result);
  }

  /** The page that a frame belongs to. */
  pageOf(context) {
    while (this.parents.get(context)) context = this.parents.get(context);
    return this.pages.get(context);
  }

  event(method, params) {
    if (method === "browsingContext.contextCreated") this.parents.set(params.context, params.parent);
    else if (method === "script.realmCreated") {
      if (params.type === "window") {
        this.realms.set(params.realm, { context: params.context });
        this.pages.get(params.context)?.heard(method, params);
      }
      if (params.type === "dedicated-worker") {
        const owner = this.realms.get(params.owners?.[0]);
        this.realms.set(params.realm, { context: owner?.context, worker: true });
        const workers = owner && !owner.worker && this.pageOf(owner.context)?.workers;
        if (workers) { workers.now++; workers.ever++; this.realms.get(params.realm).counted = workers; }
      }
    } else if (method === "script.realmDestroyed") {
      const gone = this.realms.get(params.realm);
      if (gone?.counted) gone.counted.now--;
      this.realms.delete(params.realm);
    } else {
      const context = params.context ?? params.source?.context ?? this.realms.get(params.source?.realm)?.context;
      const page = this.pageOf(context);
      // An error that leads to no page, such as one of a worker of a worker, counts for every page, so that none goes unseen.
      for (const p of page ? [page] : params.source ? this.pages.values() : []) p.event(method, params);
    }
  }

  async close() {
    for (const other of this.others.values()) await (await other).close();
    await super.close();
  }
}

class FirefoxPage extends Page {
  get context() { return this.target; }

  send(method) { assert.fail(`${method} is of the protocol of a Chromium`); }

  command(method, params) { return this.browser.send(method, { context: this.context, ...params }); }

  async close() {
    await this.command("browsingContext.close");
    this.browser.pages.delete(this.context);
  }

  event(method, params) {
    if (method === "log.entryAdded") {
      if (params.type === "console") this.console.push(params.args.map((a) => value(a)).join(" "));
      else if (params.level === "error") this.errors.push(params.text);
    } else if (method === "network.beforeRequestSent") {
      const { url, request } = params.request;
      this.requests.push(url);
      if (params.isBlocked) {
        const fails = this.blocked.some((pattern) => pattern.test(url));
        this.browser.send(fails ? "network.failRequest" : "network.continueRequest", { request }).catch(() => {});
      }
    } else if (method === "network.responseCompleted") {
      // A Chromium writes these two to its console; so that no test misses them here.
      if (params.response.status >= 400) this.errors.push(`Failed to load resource: the server responded with a status of ${params.response.status} ${params.request.url}`);
    } else if (method === "network.fetchError") {
      const why = params.errorText.replace("NS_ERROR_NET_RESET", "ERR_CONNECTION_RESET").replace("NS_ERROR_NET_EMPTY_RESPONSE", "ERR_EMPTY_RESPONSE").replace("NS_ERROR_", "ERR_");
      // A request that the page itself gave up is not an error.
      if (!why.includes("ABORT")) this.errors.push(`Failed to load resource: net::${why} ${params.request.url}`);
    }
    this.heard(method, params);
  }

  async goto(url) { await this.command("browsingContext.navigate", { url, wait: "complete" }); }

  begin(url) { return this.command("browsingContext.navigate", { url, wait: "none" }); }

  async eval(expression, pressed = true) {
    const r = await this.browser.send("script.evaluate", { expression, target: { context: this.context }, awaitPromise: true, userActivation: pressed });
    if (r.type === "exception") throw new Error(`${r.exceptionDetails.text}\n in ${expression.slice(0, 300)}`);
    return value(r.result);
  }

  perform(source) { return this.command("input.performActions", { actions: [source] }); }

  hold(type, keys) { return this.perform({ type: "key", id: "keyboard", actions: keys.map((k) => ({ type, value: KEYS[k] ?? k })) }); }

  // A Firefox never answers a question that waits for a frame of a document that has been left meanwhile. There is a new
  // document then, and nothing to wait for.
  async frame() {
    let listener;
    const left = new Promise((resolve) => {
      listener = { method: "script.realmCreated", test: () => true, resolve };
      this.listeners.push(listener);
    });
    await Promise.race([super.frame(), left]);
    this.listeners = this.listeners.filter((l) => l !== listener);
  }

  async key(name) {
    const parts = name.length > 1 ? name.split("+") : [name];
    await this.hold("keyDown", parts);
    await this.hold("keyUp", parts.reverse());
    await this.frame();
  }

  async mouse(type, x, y, { button = "left", modifiers = 0 } = {}) {
    const held = MODIFIERS.filter(([bit]) => modifiers & bit).map(([, name]) => name);
    const which = ["left", "middle", "right"].indexOf(button);
    const actions = [{ type: "pointerMove", x: Math.round(x), y: Math.round(y) }];
    if (type === "mousePressed") actions.push({ type: "pointerDown", button: which });
    if (type === "mouseReleased") actions.push({ type: "pointerUp", button: which });
    if (held.length && type === "mousePressed") await this.hold("keyDown", held);
    await this.perform({ type: "pointer", id: "mouse", parameters: { pointerType: "mouse" }, actions });
    if (held.length && type === "mouseReleased") await this.hold("keyUp", held);
  }

  size(width, height, scale = 1) { return this.command("browsingContext.setViewport", { viewport: { width, height }, devicePixelRatio: scale }); }

  async screenshot(full = false) {
    const { data } = await this.command("browsingContext.captureScreenshot", { origin: full ? "document" : "viewport" });
    return Buffer.from(data, "base64");
  }

  beforeLoad(source) { return this.browser.send("script.addPreloadScript", { functionDeclaration: `() => {\n${source}\n}`, contexts: [this.context] }); }

  // Frames of the page load, too.
  loaded(ms) { return this.once("browsingContext.load", (e) => e.context === this.context, ms); }

  navigated() { return this.loaded(); }

  /** As the editing commands of the page write it. */
  async insertText(text) { assert(await this.eval(`document.execCommand("insertText", false, ${JSON.stringify(text)})`), "nothing has the focus"); }

  async block(urls) {
    this.blocked = urls.map((u) => new RegExp(`^${u.split("*").map((s) => s.replace(/[.+?^${}()|[\]\\]/g, "\\$&")).join(".*")}$`));
    if (urls.length && !this.intercept) {
      ({ intercept: this.intercept } = await this.browser.send("network.addIntercept", { phases: ["beforeRequestSent"], contexts: [this.context] }));
    } else if (!urls.length && this.intercept) {
      await this.browser.send("network.removeIntercept", { intercept: this.intercept });
      this.intercept = undefined;
    }
  }

  async countWorkers() { return (this.workers = { now: 0, ever: 0 }); }

  async fileDialog() {
    const { element: { sharedId, value: { attributes } } } = await this.once("input.fileDialogOpened");
    return {
      many: "multiple" in attributes,
      take: (files) => this.command("input.setFiles", { element: { sharedId }, files }),
      leave: () => this.browser.send("script.callFunction", {
        functionDeclaration: "function () { this.dispatchEvent(new Event('cancel')); }", this: { sharedId }, target: { context: this.context }, awaitPromise: false,
      }),
    };
  }

  async roles() { return null; }
}
