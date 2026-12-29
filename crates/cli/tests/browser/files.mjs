// files.vow: files that the user chooses are listed, read and sent.
//   node files.mjs SITE DIR
import { Browser, findBrowser } from "./cdp.mjs";
import assert from "node:assert/strict";
import { appendFileSync, existsSync, mkdirSync, readFileSync, writeFileSync } from "node:fs";
import { createServer } from "node:http";
import { join, resolve } from "node:path";

const [, , SITE, DIR] = process.argv;
if (!findBrowser()) {
  console.error("skipping: no Chromium in the cache of Playwright, and VOW_BROWSER is not set");
  process.exit(0);
}
const KINDS = { js: "text/javascript", wasm: "application/wasm", html: "text/html; charset=utf-8" };
const papers = join(resolve(DIR), "papers");
mkdirSync(papers, { recursive: true });
const file = (name, text) => { const path = join(papers, name); writeFileSync(path, text); return path; };
let got = [], status = 200;
const server = createServer(async (q, r) => {
  if (q.method === "POST") {
    const parts = [];
    for await (const p of q) parts.push(p);
    const form = await new Response(Buffer.concat(parts), { headers: { "content-type": q.headers["content-type"] } }).formData();
    got = [];
    for (const [key, f] of form) got.push([q.url, key, f.name, f.type, await f.text()]);
    r.writeHead(status, { "content-type": "text/plain" });
    r.end(status === 200 ? `${got.length} papers` : "too much");
    return;
  }
  const path = q.url === "/" ? "/index.html" : q.url;
  if (!existsSync(join(SITE, path))) { r.writeHead(404); r.end(); return; }
  r.writeHead(200, { "content-type": KINDS[path.split(".").pop()] });
  r.end(readFileSync(join(SITE, path)));
});
await new Promise((r) => server.listen(0, "127.0.0.1", r));
const browser = await Browser.start(join(DIR, "browser"));
setTimeout(() => { console.error("this took too long"); process.exit(1); }, 100000).unref();
try {
  const page = await browser.page();
  await page.goto(`http://127.0.0.1:${server.address().port}/`);
  await page.until("document.querySelector('#papers')");
  await page.send("Page.setInterceptFileChooserDialog", { enabled: true });
  const status_ = () => page.eval("document.querySelector('[role=status]').innerText");
  const until = (text) => page.until(`document.querySelector('#said').textContent.startsWith(${JSON.stringify(text)})`);
  const button = async (name) => { const id = `b-${name.replaceAll(" ", "-")}`; await page.eval(`void ([...document.querySelectorAll('button')].find((b) => b.innerText === ${JSON.stringify(name)}).id ||= ${JSON.stringify(id)})`); await page.click(`#${id}`); };
  /** Opens the dialog with a key and takes these files. */
  const choose = async (paths) => {
    const opened = page.once("Page.fileChooserOpened");
    await page.eval("document.querySelector('#papers').focus()");
    await page.key("Enter");
    const { mode, backendNodeId } = await opened;
    assert.equal(mode, "selectMultiple");
    await page.send("DOM.setFileInputFiles", { files: paths, backendNodeId });
    await page.frame();
  };

  /** Opens the dialog and leaves it without a file. */
  const leave = async () => {
    const opened = page.once("Page.fileChooserOpened");
    await page.click("#papers");
    const { backendNodeId } = await opened, { object } = await page.send("DOM.resolveNode", { backendNodeId });
    await page.send("Runtime.callFunctionOn", { objectId: object.objectId, functionDeclaration: "function () { this.dispatchEvent(new Event('cancel')); }" });
    await page.frame();
  };

  // What a reader of the screen is told.
  const { nodes } = await page.send("Accessibility.getFullAXTree"), node = (role, name) => nodes.find((n) => n.role?.value === role && (!name || n.name?.value === name));
  assert.equal(node("button", "Papers").description.value, "Text, up to 1 KB each.");
  assert.ok(node("status"));
  assert.equal(await status_(), "No file chosen");
  await button("Read");
  await until("failed 0: There is no such file.");
  await button("Send");
  await until("failed 0: No file is chosen.");

  const strange = `"><img src=x onerror=window.bad=1>\n;é.txt`;
  await choose([file("a.txt", "één\r\ntwo\u0000"), file(strange, "<b>")]);
  await page.until("document.querySelector('[role=status]').innerText.includes('a.txt')");
  assert.ok((await status_()).includes("11 bytes") && (await status_()).includes("<img src=x onerror"), await status_());
  assert.equal(await page.eval("document.activeElement.id"), "papers", "the focus stays");
  await button("Read");
  await until("came 0: één");
  await button("Send");
  await until("came 200: 2 papers");
  assert.deepEqual(got.map(([url, key, , type, text]) => [url, key, type, text]), [["/papers", "file", "text/plain", "één\r\ntwo\u0000"], ["/papers", "file", "text/plain", "<b>"]]);
  // The program emptied its list, so the browser sends nothing either, also after a dialog that was left.
  assert.equal(await status_(), "No file chosen");
  got = [];
  await button("Send");
  await until("failed 0: No file is chosen.");
  await leave();
  assert.equal(await status_(), "No file chosen");
  await button("Send");
  await until("failed 0: No file is chosen.");
  assert.deepEqual(got, []);
  // Only what is in the list is sent.
  await choose([file("a.txt", "1"), file("b.txt", "2"), file("c.txt", "3")]);
  await page.until("document.querySelector('[role=status]').innerText.includes('c.txt')");
  await button("Without the last");
  status = 413;
  await button("Send");
  await until("failed 413: too much");

  assert.deepEqual(got.map((f) => f[4]), ["1", "2"]);
  // The user closes the dialog: what was chosen stays.
  await leave();
  assert.ok((await status_()).includes("a.txt"));
  // So it does when the program waits no longer for a dialog in which something is chosen after that.
  {
    const opened = page.once("Page.fileChooserOpened");
    await page.click("#papers");
    const { backendNodeId } = await opened;
    await button("Never mind");
    await page.send("DOM.setFileInputFiles", { files: [file("late.txt", "late")], backendNodeId });
    await page.frame();
    assert.ok((await status_()).includes("a.txt") && !(await status_()).includes("late.txt"), await status_());
    await button("Read");
    await until("came 0: 1");
  }

  for (const [name, bytes, why] of [["large.txt", "x".repeat(1001), "large.txt has 1001 bytes, and 1000 are allowed."], ["bytes.txt", Buffer.from([0x61, 0xff, 0xfe]), "bytes.txt is not text in UTF-8."]]) {
    await choose([file(name, bytes)]);
    await page.until(`document.querySelector('[role=status]').innerText.includes(${JSON.stringify(name)})`);
    await button("Read");
    await until(`failed 0: ${why}`);
  }
  const changing = file("changing.txt", "one");
  await choose([changing]);
  await page.until("document.querySelector('[role=status]').innerText.includes('changing.txt')");
  await new Promise((r) => setTimeout(r, 1100));
  appendFileSync(changing, "two");
  await button("Read");
  await until("failed 0: changing.txt could not be read.");
  // Without a press the browser opens no dialog, and the program is told.
  await new Promise((r) => setTimeout(r, 5200));
  await page.send("Runtime.evaluate", { expression: "document.querySelector('#papers').click()", userGesture: false });
  await until("failed 0: A file can only be chosen right after a press or a key.");
  assert.equal(await page.eval("window.bad ?? 0"), 0);
  assert.deepEqual(page.errors.filter((e) => !e.includes("413")), []);
} finally {
  await browser.close();
  server.close();
}
