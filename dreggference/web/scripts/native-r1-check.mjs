// Node 24 + Chrome. Use the native R1 environment, including MARKET_NODE.
// node scripts/native-r1-check.mjs dist PRIVATE_ROOT [--reopen] [--refund]
// Set DREGG_R1_RETAIN=1 for a local order with shielded worker earnings.
// The order survives the test. Chrome's scratch profile and downloads do not.
import assert from "node:assert/strict";
import { spawn } from "node:child_process";
import { once } from "node:events";
import { mkdir, mkdtemp, readFile, readdir, rm, stat, writeFile } from "node:fs/promises";
import { tmpdir } from "node:os";
import { resolve } from "node:path";
import { pathToFileURL } from "node:url";
import { createInterface } from "node:readline";
import { setTimeout as sleep } from "node:timers/promises";
import { preview } from "vite";

const existing = process.argv[4] === "--reopen";
const refund = process.argv.at(-1) === "--refund";
const restart = process.env.NATIVE_R1_CRASH === "1";
const alternate = process.env.NATIVE_R1_ALTERNATE === "1";
assert(!alternate || (!restart && !refund), "alternate text needs a paid text order");
assert(!restart || (!existing && !refund), "mid-purchase restart needs a new paid order");
assert(process.env.MARKET_NODE && process.argv.length === 4 + Number(existing) + Number(refund),
  "set MARKET_NODE and pass DIST PRIVATE_ROOT [--reopen] [--refund]");
const dist = resolve(process.argv[2]), root = resolve(process.argv[3]);
if (!existing) await mkdir(root, { mode: 0o700 });
const retained = !refund && (existing
  ? (await readFile(resolve(root, "order/settlement.mode"))).equals(Buffer.of(3))
  : process.env.DREGG_R1_RETAIN === "1");
const tmp = await mkdtemp(resolve(tmpdir(), "fi-r1-check-"));
// DevTools uses anonymous pipes. Deny off-host requests even from workers.
const chrome = spawn(process.env.CHROME || "google-chrome", [
  "--headless=new", "--disable-gpu", "--remote-debugging-pipe", "--disable-background-networking",
  "--disable-component-update", "--disable-sync", "--disable-default-apps",
  "--disable-extensions", "--no-first-run", "--no-default-browser-check", "--password-store=basic",
  "--host-resolver-rules=MAP * ~NOTFOUND, EXCLUDE 127.0.0.1",
  "--no-proxy-server",
  "--user-data-dir=" + tmp + "/profile", "about:blank",
], { stdio: ["ignore", "ignore", "pipe", "pipe", "pipe"] });
let seq = 0, stream = "", diagnostics = "";
let outside = 0, received = 0;
const waiting = new Map();
const redact = text => text.replace(/\?r1=[a-f0-9]+/gi, "?r1=redacted");
chrome.stderr.setEncoding("utf8").on("data", chunk => { diagnostics = (diagnostics + chunk).slice(-1000); });
chrome.stdio[4].setEncoding("utf8").on("data", chunk => {
  stream += chunk;
  let i;
  while ((i = stream.indexOf("\0")) >= 0) {
    const reply = JSON.parse(stream.slice(0, i));
    if (reply.method === "Network.requestWillBeSent") {
      const url = new URL(reply.params.request.url);
      if (/^https?:$/.test(url.protocol) && url.hostname !== "127.0.0.1") ++outside;
    }
    if (reply.method === "Network.loadingFinished") received += reply.params.encodedDataLength;
    if (reply.method === "Network.loadingFailed") console.warn(reply.params.errorText);
    stream = stream.slice(i + 1);
    waiting.get(reply.id)?.(reply);
  }
});

function command(method, params = {}, sessionId) {
  return new Promise((accept, reject) => {
    const id = ++seq;
    const timeout = setTimeout(() => reject(Error(method + " timed out. " + redact(diagnostics))), 45000);
    waiting.set(id, ({ result, error }) => {
      clearTimeout(timeout);
      waiting.delete(id);
      if (error) reject(Error(method + ": " + redact(error.message)));
      else accept(result);
    });
    chrome.stdio[3].write(JSON.stringify({ id, method, params, sessionId }) + "\0");
  });
}

async function pageAt(url) {
  const { targetId } = await command("Target.createTarget", { url: "about:blank" });
  const { sessionId } = await command("Target.attachToTarget", { targetId, flatten: true });
  const page = (method, params) => command(method, params, sessionId);
  await page("Network.enable");
  const navigation = await page("Page.navigate", { url });
  if (navigation.errorText) throw Error(navigation.errorText);
  async function js(expression) {
    const { result, exceptionDetails } = await page("Runtime.evaluate", {
      expression: "($ => (" + expression + "))(s => document.querySelector(s))",
      userGesture: true, returnByValue: true,
    });
    if (exceptionDetails) throw Error(redact(exceptionDetails.exception?.description || "page script error"));
    return result.value;
  }
  async function wait(expression, seconds = 15) {
    const end = Date.now() + seconds * 1000;
    while (!await js(expression)) {
      const error = await js("$('[data-r1-error]')?.textContent");
      if (error) throw Error(redact(error));
      if (Date.now() > end) throw Error("Waiting for " + expression + " at " + await js("document.readyState + ' ' + document.title + ' ' + $('[data-r1-phase]')?.textContent"));
      await sleep(200);
    }
  }
  const close = () => command("Target.closeTarget", { targetId });
  return { page, js, wait, close };
}

async function native(reopen, crash = false) {
  const host = spawn(process.env.MARKET_NODE, ["fi-r1", dist, root], { stdio: ["ignore", "pipe", "inherit"] });
  const exited = once(host, "exit");
  const lines = createInterface({ input: host.stdout });
  try {
    const timeout = AbortSignal.timeout(15000);
    const [url] = await Promise.race([once(lines, "line", { signal: timeout }), exited.then(() => [])]);
    // Never include the launch capability in diagnostics.
    assert(/^http:\/\/127\.0\.0\.1:\d+\/\?r1=[0-9a-f]{64}#buy\/native$/.test(url), "expected loopback launch URL");
    const { js, wait, close } = await pageAt(url);
    const action = reopen ? "[data-r1-reopen]" : "[data-r1-buy]";
    await wait(`$('${action}')?.checkVisibility() && !$('${action}').disabled`, restart ? 600 : 30);
    const pin = await js(`$('meta[name="dregg-r1"]').content`);
    if (!reopen) {
      assert.equal(await js("$('#r1-format').value"), "text");
      if (restart) {
        await js("$('#r1-format').value = 'ids'");
        await js("$('#r1-prompt').value = '[760,6511,314,9338,369]'");
      } else {
        const prompt = alternate ? "The capital of Japan is" : "The capital of France is";
        await js("$('#r1-prompt').value = " + JSON.stringify(prompt));
      }
      await js("$('#r1-prompt').dispatchEvent(new Event('input', { bubbles: true }))");
    }
    const start = Date.now();
    await js(`$('${action}').click()`);
    if (crash) {
      // Observe existence only. The browser never reads a voucher or wallet.
      const dir = resolve(root, "order/initial/buyer");
      while (!await stat(resolve(dir, "authorized")).catch(() => undefined)) {
        assert(Date.now() - start < 300000, "first voucher timeout");
        await sleep(50);
      }
      assert(!await stat(resolve(dir, "result.bin")).catch(() => undefined), "delivery already complete");
      host.kill("SIGKILL");
      await exited;
      await close();
      console.log("Web host killed after first authorization at", Date.now() - start, "ms");
      return { pin };
    }
    await wait("$('[data-r1-proof]')?.checkVisibility()", 600);
    const elapsed = Date.now() - start;
    const text = await js("$('[data-r1-result] pre').textContent");
    const tokens = (await js("$('[data-r1-result] code').textContent")).match(/\d+/g)?.map(Number) ?? [];
    assert.equal(await js("$('[data-r1-result]').checkVisibility()"), !refund);
    assert.deepEqual(tokens, refund ? [] : alternate ? [25358, 13] : [11751, 13]);
    assert.equal(text, refund ? "" : alternate ? " Tokyo." : " Paris.");
    assert.equal(await js("$('[data-r1-total]').textContent"), refund ? "0 units" : "8 units");
    const downloadPath = await mkdtemp(resolve(tmp, "receipt-"));
    await command("Browser.setDownloadBehavior", { behavior: "allow", downloadPath });
    await js("$('[data-r1-download]').click()");
    let file;
    for (let i = 0; i < 100 && !file; i++) {
      await sleep(100);
      file = (await readdir(downloadPath)).find(name => name.endsWith(".json"));
    }
    assert(file, "receipt download");
    const envelope = JSON.parse(await readFile(resolve(downloadPath, file), "utf8"));
    assert.equal(envelope.public_key, pin);
    const { status, legs, before, after, remaining, settlement } = JSON.parse(envelope.payload);
    assert.equal(settlement, retained ? "local_worker_retained" : undefined);
    assert.deepEqual({ status, before, after, remaining }, refund
      ? { status: "refunded", before: 250, after: 250, remaining: 140 }
      : { status: "settled", before: 250, after: retained ? 250 : 242, remaining: 132 });
    assert.equal(legs.reduce((sum, leg) => sum + leg.ticks, 0), refund ? 0 : 4);
    if (refund) assert.equal(legs[0].refund, 10);
    console.log({ reopen, elapsed, tokens, legs, before, after, remaining, receiptBytes: Buffer.byteLength(JSON.stringify(envelope)) });
    await close();
    return { pin, envelope };
  } finally {
    lines.close();
    host.kill();
    await exited;
  }
}

async function checkFile(url, first, screenshots) {
  const { page, js, wait, close } = await pageAt(url);
  await wait("$('[data-r1-proof]')?.checkVisibility()");
  assert.equal(await js("!!$('[data-r1-buy]')"), false);
  assert.equal(await js("$('[data-r1-total]').textContent"), "8 units");
  if (screenshots && process.env.NATIVE_R1_SCREENSHOT) {
    for (const width of [1280, 390]) {
      await page("Emulation.setDeviceMetricsOverride", { width, height: 1100, deviceScaleFactor: 1, mobile: width < 600 });
      await sleep(250);
      const { data } = await page("Page.captureScreenshot", { format: "png", captureBeyondViewport: true });
      await writeFile(process.env.NATIVE_R1_SCREENSHOT + "-" + width + ".png", Buffer.from(data, "base64"), { flag: "wx" });
    }
  }
  await js("$('[data-r1-import]').click()");
  await js("$('#r1-envelope').value = " + JSON.stringify(JSON.stringify(first.envelope)));
  await js("$('#r1-pin').value = " + JSON.stringify(first.pin));
  await js("$('[data-r1-verify]').click()");
  await wait(`$('[data-r1-proof]').checkVisibility() && $('[data-r1-key]').textContent === "${first.pin}"`);
  assert.equal(await js("$('[data-r1-total]').textContent"), refund ? "0 units" : "8 units");
  assert.equal(await js("location.hash"), "#buy/native");
  const summary = refund ? /vault stayed at 250/ : retained ? /shielded notes/ : /withdrew 8 units/;
  assert.match(await js("$('[data-r1-basis]').textContent"), summary);
  await js("$('[data-r1-activity]').click()");
  await wait(`$('[data-r1-receipt]')?.dataset.state === "verified"`);
  assert.equal(await js("$('#receipt-r1-key').textContent"), first.pin);
  assert.equal(await js("$('#receipt-r1-trust').textContent"), "Expected key matched");
  assert.match(await js("$('#receipt-r1-summary').textContent"), summary);
  assert.equal(outside, 0, "off-host HTTP requests");
  await close();
}

try {
  const interrupted = restart && await native(false, true);
  const first = await native(existing || restart);
  if (interrupted) assert.equal(interrupted.pin, first.pin);
  const head = await readFile(resolve(root, "order/market/market-head"));
  if (!existing) assert.deepEqual(await native(true), first);
  assert(head.equals(await readFile(resolve(root, "order/market/market-head"))), "ordered market changed on reopen");
  // Serve the same build without any local buyer or injected meta tag.
  const server = await preview({ configFile: false, root: resolve(dist, ".."), build: { outDir: dist },
    preview: { host: "127.0.0.1", port: 0, cors: false } });
  try {
    await checkFile("http://127.0.0.1:" + server.httpServer.address().port + "/#buy/native", first, true);
    console.log("Static example and imported local receipt verified.");
  } finally {
    await server.close();
  }
  if (process.env.NATIVE_R1_PORTABLE) {
    await checkFile(pathToFileURL(process.env.NATIVE_R1_PORTABLE).href, first, false);
    console.log("Portable file verified example and import.");
  }
  console.log("Chrome encoded response bytes across pages:", received);
} finally {
  chrome.stdio[3].end();
  const timeout = setTimeout(() => chrome.kill(), 3000);
  if (chrome.exitCode === null && chrome.signalCode === null) await once(chrome, "exit");
  clearTimeout(timeout);
  await rm(tmp, { recursive: true, force: true, maxRetries: 3 });
}
