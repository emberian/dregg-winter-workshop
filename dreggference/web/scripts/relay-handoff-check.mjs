// From web/ with Playwright on NODE_PATH. Supply a packed HTML file as
// the first argument to run both branches in a fresh offline browser.
import assert from "node:assert/strict";
import { createRequire } from "node:module";
import { pathToFileURL } from "node:url";
import { createServer } from "vite";
import { keccak_256 } from "@noble/hashes/sha3.js";
import osaka from "../src/flows/osaka.json" with { type: "json" };

const { chromium } = createRequire(import.meta.url)("playwright");
const file = process.argv[2];
let server, browser;
try {
  if (!file) {
    server = await createServer({ server: { host: "127.0.0.1", port: 5179, strictPort: false, hmr: false } });
    await server.listen();
  }
  const url = file ? pathToFileURL(file) : new URL("/", server.resolvedUrls.local[0]);
  browser = await chromium.launch({ channel: process.env.CHROME_CHANNEL || "chrome" });
  const page = await browser.newPage({ offline: !!file, viewport: { width: 375, height: 820 } });
  const errors = [];
  page.on("pageerror", (e) => errors.push(e.message));
  page.setDefaultTimeout(6000);
  let corrupt = false;
  await page.route("**/*", async (route) => {
    const req = new URL(route.request().url());
    if (corrupt && req.pathname.endsWith("/osaka.json")) {
      const response = await route.fetch();
      const body = (await response.text()).replace(osaka[42], "A" + osaka[42].slice(1));
      return route.fulfill({ response, body });
    }
    if (req.protocol === "data:" || req.origin === url.origin) return route.continue();
    errors.push(req.origin);
    return route.abort();
  });
  for (const paid of [true, false]) {
    const run = paid ? "sol-eth-paid" : "sol-eth-refund";
    url.hash = "protocol/interchain/" + run;
    await page.goto(url.href);
    await page.getByRole("button", { name: "Relay recovery" }).click();
    const panel = page.locator('[data-handoff="' + run + '"]');
    const output = panel.locator("output[data-status]");
    const choose = (field, value) => panel.locator("[data-" + field + "]").selectOption(value);
    const check = async (pattern, status = "ok") => {
      assert.match(await output.innerText(), pattern);
      assert.equal(await output.getAttribute("data-status"), status);
    };
    await check(
      paid
        ? /55 of 64.*9 headers.*1 more history page.*3,200 B.*1,156 B/
        : /48 of 64.*No header reads.*2,790 B.*inline/,
    );
    await panel.locator("summary").click();
    const sizes = await panel.locator("pre").innerText();
    assert.match(sizes, /74–48 · 3,656 \/ 3,693/);
    assert.match(sizes, paid ? /47–20 · 3,797 \/ 3,815.*\n.*19–11 · 1,332/ : /47–27 · 2,913 \/ 3,815/);
    await choose("bank", "prior");
    await check(paid ? /27 of 64.*page 2.*37 headers.*2 more/ : /27 of 64.*page 2.*21 headers.*1 more/);
    await choose("access", "pruned");
    await check(/Blocked.*cursor signer/, "refused");
    await choose("access", "full");
    await check(paid ? /Restart.*64 headers.*3 history/ : /Restart.*48 headers.*2 history/);
    await choose("access", "gap");
    await check(/Fetch block 47/, "refused");
    await choose("bank", "settled");
    await check(/No more payment calls/);
    await choose("access", "suffix");
    await choose("bank", "prior");
    await choose("step", { index: 0 });
    await check(/0 of 64.*Start at page 1/);
    const cursor = Buffer.from((await panel.locator("code").textContent()).split(" · ").at(-1), "hex");
    assert.equal(cursor.length, 149);
    assert.equal(cursor.toString("ascii", 0, 8), "DRGXHS01");
    assert.deepEqual(cursor.subarray(40, 72), Buffer.from(keccak_256(Buffer.from(osaka[47], "base64"))));
    assert.equal(cursor.readBigUInt64BE(132), 47n);
    assert.equal(cursor.readBigUInt64BE(140), Buffer.from(osaka[0], "base64").readBigUInt64BE(92) - 26n);
    assert.equal(cursor[148], 27);
    await choose("bank", "landed");
    await choose("step", { index: paid ? 2 : 1 });
    await choose("access", "pruned");
    await check(/No header reads.*read-only.*fresh result/);
    if (paid) {
      await choose("step", { index: 3 });
      await check(/old result signer.*new upload/);
      await choose("access", "cursor");
      await check(/old result signer.*new upload/);
      assert.match(await panel.locator("[data-calls]").innerText(), /2 packets.*1 upload/);
      await choose("access", "result");
      await check(/read-only.*3,200 B match.*1,156 B/);
      assert.match(await panel.locator("[data-calls]").innerText(), /1 packet.*0 upload/);
      await choose("access", "suffix");
      await check(/3,200 B match.*1,156 B/);
    }
    assert(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth));
  }
  if (!file) {
    await page.evaluate(async () => {
      const { matchesJournal } = await import("/src/flows/relay-handoff.ts");
      for (const [size, required] of [[149, 149], [4368, 3212]]) {
        const expected = new Uint8Array(size);
        const observed = expected.slice();
        observed[40] = 1;
        if (matchesJournal(observed, expected, required)) throw Error("Accepted inconsistent journal");
        observed[40] = 0;
        if (required < size) observed[required] = 1;
        if (!matchesJournal(observed, expected, required)) throw Error("Read beyond the committed prefix");
      }
    });
    corrupt = true;
    await page.reload();
    await page.getByRole("button", { name: "Relay recovery" }).click();
    assert.match(await page.locator("output[data-status]").innerText(), /Cannot plan.*header mismatch/);
    assert(await page.locator("[data-step]").isDisabled());
  }
  assert.deepEqual(errors, []);
  console.log("Relay handoff passed for both orders, lost replies, signer loss, cursor bytes and archive limits");
} finally {
  await browser?.close();
  await server?.close();
}
