// Run from web/ with Playwright on NODE_PATH. Pass a packed workbench HTML
// file to exercise the same controls under file: with networking disabled.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { createRequire } from "node:module";
import { pathToFileURL } from "node:url";
import { keccak_256 } from "@noble/hashes/sha3.js";
import { createServer } from "vite";

const { chromium } = createRequire(import.meta.url)("playwright");
const read = name => readFileSync(new URL("../../crates/" + name, import.meta.url));
const sdk = read("dreggference-sdk/tests/fixtures/solana-fill.bin");
const fill = read("dreggference-wire/tests/fixtures/solana-fill-evidence/five-fill.bin");
const hash = bytes => Buffer.from(keccak_256(bytes));
const order = sdk.subarray(0, 596);
const publication = fill.indexOf(hash(Buffer.from("RootCommitted(uint64,bytes32,uint64)")));
assert.ok(publication > 0);
// Indexed ABI words are RLP strings prefixed by 0xa0 in this recorded log.
const count = Buffer.alloc(32);
count[31] = 6;
assert.deepEqual(fill.subarray(publication + 32, publication + 66),
  Buffer.concat([Buffer.of(0xa0), count, Buffer.of(0xa0)]));
const pin = fill.subarray(publication + 66, publication + 98);
assert.ok(fill.includes(order));
assert.ok(fill.includes(sdk.subarray(724)));

const file = process.argv[2];
let browser, server;
try {
  if (!file) {
    server = await createServer({ server: { host: "127.0.0.1", port: 0, strictPort: false, hmr: false } });
    await server.listen();
  }
  const url = file ? pathToFileURL(file) : new URL("/", server.resolvedUrls.local[0]);
  url.hash = "protocol/interchain/sol-eth-paid";
  browser = await chromium.launch({ channel: process.env.CHROME_CHANNEL || "chrome" });
  const page = await browser.newPage({ offline: !!file, viewport: { width: 375, height: 900 } });
  const errors = [];
  page.on("pageerror", e => errors.push(e.message));
  await page.route("**/*", route => {
    const target = new URL(route.request().url());
    if (target.protocol === "data:" || target.href === url.href.split("#")[0] ||
        (!file && target.origin === url.origin)) return route.continue();
    errors.push("Unexpected request " + target.origin);
    return route.abort();
  });
  await page.goto(url.href);
  await page.getByRole("button", { name: "Deposit recovery" }).click();
  const panel = page.locator(".pr-check:visible");
  const button = name => panel.getByRole("button", { name, exact: true });
  const download = async name => {
    const href = await panel.locator('a[download="' + name + '"]').getAttribute("href");
    return Buffer.from(href.split(",")[1], "base64");
  };
  assert.deepEqual(await download("osaka-order.bin"), order);
  const packet = await download("osaka-opening.bin");
  assert.equal(packet.length, 1588);
  assert.deepEqual(packet.subarray(0, 32), pin);
  assert.deepEqual(packet.subarray(32, 48), sdk.subarray(772, 788));
  assert.equal(packet.readUInt32BE(48), 5);
  assert.deepEqual(packet.subarray(52, 84), fill.subarray(-64, -32));
  assert.deepEqual(packet.subarray(148, 180), fill.subarray(-32));
  await panel.locator("summary").click();
  const verify = async (label, status, expected) => {
    await button(label).click();
    const result = panel.locator('output[data-status="' + status + '"]');
    assert.match(await result.innerText({ timeout: 10000 }), expected);
  };
  await verify("Check deposit", "ok", /100 wei at leaf #5/);
  assert.deepEqual(await panel.locator("code").allTextContents(),
    [hash(order), sdk.subarray(412, 444), pin, sdk.subarray(788, 820)].map(b => b.toString("hex")));
  await panel.locator("input").fill("101");
  await verify("Check deposit", "refused", /101 wei.*different vault root/);
  if (!file) {
    const rejection = await page.evaluate(async () => {
      const { publicDeposit } = await import("/src/flows/recipient.ts");
      const { osakaCapture } = await import("/src/flows/osaka-history.ts");
      const { paidOrder, proof } = osakaCapture(true);
      const deposit = publicDeposit(paidOrder, proof);
      deposit.packet[52] ^= 1;
      return deposit.verify().then(() => "", error => error.message);
    });
    assert.match(rejection, /does not open under the recovered root/);
  }
  await panel.locator("input").fill("89");
  await verify("Check deposit", "refused", /minimum of 90 wei/);
  await panel.locator("input").fill(String(1n << 128n));
  await verify("Check deposit", "error", /128 bits/);
  await button("Reset").click();
  await verify("Check deposit", "ok", /100 wei at leaf #5/);
  assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth));
  assert.deepEqual(errors, []);
  console.log(file ? "Offline" : "Served", "recipient recovery, fixture pins and refusal controls passed");
} finally {
  await browser?.close();
  await server?.close();
}
