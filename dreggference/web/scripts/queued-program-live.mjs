// SPDX-License-Identifier: AGPL-3.0-or-later
// From a built app (VITE_SOLANA2_NODE=node), export QUEUED_PROGRAM_WEB=$PWD
// and PLAYWRIGHT to the Playwright module. From the repository root run
// DSIG_PIN=0 cargo test --locked -p solana-squared-node --test deploy_call_live \
//   -- --ignored --exact deployed_program_takes_an_account_and_writes_it --nocapture
// The Rust parent owns a fresh custody span. Each invocation here starts a
// fresh Chromium wallet. Only public data crosses the pipe.
import assert from "node:assert/strict";
import { join } from "node:path";
import { createInterface } from "node:readline";
import { preview } from "vite";
import { address32, base58 } from "../wallet-ext/src/wire.ts";

const { chromium } = await import(process.env.PLAYWRIGHT ?? "playwright");
const [node, rpc, program] = process.argv.slice(2);
for (const url of [node, rpc]) assert.match(url, /^http:\/\/127\.0\.0\.1:\d+\/?$/);
assert.match(program, /^[0-9a-f]{64}$/);
const input = createInterface({ input: process.stdin });
const lines = input[Symbol.asyncIterator]();
const receive = async () => (await lines.next()).value;
const send = data => console.log(JSON.stringify(data));
const server = await preview({ logLevel: "error", preview: {
  host: "127.0.0.1", port: 0,
  proxy: { "/node": { target: node, rewrite: path => path.slice("/node".length), ws: true } },
} });
const site = "http://127.0.0.1:" + server.httpServer.address().port;
let browser, page, result;
const errors = [], checks = [], sends = [];
try {
  browser = await chromium.launch();
  const context = await browser.newContext({ serviceWorkers: "block" });
  const origins = new Set([site, new URL(rpc).origin]);
  await context.route("**/*", route => {
    const url = new URL(route.request().url());
    if (origins.has(url.origin)) return route.continue();
    errors.push("unexpected origin " + url.origin);
    return route.abort();
  });
  context.on("request", request => {
    if (request.method() !== "POST") return;
    const url = new URL(request.url());
    if (url.pathname === "/node/submit") errors.push("direct submission");
    if (url.pathname === "/node/messages/check") checks.push(request.postDataJSON());
    if (url.origin === new URL(rpc).origin && request.postDataJSON().method === "sendTransaction")
      sends.push(request);
  });
  page = await context.newPage();
  page.setDefaultTimeout(60_000);
  page.on("pageerror", e => errors.push(e.message));
  const panel = name => page.getByRole("region", { name, exact: true });
  const button = (p, name) => p.getByRole("button", { name, exact: true });
  const wait = async (p, target) => {
    await target.or(p.getByRole("alert")).first().waitFor();
    if (!await target.isVisible()) throw new Error(await p.innerText());
  };

  // Opening a public ledger account would occupy the address before Assign.
  await page.goto(site + "/#/you/crossing");
  await button(panel("Deposit or withdraw"), "Open a wallet").click();
  const payer = await panel("On Solana").locator("button.copy").first().getAttribute("title");
  const me = address32(payer);
  console.error("Chromium", browser.version(), "opened", payer);
  send({ payer });

  const { entry, amount, account } = JSON.parse(await receive());
  const assign = entry === 1;
  assert.equal(account === me, assign);
  await page.goto(site + "/#/apps/solana/" + program);
  const call = panel("Call it");
  await call.getByText("Local Solana only.", { exact: false }).waitFor();
  if (assign) await call.getByRole("checkbox").check();
  else {
    await call.getByLabel("Accounts").fill(account + ":w\npayer:s");
    await call.getByLabel("Data").fill("09");
  }
  await call.getByLabel("Send with instruction").fill(String(amount));
  await button(call, "Check instruction").click();
  const sign = button(call, "Sign and enqueue");
  await wait(call, sign);
  const shot = async (panel, stage) => {
    if (process.env.WALK_SHOTS)
      await panel.screenshot({ path: join(process.env.WALK_SHOTS, entry + "-" + stage + ".png") });
  };
  const review = await call.innerText();
  for (const term of [payer, base58(program), base58(account), "Queue entry " + entry,
    amount.toLocaleString("en-US") + " lamports", assign ? "Review System Assign" : "Review program call"])
    assert.ok(review.includes(term), term);
  const message_hex = await call.locator("details").filter({ hasText: "Message bytes" }).locator("pre").textContent();
  const units = Number(review.match(/predicts ([\d,]+) compute units/)[1].replaceAll(",", ""));
  const checked = { message_hex, lamports: amount };
  assert.deepEqual(checks, [checked]);
  assert.equal(sends.length, 0);
  await shot(call, "review");
  await sign.click();
  const receipt = call.locator("button.copy");
  await wait(call, receipt);
  const signature = await receipt.getAttribute("title");
  assert.match(signature, /^[1-9A-HJ-NP-Za-km-z]{64,88}$/);
  await wait(call, call.getByText(/Pending settlement|Entry settled/));
  assert.deepEqual(checks, [checked, checked]);
  assert.equal(sends.length, 1);
  const response = await (await sends[0].response()).json();
  assert.equal(response.result, signature);
  assert.ok((await call.textContent()).includes("Vault entry " + entry + " for " + payer));
  send({ entry, units, message_hex, signature, wire: sends[0].postDataJSON().params[0] });

  // The parent has now read the actual entry and waited for the vault root.
  assert.equal(await receive(), "read");
  await wait(call, call.getByText(/Entry settled/));
  await shot(call, "settled");
  const read = panel("Read an account");
  await read.getByLabel("Address").fill(account);
  const [opening] = await Promise.all([
    page.waitForResponse(r => r.ok() && r.url() === site + "/node/light/account/" + account),
    button(read, "Read it").click(),
  ]);
  await wait(read, read.locator("button.copy"));
  assert.equal(await read.locator("button.copy").getAttribute("title"), base58(program));
  const data = assign ? "" : "09" + "00".repeat(15);
  const text = await read.innerText();
  assert.ok(text.includes("0.005 SOL") && text.includes(data.length / 2 + " bytes"), text);
  assert.deepEqual(await read.locator("pre").allTextContents(), data ? [data] : []);
  assert.equal(sends.length, 1);
  await shot(read, "account");
  assert.deepEqual(errors, []);
  const { ok } = await opening.json();
  assert.equal(ok.data_hex, data);
  assert.equal(ok.owner_hex, program);
  console.error("Entry settled", entry, "account", account, "owner", program, "read", text);
  const { key_hex, account_hex, opening_hex, owner_hex, data_hex, number } = ok;
  result = { key_hex, account_hex, opening_hex, owner_hex, data_hex, number };
} catch (e) {
  console.error(errors, await page?.locator("main").innerText({ timeout: 2000 }).catch(() => ""));
  throw e;
} finally {
  input.close();
  await browser?.close();
  await server.close();
}
send(result);
