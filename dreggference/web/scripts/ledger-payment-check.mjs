// SPDX-License-Identifier: AGPL-3.0-or-later
// Driven by solana-squared-node test:ledger_payment child_payment_in_chromium.
// The parent process runs the CLI. Only synthetic public chain responses,
// the pin and the signed payment files enter Chromium. The reader runs in
// the site's actual escape worker, and no request leaves loopback.
import assert from "node:assert/strict";
import { readFile } from "node:fs/promises";
import { createInterface } from "node:readline";
import { createServer } from "vite";
import { base58 } from "../wallet-ext/src/wire.ts";

const { chromium } = await import(process.env.PLAYWRIGHT ?? "playwright");
const input = createInterface({ input: process.stdin });
const lines = input[Symbol.asyncIterator]();
const receive = async () => JSON.parse((await lines.next()).value);
const send = data => console.log("payment " + JSON.stringify(data));
const initial = await receive();
let chain = initial.chain;
const pin = JSON.parse(initial.pin);
const server = await createServer({
  server: { host: "127.0.0.1", port: 0, hmr: false },
  optimizeDeps: { include: ["@wallet-standard/core"] },
  plugins: [{
    name: "payment-form",
    transform(code, id) {
      if (id.endsWith("/views/ledger_payment.tsx")) return code + '\nexport { render } from "solid-js/web";';
    },
  }],
});

let browser;
try {
  await server.listen();
  const origin = "http://127.0.0.1:" + server.httpServer.address().port;
  browser = await chromium.launch();
  const page = await browser.newPage({ viewport: { width: 390, height: 844 } });
  const errors = [], posts = [], reads = [];
  page.on("pageerror", e => errors.push(e.message));
  page.on("console", m => { if (m.type() === "error") console.error(m.text()); });
  await page.route("**/*", route => {
    const r = route.request(), u = new URL(r.url());
    if (u.origin !== origin) { errors.push(u.href); return route.abort(); }
    if (u.pathname === "/test") return route.fulfill({ contentType: "text/html", body: '<link rel="stylesheet" href="/src/style.css"><main></main>' });
    if (u.pathname === "/rpc") {
      reads.push(r.postDataJSON());
      return route.fulfill({ json: { result: { value: chain.vault } } });
    }
    if (u.pathname === "/operator/act") {
      posts.push(r.postData());
      return route.fulfill({ json: { ok: { state: "settled" } } });
    }
    if (Object.hasOwn(chain.get, u.pathname)) return route.fulfill({ json: { ok: chain.get[u.pathname] } });
    if (r.method() !== "GET") { errors.push(u.href); return route.abort(); }
    return route.continue();
  });

  const button = name => page.getByRole("button", { name, exact: true });
  const select = (label, data) => page.getByLabel(label).setInputFiles({
    name: "input.json", mimeType: "application/json", buffer: Buffer.from(data),
  });
  const open = async data => {
    await page.goto(origin + "/test");
    await page.evaluate(async pin => {
      const { LedgerPayment, render } = await import("/src/views/ledger_payment.tsx");
      const { Node } = await import("/wallet-ext/src/node.ts");
      const network = { vault: pin.vault, bridge: pin.bridge, instance: pin.parent }, node = new Node(location.origin);
      render(() => LedgerPayment({ chain: { network: () => network, node: () => node } }), document.querySelector("main"));
    }, pin);
    await select("Invoice or payment file", data);
    assert.ok(await button("Check payment").isDisabled());
    await select("Your ledger pin", initial.pin);
    await page.getByLabel(/Your trusted Solana RPC/).fill(origin + "/rpc");
  };
  const check = async heading => {
    await button("Check payment").click();
    const result = page.getByRole("heading", { name: heading });
    await result.or(page.getByRole("alert")).first().waitFor();
    assert.ok(await result.isVisible(), await page.locator("main").innerText());
    assert.match(await page.locator("main").innerText(), /128 lamports/);
  };
  const save = async label => {
    const [d] = await Promise.all([page.waitForEvent("download"), button(label).click()]);
    const name = d.suggestedFilename();
    const command = await page.locator(".snippet pre").textContent();
    assert.match(name, /^(invoice|payment)-[0-9a-f]{64}\.json$/);
    assert.ok(command.includes(name));
    if (label === "Download invoice") {
      assert.match(command, /--payee "\$PAYEE" --lamports "\$LAMPORTS" --reference "\$REFERENCE" --max-fee "\$MAX_FEE"/);
      assert.ok(!command.includes(JSON.parse(initial.request).terms.reference));
    } else assert.ok(command.includes("ledger receipt"));
    return readFile(await d.path(), "utf8");
  };

  await open(initial.request);
  await check("Signed by the payee");
  const invoice = await save("Download invoice");
  assert.deepEqual(JSON.parse(invoice), { kind: "solana-squared-ledger-payment-v1", request: JSON.parse(initial.request) });
  send(invoice);
  const { payment } = await receive();
  const { answer } = JSON.parse(payment);
  // Also accept a separate answer. A mismatch must clear any earlier result.
  await select("Invoice or payment file", invoice);
  assert.equal(await button("Download invoice").count(), 0);
  await button("Add a separate answer").click();
  await select("Payer’s answer", JSON.stringify({ ...answer, transaction: "00".repeat(32) }));
  await button("Check payment").click();
  await page.getByRole("alert").filter({ hasText: "another request" }).waitFor();
  assert.equal(await button("Download signed payment").count(), 0);
  await select("Payer’s answer", JSON.stringify(answer));
  await check(/Both parties signed/);
  const returned = await save("Download signed payment");
  assert.equal(returned, payment.trimEnd());
  assert.deepEqual(posts, []);

  await open(returned);
  await check(/Both parties signed/);
  await page.getByLabel(/Child operator/).fill(origin + "/operator");
  await button("Submit signed payment").click();
  await page.getByText(/Submitted to the operator/).waitFor();
  assert.equal(await page.getByRole("heading", { name: "Settled through the parent" }).count(), 0);
  assert.equal(posts.length, 1);
  send({ file: returned, body: posts[0] });
  chain = await receive();
  await open(returned);
  await check("Settled through the parent");
  assert.equal(await button("Submit signed payment").count(), 0);
  assert.equal(await save("Download signed payment"), returned);
  assert.equal(reads.length, 6);
  for (const r of reads) {
    assert.equal(r.method, "getAccountInfo");
    assert.deepEqual(r.params, [base58(pin.vault), { commitment: "finalized", encoding: "base64" }]);
  }
  assert.deepEqual(errors, []);
  send({ transaction: answer.transaction });
} finally {
  input.close();
  await browser?.close();
  await server.close();
}
