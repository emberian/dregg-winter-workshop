// SPDX-License-Identifier: AGPL-3.0-or-later
// Render the real form. Only the node, receipt and opening reads and the signing wallet are doubles.
import test from "node:test";
import assert from "node:assert/strict";
import { createServer } from "vite";
const { chromium } = await import(process.env.PLAYWRIGHT ?? "playwright");

test("named agent review and fresh receipt in a browser", async t => {
  const server = await createServer({
    cacheDir: "node_modules/.vite-named-agent-check",
    server: { port: 0, host: "127.0.0.1", strictPort: false, hmr: false },
    plugins: [{
      name: "test-agent", enforce: "pre",
      resolveId(id, from) {
        if (from?.endsWith("/views/named_agent.tsx") && id === "../lib/verified_agent") return "\0test-opening";
      },
      load(id) {
        if (id === "\0test-opening") return "export const verifiedAgent = (...a) => window.app.open(...a)";
      },
      transform(src, id) {
        if (id.endsWith("/views/named_agent.tsx")) return src + '\nexport { render } from "solid-js/web";';
      },
    }],
  });
  t.after(() => server.close());
  await server.listen();
  const origin = "http://127.0.0.1:" + server.httpServer.address().port;
  const browser = await chromium.launch();
  t.after(() => browser.close());
  const page = await browser.newPage({ viewport: { width: 390, height: 844 } }), errors = [];
  page.setDefaultTimeout(9000);
  page.on("pageerror", e => errors.push(String(e)));
  await page.route(origin + "/test", r => r.fulfill({ contentType: "text/html", body: "<main></main>" }));
  await page.route(u => u.origin !== origin, r => r.abort());
  await page.goto(origin + "/test");
  await page.evaluate(async () => {
    const { render, NamedAgent } = await import("/src/views/named_agent.tsx");
    const { fixture } = await import("/scripts/named-agent-fixture.mjs");
    window.mount = invite => {
      window.unmount?.();
      window.app = { ...fixture(), invite, base: location.origin + "/play/" };
      window.unmount = render(() => NamedAgent(window.app), document.querySelector("main"));
    };
    Object.defineProperty(navigator, "clipboard", { value: { writeText: async text => { window.shared = text; } } });
    window.mount("");
  });
  const button = name => page.getByRole("button", { name, exact: true });
  const handle = page.getByLabel("Public name"), check = button("Check agent");
  const send = button("Recheck and send for 0.000005 SOL");
  await handle.fill("~org");
  await check.click();
  await page.getByText(/Use a public @handle/).waitFor();
  assert.equal(await page.evaluate(() => window.app.reads.length), 0);
  await handle.fill("@org/team");
  await page.evaluate(() => {
    const read = window.app.session.resolve;
    window.app.session.resolve = route => new Promise(resolve => {
      window.resume = () => { window.app.session.resolve = read; resolve(read(route)); };
    });
  });
  await check.click();
  assert.ok(await handle.isDisabled());
  await page.evaluate(() => window.resume());
  await page.getByLabel("Message").fill("Hello");
  await page.getByText("Invite someone to write", { exact: true }).click();
  await button("Copy agent invitation").click();
  const shared = await page.evaluate(() => window.shared);
  assert.ok(shared.startsWith(origin + "/play/#/apps/named-agent/v1/") && !shared.includes("Hello"));
  await button("Review letter").click();
  await send.waitFor();
  await page.evaluate(() => window.app.mount.expiry = "1200");
  await send.click();
  await page.getByText(/name or agent changed/).waitFor();
  assert.equal(await page.evaluate(() => window.app.writes.length), 0);
  await button("Refresh destination and edit").click();
  await page.getByText("1200", { exact: true }).waitFor();
  assert.equal(await page.getByLabel("Message").inputValue(), "Hello");
  await button("Review letter").click();
  await send.click();
  await page.getByText(/saved in this browser/).waitFor();
  assert.ok(await send.isDisabled());
  assert.deepEqual(await page.evaluate(async () => {
    const { receipts } = await import("/src/lib/receipts.ts");
    const [r] = await receipts("i");
    return [window.app.writes.length, r.name, r.batch, r.seq, r.bytes[40]];
  }), [1, "@org/team/agent", "7", "9", 7]);
  const path = new URL(shared).hash.slice("#/apps/named-agent/".length);
  await page.evaluate(path => window.mount(path), path);
  await page.getByText(/Invitation to/).waitFor();
  assert.equal(await page.evaluate(() => window.app.reads.length), 0);
  await check.click();
  assert.equal(await page.getByLabel("Message").inputValue(), "");
  await page.evaluate(() => window.app.agent.least_fee = "7000");
  await check.click();
  await page.getByText(/invitation no longer matches/).waitFor();
  assert.equal(await button("Review letter").count(), 0);
  assert.equal(await page.evaluate(() => window.app.writes.length), 0);
  await page.evaluate(() => {
    window.mount("");
    const { chain, agent, state } = window.app;
    chain.agentBrainPin = () => "ac".repeat(32);
    chain.agentBrainShape = () => "de".repeat(32);
    agent.reserve = "1000000";
    agent.epoch_cap = "500000";
    agent.mind = { is: "brain", name: null, digest: agent.mind.digest, key: chain.agentBrainPin() + "00".repeat(18) };
    state.agents = [{ address: agent.address, mind: { ...agent.mind, determinism: "checked_unique", obs_scope: "summary_and_first_letter" } }];
  });
  await handle.fill("@org/team");
  await check.click();
  await page.getByText("Threshold rebalancer", { exact: true }).waitFor();
  assert.equal(await page.getByLabel("Message").count(), 0);
  assert.equal(await page.getByLabel("Tag", { exact: true }).count(), 0);
  await page.getByLabel(/Public observation/).fill("187420000");
  await page.getByLabel("Request").fill("0.0001");
  await button("Review letter").click();
  await page.getByText("187420000", { exact: true }).waitFor();
  await page.getByText("0.0001 SOL", { exact: true }).waitFor();
  assert.equal(await page.evaluate(() => window.app.writes.length), 0);
  await send.click();
  await page.getByText(/saved in this browser/).waitFor();
  assert.deepEqual(await page.evaluate(() => window.app.writes[0][1].map(String)), ["1","187420000","100000"]);
  await page.evaluate(() => window.mount("v2/invalid"));
  await page.getByText("Invalid agent invitation", { exact: true }).waitFor();
  assert.equal(await check.count(), 0);
  assert.deepEqual(errors, []);
});
