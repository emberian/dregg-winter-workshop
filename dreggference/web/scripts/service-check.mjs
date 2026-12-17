// Serve Vite or the built client under the public origin in an isolated
// browser. Intercept every offer and never open a real account or worker.
// Ready reports carry DRGOFFR1 offers signed for a fixture operator, and the
// page's registry reads are answered with that operator's accounts
// (scripts/offer-fixture.mjs).
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { readFile } from "node:fs/promises";
import { createRequire } from "node:module";
import { resolve } from "node:path";
import { pathToFileURL } from "node:url";
import { createServer, preview } from "vite";
import {
  PAYEE, STRANGER_SEED, fulfillRpc, offerTerms, readyReport, registryReply, rpcUrl, signOffers, siteSolana,
} from "./offer-fixture.mjs";

const { chromium } = createRequire(import.meta.url)("playwright");
const [file, dir] = process.argv.slice(2);
const offline = !!file && file !== "-";
const site = "https://fi-demo.dregg.pro";
const endpoint = site + "/v1/inference/offer";
const now = 1_800_000_000;
const pins = createRequire(import.meta.url)("../src/flows/service-pins.json");
const solana = siteSolana();
const rpc = rpcUrl(solana);
const terms = (at, patch = {}, lifetime = 60) => ({ ...offerTerms(pins, solana.pool_id, at, lifetime), ...patch });
// Offers the registry accepts on the buyer's terms, offers it accepts on other terms, offers it
// refuses, and offers outside their freshness window.
const named = {
  ready: terms(now),
  later: terms(now + 90),
  last: terms(now + 170),
  price: terms(now, { unit_price: "2" }),
  hugePrice: terms(now, { unit_price: "4611686018427387904" }),
  asset: terms(now, { settlement: { pool: solana.pool_id, asset: "ff".repeat(32) } }),
  pool: terms(now, { settlement: { pool: "ee".repeat(32), asset: pins.asset } }),
  model: terms(now, { model_sha256: "ee".repeat(32) }),
  lease: terms(now, { max_ticks: 4 }),
  groups: terms(now, { ticks_per_token: 2 }),
  stranger: terms(now, { seed: STRANGER_SEED }),
  unlisted: terms(now, { endpoints: [{ kind: "session", url: "wss://elsewhere.example/bonsai" }] }),
  cluster: terms(now, { cluster_genesis: "5eykt4UsFv8P8NJdTREpY1vzqKqZKvdpKuc147dw2N9d" }),
  expired: terms(now - 120),
  future: terms(now + 31),
  old: terms(now - 60, {}, 120),
  early: terms(now + 1),
};
const registry = signOffers(Object.values(named), { solana });
const offers = Object.fromEntries(Object.keys(named).map((name, i) => [name, registry.offers[i]]));
// The last signature byte changed.
offers.resigned = offers.ready.slice(0, -2) + (offers.ready.slice(-2) === "00" ? "01" : "00");
const valid = readyReport(offers.ready, now);
// What the native buyer's commands are built from: the payee the verified offer names.
const accepted = { worker_owner: PAYEE, ticks_per_token: pins.ticks_per_token, unit_price: pins.unit_price };
const closed = (status, observed_unix_s = now) => ({ version: 2, available: false, status, observed_unix_s });
// Check the copyable commands the page builds for the native buyer
// (dreggference-node src/bin/buy-confidential.rs, whose tests parse the
// same argument shapes) without running any of them.
function checkCommands(commands, offer, count, customized = false, lease = 1) {
  const words = (command) =>
    command.replace(/\\\n/g, "").match(/"[^"]*"|\S+/g).map((w) => w.replace(/^"(.*)"$/, "$1"));
  const base = (path) => path.split("/").pop();
  const parent = (path) => base(path.split("/").slice(0, -1).join("/"));
  const actions = [];
  for (const command of commands) {
    const [program, action, ...rest] = words(command);
    assert.equal(program, "buy-confidential");
    actions.push(action);
    const flags = new Map();
    const positional = [];
    for (let i = 0; i < rest.length; i++) {
      if (["--ids", "--helius"].includes(rest[i])) flags.set(rest[i], true);
      else if (rest[i].startsWith("--")) flags.set(rest[i], rest[++i]);
      else positional.push(rest[i]);
    }
    const prompted = !["status", "refund"].includes(action);
    assert.equal(positional.length, action === "prepare" || !prompted ? 1 : 2);
    if (action === "buy" || action === "use-funded") {
      assert.equal(flags.get("--worker-owner"), offer.worker_owner);
      const n = action === "buy" ? count : Math.min(4, count - 4 * (lease - 1));
      assert.equal(Number(flags.get("--tokens")), n);
    }
    if (action === "buy") {
      assert.equal(Number(flags.get("--max-lamports")), count * offer.ticks_per_token * Number(offer.unit_price));
      assert.match(flags.get("--devnet-payer"), /DEVNET_PAYER:\?/);
    }
    if (action !== "prepare") {
      const directory = positional[positional.length - 1];
      const root = customized ? "job_17" : "purchase";
      if (lease > 1 && ["status", "use-funded", "refund"].includes(action)) {
        assert.equal(base(directory), `lease-${lease}`);
        assert.equal(parent(directory), root);
      } else {
        assert.equal(base(directory), root);
      }
    }
    if (prompted) {
      assert.equal(flags.has("--ids"), customized);
      const file = action === "use-funded" && lease > 1 ? "restart" : "prompt";
      assert.equal(base(positional[0]), file + (customized ? ".json" : ".txt"));
    }
    if (["buy", "use-funded", "status", "refund"].includes(action)) {
      assert.equal(flags.has("--helius"), customized);
    }
  }
  assert.deepEqual(actions, ["prepare", "buy", "status", "verify", "use-funded", "refund"]);
}
let browser, server;
try {
  if (!offline) {
    const options = { host: "127.0.0.1", port: 0, strictPort: false };
    server = dir
      ? await preview({ preview: options, build: { outDir: resolve(dir) } })
      : await createServer({ server: { ...options, hmr: false } });
    if (!dir) await server.listen();
  }
  browser = await chromium.launch({ channel: process.env.CHROME_CHANNEL || "chrome" });
  const url = offline ? pathToFileURL(resolve(file)).href : site + "/";
  for (const width of [1366, 375]) {
    const page = await browser.newPage({
      offline,
      viewport: { width, height: 925 },
    });
    await page.addInitScript(() => {
      Object.defineProperty(navigator, "clipboard", {
        value: {
          writeText: async (text) => {
            window.copied = text;
          },
        },
      });
    });
    page.setDefaultTimeout(5000);
    const errors = [];
    let calls = 0;
    let wallet = false;
    let fixture = { json: closed("busy") };
    page.on("pageerror", (e) => errors.push(e.message));
    await page.route("**/*", async (route) => {
      const req = route.request(),
        url = new URL(req.url());
      if (["file:", "blob:", "data:"].includes(url.protocol)) return route.continue();
      if (!offline && url.href === endpoint) {
        const headers = await req.allHeaders();
        if (
          req.method() !== "GET" ||
          req.postData() ||
          headers.cookie ||
          headers.authorization ||
          headers.referer
        )
          errors.push("Unexpected offer request data");
        calls++;
        return route.fulfill(fixture);
      }
      if (!offline && url.href === rpc)
        return fulfillRpc(route, (method, params) => {
          const result = registryReply(registry, method, params, { solana });
          if (result === undefined) errors.push("Unexpected Solana request " + method);
          return result ?? null;
        });
      if (wallet && req.method() === "GET" && url.href === site + "/v1/status")
        return route.fulfill({ status: 503, json: { error: "Relay unavailable" } });
      if (!offline && !url.pathname.startsWith("/v1/") && url.origin === site) {
        const response = await page.request.get(
          new URL(url.pathname + url.search, server.resolvedUrls.local[0]).href,
          { headers: { accept: req.headers().accept ?? "*/*" } },
        );
        return route.fulfill({ response });
      }
      errors.push("Unexpected request " + url.origin + url.pathname);
      return route.abort();
    });
    await page.clock.install({ time: new Date(now * 1000 - 1000) });
    await page.clock.pauseAt(new Date(now * 1000));
    await page.goto(url + (width === 1366 ? "#buy" : "#protocol"));
    const panel = page.locator("#compute-view");
    const title = panel.locator("[data-state]");
    const tab = async (view) => {
      await panel.locator(`[data-tab="${view}"]`).click();
      assert(await panel.locator(`[data-view="${view}"]`).isVisible());
    };
    const copy = async (action) => {
      await panel.locator(`[data-copy="${action}"]`).click();
      assert.equal(
        await page.evaluate(() => window.copied),
        await panel.locator(`[data-action="${action}"] pre`).textContent(),
      );
    };
    const command = panel.locator("[data-command]");
    const layout = async () =>
      assert(
        await page.evaluate(() =>
          document.documentElement.scrollWidth <= innerWidth &&
          [...document.querySelectorAll(".compute pre")].every((el) => el.scrollWidth <= el.clientWidth),
        ),
        "Overflow " + width,
      );
    if (width === 375) {
      await page.waitForSelector(".df-protocol");
      assert.equal(calls, 0);
      await page.click('.df-nav a[href="#buy"]');
    }
    await title.waitFor();
    assert.equal(await panel.locator("textarea:not([data-local-prompt]), input:not([data-dir],[data-tokens],[data-model],[data-gpu]), form").count(), 0);
    assert.equal(await panel.locator("[data-copy=buy]:visible, [data-download]:visible").count(), 0);
    assert.equal(await command.textContent(), "");
    const tokens = panel.locator("[data-tokens]");
    const limit = Number(await tokens.getAttribute("max"));
    assert.equal(limit, 64);
    assert.equal(await tokens.inputValue(), "4");
    assert.equal(await panel.locator("[data-cap]").innerText(), "16 lamports");
    if (offline) {
      assert.equal(await panel.locator("[data-tab=browser], textarea, [data-model]").count(), 0);
    } else {
      const prompt = panel.locator("[data-local-prompt]");
      await prompt.waitFor();
      assert.equal(await prompt.getAttribute("spellcheck"), "false");
      assert.equal(await prompt.getAttribute("autocomplete"), "off");
      assert.equal(await panel.locator("[data-gpu]").isChecked(), false);
      assert.equal(await panel.locator("[data-tab=browser]").getAttribute("aria-pressed"), "true");
      assert.equal(await panel.locator("[data-fund]").isDisabled(), true);
      await prompt.fill("private test prompt");
      const file = panel.locator("[data-model]");
      await file.setInputFiles({ name: "test.gguf", mimeType: "application/octet-stream", buffer: Buffer.from("GGUF") });
      await panel.getByText(/Wrong model/).waitFor();
      assert.equal(await panel.locator("[data-prepare]").isDisabled(), true);
      assert.equal(await panel.locator("[data-fund]").isDisabled(), true);
      await tokens.fill("5");
      assert.match(await panel.locator("[data-fund]").textContent(), /10,020 lamports/);
      await layout();
      await tokens.fill("4");
      await tab("purchase");
      assert.doesNotMatch(await panel.innerText(), /private test prompt/);
    }
    await copy("prepare");
    await tab("setup");
    await copy("checkout");
    await copy("install");
    await copy("environment");
    // Check shell syntax without running the installer or signing anything.
    for (const input of await panel.locator("[data-view=setup] pre").allTextContents()) {
      execFileSync("/bin/sh", ["-n"], { input });
      if (input.startsWith("git clone")) continue;
      assert.ok(input.includes('export PATH="$PWD/target/debug:$PWD/target/debug/examples:$PATH"'));
      if (input.includes("cargo build")) assert.ok(input.includes('--target-dir "$PWD/target"'));
    }
    await layout();
    await tab("recovery");
    await copy("verify");
    await copy("status");
    await copy("use-funded");
    await copy("refund");
    await layout();
    await tab("purchase");
    if (offline) {
      assert.equal(
        await panel.getByRole("link", { name: "Open live service" }).getAttribute("href"),
        site + "/#buy",
      );
      assert.equal(calls, 0);
      assert.equal(await title.innerText(), "Reference terms");
    } else {
      await panel.getByText("Worker busy").waitFor();
      assert.equal(calls, 1);
      const refresh = async (response) => {
        fixture = response;
        const expected = calls + 1;
        await panel.locator("[data-refresh]").click();
        await panel.locator("[data-refresh]:enabled").waitFor();
        assert.equal(calls, expected);
        assert.doesNotMatch(await panel.innerText(), /do-not-display/);
      };
      for (const [json, expected] of [
        [closed("settlement_pending"), "Settling previous order"],
        [closed("sponsor_waiting"), "Waiting for sponsor"],
        [closed("offline"), "Worker offline"],
        [closed("busy", now - 60), "Stale worker report"],
        [closed("do-not-display"), "Status unavailable"],
        [{ version: 1, available: false }, "Status unavailable"],
        [{ ...valid, status: "busy" }, "Status unavailable"],
        [{ ...valid, version: 1 }, "Status unavailable"],
        [{ ...valid, offer: undefined }, "Status unavailable"],
      ]) {
        await refresh({ json });
        assert.equal(await title.innerText(), expected);
        assert.equal(await command.textContent(), "");
      }
      await refresh({ json: { ...valid, extra: "do-not-display" } });
      assert.equal(await title.innerText(), "Worker available");
      assert.match(await panel.innerText(), /4 lamports/);
      assert.match(await panel.innerText(), /96 encrypted projections/);
      await page.evaluate(() => window.scrollTo(0, 0));
      if (process.env.SCREEN_DIR)
        await page.screenshot({
          path: resolve(process.env.SCREEN_DIR, "service-" + width + ".png"),
          fullPage: true,
        });
      const [download] = await Promise.all([
        page.waitForEvent("download"),
        panel.locator("[data-download]").click(),
      ]);
      assert.equal(download.suggestedFilename(), "dregg-offer.json");
      // The download is the report as the operator served it, without fields it did not sign.
      assert.deepEqual(JSON.parse(await readFile(await download.path(), "utf8")), valid);
      const offer = accepted;
      const commands = async () =>
        (await panel.locator("pre").allTextContents()).filter((s) => s.startsWith("buy-confidential "));
      const readyCalls = calls;
      for (const count of [1, 2, 3, 4, 5, 17, 63, 64]) {
        await tokens.fill(String(count));
        assert.equal(await panel.locator("[data-cap]").innerText(), 4 * count + " lamports");
        assert.equal(await panel.locator("[data-limit]").innerText(), 4 * count + " lamports");
        assert.equal(await panel.locator("[data-public-cap]").innerText(), 4 * count + " Devnet lamports");
        assert.equal(await panel.locator("[data-groups]").innerText(), 4 * count + " groups");
        assert.equal(await panel.locator("[data-deposits]").innerText(), String(Math.ceil(count / 4)));
        assert.equal(await panel.locator("[data-multiple]").isVisible(), count > 4);
        await copy("buy");
        checkCommands(await commands(), offer, count);
        await layout();
      }
      for (const bad of ["", "-1", "0", "1.5", String(limit + 1)]) {
        await tokens.fill(bad);
        assert.equal(await tokens.getAttribute("aria-invalid"), "true");
        assert.equal(await panel.locator("[data-cap]").innerText(), "—");
        assert.equal(await command.textContent(), "");
      }
      await tokens.fill("17");
      await tab("recovery");
      await panel.locator("[data-lease]").selectOption("5");
      await copy("refund");
      await copy("use-funded");
      checkCommands(await commands(), offer, 17, false, 5);
      await tab("purchase");
      await tokens.fill("3");
      await panel.locator("summary").click();
      const details = await panel.innerText();
      assert.ok(details.includes(pins.pool) && details.includes(pins.model_sha256));
      await layout();
      await panel.locator("summary").click();
      const directory = panel.locator("[data-dir]");
      for (const bad of ["", "../wrong", "-opt", "sketches", "a".repeat(41), "$(do-not-display)"]) {
        await directory.fill(bad);
        assert.equal(await directory.getAttribute("aria-invalid"), "true");
        assert.equal(await command.textContent(), "");
        assert.equal(await panel.locator("[data-copy=buy]").isVisible(), false);
        assert.doesNotMatch(await panel.innerText(), /do-not-display/);
      }
      await directory.fill("job_17");
      await panel.locator("[data-format]").selectOption("ids");
      await panel.locator("[data-rpc]").selectOption("helius");
      checkCommands(await commands(), offer, 3, true);
      await copy("buy");
      await tab("recovery");
      await copy("use-funded");
      await layout();
      await tab("purchase");
      assert.equal(calls, readyCalls);
      // Offers the registry accepts, signed on terms this buyer does not pay on.
      for (const name of ["price", "hugePrice", "asset", "pool", "model", "lease", "groups"]) {
        await refresh({ json: readyReport(offers[name], now) });
        assert.equal(await title.innerText(), "Offer mismatch", name);
        assert.equal(await command.textContent(), "");
      }
      // Offers the registry refuses: another key, an endpoint the operator does not list, another
      // cluster, outside their validity window, a changed signature, bytes that are no offer.
      for (const name of ["stranger", "unlisted", "cluster", "expired", "future", "resigned"]) {
        await refresh({ json: readyReport(offers[name], now) });
        assert.equal(await title.innerText(), "Offer refused", name);
        assert.equal(await command.textContent(), "");
      }
      for (const bytes of ["do-not-display", offers.ready.slice(0, 200), offers.ready + "00"]) {
        await refresh({ json: readyReport(bytes, now) });
        assert.equal(await title.innerText(), "Offer refused");
        assert.equal(await command.textContent(), "");
      }
      // Reports and offers outside the minute this device accepts.
      for (const json of [
        readyReport(offers.ready, now + 1),
        readyReport(offers.ready, now - 60),
        readyReport(offers.ready, now - 1),
        { ...valid, observed_unix_s: "do-not-display" },
        readyReport(offers.early, now),
        readyReport(offers.old, now),
      ]) {
        await refresh({ json });
        assert.equal(await title.innerText(), "Stale worker report");
        assert.equal(await command.textContent(), "");
      }
      for (const response of [
        { body: "<html>do-not-display</html>" },
        { status: 503, json: { error: "do-not-display" } },
      ]) {
        await refresh(response);
        assert.equal(await title.innerText(), "Status unavailable");
      }
      await refresh({ json: valid });
      await layout();
      const expected = calls;
      fixture = { json: closed("busy", now + 60) };
      await page.clock.fastForward(60000);
      await panel.getByText("Worker busy").waitFor();
      assert.equal(calls, expected + 1);
      assert.equal(await command.textContent(), "");
      assert.equal(await panel.locator("[data-copy=buy]").isVisible(), false);
      assert.equal(await panel.locator("[data-download]").isVisible(), false);
      await tab("recovery");
      await copy("status");
      fixture = { json: closed("settlement_pending", now + 75) };
      await page.clock.fastForward(15000);
      await panel.getByText("Settling previous order").waitFor();
      fixture = { json: readyReport(offers.later, now + 90) };
      await page.clock.fastForward(15000);
      await panel.getByText("Worker available").waitFor();
      await tab("purchase");
      await copy("buy");
      assert.equal(await tokens.inputValue(), "3");
      assert.equal(await directory.inputValue(), "job_17");
      assert.equal(calls, expected + 3);
    }
    await layout();
    if (width === 375) {
      await page.setViewportSize({ width: 320, height: 820 });
      await layout();
    }
    await page.evaluate(() => { location.hash = "protocol/inference/full"; });
    await page.waitForSelector(".df-protocol .pr-tools");
    assert.equal(await panel.isVisible(), false);
    const previousCalls = calls;
    await page.clock.fastForward(65000);
    assert.equal(calls, previousCalls);
    if (!offline) {
      // A failed payment-relay status check in the wallet must not erase worker capacity.
      wallet = true;
      await page.click('.df-nav a[data-section="wallet"]');
      fixture = { json: readyReport(offers.last, now + 170) };
      await page.clock.fastForward(15000);
      // Inference reopens at the tab last opened in it, the recorded purchase.
      await page.click('.df-nav a[data-section="inference"]');
      await page.waitForURL(/#protocol\/inference$/);
      await page.click('.df-tabs a[href="#buy"]');
      await panel.getByText("Worker available").waitFor();
      const requests = calls;
      fixture = { json: closed("offline", now + 230) };
      await page.clock.fastForward(60000);
      await panel.getByText("Worker offline").waitFor();
      assert.equal(calls, requests + 1);
    }
    // Wallet startup may still be reading the prover when we leave Inference.
    // Drain local asset requests before closing their request context.
    await page.goto("about:blank");
    await page.unrouteAll({ behavior: "wait" });
    assert.deepEqual(errors, []);
    console.log(width, offline ? "offline" : "served", "confidential purchase and recovery checks passed");
    await page.close();
  }
} finally {
  await browser?.close();
  await server?.close();
}
