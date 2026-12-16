// Serve Vite or the built client under the public origin in an isolated
// browser. Intercept every offer and never open a real account or worker.
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { readFile } from "node:fs/promises";
import { createRequire } from "node:module";
import { resolve } from "node:path";
import { fileURLToPath, pathToFileURL } from "node:url";
import { createServer, preview } from "vite";

const { chromium } = createRequire(import.meta.url)("playwright");
const [file, dir] = process.argv.slice(2);
const offline = !!file && file !== "-";
const site = "https://fi-demo.dregg.pro";
const endpoint = site + "/v1/inference/offer";
const now = 1_800_000_000;
const pins = createRequire(import.meta.url)("../src/flows/service-pins.json");
const valid = { ...pins, available: true, status: "ready", observed_unix_s: now, checked_unix_s: now };
const closed = (status, observed_unix_s = now) => ({ version: 1, available: false, status, observed_unix_s });
// Check the copyable commands against the actual CLI without evaluating
// shell syntax or entering any of the launcher's spending paths.
function checkCommands(commands, offer, count, customized = false, lease = 1) {
  execFileSync(
    "python3",
    [
      "-I",
      "-c",
      `
import json, runpy, shlex, sys
cli = runpy.run_path("scripts/buy-confidential")
offer, commands, count, customized, lease = json.load(sys.stdin)
cli["check_offer"](json.dumps(offer), offer["worker_owner"], offer["checked_unix_s"])
actions = []
for command in commands:
    program, *args = shlex.split(command.replace(chr(92) + chr(10), ""))
    assert program == "scripts/buy-confidential"
    parsed = cli["parser"]().parse_args(args)
    actions.append(parsed.action)
    if parsed.action in ("buy", "use-funded"):
        assert parsed.worker_owner == offer["worker_owner"]
        n = count if parsed.action == "buy" else min(4, count - 4 * (lease - 1))
        assert int(parsed.tokens) == n
    if parsed.action == "buy":
        assert int(parsed.max_lamports) == count * offer["ticks_per_token"] * int(offer["unit_price"])
        assert "DEVNET_PAYER:?" in str(parsed.devnet_payer)
    if hasattr(parsed, "directory"):
        root = "job_17" if customized else "purchase"
        if lease > 1 and parsed.action in ("status", "use-funded", "refund"):
            assert parsed.directory.name == f"lease-{lease}"
            assert parsed.directory.parent.name == root
        else:
            assert parsed.directory.name == root
    if hasattr(parsed, "ids"):
        assert parsed.ids == customized
        file = "restart" if parsed.action == "use-funded" and lease > 1 else "prompt"
        assert parsed.prompt.name == file + (".json" if customized else ".txt")
    if hasattr(parsed, "helius"):
        assert parsed.helius == customized
assert actions == ["prepare", "buy", "status", "verify", "use-funded", "refund"]
`,
    ],
    {
      cwd: fileURLToPath(new URL("../../../", import.meta.url)),
      input: JSON.stringify([offer, commands, count, customized, lease]),
    },
  );
}
for (const [name, length] of [
  ["worker_owner", 64],
  ["worker_ed448_pk", 114],
  ["worker_mldsa44_hash", 64],
]) {
  assert.match(pins[name], new RegExp("^[0-9a-f]{" + length + "}$"));
  assert(!/^0+$/.test(pins[name]));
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
      assert.ok(input.includes('export PATH="$JOB/venv/bin:$PWD/target/debug:$PWD/target/debug/examples:$PATH"'));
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
      const offer = JSON.parse(await readFile(await download.path(), "utf8"));
      assert.deepEqual(offer, valid);
      const commands = async () =>
        (await panel.locator("pre").allTextContents()).filter((s) => s.startsWith("scripts/"));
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
      assert.ok((await panel.innerText()).includes(valid.worker_ed448_pk));
      await layout();
      await panel.locator("summary").click();
      const directory = panel.locator("[data-dir]");
      for (const bad of ["", "../wrong", "-opt", "venv", "a".repeat(41), "$(do-not-display)"]) {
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
      for (const patch of [
        { unit_price: 1 },
        { unit_price: "2" },
        { unit_price: "4611686018427387904" },
        { unit_price: "0" },
        { unit_price: "2; do-not-display" },
        { network: "other" },
        { asset: "ff".repeat(32) },
        { worker_owner: "00".repeat(32) },
        { worker_owner: "a1".repeat(32) },
        { worker_ed448_pk: "a2".repeat(57) },
        { worker_mldsa44_hash: "a3".repeat(32) },
        { worker_ed448_pk: "do-not-display" },
        { worker_mldsa44_hash: "aa" },
        { pool: "x" },
        { pool: "11111111111111111111111111111112" },
        { model_sha256: "do-not-display" },
        { endpoint: "wss://do-not-display/" },
        { max_ticks: 4 },
        { max_ticks: 5 },
        { ticks_per_token: 3 },
      ]) {
        await refresh({ json: { ...valid, ...patch } });
        assert.equal(await title.innerText(), "Offer mismatch");
        assert.equal(await command.textContent(), "");
      }
      for (const patch of [
        { observed_unix_s: now + 1 },
        { observed_unix_s: now - 60 },
        { observed_unix_s: now - 1 },
        { checked_unix_s: "do-not-display" },
        { checked_unix_s: now + 1 },
        { checked_unix_s: now - 60 },
      ]) {
        await refresh({ json: { ...valid, ...patch } });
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
      fixture = { json: { ...valid, checked_unix_s: now + 90, observed_unix_s: now + 90 } };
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
      // A failed payment-relay status check must not erase worker capacity.
      wallet = true;
      fixture = { json: closed("sponsor_waiting", now + 155) };
      await page.click('.df-nav a[href="#wallet"]');
      await page.getByText("Waiting for sponsor", { exact: true }).waitFor();
      await page.click("#tab-ai");
      fixture = { json: { ...valid, checked_unix_s: now + 170, observed_unix_s: now + 170 } };
      await page.clock.fastForward(15000);
      await page.getByText("4 lamports per token", { exact: true }).waitFor();
      assert.equal(await page.locator("#ai-lease").innerText(), "1–64 tokens · 4 per lease");
      await page.click('#panel-ai a[href="#buy"]');
      await panel.getByText("Worker available").waitFor();
      const requests = calls;
      fixture = { json: closed("offline", now + 230) };
      await page.clock.fastForward(60000);
      await panel.getByText("Worker offline").waitFor();
      assert.equal(calls, requests + 1);
    }
    // Wallet startup may still be reading the prover when we leave Compute.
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
