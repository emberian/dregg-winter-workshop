// Serve Vite or a built workbench under the public origin in an isolated
// browser. Intercept every offer and never open a real account or worker.
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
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
const valid = { ...pins, available: true, checked_unix_s: now };
// Check the copyable commands against the actual CLI without evaluating
// shell syntax or entering any of the launcher's spending paths.
function checkCommands(commands) {
  execFileSync(
    "python3",
    [
      "-I",
      "-c",
      `
import json, runpy, shlex, sys
cli = runpy.run_path("scripts/buy-confidential")
offer, commands = json.load(sys.stdin)
actions = []
for command in commands:
    program, *args = shlex.split(command)
    assert program == "scripts/buy-confidential"
    parsed = cli["parser"]().parse_args(args)
    actions.append(parsed.action)
    if parsed.action == "buy":
        assert parsed.worker_owner == offer["worker_owner"]
        cli["check_offer"](json.dumps(offer), parsed.worker_owner, offer["checked_unix_s"])
assert actions == ["prepare", "buy", "status", "use-funded", "verify", "refund"]
`,
    ],
    {
      cwd: fileURLToPath(new URL("../../../", import.meta.url)),
      input: JSON.stringify([valid, commands]),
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
    let fixture = { json: { version: 1, available: false } };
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
    const url = offline ? pathToFileURL(resolve(file)).href : site + (width === 1366 ? "/" : "/flows/");
    await page.goto(url);
    const panel = page.locator("#service");
    const title = panel.locator("strong");
    const command = panel.locator("[data-command]");
    const layout = async () =>
      assert(
        await page.evaluate(
          () =>
            document.documentElement.scrollWidth <= innerWidth &&
            document.querySelector("aside").scrollWidth <= document.querySelector("aside").clientWidth,
        ),
        "Overflow " + width,
      );
    await page.waitForSelector("#buy-cta");
    assert.equal(calls, 0);
    if (width === 1366) await page.click("#buy-cta");
    else await page.selectOption("#mobile", "buy");
    await panel.waitFor();
    assert.equal(await page.inputValue("#mobile"), "buy");
    assert.equal(await panel.locator("textarea, input, form").count(), 0);
    assert.equal(await panel.locator("[data-copy]:visible").count(), 0);
    if (offline) {
      assert.equal(
        await panel.getByRole("link", { name: "Open hosted workbench" }).getAttribute("href"),
        site + "/#buy",
      );
      assert.equal(calls, 0);
      assert.equal(await panel.locator("button:visible").count(), 0);
    } else {
      await panel.getByText("No worker available").waitFor();
      assert.equal(calls, 1);
      const refresh = async (response) => {
        fixture = response;
        const expected = calls + 1;
        await panel.locator("[data-refresh]").click();
        await panel.locator("[data-refresh]:enabled").waitFor();
        assert.equal(calls, expected);
        assert.doesNotMatch(await panel.innerText(), /do-not-display/);
      };
      await refresh({ json: valid });
      assert.equal(await title.innerText(), "Reserve 4 lamports");
      assert.match(await panel.innerText(), /4 groups × 1 lamport per group/);
      await panel.locator("[data-copy]").click();
      assert.equal(await page.evaluate(() => window.copied), await command.textContent());
      assert.ok(
        (await command.innerText()).endsWith("--max-lamports 4 --worker-owner " + valid.worker_owner),
      );
      await page.evaluate(() => window.scrollTo(0, 0));
      if (process.env.SCREEN_DIR)
        await page.screenshot({
          path: resolve(process.env.SCREEN_DIR, "service-" + width + ".png"),
          fullPage: true,
        });
      for (const section of await panel.locator("summary").all()) await section.click();
      assert.ok((await panel.innerText()).includes(valid.worker_ed448_pk));
      if (width === 1366)
        checkCommands((await panel.locator("pre").allTextContents()).filter((s) => s.startsWith("scripts/")));
      await layout();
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
        { max_ticks: 5 },
        { ticks_per_token: 3 },
        { checked_unix_s: now + 1 },
        { checked_unix_s: now - 60 },
      ]) {
        await refresh({ json: { ...valid, ...patch } });
        assert.equal(await title.innerText(), "Offer unavailable");
        assert.equal(await command.textContent(), "");
      }
      for (const response of [
        { body: "<html>do-not-display</html>" },
        { status: 503, json: { error: "do-not-display" } },
      ]) {
        await refresh(response);
        assert.equal(await title.innerText(), "Offer unavailable");
      }
      await refresh({ json: valid });
      await layout();
      const expected = calls;
      await page.clock.fastForward(62000);
      assert.equal(await title.innerText(), "Offer expired");
      assert.equal(await command.textContent(), "");
      assert.equal(await panel.locator("[data-copy]").isVisible(), false);
      assert.equal(calls, expected);
    }
    await layout();
    if (width === 375) {
      await page.setViewportSize({ width: 320, height: 820 });
      await layout();
    }
    await panel.getByRole("link", { name: "Review a recorded purchase" }).click();
    await page.waitForSelector('#runs a[href="#inference/full"][aria-current]');
    assert.deepEqual(errors, []);
    console.log(width, offline ? "offline" : "served", "confidential purchase and recovery checks passed");
    await page.close();
  }
} finally {
  await browser?.close();
  await server?.close();
}
