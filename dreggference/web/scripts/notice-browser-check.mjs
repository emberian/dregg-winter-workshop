// Run from web/ against the built app and a genuine native .notice.
// The expected SHA-256 comes separately from the issuer's retained output.
// Optional FI_SCREENSHOT saves a private full-page image of the verified result.
import assert from "node:assert/strict";
import { readFileSync, statSync, writeFileSync } from "node:fs";
import { createRequire } from "node:module";
import { pathToFileURL } from "node:url";
import { preview } from "vite";

const [file, pin, offline] = process.argv.slice(2);
assert(file && /^[0-9a-fA-F]{64}$/.test(pin ?? ""),
  "usage: node scripts/notice-browser-check.mjs FILE SHA256 [WORKSHOP_HTML]");
const size = statSync(file).size;
assert(size > 130 && size <= 130 + (8 << 20), "expected a bounded receipt");
const bytes = readFileSync(file);
assert(bytes.subarray(0, 8).toString("ascii") === "DRGFIAC1", "expected a native receipt");
// Assert displayed values against the export. Only the app verifies the proof.
const expected = {
  charge: bytes.toString("hex", 58, 90),
  recipient: bytes.toString("hex", 90, 122),
  form: bytes.toString("hex", 8, 58),
  sha: pin.toLowerCase(),
};
const paid = bytes.readBigUInt64LE(122);
const verificationDeadline = 310_000;

const { chromium } = createRequire(import.meta.url)("playwright");
const server = offline ? undefined : await preview({ preview: { host: "127.0.0.1", port: 0, strictPort: false } });
let browser;
try {
  const base = offline ? pathToFileURL(offline) : new URL(server.resolvedUrls.local[0]);
  browser = await chromium.launch({
    executablePath: process.env.CHROME || undefined,
    args: ["--disable-background-networking", "--host-resolver-rules=MAP * ~NOTFOUND, EXCLUDE 127.0.0.1"],
  });
  const mobile = { width: 390, height: 844 };
  const desktop = { width: 1400, height: 940 };
  const page = await browser.newPage({ viewport: mobile, serviceWorkers: "block", reducedMotion: "reduce" });
  page.setDefaultTimeout(15_000);
  const context = page.context();
  await context.routeWebSocket("**/*", socket => socket.close());
  let checks = 0;
  await context.route("**/*", route => {
    const req = route.request();
    const url = new URL(req.url());
    if (req.method() !== "GET" || url.search) return route.abort();
    if (offline) return url.href.split("#")[0] === base.href ? route.continue() : route.abort();
    if (url.origin !== base.origin || url.pathname.startsWith("/v1/")) return route.abort();
    if (url.pathname.endsWith("dregg_notice.wasm")) ++checks;
    return route.continue();
  });

  const panel = page.locator("section.notice");
  const status = page.locator("#notice-status");
  const result = page.locator("#notice-result");
  const filePicker = page.getByLabel("Receipt file");
  const digest = page.getByLabel("Expected SHA-256");
  const verify = page.getByRole("button", { name: "Verify receipt" });
  async function clean() {
    await page.getByRole("heading", { name: "Check a receipt", level: 1 }).waitFor();
    assert(new URL(page.url()).hash === "#verify");
    assert(await panel.getAttribute("data-notice-state") === "idle");
    assert(await status.getAttribute("role") === "status");
    assert(await digest.inputValue() === "");
    assert(await filePicker.evaluate(input => input.files.length === 0));
    assert(await result.isHidden());
    assert(await verify.isVisible());
  }
  async function fits() {
    assert(await panel.evaluate(el => el.scrollWidth <= el.clientWidth + 1
      && document.documentElement.scrollWidth <= window.innerWidth + 1), "receipt page overflows viewport");
  }
  const audit = async () => {
    await page.goto(new URL("#protocol/inference/full", base).href);
    await page.getByRole("button", { name: "Audit report" }).click();
    await page.locator("#protocol-view a[href='#verify']").click();
  };
  if (offline && process.env.FI_DIRECT) await page.goto(base.href);
  else if (offline) await audit();
  else {
    // The receipt reader is the Receipt tab of Proofs.
    await page.goto(new URL("#proofs", base).href);
    await page.locator(".df-tabs a[href='#verify']").click();
    assert.equal(await page.locator(".df-nav a[aria-current=page]").textContent(), "Proofs");
    assert.equal(await page.locator(".df-tabs a[aria-current=page]").textContent(), "Receipt");
  }
  await clean();
  await fits();
  const bundled = await page.locator("#notice-included").isVisible();
  if (bundled) {
    assert(offline, "No notice should be embedded in the hosted app");
    assert(await filePicker.isHidden() && await digest.isHidden());
  } else if (offline) {
    const transfer = await page.evaluateHandle(raw => {
      const dt = new DataTransfer();
      dt.items.add(new File([Uint8Array.from(atob(raw), c => c.charCodeAt(0))], "payment.notice"));
      return dt;
    }, bytes.toString("base64"));
    await page.locator(".notice form").dispatchEvent("drop", { dataTransfer: transfer });
    await transfer.dispose();
  } else {
    await filePicker.setInputFiles({ name: "payment.notice", mimeType: "application/octet-stream", buffer: bytes });
  }
  if (!bundled) {
    await digest.fill(JSON.stringify({ sha256: pin, bytes: size, paid: Number(paid) }));
    assert.equal(await digest.inputValue(), pin);
  }
  await verify.focus();
  const start = performance.now();
  await verify.press("Enter");
  await page.locator("section.notice:is([data-notice-state=verified],[data-notice-state=error])")
    .waitFor({ timeout: verificationDeadline });
  assert(await panel.getAttribute("data-notice-state") === "verified",
    "local verification failed: " + await status.textContent());
  const elapsed = (performance.now() - start) / 1000;
  assert(await result.isVisible());
  assert.match(await status.textContent(), /Payment and delivery are not confirmed/);
  assert((await page.locator("#notice-amount").textContent()).replace(/[^0-9]/g, "") === String(paid));
  assert((await page.locator("#notice-bytes").textContent()).replace(/[^0-9]/g, "") === String(size));
  await page.getByText("Proof and identifiers", { exact: true }).click();
  assert.match(await page.locator("#notice-call").textContent(), /^[0-9a-f]{32}$/);
  assert.equal((await page.locator("#notice-ceiling").textContent()).replace(/[^0-9]/g, ""), String(paid));
  const proofBytes = Number((await page.locator("#notice-proof-bytes").textContent()).replace(/[^0-9]/g, ""));
  assert(proofBytes > 0 && proofBytes < size);
  for (const [id, value] of Object.entries(expected)) {
    const text = await page.locator("#notice-" + id).textContent();
    assert(text.replace(/\s/g, "").toLowerCase() === value, "wrong displayed " + id);
  }
  if (bundled) assert.match(await status.textContent(), /Sender identity is unconfirmed/);
  assert.equal(checks, offline ? 0 : 1);
  await fits();
  await page.setViewportSize(desktop);
  await fits();
  assert(await result.isVisible());
  assert.match(await status.textContent(), /Payment and delivery are not confirmed/);
  if (process.env.FI_SCREENSHOT) {
    await page.evaluate(() => window.scrollTo(0, 0));
    const image = await page.screenshot({ fullPage: true, animations: "disabled" });
    writeFileSync(process.env.FI_SCREENSHOT, image, { flag: "wx", mode: 0o600 });
  }

  if (offline && process.env.FI_DIRECT) await page.goto(base.href);
  else if (offline) await audit();
  else {
    await page.locator(".df-nav a[data-section='wallet']").click();
    await panel.waitFor({ state: "detached" });
    await page.locator("#find-page").click();
    const search = page.locator("#df-jump input");
    await search.fill("receipt");
    await page.locator("#jump-results a[href='#verify']").click();
  }
  await clean();
  await fits();
  console.log("Verified private receipt, mobile and desktop layout, route cleanup in " +
    (offline ? "packed" : "served") + " app. Browser verification " + elapsed.toFixed(2) + " s.");
} finally {
  await browser?.close();
  await server?.close();
}
