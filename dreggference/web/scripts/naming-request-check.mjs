// Exercise the actual naming panel against a local request recorder.
import assert from "node:assert/strict";
import { createRequire } from "node:module";
import { createServer } from "vite";
const { chromium } = createRequire(import.meta.url)("playwright");
const browser = await chromium.launch({ channel: process.env.CHROME_CHANNEL || "chrome" });
const server = await createServer({ server: { host: "127.0.0.1", port: 0, strictPort: false, hmr: false } });
try {
  await server.listen();
  const url = new URL(server.resolvedUrls.local[0]);
  url.searchParams.set("api", url.origin);
  url.hash = "lab";
  const page = await browser.newPage();
  page.setDefaultTimeout(6000);
  const errors = [], requests = [];
  page.on("pageerror", err => errors.push(err.message));
  await page.route("**/*", route => {
    const dest = new URL(route.request().url());
    if (dest.origin !== url.origin) return route.abort();
    if (dest.pathname.startsWith("/v1/")) {
      requests.push(dest.pathname);
      return route.fulfill({ json: {} });
    }
    return route.continue();
  });
  await page.goto(url.href);
  await page.getByRole("link", { name: /Authmesh/ }).click();
  const panel = page.locator("#lab-view .lab-tool");
  const select = panel.locator("select");
  const query = page.getByRole("button", {name:"Run EpochPIR query"});
  const send = async (btn, path) => {
    const next = page.waitForRequest(r => r.method() === "POST" && r.url().endsWith("/v1/lab/naming/" + path));
    await btn.click();
    return (await next).postDataJSON();
  };
  await panel.getByLabel("Scope secret").fill("ab".repeat(32));
  assert.deepEqual(requests, [], "Opening the lab must not poll the daemon or initialize a wallet");
  assert.equal(await panel.getByLabel("Owner root").isVisible(), false);
  const register = panel.getByRole("button", {name:"Register",exact:true});
  assert.equal((await send(register, "register")).scope_secret_hex, "ab".repeat(32));
  await select.selectOption("scoped_public");
  await panel.getByLabel("Owner root").fill("cd".repeat(32));
  assert.equal(await panel.getByLabel("Scope secret").isVisible(), false);
  const pub = await send(query, "pir-query");
  assert.equal(pub.owner_root_hex, "cd".repeat(32));
  assert.equal(pub.scope_secret_hex, undefined);
  await select.selectOption("global_handle");
  assert.deepEqual(await send(query, "pir-query"), { mode:"global_handle",name:"alice-lab" });
  assert.equal((await send(register, "register")).include_artifacts, true);
  await select.selectOption("web_attested");
  await panel.getByLabel(/Lab notary/).check();
  assert.deepEqual(await send(register, "register"), {mode:"web_attested",name:"alice-lab",domain:"example.org",lab_notary:true});
  await select.selectOption("scoped_secret");
  const scoped = await send(query, "pir-query");
  assert.equal(scoped.tamper,undefined);
  assert.equal(scoped.owner_root_hex,undefined);
  assert.equal(scoped.scope_secret_hex,"ab".repeat(32));
  assert.equal((await send(register, "register")).lab_notary,false);
  // Complete an asynchronous registration while the scope input is hidden.
  const scopeInput = panel.getByLabel("Scope secret");
  await scopeInput.fill("");
  let capture;
  const deferred = new Promise(resolve => { capture = resolve; });
  await page.route("**/v1/lab/naming/register", route => capture(route), {times:1});
  await register.click();
  const response = await deferred;
  const pending = panel.locator(".lab-result.is-pending");
  assert.equal(await pending.locator(".lab-copy").isVisible(), false);
  assert.equal(await pending.locator(".lab-objects").isVisible(), false);
  await select.selectOption("global_handle");
  const testScope = "cd".repeat(32);
  await response.fulfill({json:{ mode:"scoped_secret", scope_secret_hex:testScope, scope_secret_generated:true }});
  await register.and(page.locator(":enabled")).waitFor();
  assert.equal((await send(query, "pir-query")).scope_secret_hex, undefined);
  await select.selectOption("scoped_secret");
  assert.equal(await scopeInput.inputValue(), testScope);
  assert.equal((await send(query, "pir-query")).scope_secret_hex, testScope);
  assert.ok(!(await panel.locator(".lab-result").first().textContent()).includes(testScope));
  assert.deepEqual(errors,[]);
  console.log("Naming request isolation passed in all four modes.");
} finally {
  await browser.close();
  await server.close();
}
