// Exercise the actual naming panel against a local request recorder.
import assert from "node:assert/strict";
import { createRequire } from "node:module";
import { createServer } from "vite";
const { chromium } = createRequire(import.meta.url)("playwright");
const browser = await chromium.launch({ channel: process.env.CHROME_CHANNEL || "chrome" });
const server = await createServer({ server: { host: "127.0.0.1", port: 0 } });
try {
  await server.listen();
  const url = new URL(server.resolvedUrls.local[0]);
  url.searchParams.set("api", url.origin);
  url.hash = "lab";
  const page = await browser.newPage();
  page.setDefaultTimeout(6000);
  const errors = [];
  page.on("pageerror", err => errors.push(err.message));
  await page.route("**/*", route => {
    const dest = new URL(route.request().url());
    if (dest.origin !== url.origin) return route.abort();
    if (dest.pathname.startsWith("/v1/")) return route.fulfill({ json: {} });
    return route.continue();
  });
  await page.goto(url.href);
  await page.getByRole("tab", { name: /Authmesh/ }).click();
  const card = page.locator("article").filter({ hasText: "Register a test name" }).last();
  const select = card.locator("select");
  const query = page.getByRole("button", {name:"Run EpochPIR query"});
  const send = async (btn, path) => {
    const next = page.waitForRequest(r => r.method() === "POST" && r.url().endsWith("/v1/lab/naming/" + path));
    await btn.click();
    return (await next).postDataJSON();
  };
  await card.getByLabel("Scope secret").fill("ab".repeat(32));
  const register = card.getByRole("button", {name:"Register",exact:true});
  assert.equal((await send(register, "register")).scope_secret_hex, "ab".repeat(32));
  await select.selectOption("scoped_public");
  await card.getByLabel("Owner root").fill("cd".repeat(32));
  const pub = await send(query, "pir-query");
  assert.equal(pub.owner_root_hex, "cd".repeat(32));
  assert.equal(pub.scope_secret_hex, undefined);
  await select.selectOption("global_handle");
  await page.getByLabel(/Tamper PIR answer/).check();
  assert.deepEqual(await send(query, "pir-query"), { mode:"global_handle",name:"alice-lab",tamper:true });
  await select.selectOption("web_attested");
  await card.getByLabel(/Lab notary/).check();
  assert.deepEqual(await send(register, "register"), {mode:"web_attested",name:"alice-lab",domain:"example.org",lab_notary:true});
  await select.selectOption("scoped_secret");
  const scoped = await send(query, "pir-query");
  assert.equal(scoped.tamper,false);
  assert.equal(scoped.owner_root_hex,undefined);
  assert.equal(scoped.scope_secret_hex,"ab".repeat(32));
  assert.equal((await send(register, "register")).lab_notary,false);
  assert.deepEqual(errors,[]);
  console.log("Naming request isolation passed in all four modes.");
} finally {
  await browser.close();
  await server.close();
}
