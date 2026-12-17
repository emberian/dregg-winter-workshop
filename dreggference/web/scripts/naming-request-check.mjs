// Exercise the Names page against a local request recorder: each scope mode sends only its own
// fields, a secret generated during a claim reaches only the secret-holders lookups, and the
// secret is never shown on the page.
//   NODE_PATH=<dir holding playwright> node scripts/naming-request-check.mjs
// With BASE=<url of a served build> it checks that build instead of starting a Vite dev server.
import assert from "node:assert/strict";
import { createRequire } from "node:module";
import { createServer } from "vite";
const { chromium } = createRequire(import.meta.url)("playwright");
const browser = await chromium.launch(process.env.CHROME_CHANNEL ? { channel: process.env.CHROME_CHANNEL } : {});
const server = process.env.BASE ? undefined
  : await createServer({ server: { host: "127.0.0.1", port: 0, strictPort: false, hmr: false } });
try {
  await server?.listen();
  const url = new URL(process.env.BASE ?? server.resolvedUrls.local[0]);
  url.searchParams.set("api", url.origin);
  url.hash = "names";
  const page = await browser.newPage();
  page.setDefaultTimeout(8000);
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
  const name = page.getByLabel("A name", { exact: true });
  await name.waitFor();
  await page.waitForTimeout(500);
  assert.deepEqual(requests, ["/v1/lab/naming/directory"], "Opening Names reads the directory and nothing else");
  const mode = label => page.getByRole("radio", { name: label, exact: true }).click();
  const claim = page.getByRole("button", { name: "Claim", exact: true });
  const lookUp = page.getByRole("button", { name: "Look up", exact: true });
  const send = async (btn, path) => {
    const next = page.waitForRequest(r => r.method() === "POST" && r.url().endsWith("/v1/lab/naming/" + path));
    await btn.click();
    const body = (await next).postDataJSON();
    await claim.and(page.locator(":enabled")).waitFor();
    return body;
  };
  await name.fill("alice-lab");

  await mode("Secret holders");
  const secret = page.getByLabel("Secret", { exact: true }), owner = page.getByLabel("Owner root", { exact: true });
  assert.equal(await owner.isVisible(), false);
  await secret.fill("ab".repeat(32));
  assert.deepEqual(await send(claim, "register"), { mode: "scoped_secret", name: "alice-lab", scope_secret_hex: "ab".repeat(32) });

  await mode("Under an owner");
  assert.equal(await secret.isVisible(), false);
  await owner.fill("cd".repeat(32));
  assert.deepEqual(await send(lookUp, "pir-query"), { mode: "scoped_public", name: "alice-lab", owner_root_hex: "cd".repeat(32) });

  await mode("Anyone");
  assert.deepEqual(await send(lookUp, "pir-query"), { mode: "global_handle", name: "alice-lab" });
  assert.deepEqual(await send(claim, "register"), { mode: "global_handle", name: "alice-lab", include_artifacts: true });

  await mode("A web domain");
  await name.fill("example.org");
  assert.deepEqual(await send(claim, "register"), { mode: "web_attested", name: "example.org", lab_notary: true });

  // A secret-holders lookup with no secret entered or held sends nothing.
  await mode("Secret holders");
  await name.fill("drop-box");
  await secret.fill("");
  const before = requests.length;
  await lookUp.click();
  await page.locator(".bn-log li[data-kind=refused]").first().waitFor();
  assert.equal(requests.length, before);

  // A secret generated during a claim lands in the secret field even when the mode changed
  // while the claim was in flight, and only secret-holders lookups carry it.
  let capture;
  const deferred = new Promise(resolve => { capture = resolve; });
  await page.route("**/v1/lab/naming/register", route => capture(route), { times: 1 });
  await claim.click();
  const response = await deferred;
  await mode("Anyone");
  const generated = "ef".repeat(32);
  await response.fulfill({ json: { mode: "scoped_secret", name: "drop-box", slot_idx: 1, name_key_hex: "11".repeat(50),
    scope_secret_hex: generated, scope_secret_generated: true, epoch: 2, registered_count: 1 } });
  await claim.and(page.locator(":enabled")).waitFor();
  assert.equal((await send(lookUp, "pir-query")).scope_secret_hex, undefined);
  await mode("Secret holders");
  assert.equal(await secret.inputValue(), generated);
  assert.equal((await send(lookUp, "pir-query")).scope_secret_hex, generated);
  assert.ok(!(await page.locator("#names-view").innerText()).includes(generated), "The secret is never shown");
  assert.deepEqual(errors, []);
  console.log("Names requests carry only their own mode's fields in all four modes.");
} finally {
  await browser.close();
  await server?.close();
}
