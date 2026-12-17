// node scripts/research-evidence-check.mjs [portable-workbench.html]
// Exercise the real downloads and, in Vite, the objects behind Inspect.
import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { readFile } from "node:fs/promises";
import { gunzipSync } from "node:zlib";
import { createRequire } from "node:module";
import { pathToFileURL } from "node:url";
import { createServer } from "vite";
import osaka from "../src/flows/osaka.json" with { type: "json" };
import { capturesDir, descriptionPath } from "./site-deployment.ts";

const { chromium } = createRequire(import.meta.url)("playwright");
const file = process.argv[2];
const binary = ({ bytes }) => {
  const data = Buffer.from(bytes.base64, "base64");
  assert.equal(data.length, bytes.length);
  assert.equal(createHash("sha256").update(data).digest("hex"), bytes.sha256);
  return data;
};
const fixture = i => Buffer.from(osaka[i], "base64");
// The swap recorded on the site's deployment (VITE_DREGG_NETWORK, default devnet), if any.
const network = JSON.parse(await readFile(descriptionPath(".", process.env.VITE_DREGG_NETWORK || "devnet"), "utf8")).network;
const captures = capturesDir("public", network);
const manifest = await readFile(captures + "/captures.json", "utf8").then(JSON.parse, () => undefined);
const swap = manifest?.captures.swap;
let server, browser;
try {
  if (!file) {
    server = await createServer({ server: { host: "127.0.0.1", port: 0, strictPort: false, hmr: false } });
    await server.listen();
  }
  const url = file ? pathToFileURL(file) : new URL("/", server.resolvedUrls.local[0]);
  browser = await chromium.launch({ channel: process.env.CHROME_CHANNEL || "chrome" });
  const page = await browser.newPage({ viewport: { width: 375, height: 800 }, offline: !!file });
  const errors = [];
  page.setDefaultTimeout(8000);
  page.on("pageerror", e => errors.push(e.message));
  await page.route("**/*", route => {
    const req = new URL(route.request().url());
    if (req.origin === url.origin || ["data:", "blob:"].includes(req.protocol)) return route.continue();
    errors.push(req.origin);
    return route.abort();
  });
  await page.goto(url.href + "#protocol");
  await page.waitForSelector(".pr-list tbody a");
  await page.emulateMedia({ colorScheme: "dark" });
  await page.waitForFunction(() => document.querySelector('meta[name="theme-color"]').content === "#14171b");
  await page.selectOption("#appearance", "light");
  await page.reload();
  assert.equal(await page.inputValue("#appearance"), "light");
  await page.selectOption("#appearance", "system");
  assert.equal(await page.locator("html").getAttribute("data-theme"), null);
  await page.waitForSelector(".pr-list tbody a");
  const paths = await page.locator(".pr-list tbody a").evaluateAll(links => links.map(a => a.hash));
  const openRun = page.getByRole("link", { name: /Open recorded run/ });
  for (const [i, path] of paths.entries()) {
    // Chrome throttles a burst of more than ten file downloads in one second.
    if (i && i % 10 === 0) await new Promise(resolve => setTimeout(resolve, 1100));
    const [, flow, run] = path.split("/");
    await page.goto(url.href + path);
    await page.waitForSelector('[data-protocol-run="' + run + '"]');
    if (flow === "swap" && !swap) {
      await page.click("[data-export]");
      await page.waitForFunction(() => /No swap was recorded/.test(document.querySelector("[data-coverage]")?.textContent ?? ""));
      continue;
    }
    const [download] = await Promise.all([page.waitForEvent("download"), page.click("[data-export]")])
      .catch(async error => { throw Error(path + " · " + await page.locator("[data-coverage]").textContent(), { cause: error }); });
    const text = await readFile(await download.path(), "utf8");
    const doc = JSON.parse(text);
    assert.equal(doc.run.id, run);
    assert(doc.coverage);
    if (flow === "swap") {
      assert.equal(doc.evidence.signature, swap.signature);
      for (const [i, stage] of doc.evidence.proofs.entries()) {
        assert.deepEqual(Buffer.from(stage.proof.base64, "base64"), await readFile(captures + "/" + swap.proofs[i].file));
        const circuit = gunzipSync(await readFile(captures + "/" + manifest.keys[stage.kind].file));
        assert.deepEqual(Buffer.from(stage.key.base64, "base64").subarray(4, 4 + circuit.length), circuit);
      }
      if (!file) {
        await page.click("[data-inspect-run]");
        assert.equal(await openRun.getAttribute("href"), path);
      }
      continue;
    }
    assert.equal(doc.format, "dregg.image/1");
    assert.equal(doc.objects[0].kind, "ResearchRun");
    const seen = new Set(doc.objects.map(o => o.id));
    assert.equal(seen.size, doc.objects.length);
    const links = await page.locator('.pr-evidence a[href^="#image/"]').evaluateAll(links =>
      links.map(a => decodeURIComponent(a.hash.slice(7))));
    const targets = doc.objects.filter(o => ["RecordedEvent", "RecoveryCase"].includes(o.kind));
    assert.deepEqual(links.sort(), file ? [] : targets.map(o => o.id).sort());
    for (const o of doc.objects) {
      for (const ref of Object.values(o.refs ?? {})) assert(seen.has(ref), "Missing " + ref);
      if (o.bytes) binary(o);
    }
    const get = kind => doc.objects.find(o => o.kind === kind);
    const historical = flow === "interchain" && run.startsWith("sol-");
    if (historical) {
      const paid = run.endsWith("paid");
      const chain = binary(get("HeaderChain"));
      assert.deepEqual(chain, Buffer.concat(Array.from({ length: paid ? 64 : 48 }, (_, i) => fixture(74 - i))));
      assert.deepEqual(binary(get("Checkpoint")), fixture(0));
      assert.deepEqual(binary(get(paid ? "FillEvidence" : "AbsenceEvidence")), fixture(paid ? 3 : 4));
      for (const key of [1, 2]) assert.deepEqual(binary(doc.objects.find(o => o.fields.key === key)), fixture(key));
      if (paid) assert.equal(binary(get("DepositPath")).length, 1588);
      else assert(!get("DepositPath"));
      assert.match(doc.coverage, /separate Osaka/);
    } else if (flow === "recursion") {
      assert.deepEqual(binary(get("SheetpanFrame")), await readFile("src/flows/payment-32.ssp1"));
      assert.deepEqual(binary(get("PaymentBook")), await readFile("../../panzk/crates/panzk-zkvm/tests/sem_payment/payment.sembook"));
      assert.equal(binary(get("Frontier")).toString("hex"),
        "54919cbff8f42ebaa91fe506e8edfa131de9c389ac163efb5c0721d32ad19c90" +
        "17f154c34a5782eb2afc49c525c538638859c7360884fde8b5f9c8a77b4099b9");
    } else if (flow === "authority") {
      assert.deepEqual(binary(get("TabProgram")), await readFile("../../panzk/crates/panzk-zkvm/artifacts/tab_step.wprog"));
    } else {
      assert.match(doc.coverage, /unavailable/);
      assert(!doc.objects.some(o => o.bytes), "Unexpected binary " + run);
      if (flow === "payments") {
        const wallets = doc.objects.filter(o => o.kind === "RecipientCosts");
        const batch = get("PaymentBatch");
        assert.equal(wallets.length, batch.fields.width);
        for (const [phase, title] of [["transfer", "Transfer"], ["withdrawal", "Withdrawal"]]) {
          const { fields } = doc.objects.find(o => o.id === batch.refs[phase]);
          const gas = wallets.reduce((total, wallet) => total + wallet.fields[title + " shared gas"], 0);
          assert.equal(gas + fields.certificateGas + fields.publicationGas, fields.gas);
          assert(wallets.every(o => o.fields[title + " proof length"] > 0));
        }
      }
    }
    if (file) continue;
    await page.click("[data-inspect-run]");
    await page.waitForURL(/#image\//);
    assert.equal(await openRun.getAttribute("href"), path);
    const live = await page.evaluate(async text => {
      const { objects, readObjects, reachable } = await import("/src/image.ts");
      const imported = readObjects(text);
      if (imported.some(o => o.actions || o.edit)) throw Error("File restored executable actions");
      const root = objects.get(decodeURIComponent(location.hash.slice(7)));
      const graph = reachable(root.id);
      for (const o of graph) {
        if (o.layout) {
          let cursor = 0;
          for (const part of o.layout()) {
            if (part.start !== cursor || part.end <= cursor) throw Error("Bad range " + part.label);
            cursor = part.end;
          }
          if (cursor !== o.bytes.length) throw Error("Partial decode " + o.kind);
        }
        if (o.edit) throw Error("Unexpected proof editor");
      }
      const decisions = [];
      for (const action of root.actions) decisions.push((await action.run()).state);
      if (!decisions.length) throw Error("No local operations on " + root.id);
      const { restoreResearchObject } = await import("/src/research-evidence.ts");
      const target = graph.at(-1).id;
      objects.delete(target);
      const restored = await restoreResearchObject(target);
      if (restored?.id !== target || !objects.has(target)) throw Error("Unavailable deep link " + target);
      const deposit = graph.find(o => o.kind === "DepositPath");
      if (deposit) {
        const membership = await restoreResearchObject(deposit.id + "/membership");
        if (membership?.fields.amountWei !== 100n || membership.fields.index !== 5)
          throw Error("Incorrect membership at the deposit link");
      }
      return { id: root.id, count: graph.length, imported: imported.length, decisions };
    }, text);
    assert.equal(live.id, doc.objects[0].id);
    assert.equal(live.count, doc.objects.length);
    assert.equal(live.imported, live.count);
    if (historical || flow === "recursion" || flow === "payments") assert.equal(live.decisions[0], "accepted");
  }
  if (!file) {
    const path = "#protocol/inference/stranded";
    await page.goto(url.href + path);
    await page.locator(".pr-evidence details summary").first().click();
    await page.getByRole("link", { name: "Inspect event" }).first().click();
    assert.equal(await openRun.getAttribute("href"), path);
    await openRun.click();
    await page.locator('[data-protocol-run="stranded"]').waitFor();
    assert.equal(new URL(page.url()).hash, path);
  }
  if (!file) await page.evaluate(async () => {
    const { queryOsaka, osakaCapture } = await import("/src/flows/osaka-history.ts");
    for (const paid of [true, false]) {
      const data = osakaCapture(paid);
      const header = data.headers[data.tip - 42];
      for (const bytes of [header, data.proof]) {
        bytes[0] ^= 1;
        if ((await queryOsaka(data)).ok) throw Error("Uncaught Osaka change");
        bytes[0] ^= 1;
      }
      if (!(await queryOsaka(data)).ok) throw Error("Unusable capture");
    }
    const { openChannel } = await import("/src/flows/compute-check.ts");
    const channel = openChannel();
    const voucher = channel.issue(1);
    voucher[107] ^= 1;
    if (channel.receive(voucher).status !== "damaged" || channel.earned()) throw Error("Damaged voucher paid");
    const { checkInferenceReport, publishedInference } = await import("/src/flows/inference-receipt.ts");
    try {
      checkInferenceReport({ ...publishedInference, worker: 24, buyer: 116 });
    } catch { return; }
    throw Error("Retries credited as payments");
  });
  assert.deepEqual(errors, []);
  console.log(paths.length, "Research downloads matched public fixtures", file ? "offline" : "with live checks");
} finally {
  await browser?.close();
  await server?.close();
}
