// Node 22.18+, Playwright with Chromium. Only give this the exported aggregate.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { createRequire, stripTypeScriptTypes } from "node:module";
import { checkInferenceReport } from "../dreggference/web/src/flows/inference-receipt.ts";

const { chromium } = createRequire(import.meta.url)("playwright");
const file = process.argv[2];
if (!file || process.argv.length !== 3) throw Error("Expected the path to summary.json");
const input = readFileSync(file);
let data;
try {
  if (input.length > 2048) throw Error();
  data = JSON.parse(input);
  checkInferenceReport(data);
} catch {
  throw Error("Expected only a validated aggregate, never a private run file");
}
const source = new URL("../dreggference/web/src/flows/inference-receipt.ts", import.meta.url);
const moduleText = stripTypeScriptTypes(readFileSync(source, "utf8"));
const browser = await chromium.launch({ headless: true });
try {
  const page = await browser.newPage({ locale: "en-US", offline: true });
  const requests = [];
  page.on("request", request => requests.push(request.url()));
  await page.setContent("<main></main>");
  await page.addScriptTag({
    type: "module",
    content: moduleText + '\nmountInferenceReceipt(document.querySelector("main"));',
  });
  const result = page.locator("[data-result]");
  await result.filter({ hasText: "Recorded run" }).waitFor();
  const [chooser] = await Promise.all([
    page.waitForEvent("filechooser"),
    page.locator("[data-import]").click(),
  ]);
  await chooser.setFiles({ name: "summary.json", mimeType: "application/json", buffer: Buffer.from(JSON.stringify(data)) });
  await result.filter({ hasText: "Local summary · Totals match" }).waitFor();
  assert.match(await result.innerText(), /worker earns 8 units and the buyer keeps 132/);
  assert.ok((await page.locator("code").textContent()).includes(data.packageBytes.toLocaleString("en-US")));
  await page.locator("[data-retry]").click();
  await result.filter({ hasText: "Rejected" }).waitFor();
  await page.locator("input").setInputFiles({
    name: "relabelled.json", mimeType: "application/json",
    buffer: Buffer.from(JSON.stringify({ ...data, worker: data.worker + 1 })),
  });
  await result.filter({ hasText: "Local summary · Rejected" }).waitFor();
  assert.equal(requests.length, 0);
  console.log("Offline Chromium accepted actual purchase totals, rejected retries and altered earnings.");
} finally {
  await browser.close();
}
