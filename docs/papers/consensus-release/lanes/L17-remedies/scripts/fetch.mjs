import { chromium } from "~/tools/playwright/node_modules/playwright/index.mjs";
import fs from "fs";
const out = process.argv[2]; const ids = process.argv.slice(3);
const browser = await chromium.launch({ headless: false });
const ctx = await browser.newContext({ acceptDownloads: true });
const page = await ctx.newPage();
for (const id of ids) {
  await page.goto(`https://eprint.iacr.org/${id}`, { waitUntil: "domcontentloaded" });
  await page.waitForTimeout(5000);
  console.log(id, "title:", await page.title());
  const b = await page.evaluate(async (u) => { const r = await fetch(u); const a = new Uint8Array(await r.arrayBuffer()); return [r.status, Array.from(a)]; }, `/${id}.pdf`);
  const buf = Buffer.from(b[1]);
  fs.writeFileSync(`${out}/${id.replace("/", "-")}.pdf`, buf);
  console.log(id, b[0], buf.length, buf.slice(0, 5).toString());
}
await browser.close();
