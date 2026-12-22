import { chromium } from "~/tools/playwright/node_modules/playwright/index.mjs";
import fs from "fs";
const out = process.argv[2]; const ids = process.argv.slice(3);
const browser = await chromium.launch({ headless: false });
const page = await (await browser.newContext()).newPage();
for (const id of ids) {
  await page.goto(`https://eprint.iacr.org/${id}`, { waitUntil: "domcontentloaded" });
  await page.waitForTimeout(4000);
  const t = await page.evaluate(() => document.querySelector("main")?.innerText || document.body.innerText);
  fs.writeFileSync(`${out}/${id.replace("/", "-")}-abstract.txt`, t);
  console.log(id, t.length);
}
await browser.close();
