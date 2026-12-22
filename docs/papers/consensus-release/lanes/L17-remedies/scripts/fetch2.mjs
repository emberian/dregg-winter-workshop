import { chromium } from "~/tools/playwright/node_modules/playwright/index.mjs";
import fs from "fs";
const out = process.argv[2]; const ids = process.argv.slice(3);
const browser = await chromium.launch({ headless: false });
const ctx = await browser.newContext({ acceptDownloads: true });
const page = await ctx.newPage();
for (const id of ids) {
  await page.goto(`https://eprint.iacr.org/${id}`, { waitUntil: "domcontentloaded" });
  await page.waitForTimeout(4000);
  const fn = `${out}/${id.replace("/", "-")}.pdf`;
  try {
    const [dl] = await Promise.all([
      page.waitForEvent("download", { timeout: 30000 }),
      page.evaluate((u) => { const a = document.createElement("a"); a.href = u; a.download = "x.pdf"; document.body.appendChild(a); a.click(); }, `/${id}.pdf`),
    ]);
    await dl.saveAs(fn);
    console.log(id, "download ok", fs.statSync(fn).size);
  } catch (e) {
    console.log(id, "no download:", String(e).slice(0, 120));
    const resp = await page.goto(`https://eprint.iacr.org/${id}.pdf`, { waitUntil: "load" }).catch(e => null);
    if (resp) { const b = await resp.body().catch(()=>Buffer.from("")); fs.writeFileSync(fn, b); console.log(id, resp.status(), b.length); }
  }
}
await browser.close();
