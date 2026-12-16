// The standalone reader knows only the original transfer. All other
// transactions and verifier inputs must cross the JSON boundary intact.
import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { execFileSync } from "node:child_process";
import { mkdtempSync, readFileSync, rmSync } from "node:fs";
import { createRequire } from "node:module";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { pathToFileURL } from "node:url";
import { createServer } from "vite";

const { chromium } = createRequire(import.meta.url)("playwright");
const scratch = mkdtempSync(join(tmpdir(), "dreggfi-evidence-"));
const hash = value => createHash("sha256").update(value).digest("hex");
const reader = join(scratch,"reader.html");
let browser, server;
const errors = [];
const download = async (page, selector = "#download") => {
  const [file] = await Promise.all([page.waitForEvent("download"), page.click(selector)]);
  return readFileSync(await file.path(), "utf8");
};
const watch = (page, origin) => {
  page.setDefaultTimeout(15000);
  page.on("pageerror", e => errors.push(e.message));
  page.on("request", req => {
    const url = new URL(req.url());
    if (url.protocol.startsWith("http") && url.origin !== origin) errors.push(req.url());
  });
};
const widthOK = page => page.evaluate(() => document.documentElement.scrollWidth <= innerWidth);
async function open(page, text, failure) {
  await page.setInputFiles("#evidence-file", {name:"proof.json",mimeType:"application/json",buffer:Buffer.from(text)});
  await page.waitForFunction(() => /^(Import refused|Local file)/.test(document.querySelector("#notice").textContent));
  const result = await page.textContent("#notice");
  assert.match(result, failure ?? /accepted/);
  assert.equal(await page.isVisible("#explorer-view article"),!failure);
}
async function inspectFields(page) {
  if (!await page.isVisible("#word-index")) await page.click("#word-editor summary");
  await page.selectOption("#word-index","0");
  assert.match(await page.textContent("#word-meaning"), /Root used/);
  const root = await page.textContent("#word-bytes");
  assert.match(root, /^[0-9a-f]{64}$/);
  await page.click("#word-location");
  const hex = (await page.locator("#dump code").allTextContents()).join("").replaceAll(" ","");
  const slab = Buffer.from(hex, "hex");
  for (let i=0;i<4;i++) {
    assert.equal(slab.readUInt16LE(10*i), i);
    assert.equal(slab.subarray(10*i+2,10*i+10).toString("hex"), root.slice(i*16,i*16+16));
  }
  assert(await widthOK(page));
}
async function inspectSettlement(page, base, funded) {
  const chart = page.locator("#image-view .im-settlement");
  const slider = chart.locator("[role=slider]");
  const byte = async (expected) => {
    await page.waitForFunction(at => document.querySelector('#image-view .im-bytes input[aria-label="Byte offset"]')?.value === String(at), expected);
  };
  await page.click("#transfer-example");
  await page.click("#stage-title a");
  await chart.waitFor();
  await slider.press("Home");
  await slider.press("ArrowRight");
  await byte(3709);
  assert.equal(await slider.getAttribute("aria-valuenow"),"2");
  await chart.getByRole("button", { name: /^Leaf 2\b/ }).click();
  await chart.getByRole("button", { name: /^Level 6, input position/ }).click();
  await byte(485);
  assert.match(decodeURIComponent(page.url()), /\/output\/1\/path\/485$/);
  const links=chart.locator(".im-code a");
  assert(await links.count() >= 3);
  for (const link of await links.all()) {
    assert(await link.isVisible());
    assert.match(await link.getAttribute("href"), /github\.com\/emberian\/dregg-winter-workshop\/blob\/[0-9a-f]{40}\/.*#L[0-9]+-L[0-9]+/);
  }
  await page.goto(new URL("/#explorer/" + funded,base).href);
  await page.locator("#proofs button").first().click();
  await page.click("#stage-title a");
  await chart.waitFor();
  await page.waitForFunction(() => document.querySelector('.im-switch button[aria-pressed="true"]')?.textContent === "Order funding");
  await chart.locator('[aria-label="Inspect nullifier 3"]').click();
  await byte(0);
  assert.match(decodeURIComponent(page.url()), /\/marker\/3\/0$/);
  await chart.getByRole("button", { name: /^View fill/ }).click();
  assert.equal(await page.textContent('.im-switch button[aria-pressed="true"]'),"Swap fill");
  console.log("Image settlement selected write #2 at 3709 and second output path level 6 at 485.");
}
try {
  execFileSync(process.execPath, ["scripts/pack-transfer.mjs", reader]);
  server = await createServer({server:{host:"127.0.0.1",port:0,strictPort:false,hmr:false}});
  await server.listen();
  const base = new URL(server.resolvedUrls.local[0]);
  browser = await chromium.launch({channel:process.env.CHROME_CHANNEL || "chrome"});
  const page = await browser.newPage();
  watch(page, base.origin);
  await page.route("**/*", route => new URL(route.request().url()).origin === base.origin
    ? route.continue() : route.abort());
  const offline = await browser.newPage({offline:true,viewport:{width:375,height:844}});
  watch(offline);
  await offline.goto(pathToFileURL(reader).href);
  await offline.waitForSelector("#download[href]");
  await page.goto(new URL("/#explorer",base).href);
  const files = new Map();
  const controls = ["transfer", "swap", "funded", "payword"];
  const captures = JSON.parse(readFileSync("src/proof-captures.json"));
  for (const name of [...controls, "send", "return", "payword-1", "payword-browser"]) {
    if (controls.includes(name)) {
      await page.click("#" + name + "-example");
    } else {
      const [sig] = Object.entries(captures).find(([, pin]) => pin.name === name);
      if (name === "payword-browser") await page.selectOption("#more-captures", sig);
      else {
        await page.fill("#sig",sig);
        await page.press("#sig","Enter");
      }
    }
    await page.waitForSelector("#explorer-view article:not([hidden]), #notice.bad");
    assert(await page.isVisible("#download"),await page.textContent("#notice"));
    const file = await download(page);
    files.set(name,file);
    const doc = JSON.parse(file);
    if (name !== "transfer") assert.equal(new URL(page.url()).hash, "#explorer/" + doc.signature);
    const refs = await page.locator("#explorer-view a[href^='#image/']").evaluateAll(anchors =>
      anchors.map(a => decodeURIComponent(a.hash.slice("#image/".length))));
    const root = "tx/" + doc.signature;
    const kind = doc.proofs.at(-1).kind;
    for (const suffix of ["", "/marker/1", "/output/0", "/output/0/path", "/pool",
        ...["receipt", "statement", "stage", "proof", "key"].map(k => "/" + kind + "/" + k)]) {
      assert(refs.includes(root + suffix), "Missing Image link to " + suffix);
    }
    for (const p of doc.proofs) {
      const bytes = Buffer.from(p.proof.base64,"base64");
      const receipt = Buffer.from(p.receiptHex, "hex");
      assert.equal(receipt.length,80);
      assert.equal(receipt.readUInt32LE(76), bytes.length);
      assert.equal(hash(bytes),p.archive.sha256);
      assert.equal(p.statement.wordsLE64Hex.length,bytes.readUInt16LE(44));
      assert.equal(p.key.sha256,hash(Buffer.from(p.key.base64,"base64")));
      for (const [i,w] of p.statement.wordsLE64Hex.entries())
        assert.equal(w,bytes.subarray(48+10*i,56+10*i).toString("hex"));
    }
    await open(offline,file);
    assert.equal(hash(await download(offline)),hash(file));
    if (controls.includes(name)) await inspectFields(offline);
    if (name === "funded") {
      assert.deepEqual(doc.proofs.map(p => p.kind),["funding", "fill"]);
      assert.equal(await offline.textContent("#retained"),"0.002163 SOL");
      assert.equal(await offline.textContent("#released"),"4.08354315 SOL");
      assert.equal(await offline.textContent("#feeScope"),"All 280 transactions");
      await offline.locator("#proofs button").first().click();
      assert.equal(await offline.textContent("#words"),"37 words");
      await inspectFields(offline);
      assert.equal(hash(await download(offline)),hash(file));
    }
    console.log(name, file.length, "bytes · accepted offline and re-exported intact");
  }
  await inspectSettlement(page,base,JSON.parse(files.get("funded")).signature);
  const unexpected = [];
  // Chromium may refresh the tab icon on a fragment change. It remains
  // offline. Treat all verifier, RPC and application reads as failures.
  const icon = new URL("/dreggfi.svg",base).href;
  const record = req => { if (req.url().startsWith("http") && req.url() !== icon) unexpected.push(req.url()); };
  page.on("request",record);
  await page.context().setOffline(true);
  assert.equal(hash(await download(page, "#image-view .im-main")), hash(files.get("funded")));
  await page.setInputFiles('#image-view input[type=file]', {
    name:"payword.json", mimeType:"application/json", buffer:Buffer.from(files.get("payword")),
  });
  await page.waitForFunction(() => document.querySelector("#image-view .im-notice")?.textContent.includes("Replayed"));
  assert.equal(hash(await download(page, "#image-view .im-main")), hash(files.get("payword")));
  await page.context().setOffline(false);
  page.off("request",record);
  assert.deepEqual(unexpected, []);
  console.log("Image replayed and re-exported payment evidence offline");
  await page.goto(new URL("/#protocol/swap/devnet",base).href);
  const research = await download(page, "#protocol-view [data-export]");
  assert.deepEqual(JSON.parse(research).evidence,JSON.parse(files.get("swap")));
  await open(offline,research);
  console.log("Research export accepted in standalone inspector");
  // Rebuild all checksums after tampering. Each refusal must come from an
  // independent check, including actual verifier replay on both stages.
  async function tamper(name, edit, expected) {
    const doc = JSON.parse(files.get(name));
    delete doc.sha256;
    edit(doc);
    doc.sha256 = hash(JSON.stringify(doc));
    await open(offline, JSON.stringify(doc), expected);
  }
  await tamper("transfer", d => d.transaction.transaction.message.recentBlockhash =
    d.transaction.transaction.message.accountKeys[0], /signature/i);
  await tamper("transfer", d => d.paths[1][0].siblings[1] = "ff".repeat(32), /opening/);
  await tamper("transfer", d => d.proofs[0].statement.wordsLE64Hex[1] = "ff".repeat(8), /Statement/);
  await tamper("payword", d => d.proofs[0].receiptHex = "00".repeat(80), /Stage differs/);
  await tamper("swap", d => d.proofs[0].archive.rows[0].cu++, /archive differs/);
  await tamper("funded", d => d.proofs.shift(), /every verifier stage/);
  for (const i of [0,1]) {
    await tamper("funded", d => {
      const {proof, archive} = d.proofs[i];
      const bytes = Buffer.from(proof.base64,"base64");
      bytes[bytes.length-17] ^= 1;
      proof.base64 = bytes.toString("base64");
      archive.sha256 = proof.sha256 = hash(bytes);
    }, /proof rejected by the verifier/);
  }
  await tamper("payword", d => {
    const {key} = d.proofs[0];
    const bytes = Buffer.from(key.base64,"base64");
    bytes[80] ^= 1;
    key.base64 = bytes.toString("base64");
    key.sha256 = hash(bytes);
  }, /verifier \(code -3\)/);
  await open(offline,files.get("payword"));
  assert.deepEqual(errors,[]);
  console.log("Refused edits to transaction, path, words, receipt, fees, stages, both proofs and key");
} finally {
  await browser?.close();
  await server?.close();
  rmSync(scratch,{recursive:true,force:true});
}
