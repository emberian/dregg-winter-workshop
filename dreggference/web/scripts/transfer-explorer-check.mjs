// Local explorer, offline handout or read-only public smoke. No wallet calls.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { createRequire } from "node:module";
import { pathToFileURL } from "node:url";
import { createServer } from "vite";
const {chromium} = createRequire(import.meta.url)("playwright");
const sig = "586Yyv9pV68AwdLionnRt9peWxj24L6e9a4tn6C95oWziKWBNV7nCcEkrPiXMvLSPQQzPvx3EF7HeR7WxZEAaohm";
const target = process.argv[2], live = target === "--public", rpc = target === "--rpc" || live, offline = !!target && !rpc;
let browser, server;
try {
  if (!offline && !live) {
    server = await createServer({ server:{host:"127.0.0.1",port:0,strictPort:false,hmr:false} });
    await server.listen();
  }
  const base = live ? "https://fi-demo.dregg.pro" : server?.resolvedUrls.local[0];
  const url = offline ? pathToFileURL(target) : new URL("/explorer/#"+sig,base);
  browser = await chromium.launch({channel:process.env.CHROME_CHANNEL || "chrome"});
  const page = await browser.newPage({offline,viewport:{width:390,height:844}});
  page.setDefaultTimeout(20000);
  const errors = [];
  page.on("pageerror",e=>errors.push(e.message));
  page.on("console",e=>{if (e.type()==="error") console.error(e.text().slice(0,180));});
  await page.route("**/*",async route=>{
    const req=route.request(),dest=new URL(req.url());
    if (rpc && !live && dest.origin===url.origin && req.method()==="GET" &&
        ["/v1/status","/v1/sync"].includes(dest.pathname)) {
      const response=await route.fetch({url:"https://fi-demo.dregg.pro"+dest.pathname+dest.search,maxRedirects:0});
      return route.fulfill({response});
    }
    if (req.method()==="GET" && (offline ? dest.href===url.href : dest.origin===url.origin)) return route.continue();
    if (rpc && req.method()==="POST" && dest.origin==="https://api.devnet.solana.com" &&
        ["getTransaction","getAccountInfo","getSignaturesForAddress"].includes(req.postDataJSON().method)) return route.continue();
    errors.push("Unexpected request "+dest.href);
    return route.abort();
  });
  await page.goto(url.href);
  if (!offline) await page.waitForURL(new URL("/#explorer/"+sig,base).href);
  await page.waitForSelector("#explorer-view article:not([hidden]), #explorer-view #notice.bad");
  assert.equal(await page.isVisible("#explorer-view article"),true,await page.textContent("#notice"));
  assert.equal(await page.textContent("#leaf"),"Leaves 1 and 2");
  assert.match(await page.textContent("#path"),/Both 12-level paths/);
  assert.match(await page.textContent("#span"),/159 transactions/);
  assert.match(await page.textContent("#compress"),/258,874 B/);
  assert.ok(await page.evaluate(()=>document.documentElement.scrollWidth <= innerWidth));
  const checkBuffer = async (name, secondWrite) => {
    const proof = readFileSync(new URL("../public/"+name+"-proof.bin",import.meta.url));
    const checkPage = async (offset) => {
      const hex = (await page.locator("#dump code").allTextContents()).join("").replaceAll(" ","");
      assert.equal(hex,proof.subarray(offset,offset+128).toString("hex"));
    };
    await page.click("#buffer summary");
    await page.waitForSelector("#dump code");
    await checkPage(0);
    await page.click("#next");
    await checkPage(128);
    await page.click("#previous");
    await checkPage(0);
    await page.click("#cost button.upload");
    await page.press("#cursor","ArrowRight");
    await checkPage(secondWrite);
    await page.fill("#offset",String(proof.length - 5));
    await page.press("#offset","Enter");
    await checkPage(proof.length - 5);
    assert.ok(await page.isDisabled("#next"));
    assert.ok(await page.evaluate(()=>document.documentElement.scrollWidth <= innerWidth));
  };
  if (!live) await checkBuffer("transfer", 3709);
  const check = async () => {
    await page.click("#run");
    await page.waitForFunction(()=>!document.querySelector("#run").disabled);
    const verdict = await page.textContent("#verdict");
    assert.match(verdict,/Original proof accepted/);
    await page.click("#flip");
    await page.waitForFunction(()=>!document.querySelector("#flip").disabled);
    assert.match(await page.textContent("#verdict"),/One-bit edit rejected/);
    await page.click("#minus");
    assert.match(await page.textContent("#match"),/mismatch/);
    await page.click("#reset");
    assert.match(await page.textContent("#match"),/Matches/);
    console.log(offline ? "Offline" : live ? "Public" : "Local",await page.textContent("#sold"),verdict);
  };
  await check();
  if (rpc) {
    await page.click("#rpc");
    await page.waitForFunction(()=>document.querySelector("#notice").textContent.startsWith("Finalized") || document.querySelector("#notice.bad"));
    assert.equal(await page.isVisible("article"),true,await page.textContent("#notice"));
    assert.match(await page.textContent("#path"),/Both 12-level paths/);
    console.log("Read finalized public data",await page.textContent("#notice"),await page.textContent("#path"));
    await check();
  }
  if (!offline) {
    await page.click("#swap-example");
    await page.waitForFunction(()=>document.querySelector("#sold").textContent.includes("USDC"));
    if (!live) await checkBuffer("coreceipt", 920);
    await check();
  }
  assert.deepEqual(errors,[]);
} finally { await browser?.close(); await server?.close(); }
