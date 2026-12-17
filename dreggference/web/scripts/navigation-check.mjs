// Same-origin, read-only tour. Pass a running local preview or the public site.
import {createRequire} from "node:module";
import assert from "node:assert/strict";
const {chromium}=createRequire(import.meta.url)("playwright");
const site=process.argv[2] || "http://127.0.0.1:4186/";
const browser=await chromium.launch({channel:"chrome"});
try {
  const page=await browser.newPage({viewport:{width:1340,height:815}});
  const errors=[];
  page.on("pageerror",e=>errors.push(e.message));
  page.on("console",m=>{if(m.type()==="error")errors.push(m.text().slice(0,180))});
  await page.route("**/*",route=>{
    const req=route.request();
    if (req.method()==="GET"&&new URL(req.url()).origin===new URL(site).origin) return route.continue();
    errors.push(req.method()+" "+new URL(req.url()).pathname);
    return route.abort();
  });
  page.setDefaultTimeout(14000);
  await page.goto(site);
  await page.locator(".hm-cards").waitFor();
  const tabs=page.locator(".df-tabs");
  const main=page.locator(".df-nav");
  assert.deepEqual(await main.locator("a").allTextContents(),["Wallet","Compute","Verify","Agent","Activity","Workshop"]);
  assert.equal(await page.locator(".hm-card").count(),4);
  assert.equal(await tabs.isHidden(),true);
  for (const [section,expected] of [["#verify",["Receipt","Solana transaction","Ethereum proofs","Chain finality"]],
      ["#activity",["Solana Devnet","Ethereum Sepolia","Deployment"]],["#buy",["Solana Devnet","Ethereum Sepolia","On your machine"]]]) {
    await page.goto(site+section);
    await tabs.waitFor();
    assert.deepEqual((await tabs.locator("a").allTextContents()).map(t=>t.replace(/\d+$/,"")),expected);
  }
  await page.goto(site+"#activity/receipts");
  await page.locator(".receipt-hub").waitFor();
  assert.equal(new URL(page.url()).hash,"#verify");
  assert.equal(await main.locator("[aria-current]").textContent(),"Verify");
  await page.goto(site+"#lab");
  await page.locator(".lab-picker").waitFor({state:"attached"});
  const link=name=>tabs.getByRole("link",{name,exact:true});
  await link("Recorded runs").click();
  await page.locator(".pr-list").waitFor();
  assert.equal(await main.locator("[aria-current]").textContent(),"Workshop");
  assert.equal(await page.locator(".pr-list tbody tr").count(),20);
  await link("Recovery cases").click();
  await page.locator(".pr-cases").waitFor();
  assert.equal(await page.locator(".pr-cases details").count(),10);
  await page.keyboard.press("/");
  const finder=page.locator("#df-finder");
  await finder.fill("worker disconnected");
  await page.locator("#jump-results a").first().waitFor();
  assert.match(await page.locator("#jump-results a").first().getAttribute("href"),/^#protocol\/recover\//);
  await finder.press("Enter");
  await page.locator(".pr-cases details[open]").waitFor();
  assert.equal(await link("Recovery cases").getAttribute("aria-current"),"page");
  await page.locator("#find-page").click();
  await finder.fill("private swap");
  await page.locator('#jump-results a[href="#lab/exchange"]').waitFor();
  await page.locator('#jump-results a[href="#lab/exchange"]').click();
  await page.locator(".exchange").waitFor();
  assert.match(await page.locator(".exchange output").innerText(),/4\/4 paths/);
  await page.keyboard.press("Control+k");
  await finder.fill("SIMD");
  await finder.press("Enter");
  await page.locator(".ct").waitFor();
  await page.goBack();
  await page.locator(".exchange").waitFor();
  await page.locator("#find-page").click();
  await finder.fill("no-such-tool-abcdef");await finder.press("Escape");
  assert.equal(await page.locator("#df-jump").isVisible(),false);
  for(const w of [320,375,480,521,680,771,980,1140,1141,1200,1211,1301,1361,1480]){
    await page.setViewportSize({width:w,height:840});
    await page.waitForTimeout(55);
    assert(await page.evaluate(()=>{
      const nav=document.querySelector(".df-nav"), find=document.querySelector("#find-page").getBoundingClientRect();
      return document.documentElement.scrollWidth<=innerWidth && [...nav.querySelectorAll("a")].every(a=>{
        const b=a.getBoundingClientRect();
        return b.right<=innerWidth&&b.left>=0&&(b.right<=find.left || b.top>=find.bottom);
      });
    }),"navigation collision at "+w);
  }
  await page.locator("#df-jump").waitFor({state:"hidden"});
  assert.deepEqual(errors,[]);
  console.log("Home, section tabs, old receipt address, Workshop tabs, 20 runs, 10 cases, filtered jump links, history and 14 header widths passed");
} finally {await browser.close()}
