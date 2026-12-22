// Same-origin, read-only tour of the navigation. Pass a running preview or the
// public site; with no argument it serves this tree with Vite. The expected
// tab labels are those of the default devnet description, which names no Solana deployment.
import {createRequire} from "node:module";
import {existsSync,readFileSync} from "node:fs";
import assert from "node:assert/strict";
import {createServer} from "vite";
const {chromium}=createRequire(import.meta.url)("playwright");
const server=process.argv[2]?undefined:await createServer({server:{host:"127.0.0.1",port:0,strictPort:false,hmr:false}});
let browser;
try {
  if (server) await server.listen();
  const site=process.argv[2]||server.resolvedUrls.local[0];
  browser=await chromium.launch({channel:process.env.CHROME_CHANNEL||"chrome"});
  const page=await browser.newPage({viewport:{width:1340,height:815}});
  // Pages read the relay and the lab service as they open. Those calls are
  // answered 503 here, so the tour does not depend on (or change) a live service.
  const errors=[], services=new Set();
  const unserved="the server responded with a status of 503";
  const hash=()=>new URL(page.url()).hash||"(no hash)";
  page.on("pageerror",e=>errors.push(hash()+" "+e.message));
  page.on("console",m=>{if(m.type()==="error"&&!m.text().includes(unserved))errors.push(hash()+" "+m.text().slice(0,180))});
  await page.route("**/*",route=>{
    const req=route.request(), url=new URL(req.url());
    if (url.pathname.startsWith("/v1/")) {
      services.add(req.method()+" "+url.pathname);
      return route.fulfill({status:503,json:{error:"Not served in the navigation check"}});
    }
    if (["GET","HEAD"].includes(req.method())&&url.origin===new URL(site).origin) return route.continue();
    errors.push(hash()+" "+req.method()+" "+url.href);
    return route.abort();
  });
  page.setDefaultTimeout(14000);
  // The CPU · SIMD walkthrough sits inside the recorded inference purchase. A build
  // whose deployment has none opens it to a line saying so (data-unrecorded).
  // Served from this tree, the captures manifest says which to expect.
  const manifest=new URL("../public/captures/devnet/captures.json",import.meta.url);
  const inferenceRecorded=server?existsSync(manifest)&&!!JSON.parse(readFileSync(manifest,"utf8")).captures?.inference:undefined;
  const simd=async()=>{
    const shown=page.locator(".ct, [data-unrecorded]").first();
    await shown.waitFor();
    const unrecorded=await shown.getAttribute("data-unrecorded");
    if (unrecorded!==null) assert.equal(unrecorded,"inference");
    if (inferenceRecorded!==undefined) assert.equal(unrecorded===null,inferenceRecorded,"SIMD walkthrough against the captures manifest");
  };
  const nav=page.locator(".df-nav"), tabs=page.locator(".df-tabs");
  const views=["home","names","grants","agent","interchain","proofs","account","ethereum-wallet","compute","gate",
    "receipt","finality","pool","explorer","image","ethereum","lab","protocol"];
  // Where the page says it is: address, current section, its tab strip and the one view shown.
  const where=()=>page.evaluate(views=>{
    const strip=document.querySelector(".df-tabs");
    return {
      hash:location.hash,
      section:document.querySelector(".df-nav a[aria-current]")?.textContent??null,
      tab:strip.hidden?null:strip.querySelector("a[aria-current]")?.textContent??null,
      tabs:strip.hidden?[]:[...strip.querySelectorAll("a")].map(a=>a.textContent),
      view:views.filter(v=>!document.getElementById(v+"-view").hidden),
    };
  },views);
  const arrive=async(hash,view)=>{
    await page.waitForFunction(h=>location.hash===h,hash);
    // The router runs on hashchange, a task queued with the address change.
    await page.evaluate(()=>new Promise(r=>setTimeout(r)));
    await page.locator("#"+view+"-view:not([hidden])").waitFor();
    return where();
  };
  const visit=async(address,hash,view)=>{
    await page.goto(site+address);
    return arrive(hash,view);
  };

  // The Desk: the landing page, outside every section. An address with no
  // hash opens the Desk, or the task its query names, and keeps its address.
  await page.goto(site);
  let at=await arrive("","home");
  await page.locator(".dk-tiles .dk-tile").first().waitFor();
  assert.deepEqual(at,{hash:"",section:null,tab:null,tabs:[],view:["home"]});
  assert.equal(await page.title(),"Desk · DreggFi");
  assert.equal(await page.locator(".df-brand").getAttribute("href"),"#desk");
  const order=["Wallet","Names","Grants","Agent","Inference","Interchain","Proofs"];
  assert.deepEqual(await nav.locator("a").allTextContents(),order);
  assert.deepEqual(await nav.locator("a").evaluateAll(a=>a.map(e=>e.dataset.section)),
    ["wallet","names","grants","agent","inference","interchain","proofs"]);
  const home=["#sepolia","#names","#grants","#agent","#buy/native","#interchain","#proofs"];
  assert.deepEqual(await nav.locator("a").evaluateAll(a=>a.map(e=>e.getAttribute("href"))),home);
  // Each object tile on the Desk opens the page its navigation entry opens.
  const tiles=await page.locator(".dk-tile").evaluateAll(t=>t.map(e=>[e.getAttribute("aria-label"),e.querySelector("header a").getAttribute("href")]));
  assert(tiles.length>=6,"Desk tiles");
  for (const [label,href] of tiles) assert.equal(href,home[order.indexOf(label)],"Desk tile "+label);

  // Every section's tab strip, opened at one of its tabs.
  const strips={
    Wallet:["Ethereum Sepolia","Ethereum activity","Experiments","Recorded payments","Deployment"],
    Names:["Directory","Sealed messages"],
    Grants:["Grant bench","Recorded delegation","Blind frames"],
    Agent:[],
    Inference:["Ethereum Sepolia","On your machine","Action gate","Walkthrough","Under the hood","Recorded purchases"],
    Interchain:["Journeys","Chain finality","Recorded events"],
    Proofs:["Gallery","Ethereum proofs","Receipt","Walkthroughs","Prove something","All recorded runs","Recovery cases"],
  };
  await page.goto(new URL("?task=network",site).href);
  assert.deepEqual(await arrive("","pool"),{hash:"",section:"Wallet",tab:"Deployment",tabs:strips.Wallet,view:["pool"]});
  at=await visit("#desk","#desk","home");
  assert.deepEqual([at.section,at.tab,at.view],[null,null,["home"]]);
  const opened=[["#network","pool","Wallet","Deployment"],["#names","names","Names","Directory"],
    ["#grants","grants","Grants","Grant bench"],["#agent","agent","Agent",null],
    ["#gate","gate","Inference","Action gate"],
    ["#buy/native","compute","Inference","On your machine"],["#interchain","interchain","Interchain","Journeys"],
    ["#proofs","proofs","Proofs","Gallery"]];
  for (const [hash,view,section,tab] of opened) {
    // A page may extend its own address (Interchain opens its first journey).
    await page.goto(site+hash);
    await page.evaluate(()=>new Promise(r=>setTimeout(r)));
    await page.locator("#"+view+"-view:not([hidden])").waitFor();
    const {hash:shown,...rest}=await where();
    assert(shown===hash||shown.startsWith(hash+"/"),hash+" became "+shown);
    assert.deepEqual(rest,{section,tab,tabs:strips[section],view:[view]},hash);
  }
  // The main navigation returns to the tab last opened in each section.
  assert.deepEqual(await nav.locator("a").evaluateAll(a=>a.map(e=>e.getAttribute("href"))),
    [...new Map(opened.map(([hash,,section])=>[section,hash])).values()]);
  await nav.getByRole("link",{name:"Wallet",exact:true}).click();
  assert.equal((await arrive("#network","pool")).tab,"Deployment");

  // Old addresses land where they now live.
  for (const [old,hash,view,section,tab,shown] of [
    ["#home","#desk","home",null,null],
    ["#lab","#proofs","proofs","Proofs","Gallery"],
    ["#lab/naming","#names","names","Names","Directory"],
    ["#lab/poa","#agent","agent","Agent",null],
    ["#activity/receipts","#verify","receipt","Proofs","Receipt",".receipt-hub"],
    ["#wallet","#sepolia","ethereum-wallet","Wallet","Ethereum Sepolia"],
    ["#activity","#activity/ethereum","pool","Wallet","Ethereum activity"],
    ["#explorer","#proofs","proofs","Proofs","Gallery"],
    ["#ai","#buy/native","compute","Inference","On your machine"],
    ["#ai/ethereum","#buy/ethereum","compute","Inference","Ethereum Sepolia"],
    ["#protocol/interchain/sol-eth-paid/finality","#verify/finality","finality","Interchain","Chain finality"],
    ["#protocol/interchain/sol-eth-paid/finality/mainnet","#verify/finality/mainnet","finality","Interchain","Chain finality"],
  ]) {
    at=await visit(old,hash,view);
    assert.deepEqual([at.section,at.tab,at.view],[section,tab,[view]],old);
    if (shown) await page.locator(shown).waitFor();
  }

  // Experiments: each sits under one section, and the lab lists only that section's.
  const lab=page.locator("#lab-view");
  for (const [hash,section,tab,listed,current] of [
    ["#lab/exchange","Wallet","Experiments",["Paired exchange","Ethereum vault","Escrow & messaging","Bounty proof"],"Paired exchange"],
    ["#lab/ble","Names","Sealed messages",[],"Cuckoo encryption"],
    ["#lab/lair","Grants","Blind frames",[],"Lair"],
    ["#lab/roles/projection","Inference","Under the hood",["Operator selection","Encrypted projection","PayWord settlement","Inference status"],"Encrypted projection"],
    ["#lab/prover","Proofs","Prove something",["Reflective kernel","Browser prover"],"Browser prover"],
  ]) {
    at=await visit(hash,hash,"lab");
    assert.deepEqual([at.section,at.tab],[section,tab],hash);
    await lab.locator(".lab-tool, .exchange").first().waitFor();
    assert.deepEqual(await lab.locator(".lab-index a").evaluateAll(a=>a.map(e=>e.textContent)),
      listed.length?listed:[current],hash);
    assert.equal(await lab.locator(".lab-index a[aria-current=page]").textContent(),current,hash);
    assert.equal(await lab.locator(".lab-layout[data-solo]").count(),listed.length?0:1,hash);
    assert.equal(await lab.locator(".lab-index").isVisible(),listed.length>0,hash);
  }

  // Recorded runs: all of them under Proofs, each one under the section it is about.
  at=await visit("#protocol","#protocol","protocol");
  assert.deepEqual([at.section,at.tab],["Proofs","All recorded runs"]);
  await page.locator(".pr-list tbody tr").first().waitFor();
  const runs=await page.locator(".pr-list tbody a").evaluateAll(a=>a.map(e=>e.hash));
  assert.equal(runs.length,20);
  const recorded={payments:["Wallet","Recorded payments"],swap:["Wallet","Recorded payments"],
    market:["Inference","Recorded purchases"],inference:["Inference","Recorded purchases"],
    authority:["Grants","Recorded delegation"],interchain:["Interchain","Recorded events"],
    recursion:["Proofs","All recorded runs"]};
  assert.deepEqual([...new Set(runs.map(r=>r.split("/")[1]))].sort(),Object.keys(recorded).sort());
  for (const run of runs) {
    const [,flow,id]=run.split("/");
    at=await visit(run,run,"protocol");
    await page.locator('[data-protocol-run="'+id+'"]').waitFor();
    assert.deepEqual([at.section,at.tab],recorded[flow],run);
  }
  // Addresses from before the recorded runs had a place of their own.
  for (const flow of ["payments","swap","market","inference","authority","recursion"]) {
    const run=runs.find(r=>r.startsWith("#protocol/"+flow+"/"));
    at=await visit("#"+run.slice("#protocol/".length),run,"protocol");
    assert.deepEqual([at.section,at.tab],recorded[flow],run);
  }
  const link=name=>tabs.getByRole("link",{name,exact:true});
  await visit("#protocol","#protocol","protocol");
  await link("Recovery cases").click();
  assert.deepEqual((await arrive("#protocol/recover","protocol")).tab,"Recovery cases");
  await page.locator(".pr-cases").waitFor();
  assert.equal(await page.locator(".pr-cases details").count(),10);

  // Find: its shortcuts, then searches that open pages under their sections.
  const finder=page.locator("#df-finder"), results=page.locator("#jump-results a");
  await page.keyboard.press("/");
  await results.first().waitFor();
  assert.equal(await page.locator("#df-jump [role=status]").textContent(),"Shortcuts");
  assert.deepEqual(await results.evaluateAll(a=>a.map(e=>[e.getAttribute("href"),e.querySelector("em").textContent])),[
    ["#desk","Desk"],["#wallet","Wallet"],["#names","Names"],["#grants","Grants"],["#agent","Agent"],["#buy","Inference"],
    ["#interchain","Interchain"],["#proofs","Proofs"],["#explorer","Proofs"],["#verify/finality","Interchain"],
    ["#image/inference","Walkthrough"],["#protocol","Proofs"]]);
  await finder.fill("worker disconnected");
  await page.waitForFunction(()=>document.querySelector("#jump-results a")?.getAttribute("href")?.startsWith("#protocol/recover/"));
  await finder.press("Enter");
  await page.locator(".pr-cases details[open]").waitFor();
  assert.deepEqual([(await where()).section,(await where()).tab],["Proofs","Recovery cases"]);
  await page.locator("#find-page").click();
  await finder.fill("private swap");
  await page.locator('#jump-results a[href="#lab/exchange"]').click();
  at=await arrive("#lab/exchange","lab");
  assert.deepEqual([at.section,at.tab],["Wallet","Experiments"]);
  await page.locator(".exchange").waitFor();
  assert.match(await page.locator(".exchange output").innerText(),/4\/4 paths/);
  await page.keyboard.press("Control+k");
  await finder.fill("SIMD");
  await finder.press("Enter");
  await simd();
  at=await where();
  assert.deepEqual([at.section,at.tab,at.view],["Inference","Walkthrough",["image"]]);

  // Back and forward keep each page's section.
  await page.goBack();
  at=await arrive("#lab/exchange","lab");
  await page.locator(".exchange").waitFor();
  assert.deepEqual([at.section,at.tab],["Wallet","Experiments"]);
  await page.goForward();
  await simd();
  assert.deepEqual([(await where()).section,(await where()).tab],["Inference","Walkthrough"]);
  const grantRun=runs.find(r=>r.startsWith("#protocol/authority/"));
  await visit(grantRun,grantRun,"protocol");
  // Names was last left at its Sealed messages tab.
  await nav.getByRole("link",{name:"Names",exact:true}).click();
  at=await arrive("#lab/ble","lab");
  assert.deepEqual([at.section,at.tab],["Names","Sealed messages"]);
  await page.goBack();
  at=await arrive(grantRun,"protocol");
  assert.deepEqual([at.section,at.tab],["Grants","Recorded delegation"]);

  await page.locator("#find-page").click();
  await finder.fill("no-such-tool-abcdef");await finder.press("Escape");
  assert.equal(await page.locator("#df-jump").isVisible(),false);
  for(const w of [320,375,480,521,680,771,980,1140,1141,1200,1211,1301,1361,1480,1559,1560,1720]){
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
  console.log("Relay and lab calls answered 503:",[...services].sort().join(", "));
  console.log("Desk, 7 sections and their tabs, "+tiles.length+" Desk tiles, 12 old or absent addresses, 5 experiments, "+runs.length+
    " recorded runs and 6 old run addresses under their sections, 10 cases, Find shortcuts and searches, back/forward and 17 header widths passed");
} finally {await browser?.close();await server?.close()}
