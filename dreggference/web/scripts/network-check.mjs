// Production and offline smoke test. Only same-origin assets are read.
// Simulate the public history and relay separately, including unavailable RPC.
import assert from "node:assert/strict";
import {createRequire} from "node:module";
import {pathToFileURL} from "node:url";
import {resolve} from "node:path";
import {createServer,preview} from "vite";
import {offerTerms,readyReport,registryReply,rpcUrl,signOffers,siteSolana} from "./offer-fixture.mjs";
import {capturesDir,descriptionPath} from "./site-deployment.ts";
const require=createRequire(import.meta.url);
const {chromium}=require("playwright");
// The private send recorded on the site's deployment (public/captures/<network>/).
const network=require(resolve(descriptionPath(".",process.env.VITE_DREGG_NETWORK||"devnet"))).network;
const recorded=require(resolve(capturesDir("public",network),"captures.json")).captures.transfer;
if(!recorded)throw Error("network-check replays the private send recorded on "+network+"; none is recorded");
const captured=require(resolve(capturesDir("public",network),recorded.file));
const pins=require("../src/flows/service-pins.json");
// A ready worker serves an offer the enrolled fixture operator signs that second; the page reads
// that operator's registry accounts (scripts/offer-fixture.mjs).
const solana=siteSolana();
const registry=signOffers([],{solana});
const offer=now=>readyReport(signOffers([offerTerms(pins,solana.pool_id,now)],{solana}).offers[0],now);
const signature=captured.transaction.transaction.signatures[0];
const [arg,dir]=process.argv.slice(2);
const file=arg&&arg!=="-"?pathToFileURL(resolve(arg)):null;
let server,browser;
try {
  const options={host:"127.0.0.1",port:0,strictPort:false};
  if(!file){
    server=dir?await preview({preview:options,build:{outDir:resolve(dir)}})
      :await createServer({server:{...options,hmr:false}});
    if(!dir)await server.listen();
  }
  const origin=server?.resolvedUrls.local[0]??file.href;
  browser=await chromium.launch({channel:"chrome"});
  for(const width of [1366,375]){
    const page=await browser.newPage({viewport:{width,height:910},offline:!!file});
    page.setDefaultTimeout(6500);
    const errors=[], calls=[], transactions=[];
    page.on("pageerror",e=>errors.push(e.message));
    let pinOK=true,net=true,worker=true;
    await page.route("**/*",r=>{
      const req=r.request(),u=new URL(req.url());
      if(["file:","blob:","data:"].includes(u.protocol))return r.continue();
      if(!file && u.origin===new URL(origin).origin && req.method()==="GET" && !u.pathname.startsWith("/v1/"))return r.continue();
      calls.push([req.method(),u.pathname]);
      const headers={"access-control-allow-origin":"*"};
      const ok=json=>r.fulfill({headers,json});
      assert(!file);
      if(u.origin==="https://api.devnet.solana.com" && req.method()==="POST"){
        const {method,params}=req.postDataJSON();
        if(!net)return r.abort();
        const registered=u.href===rpcUrl(solana)&&registryReply(registry,method,params,{solana});
        if(registered!==undefined&&registered!==false)return ok({jsonrpc:"2.0",id:1,result:registered});
        if(method==="getSignaturesForAddress" && params[0]===pins.pool) {
          const row={signature,slot:captured.transaction.slot,blockTime:captured.transaction.blockTime,err:null};
          const other={...row,signature:"9c1hb5P2CB4Z9dKBJoVcFjeWsrQKVWThVLVuPrwYNbcZJC2vaBhseBy92yE63E1XHj9Wju66JQ4XhSarCDJECCY",
            slot:row.slot+1};
          return ok({id:1,result:params[1].limit===1000 ? [other,row] : [row]});
        }
        if(method==="getTransaction")transactions.push(params[0]);
        if(method==="getTransaction"&&params[0]===signature)return ok({id:1,result:captured.transaction});
      }
      if(req.method()==="GET"&&u.pathname==="/v1/status")return ok({...captured.status,
        ...(pinOK?{}:{pool_id:"00".repeat(32)}),recent_txs:[{tx_signature:signature,kind:"joinsplit_direct_l1"}],
        leaf_count:"3",current_slot:captured.transaction.slot,pool_depth:12,min_security_tier:"Everyday80"});
      if(req.method()==="GET"&&u.pathname==="/v1/inference/offer")
        return ok(worker ? offer(Math.floor(Date.now()/1000))
          : {version:2, available:false, status:"settlement_pending", observed_unix_s:Math.floor(Date.now()/1000)});
      errors.push(req.method()+" "+u.origin+u.pathname);return r.abort();
    });
    await page.goto(origin+"#network");
    const root=page.locator("#pool-view");
    if(file){
      await root.getByText("Live checks disabled").waitFor();
      assert.equal(await root.locator("button").count(),0);
      assert.deepEqual(calls,[]);
    }else{
      await root.getByText(/Worker available · 4 lamports per token/).waitFor();
      worker=false;
      await root.getByText("Refresh",{exact:true}).click();
      await root.getByText(/Settling previous order/).waitFor();
      await page.locator('.df-tabs a[href="#activity"]').click();
      await root.getByText("Inspect proof").waitFor();
      assert.match(await root.innerText(),/178,347 CU/);
      assert.equal(await root.getByText("Inspect proof").getAttribute("href"),"#explorer/"+signature);
      await root.getByRole("searchbox").fill("missing");
      await root.getByText("No matching transactions.").waitFor();
      await root.getByRole("searchbox").fill(signature.slice(0,10));
      await root.getByText("Inspect proof").waitFor();
      // An unknown base58 value must never enter a direct RPC query.
      const seen=transactions.length;
      await page.evaluate(()=>{location.hash="activity/"+"x".repeat(88)});
      await root.getByText(/Requested transaction missing/).waitFor();
      assert.equal(transactions.length,seen);
      // Choose the second finalized row. Entering the proof inspector and
      // going Back must restore that row, not the missing target or first row.
      await root.locator('[data-sig="'+signature+'"]').click();
      await root.getByText("Inspect proof").waitFor();
      assert.equal(new URL(page.url()).hash,"#activity/"+signature);
      assert.equal(transactions.length,seen+1);
      await root.getByText("Inspect proof").click();
      await page.locator("#explorer-view article").waitFor();
      assert.equal(await page.locator("#explorer-view #sig").inputValue(),signature);
      await page.goBack();
      await root.getByText("Inspect proof").waitFor();
      assert.equal(new URL(page.url()).hash,"#activity/"+signature);
      assert.equal(await root.locator("[data-sig][aria-pressed=true]").getAttribute("data-sig"),signature);
      await root.getByRole("searchbox").fill("missing");
      await root.getByText("No matching transactions.").waitFor();
      await page.waitForURL(/#activity$/);
      net=false;
      await root.getByText("Refresh",{exact:true}).click();
      await root.getByText(/Devnet history unavailable/).waitFor();
      pinOK=false;
      await root.getByText("Refresh",{exact:true}).click();
      await root.getByText(/Unable to confirm/).waitFor();
      assert.equal(await root.locator(".ac-row").count(),0);
    }
    assert(await page.evaluate(()=>document.documentElement.scrollWidth<=innerWidth));
    assert.deepEqual(errors,[]);
    console.log(width,file?"offline network isolation passed":"history, offer, unavailable RPC, invalid pool and filtering passed");
    await page.close();
  }
}finally {await browser?.close();await server?.close()}
