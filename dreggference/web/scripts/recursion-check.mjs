// Local display test. Run from dreggference/web with Playwright and Chrome.
import assert from "node:assert/strict";
import { createRequire } from "node:module";
import { createServer } from "vite";
const { chromium } = createRequire(import.meta.url)("playwright");
const server = await createServer({
  server: { host:"127.0.0.1", port:0, strictPort:false, hmr:false },
});
let browser;
try {
  await server.listen();
  browser=await chromium.launch({channel:process.env.CHROME_CHANNEL || "chrome"});
  const page=await browser.newPage({viewport:{width:1440,height:1040}});
  const errors=[];
  page.setDefaultTimeout(6000);
  page.on("pageerror",error=>errors.push(error.message));
  page.on("console", msg=>{ if(msg.type()==="error") errors.push(msg.text()); });
  const url=new URL("/#image/history%2F32", server.resolvedUrls.local[0]);
  await page.route("**/*", route => new URL(route.request().url()).origin===url.origin?route.continue():route.abort());
  await page.goto(url.href);
  assert.deepEqual(errors,[]);
  const svg=page.locator("svg.im-art");
  await svg.waitFor().catch(e=>{throw Error(JSON.stringify(errors),{cause:e});});
  const report=await page.evaluate(async()=>{
    const {objects, reachable, readObjects, encodeObjects}=await import("/src/image.ts");
    const frame=objects.get("history/32");
    const items=reachable(frame.id);
    const ids=new Set(items.map(it=>it.id));
    const copy=readObjects(encodeObjects(items));
    if(copy.length!==items.length || copy[0].bytes.length!==frame.bytes.length) throw Error("Lost exported history");
    let elements=0;
    function cover(parts,start,end){
      for(const p of parts){
        if(p.start!==start || p.end<=start || p.end>end) throw Error("Invalid layout at "+p.label);
        if(p.children) cover(p.children,p.start,p.end);
        else if(p.detail.includes("GF(2³²⁰)")) elements++;
        start=p.end;
      }
      if(start!==end) throw Error("Layout ends early");
    }
    for(const it of items){
      if(it.layout) cover(it.layout(),0,it.bytes.length);
      for(const ref of Object.values(it.refs??{})) if(!ids.has(ref)) throw Error("Missing reference "+ref);
    }
    const calls=items.filter(x=>x.kind==="PaymentCall").sort((a,b)=>+a.id.split("/").pop()- +b.id.split("/").pop());
    for(const [i,c] of calls.entries()) {
      if(c.fields.input!==(calls[i-1]?.fields.output??frame.fields.genesis)) throw Error("Disconnected call");
      if(c.fields.payer+c.fields.received+c.fields.fees!==1e6) throw Error("Balance mismatch");
    }
    return {proof:frame.bytes.length,elements,calls:calls.length,
      tip:calls.at(-1).fields.output === (await frame.actions[0].run()).fields.tip,
      swapped:items.find(it=>it.id.endsWith("/order")).fields.sameEndpoint,
      trees:items.filter(it=>it.kind==="MerkleLevel").length};
  });
  assert.deepEqual(report,{proof:616960,elements:1236,calls:32,tip:true,swapped:false,trees:18});
  if(process.argv[2]) await svg.screenshot({path:process.argv[2]});
  assert((await svg.locator("a[href*='github.com']").count())>=4);
  const selection=()=>page.evaluate(()=>{
    const [,id,offset]=location.hash.split("/");
    return {id:decodeURIComponent(id),offset:Number(offset??0)};
  });
  await page.getByRole("button",{name:"Call 2 · pay 20 and 23",exact:true}).click();
  assert.equal((await selection()).id,"history/32/call/2");
  await svg.getByText("Debit 45 · fuel 2").waitFor();
  await page.getByRole("slider",{name:"Computation time"}).press("End");
  await svg.getByText("Debit 47 · fuel 2").waitFor();
  const field=page.getByRole("slider",{name:"Keccak field"});
  const box=await field.boundingBox();
  await field.click({position:{x:box.width*1.5/103,y:box.height*1.5/12}});
  assert.equal((await selection()).offset,404112+104*40);
  await field.press("Home");
  assert.deepEqual(await selection(),{id:"history/32",offset:404112});
  await field.press("ArrowDown");
  assert.equal((await selection()).offset,404112+103*40);
  await field.press("End");
  assert.equal((await selection()).offset,404112+1235*40);
  await page.reload();
  assert.equal(await page.getByRole("spinbutton",{name:"Byte offset"}).inputValue(),"453512");
  assert.match(await page.locator(".im-meaning").innerText(),/Adjacent columns/);
  const tree=page.getByRole("slider",{name:"Tree 1 canopy node"});
  await tree.press("End");
  assert.equal((await selection()).offset,525200);
  await page.getByRole("button",{name:"Tree 1 level 8",exact:true}).click();
  assert.equal((await selection()).id,"history/32/tree/1/8");
  assert.deepEqual(errors,[]);
  console.log("Payment frame, 32 calls, byte ranges, keyboard and pointer navigation passed.");
} finally { await browser?.close(); await server.close(); }
