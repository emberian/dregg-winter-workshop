// From web/ with Playwright + Chrome. Only read public diagrams.
import {createRequire} from "node:module";
import assert from "node:assert/strict";
import {readFileSync} from "node:fs";
const {chromium}=createRequire(import.meta.url)("playwright");
const {columns}=JSON.parse(readFileSync("src/plates/bonsai-slice.json","utf8"));
const site=process.argv[2]??"http://127.0.0.1:4186/";
const b=await chromium.launch({channel:"chrome"});
try{
  const p=await b.newPage({viewport:{width:1380,height:900},reducedMotion:"reduce"});
  p.setDefaultTimeout(14000);
  const errors=[];
  p.on("pageerror",err=>errors.push(err.message));
  const shot=async (id,name)=>{
    if (process.env.SHOTS) await p.locator(id).first().screenshot({path:process.env.SHOTS+"/"+name+".png"});
  };
  const btn=name=>p.getByRole("button",{name,exact:true});
  await p.goto(site+"#image/inference");
  const speed=p.getByRole("slider",{name:"Playback speed"});
  await speed.press("ArrowRight");
  assert.equal(await speed.getAttribute("aria-valuenow"),"1.5");
  await speed.press("Enter");
  const wheel=p.getByRole("slider",{name:"Bonsai layer"});
  await wheel.press("End");
  assert.match(await wheel.getAttribute("aria-valuetext"),/24, Grouped/);
  assert.match(await p.locator(".lr-signal").textContent(),/5120/);
  await btn("Inspect matrix 4").click();
  assert.match(await p.locator(".lr-caption").textContent(),/96 \/ 96/);
  await p.locator(".lr-caption button").click();
  assert.match(p.url(),/matrix%2F96$/);
  await p.reload();
  await p.locator(".lr-caption button").waitFor();
  assert.match(await p.locator(".lr-caption").textContent(),/96 \/ 96/);
  await btn("WebGPU checks").click();
  const thread=p.getByRole("slider",{name:"Local thread index"});
  await thread.press("End");
  assert.equal(await thread.inputValue(),"255");
  await shot(".gpu-plate","gpu");
  await btn("CPU · SIMD").click();
  assert.match(await wheel.getAttribute("aria-valuetext"),/1, Gated/);
  const check=async(inputs)=>{
    const values=await p.locator(".ct-pin").evaluateAll(keys=>keys.map(k=>k.dataset.value));
    assert.equal(values.length,64);
    for(let i=0;i<64;i++){
      const j=16*(i>>4)+2*(i%8)+(Math.floor(i/8)%2);
      assert.equal(BigInt(values[i]),inputs.reduce((sum,v,k)=>sum+v*BigInt(columns[j].weights[k]),0n));
    }
  };
  const values=[1n,2n,3n,4n,5n,6n,7n,8n];
  await check(values);
  assert.match(await p.locator(".ct-sum output").innerText(),/515$/);
  await p.getByLabel("Test input 1",{exact:true}).fill("-7");
  values[1]=-7n;
  await check(values);
  await btn("Add 2³¹ to each").click();
  await check(values.map(x=>x+(1n<<31n)));
  await p.locator(".ct-pin").first().press("ArrowDown");
  assert.equal(await p.locator(".ct-pin[aria-pressed=true] span").innerText(),"01");
  await shot(".ct","simd");
  await p.getByLabel("Inputs accumulated").press("Home");
  await check([]);
  await btn("Next pair").first().click();
  await btn("Lane 31").first().click();
  await shot(".fold-lanes","fold");
  await btn("Relations").click();
  await btn("Copper").click();
  await p.locator(".pb-key").first().click();
  assert(p.url().endsWith("/copper"));
  const saved=p.url();
  await p.reload();
  await p.locator(".pb-copper .pb-key").first().waitFor();
  assert.equal(p.url(),saved);
  await btn("Cables").click();
  assert(p.url().endsWith("/patch"));
  await btn("Relations").click();
  const time=p.getByRole("slider",{name:"Computation time"});await time.press("Home");await time.press("ArrowRight");assert.equal(+await time.inputValue(),1);
  await p.goto(site+"#image/inference/simd");
  await p.locator(".ct").waitFor();
  for(const width of [320,390,740,1140,1440]){
    await p.setViewportSize({width,height:840});
    await p.waitForTimeout(90);
    const bounds=await p.evaluate(()=>[document.documentElement,...document.querySelectorAll(".ct, .ct-inputs, .lr, .im-play")].map(el=>el.scrollWidth-el.clientWidth));
    assert.ok(bounds.every(n=>n<2),width+" overflow "+bounds);
    if(width===320)await shot(".ct","simd-small");
  }
  assert.deepEqual(errors,[]);
  console.log("Layer selection, 256 threads, 64 column results, ring switch, copper links, keyboard and small screens passed.");
}finally{await b.close()}
