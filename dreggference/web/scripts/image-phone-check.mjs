// Touch regression for the proof viewer. Uses only archived transactions.
import assert from "node:assert/strict";
import {createRequire} from "node:module";
const {chromium,webkit}=createRequire(import.meta.url)("playwright");
const site=process.argv[2]||"http://127.0.0.1:4186/";
const engine=process.env.WEBKIT ? webkit : chromium;
const browser=await engine.launch(engine===chromium?{channel:"chrome"}:{});
try{
  const p=await browser.newPage({viewport:{width:390,height:844},hasTouch:true,isMobile:true,
    reducedMotion:"reduce",colorScheme:"dark"});
  p.setDefaultTimeout(12000);
  const errors=[];
  p.on("pageerror",e=>errors.push(e.message));
  p.on("console",m=>{if(m.type()==="error")errors.push(m.text().slice(0,160))});
  await p.goto(site+"#image/inference");
  const panel=p.locator("#image-view");
  const chain=panel.locator(".ar-chain");
  const cabinet=panel.locator(".im-side");
  const inspector=panel.getByRole("button",{name:"Inspect",exact:true});
  const hide=async()=>{
    await cabinet.getByRole("button",{name:"Back to diagram"}).tap();
    await cabinet.waitFor({state:"hidden"});
  };
  await panel.locator(".im-steps button").nth(1).tap();
  await chain.waitFor();
  assert.equal(await chain.locator("button").count(),7);
  await chain.evaluate(e=>e.scrollIntoView({block:"center"}));
  await p.waitForTimeout(240);
  assert.equal(await panel.locator(".im-steps button[aria-pressed=true]").innerText(),"Proof");
  const shot=async name=>{if(process.env.SHOTS)await p.screenshot({path:process.env.SHOTS+"/"+name+".png"})};
  await shot("seven-trees");
  for(const i of [0,3,6]) {
    await chain.locator("button").nth(i).tap();
    assert.equal(await chain.locator("button").nth(i).getAttribute("aria-pressed"),"true");
    assert(!await cabinet.isVisible());
    const open=panel.locator(".ar-lens .ar-bar button").first();
    await open.scrollIntoViewIfNeeded();
    const y=await p.evaluate(()=>scrollY);
    await open.tap();
    await cabinet.locator(".im-bytes").waitFor();
    assert(await cabinet.evaluate(e=>e.matches(":modal")));
    await shot("selected-bytes");
    await hide();
    assert(Math.abs(await p.evaluate(()=>scrollY)-y)<5,"lost diagram position");
  }
  await inspector.tap();await hide();
  for(const w of [320,360,390,540,760]){
    await p.setViewportSize({width:w,height:844});await p.waitForTimeout(200);
    const overflow=await p.evaluate(()=>[document.documentElement,...document.querySelectorAll(
      ".im-play,.im-surface,.im-scene,.ar-chain,.lr-glass,.lr-route-scroll")].filter(e=>e.scrollWidth>e.clientWidth+1).map(e=>[e.className,e.scrollWidth,e.clientWidth]));
    assert.deepEqual(overflow,[],"width "+w+": "+JSON.stringify(overflow));
  }
  await p.setViewportSize({width:1290,height:844});await cabinet.waitFor();
  assert(!await cabinet.evaluate(e=>e.matches(":modal")));
  await p.setViewportSize({width:360,height:760});await cabinet.waitFor({state:"hidden"});
  for(const id of ["history","browser","transfer","swap","sepolia"]){
    await p.goto(site+"#image/"+id);await panel.locator(".im-work").waitFor();
    await p.waitForTimeout(200);
    assert(await p.evaluate(()=>document.documentElement.scrollWidth<=innerWidth),id);
    await inspector.tap();await hide();
  }
  assert.deepEqual(errors,[]);
  console.log("Portrait tree overview, branch selection, byte sheet, preserved position, 5 widths and 6 archives passed.");
}finally{await browser.close()}
