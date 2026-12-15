"""Probe browser operation lifetimes using production handlers and deterministic replies.

Run with Python 3 and Node 22.18+ from any directory. --strict exits nonzero for
any mismatch. --wasm also exercises the checked-in engine. No browser or endpoints.
"""
import argparse
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROGRAM = r"""
import {readFileSync} from 'node:fs';
import {runInNewContext} from 'node:vm';
import {LabActions} from './dreggference/web/src/lab-actions.ts';
import {FlappyWasm,STATUS,computeAutopilotFlap} from './dreggference/flappy-dreggon/engine.mjs';
import {matchesClaim} from './dreggference/flappy-dreggon/claim-receipt.mjs';
import {stage} from './dreggference/web/src/stage.ts';
import {watchInference} from './dreggference/web/src/payword.ts';
const source = readFileSync('dreggference/flappy-dreggon/app.js', 'utf8');
// Run only the current declarations. Fail loudly if a refactor changes the boundaries.
const select = name => {
  const start = source.search(new RegExp('^(?:async )?function ' + name + '\\(', 'm'));
  const end = source.indexOf('\n}', start);
  if (start < 0 || end < 0) throw Error('update adapter for ' + name);
  return source.slice(start, end + 2);
};
const deferred = () => {
  let release;
  const promise = new Promise(resolve => { release = resolve; });
  return {promise, release};
};
const bundle = {escrowId:'11'.repeat(32), bountyNullifier:'22'.repeat(32),
                bountyAmountStr:'43', format:'FDRP0002', wireBytes:64};
const receipt = {claimed:true, settlement:'local_acknowledgement_only',
  bounty_nullifier_hex: bundle.bountyNullifier, escrow_id_hex:bundle.escrowId,
  bounty_amount_str:bundle.bountyAmountStr, claim_tx_id:'flappy_bounty_'+bundle.bountyNullifier};
const ok = {ok:true,status:200,json:async()=>receipt};
const duplicate = {ok:false,status:409,json:async()=>({error:'already claimed'})};
const game = () => {
  const network = [], copy = deferred();
  const ctx = {
    matchesClaim, shortHex: value => value.slice(0,8),
    fetch: () => { const req = deferred(); network.push(req); return req.promise; },
    navigator:{clipboard:{writeText:()=>copy.promise}},
    el:{btnClaimBounty:{disabled:false},prBounty:{style:{}},exportResult:{textContent:''},
        claimResult:{classList:{remove(){}},textContent:''}},
    lastSealedProof: {}, wasm:{exportSealedProof:()=>bundle}
  };
  runInNewContext(select('submitBountyClaim')+'\n'+select('exportPortableProof'),ctx);
  return {ctx,network,copy};
};
const issues=[];
function check(label, condition) {
  if (!condition) issues.push(label);
  console.log(condition ? 'PASS' : 'GAP ',label);
}
// The second activation used to issue a duplicate. Force the API call
// directly as well as checking the button so both entry points are covered.
{
  const {ctx,network} = game();
  const first = ctx.submitBountyClaim();
  const second = ctx.submitBountyClaim();
  check('one pending claim per proof',network.length===1 && ctx.el.btnClaimBounty.disabled);
  network[0].release(ok);
  await first;
  network[1]?.release(duplicate);
  await second;
  check('accepted reference survives duplicate activation',
        ctx.el.claimResult.textContent.includes(receipt.claim_tx_id) && ctx.el.btnClaimBounty.disabled);
  const after=ctx.submitBountyClaim();
  if(network.length>1)network.at(-1).release(duplicate);
  await after;
  check('accepted claim stays closed',network.length===1 &&
        ctx.el.claimResult.textContent.includes(receipt.claim_tx_id));
}
{
  const {ctx,network,copy} = game();
  const refused=ctx.submitBountyClaim();
  network[0].release(duplicate);
  await refused;
  check('refusal releases retry control',!ctx.el.btnClaimBounty.disabled);
  const retry=ctx.submitBountyClaim();
  const copying=ctx.exportPortableProof();
  network[1].release(ok);
  await retry;
  copy.release();
  await copying;
  check('copy confirmation and accepted reference coexist',
        ctx.el.claimResult.textContent.includes(receipt.claim_tx_id) &&
        ctx.el.exportResult.textContent.includes('Copied'));
  ctx.navigator.clipboard=undefined;
  await ctx.exportPortableProof();
  check('clipboard unavailable reported',ctx.el.exportResult.textContent.includes('not copied'));
  ctx.navigator.clipboard={writeText:async()=>{throw Error('permission denied')}};
  ctx.el.exportResult.textContent='';
  const result=await ctx.exportPortableProof();
  check('denied clipboard returns proof and preserves reference',result===bundle &&
        ctx.el.exportResult.textContent.includes('not copied') &&
        ctx.el.claimResult.textContent.includes(receipt.claim_tx_id));
}
for(const kind of ['claim','clipboard']){
  const {ctx,network,copy}=game();
  const activity=kind==='claim'?ctx.submitBountyClaim():ctx.exportPortableProof();
  // Simulate the identity change performed by resetRunUIState.
  ctx.lastSealedProof=null;
  ctx.el.btnClaimBounty.disabled=true;
  ctx.el.claimResult.textContent='new run';
  ctx.el.exportResult.textContent='new run';
  if(kind==='claim')network[0].release(ok); else copy.release();
  await activity;
  check('old '+kind+' completion leaves new run alone',
        ctx.el.claimResult.textContent==='new run' && ctx.el.exportResult.textContent==='new run' &&
        ctx.el.btnClaimBounty.disabled);
}
// Withheld editor reads are a documented outcome of active fog play.
const element = () => ({setAttribute(){},classList:{toggle(){}},style:{},children:[],
  append(...nodes){this.children.push(...nodes)},replaceChildren(){this.children=[];},
  dispatchEvent(){this.oninput()}});
const ctx = {activeTab:'play',merkleToast:{}, el:{tabPlay:element(),tabMapmaker:element(),
  panelPlay:element(),panelMapmaker:element()},wasm:{readEditorTiles(){throw Error('readEditorTiles failed')}}};
runInNewContext(select('switchTab'),ctx);
try {
  ctx.switchTab('mapmaker');
  check('withheld editor read leaves consistent tab',ctx.activeTab==='play' && ctx.merkleToast.ttl>0);
} catch(err) {
  if (err.message!=='readEditorTiles failed') throw err;
  check('withheld editor read leaves consistent tab',false);
}
ctx.wasm.readEditorTiles=()=>new Uint8Array(768);
ctx.refreshMapmakerExport=()=>{};
ctx.renderMapmaker=()=>{};
ctx.switchTab('mapmaker');
check('successful editor read opens tab',ctx.activeTab==='mapmaker');
// Exercise the actual stage renderer and a partial archive with no predecessor.
const dom = new Map();
globalThis.document={
  getElementById(id){if(!dom.has(id))dom.set(id,element());return dom.get(id)},
  createElement:element,
};
const event={signature:'a'.repeat(88),blockTime:11,slot:1};
const upload={phase:'upload',cu:1,fee:1,end:16};
stage([event,event],{rows:[{...upload,phase:'init',end:0},upload]},1,1);
check('staged upload has a byte interval',dom.get('position').textContent.includes('bytes 0'));
try {
  stage([event],{rows:[upload]},1,1);
  check('partial upload archive renders safely',dom.get('position').textContent.includes('byte range unavailable'));
} catch(err) {
  if(!(err instanceof TypeError) || !err.message.includes('end'))throw err;
  check('partial upload archive renders safely',false);
}
stage([event,event],{rows:[upload,{...upload,end:4}]},1,1);
check('regressed byte interval is unavailable',dom.get('position').textContent.includes('byte range unavailable'));
// Interleave visibility changes and two replies. This fixture has no API timeout.
// The live client sets 5 s against a 15 s polling interval.
const timers=new Map();
globalThis.window={setTimeout:f=>{timers.set(f,true);return f},clearTimeout:id=>timers.delete(id)};
const jobs=[],state={},ticks={},refresh={};
const show=watchInference({inferenceStatus(){
  const j=deferred();jobs.push(j);return j.promise;
}},state,ticks,refresh);
show(true);show(false);show(true);
check('reopening waits for the pending poll',jobs.length===1 && refresh.disabled);
jobs[0].release({model:'Ternary-Bonsai-2-2B',
  model_commitment:'24b224a6f503d08ba673e5636604edb6c1148588ed0d000e356dd9decfaa1a8e',
  phase:'ready',ready:true,verified_ticks:1,max_ticks:2,updated_unix_s:Math.floor(Date.now()/1000)});
await new Promise(r=>setImmediate(r));
check('superseded poll triggers a single replacement',jobs.length===2 &&
      state.textContent==='Checking client…' && refresh.disabled);
jobs[1].release({});
await new Promise(r=>setImmediate(r));
check('replacement restores manual refresh',state.textContent==='No current client report' &&
      !refresh.disabled && timers.size===1);
show(false);
check('hidden view releases periodic timer',timers.size===0);
// Exercise the same route grouping as ProtocolLab.runner. A forced event on
// a disabled peer cannot reach the daemon or run the view's after callback.
{
  const actions = new LabActions(), response = deferred(), writes = [];
  const bind = (path, name, run) => {
    const button={disabled:false,classList:{add(){},remove(){}},addEventListener(_,f){this.click=f}};
    actions.bind(path,button,async()=>{ writes.push(name); await run(); writes.push(name+' done'); });
    return button;
  };
  const step=bind('poa','step',()=>response.promise), reset=bind('poa','reset',()=>{});
  const trial=bind('lair','trial',()=>{throw Error('failed render')});
  const first=step.click();
  await reset.click();
  check('pending POA step blocks sibling reset only',step.disabled && reset.disabled &&
        !trial.disabled && writes.join()==='step');
  try { await trial.click() } catch(err) { if(err.message!=='failed render') throw err }
  check('lab failure releases the affected route',!trial.disabled && reset.disabled);
  response.release();
  await first;
  await reset.click();
  check('lab retry after result callback',!step.disabled && !reset.disabled &&
        writes.join()==='step,trial,step done,reset,reset done');
}
{
  const css = readFileSync('dreggference/web/src/styles.css','utf8');
  const luminance = key => {
    const hex=css.match(new RegExp('--'+key+': #([a-f0-9]{6});'))[1];
    const linear=hex.match(/../g).map(c=>parseInt(c,16)/255)
      .map(v=>v<=.04045 ? v/12.92 : ((v+.055)/1.055)**2.4);
    return linear.reduce((sum,v,i)=>sum+v*[.2126,.7152,.0722][i],0);
  };
  const minimum = Math.min(...['bg','bg-raised','panel','panel-soft']
    .map(bg=>(luminance('dim')+.05)/(luminance(bg)+.05)));
  check('dim text contrast across base panels ('+minimum.toFixed(2)+')',minimum>=4.5);
}
if(process.argv.includes('--wasm')){
  const mod=await WebAssembly.compile(readFileSync('dreggference/flappy-dreggon/public/flappy_dreggon.wasm'));
  function run(batched){
    const wasm=new FlappyWasm(new WebAssembly.Instance(mod));
    wasm.loadBuiltin(0,true,true,250000000n);
    const tape=[];
    const advance=wasm.stepFrame.bind(wasm);
    wasm.stepFrame=flap=>{const moved=advance(flap);if(moved)tape.push(Number(flap));return moved};
    let paints=0;
    const el=new Proxy({}, {get(obj,key){
      return obj[key]??={classList:{add(){},remove(){}}};
    }});
    const state={wasm,el,STATUS,performance,computeAutopilotFlap,activeTab:'play',armed:false,
      queuedFlap:false,autopilotOn:true,voleSamplesUs:[],particles:[],lastRafTs:1,animClock:0,
      fpsEma:60,accumMs:0,FIXED_DT_MS:1000/60,requestAnimationFrame(){},renderArena(){},
      setTextIfChanged(){},updateHudDom(){},MICRO_DRG_SCALE:1000000n,U64_MAX:(1n<<64n)-1n,
      syncAndRenderFrameEffects(){state.syncPlayBuffersFromWasm(); paints++}};
    runInNewContext(['syncDecisionInputs','syncPlayBuffersFromWasm','stepSubstepCore','stepOneFrame',
      'tickLoop','resetRunUIState','applyBountyTerms','parseDrgToMicroDrg','formatMicroDrg']
      .map(select).join('\n'),state);
    state.syncPlayBuffersFromWasm();
    let frames=0;
    while(state.hud.status===STATUS.RUNNING && frames<1600){
      frames++;
      if(batched)state.tickLoop(1+frames*50);
      else state.stepOneFrame();
    }
    return {state,frames,paints,tape:tape.join('')};
  }
  const reference=run(false), grouped=run(true), final=grouped.state.hud;
  check('50ms catch-up matches single steps ('+final.tick+' ticks)',reference.tape===grouped.tape &&
        final.inputTapeCommit===reference.state.hud.inputTapeCommit && final.status===STATUS.CLEARED &&
        final.voleTicksVerified===final.tick && final.voleFailures===0 &&
        final.score===reference.state.hud.score && final.tick===reference.state.hud.tick);
  check('one effects pass per catch-up frame',grouped.frames===grouped.paints &&
        grouped.frames<reference.frames/2);
  const {state}=grouped;
  state.el.chkFog.checked=true;
  state.el.inputBountyDrg.value='7.25';
  for(const enabled of [false,true]){
    state.lastSealedProof={};
    state.el.btnExportProof.disabled=state.el.btnClaimBounty.disabled=false;
    const tick=state.hud.tick;
    state.applyBountyTerms(enabled,'0');
    check('bounty edit retires proof at tick '+tick,state.lastSealedProof===null &&
      state.el.btnExportProof.disabled && state.el.btnClaimBounty.disabled &&
      state.hud.tick===0 && state.hud.bountyEnabled===enabled &&
      state.hud.bountyAmountStr===(enabled?'7250000':'0'));
  }
}
if(process.argv.includes('--strict') && issues.length)process.exitCode=1;
"""
if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--strict", action="store_true")
    parser.add_argument("--wasm", action="store_true", help="compare complete runs using checked-in Wasm")
    args = parser.parse_args()
    cmd = ["node", "--input-type=module", "-"]
    if args.wasm:
        cmd.append("--wasm")
    if args.strict:
        cmd.append("--strict")
    raise SystemExit(subprocess.run(cmd, input=PROGRAM, text=True, cwd=ROOT, timeout=15).returncode)
