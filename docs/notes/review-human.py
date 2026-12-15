"""Probe browser operation lifetimes using production handlers and deterministic replies.

Run with Python 3 and Node 22.18+ from any directory. --strict exits nonzero for
any mismatch. No browser, endpoints, accounts or built Wasm are needed.
"""
import argparse
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROGRAM = r"""
import {readFileSync} from 'node:fs';
import {runInNewContext} from 'node:vm';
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
globalThis.window={setInterval:f=>{timers.set(f,true);return f},clearInterval:id=>timers.delete(id)};
const jobs=[],state={},ticks={},refresh={};
const show=watchInference({inferenceStatus(){
  const j=deferred();jobs.push(j);return j.promise;
}},state,ticks,refresh);
show(true);show(false);show(true);
jobs.at(-1).release({});
await new Promise(r=>setImmediate(r));
const text=state.textContent;
jobs[0].release({model:'Ternary-Bonsai-2-2B',
  model_commitment:'24b224a6f503d08ba673e5636604edb6c1148588ed0d000e356dd9decfaa1a8e',
  phase:'ready',ready:true,verified_ticks:1,max_ticks:2,updated_unix_s:Math.floor(Date.now()/1000)});
await new Promise(r=>setImmediate(r));
check('superseded poll leaves current view usable',text==='No current client report' &&
      state.textContent===text && !refresh.disabled);
show(false);
check('hidden view releases periodic timer',timers.size===0);
if(process.argv.includes('--strict') && issues.length)process.exitCode=1;
"""
if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--strict", action="store_true")
    args = parser.parse_args()
    cmd = ["node", "--input-type=module", "-"]
    if args.strict:
        cmd.append("--strict")
    raise SystemExit(subprocess.run(cmd, input=PROGRAM, text=True, cwd=ROOT, timeout=15).returncode)
