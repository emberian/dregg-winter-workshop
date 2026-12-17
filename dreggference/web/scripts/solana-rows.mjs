// Local JSP2 fixture driver for the signed LiteSVM test. Each invocation
// starts a fresh browser. Only the claim lane uses a virtual authenticator.
import assert from "node:assert/strict";
import {createRequire} from "node:module";
import {createServer} from "vite";

const [mode, scope, history, destination, schedule, serviceFee] = process.argv.slice(2);
assert.ok(["claim", "claim-legacy-agave", "invoice", "owners", "transfer", "recipient", "change", "paid", "paid-change"].includes(mode));
const {chromium} = createRequire(import.meta.url)("playwright");
const vite = await createServer({logLevel:"silent",server:{host:"127.0.0.1",port:0,strictPort:false}});
let browser;
try {
  await vite.listen();
  browser=await chromium.launch({channel:process.env.CHROME_CHANNEL || "chrome",
    args:["--host-resolver-rules=MAP localhost 127.0.0.1"]});
  const open=async seed=>{
    const page=await browser.newPage();
    await page.goto(vite.resolvedUrls.local[0]+"#lab/prover");
    const owner=await page.evaluate(async seed=>{
      const {VaultWasm}=await import("/src/vault.ts");
      const {bytesToHex,hexToBytes}=await import("/src/encoding.ts");
      const vault=await VaultWasm.load({threads:1});
      const {ownerRoot}=await vault.open(typeof seed==="string"?hexToBytes(seed,32):new Uint8Array(32).fill(seed));
      window.fixture={vault,ownerRoot};
      return bytesToHex(ownerRoot);
    },seed);
    return {page,owner};
  };
  if(mode==="claim" || mode==="claim-legacy-agave"){
    const {claimSession}=await import("./solana-passkey.mjs");
    const [, , program, gross, billingFd] = process.argv.slice(2);
    await claimSession(browser,vite.resolvedUrls.local[0],scope,program,gross,Number(billingFd),mode==="claim-legacy-agave");
  }else if(mode==="invoice"){
    const {invoiceSession}=await import("./solana-invoice.mjs");
    await invoiceSession(open,scope,history);
  }else{
    const {page,owner}=await open(mode==="recipient"?23:17);
    if(mode==="owners"){
      process.stdout.write(owner);
    }else{
      let payee;
      if(mode==="transfer" || mode==="paid"){
        const other=await open(23);
        payee=other.owner;
        assert.notEqual(payee,owner);
        await other.page.context().close();
      }
      const fee = mode==="paid" || mode==="paid-change" ? Number(serviceFee) : 0;
      assert.ok(Number.isSafeInteger(fee) && fee>=0 && fee<=30000000);
      if(mode==="paid" || mode==="paid-change") assert.ok(fee>0);
      const output=await page.evaluate(async ({mode,scope,history,destination,payee,schedule,fee})=>{
        const {vault,ownerRoot}=window.fixture;
        const {bytesToHex,hexToBytes,randomBytes}=await import("/src/encoding.ts");
        const note=(amount,salt,owner=ownerRoot)=>({amount:BigInt(amount),salt:new Uint8Array(24).fill(salt),ownerRoot:owner});
        const empty=()=>({amount:0n,salt:randomBytes(24),ownerRoot});
        const asset=new Uint8Array(32);
        const paid=mode==="paid", transfer=mode==="transfer"||paid, receiver=mode==="recipient";
        const index=transfer?0:receiver?2:3;
        const prefix=hexToBytes(history,history.length/2);
        const {root,paths}=await vault.evmPaths(prefix,index,transfer?1:0);
        const input=transfer?note(75000000,1):receiver?note(70000000,3):note(30000000-fee,4);
        if(bytesToHex(await vault.evmCommitment(asset,input))!==history.slice(index*64,(index+1)*64)) throw new Error("No matching funded note");
        const memoHash=transfer&&!paid?new Uint8Array(32):hexToBytes(destination,32);
        const {statement,digest,proofBytes}=await vault.proveEvm({
          poolScope:hexToBytes(scope,32),root,asset,
          inputs:[{index,path:paths[0],note:input},
            {index:transfer?1:0,path:paths[1],note:transfer?note(25000000,2):empty(),dummy:!transfer}],
          outputs:transfer?[note(70000000,3,hexToBytes(payee,32)),note(30000000-fee,4),empty()]:
            [empty(),empty(),empty()],
          withdrawal:transfer?BigInt(fee):input.amount,recipient:memoHash.slice(12),memoHash,
        },schedule,true);
        return [statement,digest,proofBytes].map(x=>bytesToHex(x)).join("");
      },{mode,scope,history,destination,payee,schedule,fee});
      process.stdout.write(output);
    }
  }
} finally {
  await browser?.close();
  await vite.close();
}
