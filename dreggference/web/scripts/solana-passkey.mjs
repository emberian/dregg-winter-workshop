// One simulated CTAP2 device per recipient. Chrome binds the virtual device
// to the tab. Keep that tab alive, never export its credentials, and destroy
// the wallet document, Wasm instance and origin storage between actions.
import assert from "node:assert/strict";
import {closeSync,writeFileSync} from "node:fs";
import {createInterface} from "node:readline";
import {invoiceRequest} from "./solana-invoice.mjs";

async function device(browser, base) {
  const page = await browser.newPage();
  const cdp = await page.context().newCDPSession(page);
  await cdp.send("WebAuthn.enable");
  await cdp.send("WebAuthn.addVirtualAuthenticator", {options:{
    protocol:"ctap2", transport:"internal", hasResidentKey:true, hasUserVerification:true,
    isUserVerified:true, hasPrf:true,
  }});
  const origin = new URL(base.replace("127.0.0.1","localhost")).origin;
  // No application boot, API or external asset requests.
  await page.route("**/__claim", route=>route.fulfill({contentType:"text/html",body:"<!doctype html>"}));
  async function cold(scope, commitment, create, action) {
    await page.goto(origin+"/__claim");
    await page.evaluate(async ({scope,commitment,create})=>{
      if (window.fixture || localStorage.length || sessionStorage.length) throw new Error("Wallet not cold");
      const {createHardwarePasskey,unlockHardwarePasskey} = await import("/src/webauthn_prf.ts");
      const {VaultWasm} = await import("/src/vault.ts");
      const {hexToBytes} = await import("/src/encoding.ts");
      const {claimKeys} = await import("/src/solana-claim.ts");
      const vault = await VaultWasm.load({threads:1});
      const secret = await (create ? createHardwarePasskey() : unlockHardwarePasskey());
      try {
        if (secret.demo) throw new Error("Expected a WebAuthn PRF");
        await vault.open(secret.prf);
        const keys = commitment && await claimKeys(secret.prf,hexToBytes(scope,32),hexToBytes(commitment,32));
        window.fixture = {vault,keys};
      } finally { secret.prf.fill(0); }
    }, {scope,commitment,create});
    try { return await action(page); }
    finally {
      await page.evaluate(async ()=>{
        await window.fixture.vault.clear();
        delete window.fixture;
        localStorage.clear();
        sessionStorage.clear();
      });
      await page.goto(base+"__claim"); // cross-site navigation away from localhost
      await cdp.send("Storage.clearDataForOrigin",{origin,storageTypes:"all"});
    }
  }
  return {page,cold};
}

async function addresses(page) {
  return page.evaluate(async ()=>{
    const {bytesToHex} = await import("/src/encoding.ts");
    const {recipient,onward} = window.fixture.keys;
    return [recipient,onward].map(bytesToHex).join(" ");
  });
}

async function signOnward(page, blockhash) {
  return page.evaluate(async hash=>{
    const {bytesToHex,hexToBytes,concatBytes,u32le,u64le} = await import("/src/encoding.ts");
    const {recipient,onward,signer} = window.fixture.keys;
    // Only authorize the fixture's own fixed 1M lamport transfer. The bank
    // supplies a blockhash, never message bytes, an address, or an amount.
    const message = concatBytes(Uint8Array.of(1,0,1,3),recipient,onward,new Uint8Array(32),
      hexToBytes(hash,32),Uint8Array.of(1,2,2,0,1,12),u32le(2),u64le(1_000_000));
    const sig = await crypto.subtle.sign("Ed25519",signer,message);
    const pub = await crypto.subtle.importKey("raw",recipient,"Ed25519",false,["verify"]);
    if (!await crypto.subtle.verify("Ed25519",pub,sig,message)) throw new Error("Wrong signer");
    return bytesToHex(new Uint8Array(sig));
  },blockhash);
}

export async function claimSession(browser,base,scope,program,gross,billingFd,legacyAgave=false) {
  assert.ok(Number.isInteger(billingFd) && billingFd > 2,"Expected a private billing pipe");
  const schedule = "quarter-everyday";
  // Choose the quote locally before issuing a public payment request.
  if (legacyAgave) assert.equal(gross,"13700000");
  const price = legacyAgave ? {fee:"2700000",capitalBps:200,uploadBps:2000}
    : {fee:"2000000",capitalBps:200,uploadBps:600};
  const wallet = await device(browser,base);
  const lines = createInterface({input:process.stdin});
  const input = lines[Symbol.asyncIterator]();
  const reply = value=>process.stdout.write("!"+value+"\n");
  const read = async ()=> {
    const {done,value} = await input.next();
    assert.ok(!done,"Incomplete wallet request");
    return value;
  };
  try {
    const commitment = await wallet.cold(scope,null,true,async page=>{
      const issued = await invoiceRequest(page,scope,schedule,[gross,"descriptor"]);
      assert.equal(issued.length,2*(169+1728));
      // Hand the opening directly to the pre-pinned billing process.
      try { writeFileSync(billingFd,issued+"\n"); }
      finally { closeSync(billingFd); }
      reply(issued.slice(2*169)); // public descriptor
      return issued.slice(2*105,2*137); // order commitment, no opening
    });
    const claim = {commitment,program,gross,...price};
    const reopen = action=>wallet.cold(scope,commitment,false,action);
    const command = await input.next();
    if (command.done) return; // expired order
    assert.equal(command.value,"destination");
    const payout = await reopen(addresses);
    reply(payout);
    const request = (await read()).split(" ");
    const spend = (page,fields=request)=>invoiceRequest(page,scope,schedule,fields,claim);
    const other = await device(browser,base);
    try {
      await other.cold(scope,commitment,true,async page=>{
        assert.notEqual(await addresses(page),payout);
        assert.equal(await spend(page),"unavailable");
      });
    } finally { await other.page.context().close(); }
    await wallet.page.exposeFunction("rowSpent",async nf=>{
      process.stdout.write("?"+nf+"\n");
      const answer = await read();
      assert.ok(answer==="0" || answer==="1","Missing marker status");
      return answer==="1";
    });
    const proof = await reopen(async page=>{
      assert.equal(await addresses(page),payout);
      // Clearing the previous opening must make recovery depend on a real
      // capsule in the scan, even if the leaf and passkey are both present.
      assert.equal(await spend(page,Object.assign([...request],{7:"-"})),"unavailable");
      // A changed destination, program or fee with compensating net must
      // all fail before a private marker query.
      const reject = edits=>assert.rejects(spend(page,Object.assign([...request],edits)),/Exit differs/);
      await reject({4:payout.split(" ")[1]});
      await reject({8:"00".repeat(32)});
      const raised = BigInt(price.fee)+1n;
      await reject({0:String(raised),13:String(BigInt(gross)-raised)});
      await reject({12:String(price.uploadBps+1)});
      return spend(page);
    });
    assert.notEqual(proof,"unavailable");
    reply(proof);
    const blockhash = await read();
    if (legacyAgave && blockhash==="recovered-unspent") {
      // Reopen after an expired partial upload. Never expose the second proof.
      assert.notEqual(await reopen(page=>spend(page)),"unavailable");
      reply("unspent");
      return;
    }
    reply(await reopen(page=>signOnward(page,blockhash)));
    assert.equal(await read(),"spent");
    assert.equal(await reopen(page=>spend(page)),"unavailable");
    reply("unavailable");
  } finally { lines.close(); process.stdin.pause(); }
}
