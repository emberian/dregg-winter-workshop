// Run from web/. Use the existing browser WASM and stop before proving.
// The signed row fixture separately exercises a real proof and settlement.
import assert from "node:assert/strict";
import { readFile } from "node:fs/promises";
import { build } from "esbuild";
import { keccak_256 } from "@noble/hashes/sha3.js";

const {outputFiles} = await build({
  stdin: { contents: 'export * from "./src/solana-invoice"; export * from "./src/vault"; export * from "./src/encoding";',
    resolveDir: process.cwd() },
  platform: "browser", bundle: true, write: false, format: "esm",
});
const { VaultWasm, issueInvoice, issueRecoverableInvoice, recoverInvoices, spendInvoice, concatBytes, textBytes, u64le } =
  await import("data:text/javascript;base64," + Buffer.from(outputFiles[0].contents).toString("base64"));
globalThis.document = { baseURI: new URL("../public/", import.meta.url).href };
globalThis.fetch = async url => {
  assert.equal(url.href, new URL("../public/dreggfi_vault.wasm", import.meta.url).href);
  return new Response(await readFile(url), { headers: {"Content-Type":"application/wasm"} });
};

const word = n => new Uint8Array(32).fill(n);
const flip = (x, i=0) => {const y=x.slice(); y[i]^=1; return y;};
const chain = {scope: word(7), schedule:"quarter-everyday"};
const cold = async n => {
  const vault = await VaultWasm.load({threads:1});
  await vault.open(word(n));
  return vault;
};
const issue = async (seed, amount) => {
  const v = await cold(seed);
  try {
    const inv = await issueRecoverableInvoice(v, chain, amount);
    assert.equal(inv.length,169);
    assert.deepEqual(inv.subarray(0,8),textBytes("DRGINV02"));
    return inv;
  } finally { await v.clear(); v.dispose(); }
};
const a = await issue(17,50_000_000n);
const b = await issue(23,46_500_000n);
const c = await issue(17,50_000_000n);
assert.notDeepEqual(a.subarray(81),c.subarray(81));
const cm = inv=>inv.subarray(105,137);
const capsule = inv=>inv.subarray(137);
const record = (i,inv)=>concatBytes(u64le(i),capsule(inv));
const leaves = concatBytes(cm(a),cm(b),cm(a),cm(c));
const records = concatBytes(record(0,a),record(1,b),record(2,a),record(3,c));
const v = await cold(17);
try {
  const {root} = await v.evmPaths(leaves,0,1);
  const snapshot = {...chain,leaves,root};
  const recovered = await recoverInvoices(v,snapshot,records);
  assert.deepEqual(recovered,[a,c]);
  const none = async (s,r)=>assert.deepEqual(await recoverInvoices(v,s,r),[]);
  const bob = await cold(23);
  try { assert.deepEqual(await recoverInvoices(bob,snapshot,records),[b]); }
  finally { await bob.clear(); bob.dispose(); }
  await none({...snapshot,scope:word(9)},records);
  await none({...snapshot,schedule:"quarter"},records);
  await none(snapshot,record(1,a));
  await none(snapshot,new Uint8Array());
  await none({...snapshot,leaves:flip(leaves)},record(0,a));
  for(let i=0;i<32;i++) await none(snapshot,flip(record(0,a),8+i));
  for(const bad of [record(4,a),concatBytes(record(1,b),record(0,a)),concatBytes(record(1,b),record(1,b)),records.slice(1)]) {
    await assert.rejects(recoverInvoices(v,snapshot,bad),/position|history/);
  }
  const to = word(55);
  const send = {kind:"send",destination:to,invoice:b,expectedPin:keccak_256(b),fee:3_500_000n};
  const premature = ()=>assert.fail("Unexpected marker lookup");
  const legacy = await issueInvoice(v,chain,46_500_000n);
  const v1 = { kind:"send", destination:to, invoice:legacy, expectedCommitment:cm(legacy), fee:send.fee };
  assert.equal(await spendInvoice(v,snapshot,a,v1,async ()=>true),null);
  await assert.rejects(spendInvoice(v,snapshot,a,{...v1,invoice:b,expectedCommitment:cm(b)},premature),/exact invoice/);
  await assert.rejects(spendInvoice(v,snapshot,a,{...send,invoice:flip(b,137)},premature),/exact invoice/);
  await assert.rejects(spendInvoice(v,snapshot,a,{...send,expectedPin:cm(b)},premature),/exact invoice/);
  await assert.rejects(spendInvoice(v,{...snapshot,root:flip(root)},a,send,premature),/path/);
  // Stop at marker lookup. Real WASM computes paths, nullifiers and all public words.
  const preview = v.previewEvm.bind(v);
  let statement;
  v.previewEvm = async input => statement = await preview(input);
  v.proveEvm = async ()=>assert.fail("Spent notes should never prove");
  for(const payment of [send,{kind:"exit",destination:to}]) {
    const markers=[];
    const result=await spendInvoice(v,snapshot,recovered[0],payment,async nf=>{
      markers.push(nf);
      if(payment===send){
        assert.deepEqual(statement.slice(128,160),cm(b));
        assert.deepEqual(statement.slice(320),keccak_256(concatBytes(textBytes("ROWSEND2"),to,capsule(b))));
      }
      for(let j=payment===send?1:0;j<3;j++){
        const owner=keccak_256(concatBytes(textBytes("ROWPAD02"),chain.scope,statement.slice(64,128),Uint8Array.of(j)));
        const pad=keccak_256(concatBytes(textBytes("DRGPN5K"),word(0),new Uint8Array(16),owner,word(0),new Uint8Array(24)));
        assert.deepEqual(statement.slice(128+32*j,160+32*j),pad);
      }
      return true;
    });
    assert.equal(result,null);
    assert.equal(markers.length,2);
    assert.notDeepEqual(...markers);
  }
  console.log("Row v2 cold recovery, 32 altered capsule bytes, scoped invoice pin, duplicate markers and zero outputs passed.");
} finally { await v.clear(); v.dispose(); }
