// Read-only comparison of the public AMM funding instruction and both
// opaque discovery envelopes. No wallet, spending keys or decryption.
import assert from "node:assert/strict";
import { keccak_256 } from "@noble/hashes/sha3.js";

const signature="57xzpSgVSx3Gb2iyEoUdY7sTzq9Hqe93xXvca2k1YjHKu97LCuSpcQqsU1TywaXzyKV2dTYVq3UokGxU8g31Zfmx";
const deployment="4wrNLFWSEBbQPbPRT6rJYJnd7aULW8V62YgtTBh9UW4a";
const first=26;
const options={signal:AbortSignal.timeout(20000),redirect:"error",credentials:"omit"};

function decode(key){
  let n=0n;
  for (const c of key) {
    const x="123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz".indexOf(c);
    assert(x>=0);
    n=58n*n+BigInt(x);
  }
  const s=n.toString(16);
  return Buffer.concat([Buffer.alloc(key.match(/^1*/)[0].length),
    n?Buffer.from(s.padStart(s.length+(s.length%2),"0"),"hex"):Buffer.alloc(0)]);
}
const length=n=>{const b=Buffer.alloc(4);b.writeUInt32LE(n);return b;};
const [ledger,rpc]=await Promise.all([
  fetch("https://fi-demo.dregg.pro/v1/sync?after="+(first-1)+"&limit=8",options),
  fetch("https://api.devnet.solana.com",{...options,method:"POST",headers:{"Content-Type":"application/json"},
    body:JSON.stringify({jsonrpc:"2.0",id:1,method:"getTransaction",params:[signature,{
      encoding:"json",commitment:"finalized",maxSupportedTransactionVersion:1}]} )})
]);
assert(ledger.ok && rpc.ok);
const sync=await ledger.json();
const {result:tx}=await rpc.json();
assert(tx,"The RPC did not return the finalized transaction");
assert.equal(tx.meta.err,null);
assert.equal(tx.transaction.signatures[0],signature);
const msg=tx.transaction.message;
const instructions=msg.instructions.filter(ix=>msg.accountKeys[ix.programIdIndex]===deployment).map(ix=>decode(ix.data));
const inputs=instructions.filter(b=>b[0]===98);
assert.equal(inputs.length,1);
assert.equal(inputs[0].length,266);
assert(instructions.some(b=>b[0]===99));
const [matched]=sync.drgdisc3_pairs.filter(p=>p.tx_signature===signature);
assert(matched && matched.atomic_swap && Number(matched.first_leaf_index)===first);
const frames=matched.memos.map((b,i)=>{
  const raw=Buffer.from(b,"base64");
  assert.equal(raw.length,2136);
  assert.equal(raw.subarray(0,8).toString(),"DRGJSM03");
  assert.equal(raw[8],0);
  assert.equal(raw[9],i);
  return raw;
});
assert.equal(frames.length,2);
const digest=Buffer.from(keccak_256(Buffer.concat([Buffer.from("DRGJS5/MEMO/v1"),length(2),
  ...frames.flatMap(f=>[length(f.length),f])])));
const funding=inputs[0];
assert.equal(digest.toString("hex"),matched.memo_hash);
assert(digest.equals(funding.subarray(233,265)));
assert.equal(funding.subarray(129,161).toString("hex"),matched.cm_out0);
assert.equal(funding.subarray(161,193).toString("hex"),matched.cm_out1);
console.log("Finalized Devnet slot",tx.slot,"· two encrypted frames match OP98 memo hash and output commitments ·",digest.toString("hex"));
