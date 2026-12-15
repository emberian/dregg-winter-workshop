// Shared public quote encoding for the two independent proof backends.
import assert from "node:assert/strict";

export function quoteCalls({rpc,verifier,transact,sig,word,encode,wireCost}) {
  const clean = leg => (typeof leg === "string" ? leg : leg.statement).replace(/^0x/,"");
  const statement = leg => {
    const raw = clean(leg);
    assert.match(raw,/^[0-9a-f]{704}$/i);
    return raw;
  };
  const deadline = expiry => {
    assert.ok(BigInt(expiry) >= 0n && BigInt(expiry) < (1n<<256n));
    return word(expiry);
  };
  // Each side independently checks its receiving commitment, then proves
  // agreement on both ordered statements, excluding their memo words.
  async function capsule(leg) {
    if (/^[0-9a-f]{128}$/i.test(clean(leg))) return clean(leg);
    const s=statement(leg);
    const h=await rpc("web3_sha3","0x"+s.slice(0,640));
    return h.slice(2)+s.slice(256,320);
  }
  async function quote(expiry,left,right) {
    const domain=Buffer.from("DRGPOOL5/EVM/RFQ/v1").toString("hex");
    const data=domain+deadline(expiry)+(await capsule(left))+(await capsule(right));
    const h=await rpc("web3_sha3","0x"+data);
    return "0x52465131"+h.slice(2,58);
  }
  const pairCall=(expiry,left,right)=>encode("settlePair(uint256,bytes,bytes)",
    [statement(left),statement(right)],deadline(expiry));
  const clearCall=(expiry,left,right)=>encode("clearExpired(uint256,bytes,bytes)",
    [statement(left),statement(right)],deadline(expiry));
  const ready=async result=>BigInt(await rpc("eth_call",
    {to:verifier,data:sig("legReady(bytes32)")+result.digest.slice(2)},"latest"))===1n;
  async function settlePair(expiry,left,right) {
    const data=pairCall(expiry,left,right);
    const receipt=await transact(data,"0x0",verifier);
    const gas=Number(BigInt(receipt.gasUsed));
    assert.ok(!await ready(left) && !await ready(right));
    return {wire:[wireCost(data,gas)],transactions:1,gas,peak:gas,bytes:(data.length-2)/2,hash:receipt.transactionHash};
  }
  return {quote,pairCall,clearCall,ready,settlePair,deadline,statement};
}
