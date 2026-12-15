// Loopback-only bridge for the signed fixture. Every invocation runs
// in a fresh browser. Wallet openings stay off the command line.
import {createInterface} from "node:readline";
import assert from "node:assert/strict";

export async function invoiceSession(open, scope, schedule) {
  const lines=createInterface({input:process.stdin});
  const input=lines[Symbol.asyncIterator]();
  const read=async()=>{
    const {value,done}=await input.next();
    assert.ok(!done,"Incomplete wallet request");
    return value;
  };
  try {
    process.stdout.write("ready\n");
    const [owner,...request]=(await read()).split(" ");
    const {page}=await open(owner.length===64?owner:Number(owner));
    await page.exposeFunction("rowSpent",async nf=>{
      process.stdout.write("?"+nf+"\n");
      const answer=await read();
      assert.ok(answer==="0"||answer==="1","Missing marker status");
      return answer==="1";
    });
    const result=await invoiceRequest(page,scope,schedule,request);
    process.stdout.write("!"+result+"\n");
  } finally {lines.close();process.stdin.pause()}
}

export async function invoiceRequest(page,scope,schedule,request,claim){
  return page.evaluate(async ({scope,schedule,request,claim})=>{
    const [amount,source,recipient,pin,destination,root,leaves,capsules,...exit]=request;
    const {issueRecoverableInvoice,recoverInvoices,spendInvoice}=await import("/src/solana-invoice.ts");
    const {bytesToHex,hexToBytes,readU64le}=await import("/src/encoding.ts");
    const {vault}=window.fixture;
    const chain={scope:hexToBytes(scope,32),schedule};
    if(claim && (source!=="-" || recipient!=="-" || pin!=="-" || exit.length!==6))
      throw new Error("Expected a paid exit");
    if(!source || source==="descriptor"){
      const invoice=await issueRecoverableInvoice(vault,chain,BigInt(amount));
      return bytesToHex(invoice)+(source==="descriptor"?bytesToHex((await vault.descriptor()).raw):"");
    }
    if(source!=="-") throw new Error("Expected a cold wallet");
    const [verifier,sponsor,writer,capital,upload,net]=exit;
    const payment=exit.length?
      {kind:"paid-exit",destination:hexToBytes(destination,32),fee:BigInt(amount),expectedNet:BigInt(net),
        verifier:hexToBytes(verifier,32),sponsor:hexToBytes(sponsor,32),writer:hexToBytes(writer,32),
        capitalBps:Number(capital),uploadBps:Number(upload)}:recipient==="-"?
      {kind:"exit",destination:hexToBytes(destination,32)}:
      {kind:"send",destination:hexToBytes(destination,32),fee:BigInt(amount),
        invoice:hexToBytes(recipient,169),expectedPin:hexToBytes(pin,32)};
    const snapshot={...chain,leaves:hexToBytes(leaves),root:hexToBytes(root,32)};
    const recovered=await recoverInvoices(vault,snapshot,hexToBytes(capsules==="-"?"":capsules));
    const gross=payment.kind==="exit"?null:payment.fee+(payment.kind==="send"?
      readU64le(payment.invoice.subarray(41,49)):payment.expectedNet);
    const candidates=recovered.filter(r=>(gross===null || readU64le(r.subarray(41,49))===gross)
      && (!claim || bytesToHex(r.subarray(105,137))===claim.commitment));
    const retained=candidates[0];
    if(!retained) return "unavailable";
    if(claim){
      const {approveExit}=await import("/src/solana-claim.ts");
      approveExit(payment,window.fixture.keys.recipient,claim);
    }
    if(payment.kind!=="exit"){
      // All these checks precede both the private marker lookup and proving.
      const flip=x=>{const y=x.slice();y[0]^=1;return y};
      const reject=async (why,s=snapshot,r=retained,p=payment)=>{
        try {
          await spendInvoice(vault,s,r,p,()=>{throw new Error("Premature marker lookup")});
        } catch(e) {
          if(e.message.includes(why))return;
          throw e;
        }
        throw new Error("Wallet accepted malformed request: "+why);
      };
      await reject("scope or profile",{...snapshot,scope:flip(snapshot.scope)});
      await reject("scope or profile",{...snapshot,schedule:schedule==="quarter"?"quarter-everyday":"quarter"});
      await reject("Unauthenticated invoice path",{...snapshot,root:flip(snapshot.root)});
      if(payment.kind==="paid-exit"){
        const gross=payment.fee+payment.expectedNet;
        await reject("exact net",snapshot,retained,{...payment,fee:0n,expectedNet:gross});
        await reject("exact net",snapshot,retained,{...payment,fee:gross,expectedNet:0n});
        await reject("exact net",snapshot,retained,{...payment,expectedNet:payment.expectedNet+1n});
        await reject("Invalid exit quote",snapshot,retained,{...payment,capitalBps:10000});
      }else{
        await reject("does not own",snapshot,payment.invoice);
        const altered=payment.invoice.slice();
        altered[81]^=1;
        await reject("opening differs",snapshot,retained,{...payment,invoice:altered});
        await reject("exact invoice",snapshot,retained,{...payment,expectedPin:flip(payment.expectedPin)});
        const corrupted=payment.invoice.slice();
        corrupted[137]^=1;
        await reject("exact invoice",snapshot,retained,{...payment,invoice:corrupted});
        await reject("exact invoice",snapshot,retained,{...payment,fee:payment.fee+1n});
      }
    }
    for(const opening of candidates){
      const out=await spendInvoice(vault,snapshot,opening,payment,nf=>window.rowSpent(bytesToHex(nf)));
      if(out) return [out.statement,out.digest,out.proofBytes].map(bytesToHex).join("");
    }
    return "unavailable";
  },{scope,schedule,request,claim});
}
