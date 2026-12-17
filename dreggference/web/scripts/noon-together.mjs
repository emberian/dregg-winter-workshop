// Application-level conditional acceptance over the ordinary S03 transfer.
// The lab supplies authenticated session key pins and a fresh public job ID.
// Never publish note preimages or reusable credentials in a measurement.
import assert from "node:assert/strict";
import { randomBytes, webcrypto } from "node:crypto";

const fromHex = s => Buffer.from(s,"hex");
const message = v => Buffer.from(JSON.stringify(v));
const cm = (p,i) => p.statement.slice(256+64*i,320+64*i);
const slot = (p,i) => p.memo.slice(16+4252*i,16+4252*(i+1));
const same = (p,i,invoice) => cm(p,i)===invoice.commitment && slot(p,i)===invoice.envelope;
const source = p => p.statement.slice(128,192); // real input in position zero

// Executed locally by each recipient. Only one of the three sealed buckets
// is needed. No ML-KEM descriptor or signing secret travels to the payer.
async function invoice({amount,scope,series,context,mail}) {
  const {bytesToHex,hexToBytes,randomBytes} = await import("/src/encoding.ts");
  const {vault,ownerRoot} = window.fixture;
  const asset = hexToBytes(series.padStart(64,"0"),32);
  const self = await vault.descriptor();
  const notes = [amount,0n,0n].map(n=>({amount:n,ownerRoot,salt:randomBytes(24)}));
  const memo = await vault.sealEvmMemo(hexToBytes(scope,32),asset,notes,[self,self,self]);
  const commitment = bytesToHex(await vault.evmCommitment(asset,notes[0]));
  const opened = await vault.discoverEvmNotes(hexToBytes(scope,32),memo);
  if(opened.length!==1 || opened[0].amount!==amount || bytesToHex(opened[0].commitment)!==commitment)
    throw Error("Cannot recover invoice");
  const envelope = bytesToHex(memo.slice(8,8+2126));
  const out = {amount,owner:bytesToHex(ownerRoot),salt:bytesToHex(notes[0].salt),commitment,envelope};
  if(amount===1n) {
    const key = await crypto.subtle.generateKey("Ed25519",false,["sign","verify"]);
    const pin = bytesToHex(new Uint8Array(await crypto.subtle.exportKey("raw",key.publicKey)));
    const data = new TextEncoder().encode(JSON.stringify(["receive-one",context,commitment,envelope]));
    const signature = bytesToHex(new Uint8Array(await crypto.subtle.sign("Ed25519",key.privateKey,data)));
    return {out,pin,signature};
  }
  if(mail) {
    // Separate policy. Accept any change and dummy input, but designate
    // the funding nullifier and both recipient commitments and envelopes.
    const {payeePin,payeeSig,recipient,cipher,debit} = mail;
    const encode = value => new TextEncoder().encode(JSON.stringify(value));
    const peer = await crypto.subtle.importKey("raw",hexToBytes(payeePin,32),"Ed25519",false,["verify"]);
    if(amount!==2n || !await crypto.subtle.verify("Ed25519",peer,hexToBytes(payeeSig,64),
      encode(["receive-one",context,recipient,cipher]))) throw Error("Invalid forwarding invoice");
    const key = await crypto.subtle.generateKey("Ed25519",false,["sign","verify"]);
    const pin = bytesToHex(new Uint8Array(await crypto.subtle.exportKey("raw",key.publicKey)));
    const data = encode(["direct-three",context,payeePin,debit,recipient,cipher,commitment,envelope]);
    const signature = bytesToHex(new Uint8Array(await crypto.subtle.sign("Ed25519",key.privateKey,data)));
    return {out,pin,signature};
  }
  return out;
}

// Worker sees the public proposal, a receipt from the final recipient and
// their own incoming payment. The worker does not receive Alice's input or
// the final recipient's opening. Refusal releases no countersignature.
async function decide({scope,series,context,offer,payeePin,payeeSig,accept}) {
  const {vault} = window.fixture;
  const {bytesToHex,hexToBytes} = await import("/src/encoding.ts");
  const {evmMemoHash} = await import("/src/evm-discovery.ts");
  const encode = value => new TextEncoder().encode(JSON.stringify(value));
  const {statement,memo} = offer;
  const ciphertext = hexToBytes(memo,6386);
  if(statement.length!==704 || statement.slice(0,64)!==scope ||
      !/^0+$/.test(statement.slice(448,640)) || bytesToHex(evmMemoHash(ciphertext))!==statement.slice(640))
    throw Error("Unexpected proposed spend");
  const peer = await crypto.subtle.importKey("raw",hexToBytes(payeePin,32),"Ed25519",false,["verify"]);
  const one = ["receive-one",context,statement.slice(256,320),memo.slice(16,4268)];
  if(!await crypto.subtle.verify("Ed25519",peer,hexToBytes(payeeSig,64),encode(one)))
    throw Error("Missing payee agreement");
  const opened = await vault.discoverEvmNotes(hexToBytes(scope,32),ciphertext);
  if(opened.length!==1 || opened[0].slot!==1 || opened[0].amount!==2n ||
     bytesToHex(opened[0].asset)!==series.padStart(64,"0") ||
     bytesToHex(opened[0].commitment)!==statement.slice(320,384))
    throw Error("Missing worker payment");
  if(!accept) return null;
  const data = encode(["accept-three-if-published",context,payeePin,statement]);
  return bytesToHex(new Uint8Array(await crypto.subtle.sign("Ed25519",window.fixture.approver,data)));
}

async function valid(pin,sig,parts) {
  if(!sig) return false;
  const peer = await webcrypto.subtle.importKey("raw",fromHex(pin),"Ed25519",false,["verify"]);
  return webcrypto.subtle.verify("Ed25519",peer,fromHex(sig),message(parts));
}

export async function compare({scope,vault,router,series:address,due,salt,users,wallet,prove,alice,
  sendSplit,snapshot,restore,costs,proofStats,exits,exercise,rejected}) {
  const series = address.slice(2);
  const clock = () => Math.round(performance.now());
  const times = {};
  const balances = async () => {
    const sums = [];
    for (const seed of users) sums.push(await wallet(seed,page=>page.evaluate(async({vault,router,series})=>{
      const {discoverUnspentEvmPayments} = await import("/src/evm-discovery.ts");
      const {bytesToHex} = await import("/src/encoding.ts");
      const found = await discoverUnspentEvmPayments({request:window.snapshotRpc},window.fixture.vault,vault,router);
      return found.filter(x=>bytesToHex(x.note.asset)===series.padStart(64,"0"))
        .reduce((x,y)=>x+Number(y.note.amount),0);
    },{vault,router,series})));
    return sums;
  };
  const context = ["noon/1",31337,vault,router,scope,address,due,"direct",randomBytes(32).toString("hex")];
  const make = (i,amount,mail) => wallet(users[i],page=>page.evaluate(invoice,{scope,series,context,amount,mail}));
  // A preview to Alice's own account supplies a stable input identifier.
  // No proof of that hypothetical withdrawal is generated or released.
  const started = clock();
  const debit = source(await prove("debit",0,{salt,preview:true,destination:alice}));
  times.sourcePreview = clock()-started;
  // Different policies for the same job on isolated forks. In the
  // asynchronous policy the worker leaves before Alice makes her change.
  const invoicesStart = clock();
  const {out:one,pin:payeePin,signature:payeeSig} = await make(2,1n);
  const {out:two,pin:mailPin,signature:mailSig} = await make(1,2n,
    {payeePin,payeeSig,debit,recipient:one.commitment,cipher:one.envelope});
  const three = await make(1,3n), seven = await make(0,7n);
  times.fourInvoices = clock()-invoicesStart;
  const mailAccepts = async p =>
    p.statement.startsWith(scope) && /^0+$/.test(p.statement.slice(448,640)) &&
    await valid(payeePin,payeeSig,["receive-one",context,cm(p,0),slot(p,0)]) &&
    await valid(mailPin,mailSig,["direct-three",context,payeePin,source(p),cm(p,0),slot(p,0),cm(p,1),slot(p,1)]);
  const direct = {salt,invoices:[one,two,seven]};
  const sale = await snapshot();
  const wrong = await prove("wrong",0,{salt,invoices:[one,seven,two],preview:true});
  assert.ok(!await mailAccepts(wrong));
  let workerPin;
  const authorized = async (p,signature) =>
    await valid(payeePin,payeeSig,["receive-one",context,cm(p,0),slot(p,0)]) &&
    await valid(workerPin,signature,["accept-three-if-published",context,payeePin,p.statement]);
  // Application rule only. A valid on-chain transfer by itself does not
  // prove that it counts against this particular job.
  const requireApproval = async (p,sig) => {
    if(!await authorized(p,sig)) throw Error("No joint acceptance for this proposal");
  };
  const preparation = clock();
  const {proposed,signature,joined} = await wallet(users[0],async alice=>{
    const proposed = await prove("preview",0,{...direct,preview:true},alice);
    const meeting = clock();
    const signature = await wallet(users[1],async page=>{
      workerPin = await page.evaluate(async()=>{
        const {bytesToHex} = await import("/src/encoding.ts");
        const key = await crypto.subtle.generateKey("Ed25519",false,["sign","verify"]);
        window.fixture.approver = key.privateKey;
        return bytesToHex(new Uint8Array(await crypto.subtle.exportKey("raw",key.publicKey)));
      });
      const choose = (accept,overrides={}) => page.evaluate(decide,
        {scope,series,context,offer:proposed,payeePin,payeeSig,accept,...overrides});
      await assert.rejects(()=>choose(true,{context:[...context,"other"]}),/Missing payee agreement/);
      await assert.rejects(()=>choose(true,{offer:wrong}),/Missing worker payment/);
      const refusal = await choose(false);
      assert.equal(refusal,null);
      await assert.rejects(()=>requireApproval(proposed,refusal),/No joint acceptance/);
      return choose(true);
    });
    times.workerSessionWithControls = clock()-meeting;
    await requireApproval(proposed,signature);
    await assert.rejects(()=>requireApproval(wrong,signature),/No joint acceptance/);
    times.prepareWithControls = clock()-preparation;
    const joined = await prove("joined",0,{...direct,approved:proposed.statement},alice);
    return {proposed,signature,joined};
  });

  // Keep the two possible futures mutually exclusive. Neither proof is an
  // advance guarantee of inclusion. A pin and the accepted emission matter.
  assert.equal(joined.statement,proposed.statement);
  assert.equal(joined.memo,proposed.memo);
  assert.ok(await mailAccepts(joined));
  const first = await prove("first",0,{salt,invoices:[three,seven]});
  assert.equal(first.statement.slice(128,192),joined.statement.slice(128,192));
  assert.ok(!await authorized(first,signature));
  const detail = (names,stats) => ({
    calls:stats.length,
    proofMs:stats.reduce((s,p)=>s+p.proofMs,0),
    calldataBytes:stats.reduce((s,p)=>s+p.bytes,0),
    gas:names.reduce((s,n)=>s+costs[n]+costs[n+"Publish"],0),
  });
  const recover = async names => {
    const start = proofStats.length;
    const payments = await exits();
    const withdrawals = proofStats.slice(start);
    const test = await exercise();
    const entry = detail(names,proofStats.filter(p=>names.includes(p.name)));
    const exit = detail([],withdrawals);
    exit.gas = costs.exit0+costs.exit1+costs.exit2;
    const metrics = {entry,exit,test};
    return {payments,metrics};
  };
  await sendSplit("first");
  await rejected("joined");
  const interrupted = await balances();
  assert.deepEqual(interrupted,[7,3,0]);
  // Only after the first payment has settled does the worker spend the
  // three-unit note, including when the worker declined direct routing.
  const second = await prove("second",1,{invoices:[one,two]});
  assert.ok(!await authorized(second,signature));
  // Naming the outputs alone would credit the worker's own forwarding
  // transfer as if it came from Alice. The source condition excludes it.
  assert.ok(same(second,0,one) && same(second,1,two));
  assert.notEqual(source(second),debit);
  assert.ok(!await mailAccepts(second));
  await sendSplit("second");
  assert.ok(same(first,0,three) && same(first,1,seven) && same(second,0,one) && same(second,1,two));
  const serial = await recover(["first","second"]);
  await restore(sale);

  // The actual router log must carry the approved statement and the exact
  // memo. The subsequent cold scans check inclusion under the published root.
  const publish = async (name,proposal) => {
    const accepted = await sendSplit(name);
    await rejected("first");
    const logs = accepted.logs.filter(x=>x.address.toLowerCase()===router.toLowerCase());
    assert.equal(logs.length,1);
    const data = fromHex(logs[0].data.slice(2));
    assert.equal(data.length,6816);
    const actual = {statement:data.subarray(64,416).toString("hex"),memo:data.subarray(416,6802).toString("hex")};
    assert.equal(actual.memo,proposal.memo);
    assert.equal(actual.statement,proposal.statement);
    return actual;
  };
  const beforeJoined = await snapshot();
  const actual = await publish("joined",proposed);
  await assert.rejects(()=>requireApproval(actual,null),/No joint acceptance/);
  await requireApproval(actual,signature);
  assert.ok(same(actual,0,one) && same(actual,1,two) && same(actual,2,seven));
  const delivered = await balances();
  assert.deepEqual(delivered,[7,2,1]);
  // Even with identical terminal commitments, the published trees differ.
  // Check an old packet before its replacement overwrites the test entry.
  for(let i=0;i<3;i++) await rejected("exit"+i);
  const together = await recover(["joined"]);
  for(const i of [0,1,2]) {
    const a = serial.payments[i].statement, b = together.payments[i].statement;
    assert.notEqual(a.slice(64,128),b.slice(64,128));
    assert.equal(a.slice(448,640),b.slice(448,640));
  }
  assert.deepEqual(together.metrics.test,serial.metrics.test);
  await restore(beforeJoined);
  // Rebuild in a cold payer wallet. Only the dummy nullifier changes.
  const rebuilt = await prove("mail",0,direct);
  assert.equal(rebuilt.memo,joined.memo);
  for(let i=0;i<11;i++) {
    const field = p=>p.statement.slice(64*i,64*(i+1));
    assert.equal(field(rebuilt)===field(joined),i!==3);
  }
  await assert.rejects(()=>requireApproval(rebuilt,signature),/No joint acceptance/);
  assert.ok(await mailAccepts(rebuilt));
  const posted = await publish("mail",rebuilt);
  assert.ok(await mailAccepts(posted));
  await rejected("joined");
  assert.deepEqual(await balances(),delivered);
  // Reuse the exact three exit packets from the joint branch, with no
  // second set of withdrawal proofs. The insertion order also matches.
  const retest = await exercise();
  assert.deepEqual(retest,together.metrics.test);
  const mail = {entry:detail(["mail"],proofStats.filter(p=>p.name==="mail")),
    reusedJoinedExits:3,test:retest};
  return {serial:serial.metrics,together:together.metrics,commonPositiveOutputs:3,
    afterOnePublication:{serial:interrupted,together:delivered},labMs:times,
    mail,priorExitsRefused:3,alternateSpendsRefused:4,conditionalSignaturesPerDirectRoute:2};
}
