// Four exclusive Anvil histories coupled by the same random tape per slot.
// The synthetic driver supplies test PRFs, authenticated peers and private
// channels. A real recipient must generate its own independent child secret.
// The driver can read all test secrets. Never deploy this as a key service.
import assert from "node:assert/strict";
import { randomBytes, webcrypto } from "node:crypto";

const key = () => [...randomBytes(32)];
const encode = x => new TextEncoder().encode(JSON.stringify(x));
const raw = x => Buffer.from(x,"hex");
const credit = (context,id,note) =>
  ["noon-receive/v1",context,id,String(note.amount),note.commitment,note.envelope];
const source = p => p.statement.slice(128,192);

async function verify(pin,signature,terms) {
  const k = await webcrypto.subtle.importKey("raw",raw(pin),"Ed25519",false,["verify"]);
  assert.ok(await webcrypto.subtle.verify("Ed25519",k,raw(signature),encode(terms)));
}

// Sample the public invoice and the independent encryption coins once
// per denomination in the coupling. The issuer checks its own envelope.
async function issue({assetId,scope,amount}) {
  const {vault,ownerRoot} = window.fixture;
  const {bytesToHex,hexToBytes,randomBytes} = await import("/src/encoding.ts");
  const asset = hexToBytes(assetId,32), pool = hexToBytes(scope,32);
  const self = await vault.descriptor();
  const notes = [amount,0n,0n].map(n=>({ownerRoot,amount:n,salt:randomBytes(24)}));
  const memo = await vault.sealEvmMemo(pool,asset,notes,[self,self,self]);
  const commitment = bytesToHex(await vault.evmCommitment(asset,notes[0]));
  const opened = await vault.discoverEvmNotes(pool,memo);
  if(opened.length!==1 || bytesToHex(opened[0].commitment)!==commitment)
    throw Error("Failed to open the proposed denomination");
  return {amount,owner:bytesToHex(ownerRoot),salt:bytesToHex(notes[0].salt),
    commitment,envelope:bytesToHex(memo.slice(8,8+2126))};
}

// Run in the selected holder's private context. The application uses the
// existing encrypted buyer book to preserve exactly one credential per slot.
async function accept({master,records,scope,memo,context}) {
  const {vault} = window.fixture;
  const {paymentStorage} = await import("/src/buyer/payment-storage.ts");
  const {bytesToHex,hexToBytes} = await import("/src/encoding.ts");
  const book = await paymentStorage(Uint8Array.from(master));
  const signer = await crypto.subtle.generateKey("Ed25519",false,["sign","verify"]);
  const pin = bytesToHex(new Uint8Array(await crypto.subtle.exportKey("raw",signer.publicKey)));
  const receipts = [];
  for(const {id,secret,note} of records) {
    const local = Uint8Array.from(secret);
    try {
      await vault.clear();
      const child = await vault.open(local);
      if(bytesToHex(child.ownerRoot)!==note.owner) throw Error("Different child root");
      const opened = await vault.discoverEvmNotes(hexToBytes(scope,32),hexToBytes(memo,6386));
      if(opened.length!==1 || opened[0].slot!==id ||
         bytesToHex(opened[0].commitment)!==note.commitment || opened[0].amount!==note.amount)
        throw Error("Incorrect private denomination");
      await book.write(context.at(-1)+"/"+id,local,true);
      const msg = ["noon-receive/v1",context,id,String(note.amount),note.commitment,note.envelope];
      const bytes = new TextEncoder().encode(JSON.stringify(msg));
      const sig = await crypto.subtle.sign("Ed25519",signer.privateKey,bytes);
      receipts.push({id,signature:bytesToHex(new Uint8Array(sig))});
    } finally { local.fill(0); }
  }
  return {pin,receipts};
}

// Export just the encrypted buyer book from this isolated test context.
// Restoring all origin data would couple recovery to unrelated app state.
async function encryptedBook(backup) {
  const {paymentStorage} = await import("/src/buyer/payment-storage.ts");
  if(backup) await (await paymentStorage(Uint8Array.from(backup.master))).keys("");
  const db = await new Promise((resolve,reject)=>{
    const request = indexedDB.open("DreggFi/Bonsai/Devnet/v1");
    request.onsuccess = ()=>resolve(request.result);
    request.onerror = ()=>reject(request.error);
  });
  try {
    return await new Promise((resolve,reject)=>{
      const tx = db.transaction("records",backup?"readwrite":"readonly");
      const store = tx.objectStore("records");
      if(backup) for(const [id,value] of backup.rows) store.add(Uint8Array.from(value),id);
      const keys = store.getAllKeys(), values = store.getAll();
      tx.oncomplete = ()=>resolve(keys.result.map((id,i)=>[id,Array.from(values.result[i])]));
      tx.onabort = ()=>reject(tx.error);
    });
  } finally { db.close(); }
}

// Fresh browser context. The holder needs its own synthetic passkey and
// encrypted local book only. Discover openings from the public ledger.
async function reopenChild({master,job,id}) {
  const {paymentStorage} = await import("/src/buyer/payment-storage.ts");
  const book = await paymentStorage(Uint8Array.from(master));
  const seed = await book.read(job+"/"+id);
  if(seed?.length!==32) throw Error("No local credential for denomination");
  try {
    const {vault} = window.fixture;
    await vault.clear();
    const child = await vault.open(seed);
    window.fixture.ownerRoot = child.ownerRoot;
  } finally { seed.fill(0); }
}

export async function routeDenominations({scope,vault,router,series,due,salt,alice,
  users,wallet,holders,named,prove,sendSplit,snapshot,restore,costs,proofStats,
  packets,exercise,linked}) {
  const job = randomBytes(32).toString("hex");
  const context = ["denominations/v1",31337,vault,router,scope,series,due,"direct",job];
  const [amounts,...routes] = JSON.parse(process.env.NOON_ROUTES);
  assert.deepEqual(amounts,[1,2]);
  assert.equal(routes.length,4);
  const assetId = series.slice(2).padStart(64,"0");
  const started = Date.now();
  const debit = source(await prove("source",0,{salt,preview:true,destination:alice}));
  // Synthetic independent coins. In a real execution only one world occurs
  // and the two 32-byte child seeds never go from one party to another.
  const slots = [key(),key()];
  const masters = [key(),key()];
  const invoices = [];
  for(const [id,seed] of [...slots,users[0]].entries()) {
    invoices.push(await wallet(seed,p=>p.evaluate(issue,{scope,assetId,amount:BigInt([...amounts,7][id])})));
  }
  assert.equal(new Set(invoices.map(x=>x.owner)).size,3);
  const memo = Buffer.from("DRGUMEM1").toString("hex")+invoices.map(x=>x.envelope).join("");
  const privatePapers = [];
  const workerKey = await webcrypto.subtle.generateKey("Ed25519",false,["sign","verify"]);
  const workerPin = Buffer.from(await webcrypto.subtle.exportKey("raw",workerKey.publicKey)).toString("hex");
  const workerTerms = ["noon-three/v1",context,debit,...invoices.slice(0,2).flatMap(x=>[x.commitment,x.envelope])];
  const worlds = [];
  for(let q=0;q<=3;q++) {
    const startedAt = Date.now();
    const roles = routes[q]; // Lean assignment. 0 is the worker, 1 is the payee.
    assert.equal(roles.length,2);
    const books = [];
    const endorsed = new Set();
    for(const actor of [0,1]) {
      const master = masters[actor];
      const records = roles.flatMap((r,id)=>r===actor?[{id,secret:slots[id],note:invoices[id]}]:[]);
      if(records.length===0) { books.push(null); continue; }
      await wallet(master,async page=>{
        const {pin,receipts} = await page.evaluate(accept,{master,records,scope,memo,context});
        // Session pin supplied by the trusted harness, visible to the
        // worker only. Nothing about this exchange is exposed to Alice.
        for(const {id,signature} of receipts) {
          assert.equal(roles[id],actor);
          await verify(pin,signature,credit(context,id,invoices[id]));
          endorsed.add(id);
        }
        const rows = await page.evaluate(encryptedBook);
        assert.equal(rows.length,records.length);
        books.push(rows);
      });
    }
    assert.equal(endorsed.size,2);
    const workerSig = Buffer.from(await webcrypto.subtle.sign(
      "Ed25519",workerKey.privateKey,encode(workerTerms))).toString("hex");
    const instruction = encode([workerPin,workerTerms,workerSig,
      invoices.slice(0,2).map(x=>[x.owner,x.salt,String(x.amount)])]);
    if(q!==0) assert.ok(Buffer.from(instruction).equals(privatePapers[0].instruction));
    await verify(workerPin,workerSig,workerTerms);
    privatePapers.push({books,roles,instruction});
    worlds.push({q,holderPreparationMs:Date.now()-startedAt,
      encryptedRecordBytes:books.map(book=>book?.reduce((s,x)=>s+x[1].length,0)??0)});
  }
  for(const secret of slots) secret.fill(0);
  const preparationMs = Date.now()-started;
  const split = await prove("denom",0,{salt,invoices});
  assert.equal(source(split),debit);
  assert.equal(split.memo,memo);
  for(const [i,note] of invoices.entries())
    assert.equal(split.statement.slice(256+64*i,320+64*i),note.commitment);
  const linkedPackets = new Set();
  // All four holder assignments produced the same authorization above.
  // Submit once and fork *after* publication. This pins the entire public
  // prefix, including the relay's fees and nonce, across the four worlds.
  await sendSplit("denom");
  for(const world of worlds) {
    const {q} = world;
    const {books,roles} = privatePapers[q];
    const sale = await snapshot();
    const namedCalls = [];
    const claimants = ["alice","worker","payee"].map(role=>({role,amount:0,credentials:0,
      proofMs:0,calldataBytes:0,withdrawGas:0,redeemGas:0}));
    const payments = [];
    for(const [i,id] of [2,1,0].entries()) {
      const actor = i===0?-1:roles[id];
      const who = claimants[actor+1];
      const before = proofStats.length;
      if(i===0) {
        await prove("exit0",0,{destination:alice});
      } else {
        const master = masters[actor];
        await wallet(master,async page=>{
          await page.evaluate(encryptedBook,{master,rows:books[actor]});
          await page.evaluate(reopenChild,{master,job,id});
          await prove("exit"+i,i,{destination:holders[i]},page);
          // Public wallet addresses are a different observation. Derive each
          // possible destination once and run its packet on compatible forks.
          const name = "named"+i+actor;
          if(!linkedPackets.has(name)) {
            await prove(name,i,{destination:named[actor]},page);
            linkedPackets.add(name);
          }
          namedCalls.push(name);
        });
      }
      const stat = proofStats[before];
      assert.equal(stat.name,"exit"+i);
      who.amount+=stat.withdrawn;
      who.credentials++;
      who.proofMs+=stat.proofMs;
      who.calldataBytes+=stat.bytes;
      payments.push(who);
    }
    assert.deepEqual(claimants.map(x=>x.amount),[7,3-q,q]);
    const publicBalances = await linked(namedCalls);
    assert.deepEqual(publicBalances,[3-q,q]);
    const result = await exercise();
    assert.deepEqual(result.limits,[48178,48178,48178]);
    for(const [i,who] of payments.entries()) {
      who.withdrawGas+=costs["exit"+i];
      who.redeemGas+=costs["burn"+i];
    }
    Object.assign(world,{claimants,publicBalances,firstLimits:result.limits,
      orders:result.redemptionOrders,lateClaims:result.lateExits});
    console.log(JSON.stringify({assignment:world}));
    await restore(sale);
  }
  return {worlds,preparationMs,workerInstructionBytes:privatePapers[0].instruction.length,
    sharedPayerTransactions:1,publicAddressProfiles:4,activeSlots:2,receiptCountToAlice:1,
    transfer:proofStats[0],transferGas:costs.denom,publicationGas:costs.denomPublish,
    privacy:"Experimental S03 blinding. Trusted test driver, private holder links and one-use addresses assumed."};
}
