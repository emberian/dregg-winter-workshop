// Isolated Osaka / Anvil experiment. Each call opens a fresh browser context.
// The harness controls synthetic identities, time, and deterministic test forks.
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { randomBytes } from "node:crypto";
import { fileURLToPath } from "node:url";

// Executed inside exactly one holder's page. No previous note openings are
// passed in. The first note uses the public series purchase salt.
async function spend({vault:address, router, assetId, salt, next, send, destination, pin, invoices, preview, approved}) {
  const {readEvmSnapshot} = await import("/src/evm-snapshot.ts");
  const {discoverUnspentEvmPayments,evmMemoHash} = await import("/src/evm-discovery.ts");
  const {bytesToHex,hexToBytes,randomBytes} = await import("/src/encoding.ts");
  const {vault,ownerRoot} = window.fixture;
  const provider = {request:window.snapshotRpc};
  const asset = hexToBytes(assetId,32);
  let note, s;
  if (salt) {
    note = {ownerRoot,amount:10n,salt:hexToBytes(salt,24)};
    const invoice = await vault.evmCommitment(asset,note);
    s = await readEvmSnapshot(provider,vault,address,0n,{invoice});
  } else {
    const found = (await discoverUnspentEvmPayments(provider,vault,address,router))
      .filter(x=>x.note.amount>0n && bytesToHex(x.note.asset)===assetId);
    if (found.length!==1) throw Error("Expected one live series payment, found "+found.length);
    ({note,snapshot:s} = found[0]);
  }
  if(s.state!=="verified" || s.hash!==pin) throw Error("Unexpected settlement checkpoint");
  const empty = () => ({ownerRoot:new Uint8Array(32),amount:0n,salt:new Uint8Array(24)});
  let outputs, memo;
  if (invoices) {
    // A wallet assembles independently sealed standard DRGUMEM1 slots.
    // It cannot check decryption for a peer. Each peer checked its own.
    const self = await vault.descriptor();
    outputs = invoices.map(i=>({ownerRoot:hexToBytes(i.owner,32),amount:i.amount,salt:hexToBytes(i.salt,24)}));
    while (outputs.length<3) outputs.push({ownerRoot,amount:0n,salt:randomBytes(24)});
    const blanks = Array.from({length:3},()=>({ownerRoot,amount:0n,salt:randomBytes(24)}));
    memo = await vault.sealEvmMemo(s.poolScope,asset,blanks,[self,self,self]);
    for (const [i,invoice] of invoices.entries()) {
      if(bytesToHex(await vault.evmCommitment(asset,outputs[i]))!==invoice.commitment)
        throw Error("Payment opening differs from invoice");
      memo.set(hexToBytes(invoice.envelope,2126),8+2126*i);
    }
  } else if (next) {
    const self = await vault.descriptor();
    const recipients = [await vault.validateDescriptor(hexToBytes(next,1728)),self,self];
    if (send<=0n || send>=note.amount) throw Error("Expected a split");
    outputs = recipients.map((r,i)=>({ownerRoot:r.ownerRoot,salt:randomBytes(24),
      amount:[send,note.amount-send,0n][i]}));
    memo = await vault.sealEvmMemo(s.poolScope,asset,outputs,recipients);
  } else {
    outputs = [empty(),empty(),empty()];
    memo = new Uint8Array();
  }
  const started = performance.now();
  // A fresh salt even on the dummy input changes the signed statement.
  // Keep the proposed input inside Alice's live wallet during negotiation.
  const input = approved ? window.fixture.proposal : {
    asset,poolScope:s.poolScope,root:s.root,
    inputs:[{index:s.indices[0],path:s.paths[0],note},
      {index:0,path:s.paths[1],note:{ownerRoot,amount:0n,salt:randomBytes(24)},dummy:true}],
    outputs,withdrawal:destination?note.amount:0n,
    recipient:destination?hexToBytes(destination,20):new Uint8Array(20),memoHash:evmMemoHash(memo),
  };
  if (preview) {
    const statement = bytesToHex(await vault.previewEvm(input));
    window.fixture.proposal = input;
    return {statement,memo:bytesToHex(memo)};
  }
  if (approved) {
    delete window.fixture.proposal;
    if (!input || bytesToHex(await vault.previewEvm(input))!==approved ||
        bytesToHex(input.memoHash)!==bytesToHex(evmMemoHash(memo)) || bytesToHex(s.root)!==bytesToHex(input.root))
      throw Error("Payment proposal changed");
  }
  const result = await vault.proveEvmDirect(input);
  return {statement:bytesToHex(result.statement),proof:bytesToHex(result.proofBytes),
    memo:bytesToHex(memo),proofMs:Math.round(performance.now()-started)};
}

export async function runNoon({rpc,transact,rows,reopen,vault,sig,word}) {
  const [issuer,alice,bob,relay,worker,stranger,aliasTwo,aliasOne] = await rpc("eth_accounts");
  const denominations = process.env.NOON_DENOMINATIONS==="1";
  const holders = denominations?[alice,aliasTwo,aliasOne]:[alice,worker,stranger];
  const amounts = [7n,2n,1n];
  const {verifier:router} = rows;
  const program = fileURLToPath(new URL("../../evm/test/NoonSeries.sol",import.meta.url));
  const {contracts} = JSON.parse(execFileSync(process.env.SOLC || "solc",
    ["--optimize","--combined-json","bin",program],{encoding:"utf8"}));
  const costs = {};
  const record = (name,r) => {
    costs[name] = Number(BigInt(r.gasUsed));
    return r;
  };
  const deploy = async (name,...args) => {
    const bin = contracts[program+":"+name].bin;
    const r = await transact("0x"+bin+args.map(word).join(""),"0x0",undefined,issuer);
    return record(name,r).contractAddress;
  };
  const block = () => rpc("eth_getBlockByNumber","latest",false);
  const due = Number(BigInt((await block()).timestamp))+86400;
  const y = await deploy("TestY",alice);
  const early = due-3600;
  const series = await deploy("NoonSeries",vault,y,bob,early,due);
  const selectors = new Map();
  const selector = name => { if (!selectors.has(name)) selectors.set(name,sig(name)); return selectors.get(name); };
  const calldata = (name,...args) => selector(name)+args.map(word).join("");
  const call = async (to,name,...args) => BigInt(await rpc("eth_call",{to,data:calldata(name,...args)},"latest"));
  const prior = "0x"+word(await call(series,"earlier()")).slice(-40);
  const bal = (token,who) => call(token,"balanceOf(address)",who);
  const native = async who => BigInt(await rpc("eth_getBalance",who,"latest"));
  const tx = (who,to,data,value="0x0") => transact(data,value,to,who);
  const refuse = (from,to,data,value="0x0") =>
    assert.rejects(()=>rpc("eth_call",{from,to,data,value,gas:"0x1000000"},"latest"),/revert/i);
  const snapshot = () => rpc("evm_snapshot");
  const restore = async id => assert.equal(await rpc("evm_revert",id),true);
  const approve = (to,n) => calldata("approve(address,uint256)",to,n);
  const redeem = n => calldata("redeem(uint256)",n);
  const supply = () => call(series,"totalSupply()");
  const fund = sig("fund()"), assign = calldata("assign(bool)",0), sell = sig("sell()");
  const extend = calldata("assign(bool)",1);
  const salt = randomBytes(24).toString("hex");
  async function wallet(seed,fn) {
    const {page,owner} = await reopen(seed);
    try { return await fn(page,owner); }
    finally { await page.context().close(); }
  }
  const users = [17,23,24];
  const owner = await wallet(users[0],(_,owner)=>owner);
  const descriptor = seed => wallet(seed,page=>page.evaluate(async()=>{
    const {bytesToHex} = await import("/src/encoding.ts");
    return bytesToHex((await window.fixture.vault.descriptor()).raw);
  }));
  const purchase = sig("buy(bytes32,bytes24,bool)")+owner+salt.padEnd(64,"0");
  const buy = purchase+word(0), protectedBuy = purchase+word(1);
  record("buyerApproval",await tx(alice,y,approve(series,40)));
  await refuse(alice,series,buy);
  assert.equal(await bal(y,alice),40n);
  const beforeFunding = await snapshot();
  await tx(issuer,series,fund,"0xa");
  await tx(issuer,series,sig("cancel()"));
  assert.equal(await native(series),0n);
  await refuse(alice,series,buy);
  await restore(beforeFunding);
  record("fund",await tx(issuer,series,fund,"0xa"));
  const withoutBuyerApproval = await snapshot();
  await tx(alice,y,approve(series,0));
  await refuse(alice,series,buy);
  assert.equal(await bal(y,alice),40n);
  assert.equal(await supply(),0n);
  await restore(withoutBuyerApproval);
  await refuse(bob,series,buy);
  assert.equal(await supply(),0n);
  const beforeSale = await snapshot();
  record("buy",await tx(alice,series,buy));
  assert.equal(await call(series,"requireDirect()"),0n);
  assert.equal(await bal(y,issuer),40n);
  assert.equal(await bal(y,alice),0n);
  assert.equal(await bal(series,vault),10n);
  await refuse(issuer,series,sig("cancel()"));
  await refuse(alice,series,buy);
  const packets = {};
  const proofStats = [];
  const prove = async (name,i,details,livePage) => {
    const pin = (await block()).hash;
    const run = page=>page.evaluate(spend,{vault,router,assetId:word(series),pin,...details});
    const p = livePage ? await run(livePage) : await wallet(users[i],run);
    if (details.preview) return p;
    assert.equal(Buffer.from(p.proof.slice(0,16),"hex").toString(),"DWWP3S03");
    const data = rows.encode("spendDelivered(bytes,bytes,bytes)",p.statement,p.memo,p.proof);
    const asset = p.statement.slice(448,512);
    const amount = BigInt("0x"+p.statement.slice(512,576));
    assert.equal(amount,details.destination?amounts[i]:0n);
    assert.equal(asset,details.destination?word(series):word(0));
    const stat = {name,proofMs:p.proofMs,bytes:(data.length-2)/2,
      asset:asset===word(series)?"series":asset===word(0)?"zero":"other",withdrawn:Number(amount)};
    console.log(JSON.stringify(stat));
    proofStats.push(stat);
    packets[name] = data;
    return p;
  };
  const sendSplit = async name => {
    const accepted = record(name,await tx(relay,router,packets[name]));
    await refuse(relay,router,packets[name]);
    const publisher = denominations?relay:(name==="first"?worker:stranger);
    record(name+"Publish",await tx(publisher,vault,sig("commitRoot()")));
    assert.equal(await bal(series,vault),10n);
    return accepted;
  };
  async function exits() {
    const out = [];
    for(let i=0;i<3;i++) out.push(await prove("exit"+i,i,{destination:holders[i]}));
    return out;
  }

  // Reuse the very same five proof packets on controlled forks
  // of the same ledger. No fork reuses an authorization on a live network.
  const orders = [[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]];
  const gasPaid = r => BigInt(r.gasUsed)*BigInt(r.effectiveGasPrice);
  const checkPaid = async (who,to,data,n) => {
    const before = await native(who);
    const r = await tx(who,to,data);
    assert.equal(await native(who)+gasPaid(r)-before,n);
    return r;
  };
  const advance = async t => {
    await rpc("evm_setNextBlockTimestamp",t);
    await rpc("evm_mine");
    assert.equal(Number((await block()).timestamp),t);
  };
  const invariant = async left => {
    assert.equal(await supply(),left);
    assert.equal(await native(series)+await bal(prior,series),left);
    assert.equal(await native(prior),await call(prior,"totalSupply()"));
  };
  const authorize = async () => {
    record("offer",await tx(issuer,y,approve(prior,24)));
    record("authorizeAssignment",await tx(issuer,prior,approve(series,6)));
    await refuse(stranger,prior,sell,"0x6");
    await refuse(bob,prior,sell,"0x5");
    await refuse(issuer,series,assign);
    await refuse(issuer,series,extend);
    await invariant(10n);
  };
  const receiveEarlier = async () => {
    await refuse(bob,prior,sell,"0x6"); // no issuer consideration yet
    await authorize();
    record("earlierSale",await tx(bob,prior,sell,"0x6"));
    assert.equal(await bal(y,bob),24n);
    assert.equal(await bal(y,issuer),16n);
    assert.equal(await bal(prior,issuer),6n);
    assert.equal(await native(prior)+await native(series),16n);
    await refuse(issuer,prior,redeem(6));
    await refuse(issuer,prior,sig("extendLock()"));
    await refuse(bob,series,assign);
  };
  const substitute = async roll => {
    record(roll?"extend":"assign",await checkPaid(issuer,series,roll?extend:assign,6n));
    await refuse(issuer,series,assign);
    await refuse(issuer,series,extend);
    assert.equal(await bal(prior,issuer),0n);
    assert.equal(await native(series),roll?10n:4n);
    assert.equal(await native(prior),roll?0n:6n);
    await invariant(10n);
  };
  const results = [];
  // Measure a successful gas limit before refunds. The fixture has only
  // EOAs as beneficiaries and no gas-sensitive branching.
  const threshold = async (from,data) => {
    let lo = 20999, hi = 100000;
    const probe = gas => rpc("eth_call",{from,to:series,data,gas:"0x"+gas.toString(16)},"latest");
    await probe(hi);
    while(hi-lo>1) {
      const mid = Math.floor((hi+lo)/2);
      try { await probe(mid); hi = mid; }
      catch(error) {
        assert.match(error.message,/gas|revert/i);
        lo = mid;
      }
    }
    return hi;
  };
  const gasCap = 55000;
  const test = async (mode,splitDone=true) => {
    const assigned = mode.startsWith("assigned");
    const roll = mode==="extended" || mode==="protected";
    const separate = mode==="separate";
    if(mode==="withheld") await authorize();
    if(assigned || separate || roll) await receiveEarlier();
    if(mode==="protected") {
      // All parties have funded and authorized the assignment. The
      // purchase condition alone prevents imposing a new recovery step.
      assert.equal(await call(series,"requireDirect()"),1n);
      await transact(assign,"0x0",series,issuer,"0x0");
      assert.equal(await call(series,"assigned()"),0n);
      assert.equal(await bal(prior,issuer),6n);
      await invariant(10n);
    }
    if(separate) {
      const limit = await snapshot();
      await advance(early-1);
      await rpc("eth_call",{from:issuer,to:series,data:assign},"latest");
      await rpc("eth_call",{from:issuer,to:series,data:extend},"latest");
      await advance(early);
      await refuse(issuer,series,assign);
      await refuse(issuer,series,extend);
      await restore(limit);
    }
    if(assigned || roll) await substitute(roll);
    if(!splitDone) {
      await sendSplit("first");
      await sendSplit("second");
    }
    assert.equal(await bal(series,vault),10n);
    await invariant(10n);
    const locked = Number(await native(prior)+await native(series));
    assert.equal(locked,separate?16:10);
    if(!assigned && !separate && !roll) assert.equal(await bal(y,bob),0n);
    const start = await snapshot();

    // Any one holder can leave while every other wallet remains closed.
    // In particular the worker and stranger do not need Alice's exit.
    for(const i of [1,2,0]) {
      const name = "exit"+i;
      record(name,await tx(holders[i],router,packets[name]));
      await refuse(holders[i],router,packets[name]);
      assert.equal(await bal(series,holders[i]),amounts[i]);
      await refuse(holders[i],series,redeem(amounts[i]));
      await invariant(10n);
    }
    assert.equal(await bal(series,vault),0n);
    await advance(due-1);
    for(const who of holders) await refuse(who,series,redeem(1));
    if(assigned) await refuse(issuer,prior,redeem(6));
    if(separate) {
      record("separateCollection",await checkPaid(issuer,prior,redeem(6),6n));
      assert.equal(await native(prior),0n);
    }
    if (Number((await block()).timestamp)<due) await advance(due);
    if(mode==="withheld") await refuse(bob,prior,sell,"0x6");
    // Hold the wallet's gas budget fixed. Check actual transactions on
    // isolated forks, including that a failed collection leaves the claim.
    let capped = 0;
    const limits = [];
    for(const i of [0,1,2]) {
      limits.push(await threshold(holders[i],redeem(amounts[i])));
      const saved = await snapshot();
      const r = await transact(redeem(amounts[i]),"0x0",series,holders[i],
        limits[i]>gasCap?"0x0":"0x1",{gas:"0x"+gasCap.toString(16)});
      if(r.status==="0x1") capped++;
      assert.equal(await bal(series,holders[i]),r.status==="0x0"?amounts[i]:0n);
      await invariant(r.status==="0x0"?10n:10n-amounts[i]);
      await restore(saved);
    }
    const firstGas = [];
    for(const order of orders) {
      const atNoon = await snapshot();
      let left = 10n;
      for(const i of order) {
        const who = holders[i], n = amounts[i];
        await refuse(who,series,redeem(n+1n));
        const r = await checkPaid(who,series,redeem(n),n);
        if(left===10n) firstGas[i] = Number(BigInt(r.gasUsed));
        record(assigned && left===10n?"collectWithPrior":"collect",r);
        await refuse(who,series,redeem(n));
        assert.equal(await bal(series,who),0n);
        left -= n;
        await invariant(left);
      }
      assert.equal(await native(prior),0n);
      await restore(atNoon);
    }
    // Keep the notes in the pool through maturity on a separate fork.
    await restore(start);
    await advance(due);
    for(const i of [2,1,0]) {
      await tx(holders[i],router,packets["exit"+i]);
      const r = await checkPaid(holders[i],series,redeem(amounts[i]),amounts[i]);
      if (denominations) record("burn"+i,r);
    }
    await invariant(0n);
    const result = {mode,locked,firstGas,limits,capped,redemptionOrders:orders.length,lateExits:3};
    results.push(result);
    console.log(JSON.stringify(result));
  };
  if(denominations) {
    await restore(beforeSale);
    record("protectedBuy",await tx(alice,series,protectedBuy));
    assert.equal(await call(series,"requireDirect()"),1n);
    const {routeDenominations} = await import("./noon-denominations.mjs");
    const report = await routeDenominations({
      scope:word(await call(vault,"poolScope()")),vault,router,series,due,salt,alice,
      users,wallet,holders,named:[worker,stranger],prove,sendSplit,snapshot,restore,
      costs,proofStats,packets,
      exercise:async()=>{ await test("protected"); return results.at(-1); },
      linked:async names=>{
        const start = await snapshot();
        for (const name of names) await tx(relay,router,packets[name]);
        const balances = [Number(await bal(series,worker)),Number(await bal(series,stranger))];
        await restore(start);
        return balances;
      }
    });
    console.log(JSON.stringify({noon:true,denominations:report}));
    return;
  }
  if(process.env.NOON_TOGETHER==="1") {
    await restore(beforeSale);
    record("protectedBuy",await tx(alice,series,protectedBuy));
    assert.equal(await call(series,"requireDirect()"),1n);
    const {compare} = await import("./noon-together.mjs");
    const comparison = await compare({
      scope:word(await call(vault,"poolScope()")),vault,router,series,due,salt,users,wallet,alice,
      prove,sendSplit,snapshot,restore,costs,proofStats,exits,
      exercise:async()=>{ await test("protected"); return results.at(-1); },
      rejected:name=>refuse(relay,router,packets[name]),
    });
    console.log(JSON.stringify({noon:true,comparison}));
    return;
  }
  const afterSale = await snapshot();
  const salePin = (await block()).hash;
  await prove("first",0,{salt,next:await descriptor(users[1]),send:3n});
  await sendSplit("first");
  await prove("second",1,{next:await descriptor(users[2]),send:1n});
  await sendSplit("second");
  const current = (await block()).hash;
  await assert.rejects(()=>wallet(users[1],page=>page.evaluate(spend,
    {vault,router,assetId:word(series),pin:salePin,destination:worker})),/Unexpected settlement checkpoint/);
  assert.equal((await block()).hash,current);
  await exits();
  for(const mode of ["absent","withheld","separate","assignedAfter","extended"]) {
    const base = await snapshot();
    await test(mode);
    await restore(base);
  }
  await restore(afterSale);
  await test("assignedBefore",false);
  // Same pool address and note commitments on this fork, different sale
  // terms. The transfer proof itself does not certify the external terms.
  await restore(beforeSale);
  record("protectedBuy",await tx(alice,series,protectedBuy));
  await refuse(alice,series,buy);
  await sendSplit("first");
  await sendSplit("second");
  await test("protected");
  for(const mode of ["extended","protected"]) {
    const r = results.find(x=>x.mode===mode);
    assert.deepEqual(r.firstGas,results[0].firstGas);
    assert.deepEqual(r.limits,results[0].limits);
  }
  for(const r of results) assert.equal(r.capped,r.mode.startsWith("assigned")?0:3);
  console.log(JSON.stringify({noon:true,gasCap,results,proofStats,gas:costs}));
}
