// Two real, independently generated browser proofs on local Osaka Anvil.
// Recovery uses test identities, incoming invoices and local change records.
import assert from "node:assert/strict";
import { randomBytes } from "node:crypto";
import { execFileSync } from "node:child_process";
import { fileURLToPath } from "node:url";

const field = (leg, i) => leg.statement.slice(i * 64, (i + 1) * 64);
const gas = receipt => Number(BigInt(receipt.gasUsed));
const totals = entries => ({
  transactions: entries.reduce((a, b) => a + b.transactions, 0),
  bytes: entries.reduce((a, b) => a + b.bytes, 0),
  gas: entries.reduce((a, b) => a + b.gas, 0),
  peak: Math.max(...entries.map(x => x.peak)),
});

// The first output pays the opposite invoice. The maker retains the private
// spend and a separate copy of its own incoming invoice in its browser.
async function prepare({ side, deposit, changeSalt, pays, receives, expiry, address }) {
  const { readEvmSnapshot } = await import("/src/evm-snapshot.ts");
  const { bytesToHex, hexToBytes, randomBytes } = await import("/src/encoding.ts");
  const { vault, ownerRoot } = window.fixture;
  const asset = hexToBytes(pays.asset, 32);
  const note = (amount, salt = randomBytes(24)) => ({ ownerRoot, amount, salt });
  const funded = note(deposit.amount, hexToBytes(deposit.salt, 24));
  const invoice = await vault.evmCommitment(asset, funded);
  const s = await readEvmSnapshot({ request: window.snapshotRpc }, vault, address, 0n, { invoice });
  if (s.state !== "verified") throw new Error("Missing deposit.");
  const spend = {
    asset, poolScope: s.poolScope, root: s.root, memoHash: new Uint8Array(32),
    inputs: [{ index: s.indices[0], path: s.paths[0], note: funded },
      { index: 0, path: s.paths[1], note: note(0n), dummy: true }],
    outputs: [{ amount: pays.amount, ownerRoot: hexToBytes(pays.owner, 32), salt: hexToBytes(pays.salt, 24) },
      note(deposit.amount - pays.amount, hexToBytes(changeSalt, 24)), note(0n)],
    recipient: new Uint8Array(20), withdrawal: 0n,
  };
  const receive = { asset: hexToBytes(receives.asset, 32), note: note(receives.amount, hexToBytes(receives.salt, 24)) };
  window.fixture.plan = { side, expiry, spend, receive };
  const { evmQuoteCapsule } = await import("/src/evm-rfq.ts");
  return bytesToHex(evmQuoteCapsule(await vault.previewEvm(spend)));
}

async function proveLeg({ previews, memo, schedule, now, direct }) {
  const { approveEvmQuote, evmQuoteCapsule, evmQuoteMemo } = await import("/src/evm-rfq.ts");
  const { bytesToHex, hexToBytes } = await import("/src/encoding.ts");
  const { vault, plan } = window.fixture;
  const legs = previews.map(x => hexToBytes(x, 64));
  const agreed = hexToBytes(memo, 32);
  // Rehash each bad proposal so the wallet has to check the terms.
  const refuse = async (pair, time, expected) => {
    try { await approveEvmQuote(vault, plan, pair, evmQuoteMemo(plan.expiry, pair), time); }
    catch (err) { if (expected.test(err.message)) return; throw err; }
    throw new Error("Wallet accepted changed terms.");
  };
  const other = 1 - plan.side;
  const wrongPayout = legs.map(v => v.slice());
  wrongPayout[other][32] ^= 1;
  await refuse(wrongPayout, now, /payout differs/);
  const wrongLocal = legs.map(v => v.slice());
  wrongLocal[plan.side][0] ^= 1;
  await refuse(wrongLocal, now, /changed this wallet/);
  await refuse([legs[1], legs[0]], now, /payout differs/);
  await refuse(legs, plan.expiry + 1n, /expired/);
  const input = await approveEvmQuote(vault, plan, legs, agreed, now);
  const began=performance.now();
  const { statement, digest, proofBytes } = direct ? await vault.proveEvmDirect(input) : await vault.proveEvm(input, schedule, true);
  if (bytesToHex(evmQuoteCapsule(statement)) !== previews[plan.side] ||
      bytesToHex(statement.subarray(320)) !== bytesToHex(agreed)) {
    throw new Error("Proved leg differs from approved quote.");
  }
  return { proofMs:performance.now()-began, statement: bytesToHex(statement), digest: "0x" + bytesToHex(digest), proof: bytesToHex(proofBytes) };
}

async function withdraw({ address, invoice, destination, schedule, direct }) {
  const { readEvmSnapshot } = await import("/src/evm-snapshot.ts");
  const { bytesToHex, hexToBytes, randomBytes } = await import("/src/encoding.ts");
  const { vault, ownerRoot } = window.fixture;
  let note, asset;
  if (invoice.sealed) {
    const notes = await vault.discoverEvmNotes(hexToBytes(invoice.scope,32),hexToBytes(invoice.sealed,6386));
    note = notes.find(x=>x.slot===0 && bytesToHex(x.commitment)===invoice.expected);
    if(!note || note.amount<=0n || bytesToHex(note.ownerRoot)!==bytesToHex(ownerRoot))
      throw Error("Wrong recovery record");
    asset = note.asset;
  } else {
    asset = hexToBytes(invoice.asset, 32);
    note = { ownerRoot, amount: invoice.amount, salt: hexToBytes(invoice.salt, 24) };
  }
  const commitment = await vault.evmCommitment(asset, note);
  if(invoice.sealed && bytesToHex(commitment)!==invoice.expected) throw Error("Wrong recovered commitment");
  const s = await readEvmSnapshot({ request: window.snapshotRpc }, vault, address, 0n, { invoice: commitment });
  if (s.state !== "verified") throw new Error("Invoice was not published.");
  if (invoice.sealed && bytesToHex(s.poolScope)!==invoice.scope) throw Error("Wrong recovery scope");
  const empty = () => ({ ownerRoot, amount: 0n, salt: randomBytes(24) });
  const absent = () => ({ ownerRoot:new Uint8Array(32), amount:0n, salt:new Uint8Array(24) });
  const { evmMemoHash } = await import("/src/evm-discovery.ts");
  const began=performance.now();
  const input = {
    asset, poolScope: s.poolScope, root: s.root,
    inputs: [{ index: s.indices[0], path: s.paths[0], note },
      { index: 0, path: s.paths[1], note: empty(), dummy: true }],
    outputs: direct ? [absent(),absent(),absent()] : [empty(), empty(), empty()], withdrawal: note.amount, recipient: hexToBytes(destination, 20),
    memoHash: direct ? evmMemoHash(new Uint8Array()) : new Uint8Array(32),
  };
  const { statement, digest, proofBytes } = direct ? await vault.proveEvmDirect(input) : await vault.proveEvm(input, schedule, true);
  return { proofMs:performance.now()-began, statement: bytesToHex(statement), digest: "0x" + bytesToHex(digest), proof: bytesToHex(proofBytes),
    received: bytesToHex(commitment), index: s.indices[0] };
}

export async function runQuote({ rpc, transact, sig, word, tail, rows, reopen, tier, schedule, vault }) {
  const direct = !!rows.quoteS03;
  const [relay, alice, bob] = await rpc("eth_accounts");
  assert.equal(new Set([relay, alice, bob]).size, 3);
  const script = fileURLToPath(new URL("../../scripts/p3_native_jaune.py", import.meta.url));
  const [code,runtime] = JSON.parse(execFileSync("python3",["-B",script,"--quote-token"],
    {encoding:"utf8",stdio:["ignore","pipe","inherit"]}));
  const issuance = await transact(code,"0x0");
  const token = issuance.contractAddress;
  assert.equal(await rpc("eth_getCode",token,"latest"),runtime);
  const wallets = [await reopen(17), await reopen(23)];
  assert.notEqual(wallets[0].owner, wallets[1].owner);
  const salt = wallet => wallet.page.evaluate(async () => {
    const { bytesToHex, randomBytes } = await import("/src/encoding.ts");
    return bytesToHex(randomBytes(24));
  });
  const accounts = [alice, bob];
  // ETH holder buys 250 Q for 100 wei. The two deposits also cover change.
  const deposits = [
    { asset: word(0), amount: 125n, salt: await salt(wallets[0]) },
    { asset: word(token), amount: 300n, salt: await salt(wallets[1]) },
  ];
  const invoices = [
    { asset: word(token), amount: 250n, owner: wallets[0].owner, salt: direct ? undefined : await salt(wallets[0]) },
    { asset: word(0), amount: 100n, owner: wallets[1].owner, salt: direct ? undefined : await salt(wallets[1]) },
  ];
  // Retain each wallet's own change opening separately from the negotiation.
  const changes = [];
  for (const i of [0, 1]) changes.push({
    asset: deposits[i].asset, owner: wallets[i].owner, salt: direct ? undefined : await salt(wallets[i]),
    amount: deposits[i].amount - invoices[1-i].amount,
  });
  const balance = async (asset, account) => BigInt(asset === word(0)
    ? await rpc("eth_getBalance", account, "latest")
    : await rpc("eth_call", { to: token, data: sig("balanceOf(address)") + word(account) }, "latest"));
  const receipt = async (data, to, from, value = 0n) => transact(data, "0x" + value.toString(16), to, from);
  const m = deposits[1].amount;
  const prep = [
    await receipt(sig("mint(address,uint256)") + word(bob) + word(m), token, relay),
    await receipt(sig("approve(address,uint256)") + word(vault) + word(m), token, bob),
  ];
  const destination = i => wallets[i].owner + word(0) + deposits[i].salt.padEnd(64, "0");
  const funding = [
    await receipt(sig("depositEth(bytes32,bytes32,bytes24)") + destination(0), vault, alice, deposits[0].amount),
    await receipt(sig("depositErc20AndCommit(address,uint128,bytes32,bytes32,bytes24)")
      + word(token) + word(m) + destination(1), vault, bob),
  ];
  for (const d of deposits) assert.equal(await balance(d.asset, vault), d.amount);
  const remaining = await rpc("eth_call",{to:token,
    data:sig("allowance(address,address)")+word(bob)+word(vault)},"latest");
  assert.equal(BigInt(remaining),0n);
  assert.equal(await balance(word(token),bob),0n);
  const clock = async () => BigInt((await rpc("eth_getBlockByNumber", "latest", false)).timestamp);
  const expiry = await clock() + 3600n;
  const previews = [];
  if (direct) {
    const {issue,accept} = await import("./p3-rfq.mjs");
    const secret = randomBytes(32), session = randomBytes(32).toString("hex");
    const frames = [];
    try {
      for (const side of [0,1]) {
        frames.push(await wallets[side].page.evaluate(issue, {side,secret:[...secret],session,expiry,
          owners:wallets.map(w=>w.owner), address:vault, receive:invoices[side], deposit:deposits[side]}));
      }
    } finally { secret.fill(0); }
    assert.deepEqual(frames.map(x=>x.length/2),[52,52]);
    for (const side of [0,1]) {
      const result = await wallets[side].page.evaluate(accept, {frame:frames[1-side],amount:invoices[1-side].amount});
      Object.assign(invoices[side],result.incoming);
      Object.assign(changes[side],result.change);
      previews.push(result.preview);
    }
    const browserStats = [];
    for (const { page } of wallets) browserStats.push(await page.evaluate(() => window.fixture.vault.prover.mode));
    const sizes = invoices.map((note,i)=>(note.sealed.length+changes[i].sealed.length)/2);
    assert.deepEqual(sizes,[12772,12772]);
    console.log(JSON.stringify({quoteS03:true,invoiceFrameBytes:frames[0].length/2,invoiceRefusals:18,
      encryptedRecoveryBytesPerWallet:sizes[0],profile:rows.vk,browserStats}));
  } else for (let i = 0; i < 2; i++) {
    previews.push(await wallets[i].page.evaluate(prepare, {
      side: i, deposit: deposits[i], changeSalt: changes[i].salt,
      pays: invoices[1-i], receives: invoices[i], expiry, address: vault,
    }));
  }
  assert.deepEqual(previews.map(p => p.length / 2), [64, 64]);
  const memo = await rows.quote(expiry, ...previews);
  const legs = [];
  for (let i = 0; i < 2; i++) {
    const leg = await wallets[i].page.evaluate(proveLeg, { previews, memo, schedule, direct, now: await clock() });
    assert.equal("0x" + field(leg, 10), memo);
    legs.push(leg);
  }
  assert.equal(await rows.quote(expiry, ...legs), memo);
  // Competing direct spend for the stale-quote branch only.
  const rival = await wallets[1].page.evaluate(withdraw, {
    address: vault, invoice: deposits[1], destination: bob, schedule, direct,
  });
  assert.equal(field(rival, 2), field(legs[1], 2));
  for (const { page } of wallets) await page.context().close();
  console.log(JSON.stringify({ tier, quoteProofBytes: legs.map(l => l.proof.length / 2),
    competingProofBytes: rival.proof.length / 2, tokenCreationGas: gas(issuance), setupGas: prep.map(gas), fundingGas: funding.map(gas) }));

  const latest = data => rpc("eth_call", {to:vault, data}, "latest");
  const nfs = legs.flatMap(l => [field(l, 2), field(l, 3)]);
  const snapshot = async () => ({
    root: await latest(sig("currentRoot()")),
    count: Number(BigInt(await latest(sig("committedLeafCount()")))),
    next: Number(BigInt(await latest(sig("nextLeafIndex()")))),
    spent: await Promise.all(nfs.map(async nf => Boolean(BigInt(await latest(sig("nullifiers(bytes32)") + nf))))),
    held: await Promise.all(deposits.map(d => balance(d.asset, vault))),
  });
  const initial = await snapshot();
  assert.equal(initial.count, 2);
  assert.equal(initial.next, 2);
  assert.deepEqual(initial.spent, [false,false,false,false]);
  const action = rows.pairCall(expiry, ...legs);
  const refuse = async data => assert.rejects(
    () => rpc("eth_call", { to:rows.verifier, data }, "latest"), /revert/i);
  const ready = () => Promise.all(legs.map(rows.ready));
  const stages = [];
  if (rows.stageGroup) {
    stages.push(await rows.stageGroup(legs));
    assert.deepEqual(await snapshot(),initial);
    assert.deepEqual(await ready(),[false,false]);
  }
  // Each folded direct proof fits one call. Keep a checkpoint before
  // either proof to exercise both possible last signers and stale legs.
  const unstaged = rows.settleLast ? await rpc("evm_snapshot") : null;
  const stageSide = i => rows.stageLeg(vault,legs[i],expiry,legs,i);
  for (let i=0; i<2; i++) {
    await refuse(action);
    stages.push(await stageSide(i));
    assert.deepEqual(await snapshot(), initial);
  }
  assert.deepEqual(await ready(), [true,true]);
  await refuse(rows.pairCall(expiry, legs[1], legs[0]));
  await refuse(rows.pairCall(expiry + 1n, ...legs));
  await refuse(rows.pairCall(expiry, legs[0], rival.statement.slice(0, 640) + memo.slice(2)));
  await refuse(rows.pairCall(expiry, legs[0], legs[0]));
  const clear = rows.clearCall(expiry, ...legs);
  await refuse(clear);

  // Branches share the exact two staged proofs. Anvil rollback isolates
  // negative controls; no reverted branch is part of the successful bill.
  const branch = async run => {
    const checkpoint = await rpc("evm_snapshot");
    try { await run(); } finally { assert.equal(await rpc("evm_revert", checkpoint), true); }
    assert.deepEqual(await snapshot(), initial);
    assert.deepEqual(await ready(), [true,true]);
  };
  const failPair = async () => {
    const before = await snapshot();
    const r = await transact(action, "0x0", rows.verifier, relay, "0x0");
    assert.equal(r.logs.length, 0);
    assert.deepEqual(await snapshot(), before);
    assert.deepEqual(await ready(), [true,true]);
    return gas(r);
  };
  let expiredGas, staleGas, oneReadyCleanup, rivalGas;
  const cleanupGas=[];
  await branch(async () => {
    await rpc("evm_setNextBlockTimestamp", Number(expiry+1n));
    expiredGas = await failPair();
    assert.ok(await clock() > expiry);
    // An expired cleanup is idempotent. Neither attempt can change vault state.
    for (const caller of [bob, relay]) {
      cleanupGas.push(gas(await receipt(clear, rows.verifier, caller)));
      assert.deepEqual(await ready(), [false,false]);
      assert.deepEqual(await snapshot(), initial);
    }
  });
  await branch(async () => {
    rivalGas=(await rows.spend(vault, rival)).gas;
    const afterRival = await snapshot();
    assert.deepEqual(afterRival.spent, [false,false,true,false]);
    assert.deepEqual(afterRival.held, [deposits[0].amount,0n]);
    staleGas = await failPair();
  });

  let settlement;
  if (rows.settleLast) {
    const standalone = await rows.settlePair(expiry,...legs);
    const reference = await snapshot();
    assert.deepEqual(reference.spent,[true,true,true,true]);
    const separate=totals([...stages,standalone]);
    assert.equal(await rpc("evm_revert",unstaged),true);
    assert.deepEqual(await snapshot(),initial);
    assert.deepEqual(await ready(),[false,false]);
    await refuse(rows.lastCall(expiry,legs,0));
    const unstarted = await rpc("evm_snapshot");
    const firstRight=await stageSide(1);
    // The staged side can still withdraw independently. A live proof
    // for the other side must then fail before the expensive verifier.
    const stagedRace=await rpc("evm_snapshot");
    await rows.spend(vault,rival);
    const afterSpent=await snapshot();
    const oldLeg=await transact(rows.lastCall(expiry,legs,0),"0x0",rows.verifier,relay,"0x0");
    assert.equal(oldLeg.logs.length,0);
    assert.deepEqual(await snapshot(),afterSpent);
    assert.deepEqual(await ready(),[false,true]);
    assert.equal(await rpc("evm_revert",stagedRace),true);
    const lastLeft=await rows.settleLast(expiry,legs,0);
    assert.equal(gas(oldLeg),lastLeft.wire[0].floor);
    assert.deepEqual(await snapshot(),reference);
    assert.equal(await rpc("evm_revert",unstarted),true);
    assert.deepEqual(await snapshot(),initial);
    stages.length=0;
    stages.push(await stageSide(0));
    assert.deepEqual(await snapshot(),initial);
    assert.deepEqual(await ready(),[true,false]);
    const lone=await rpc("evm_snapshot");
    const late = rows.lastCall(expiry,legs,1);
    await rpc("evm_setNextBlockTimestamp", Number(expiry+1n));
    const dead = await transact(late,"0x0",rows.verifier,relay,"0x0");
    assert.equal(dead.logs.length,0);
    assert.deepEqual(await snapshot(),initial);
    oneReadyCleanup=gas(await receipt(clear,rows.verifier,bob));
    await refuse(rows.stageCall(expiry,legs,0));
    assert.deepEqual(await ready(),[false,false]);
    assert.equal(await rpc("evm_revert",lone),true);
    // Spend the last leg's input before submission. The other side's
    // approval stays intact and neither leg can be partially applied.
    const race=await rpc("evm_snapshot");
    await rows.spend(vault,rival);
    const competed=await snapshot();
    const stale=await transact(late,"0x0",rows.verifier,relay,"0x0");
    assert.equal(stale.logs.length,0);
    assert.deepEqual(await snapshot(),competed);
    assert.deepEqual(await ready(),[true,false]);
    assert.equal(await rpc("evm_revert",race),true);
    if(direct) await rpc("evm_setNextBlockTimestamp", Number(expiry));
    settlement=await rows.settleLast(expiry,legs,1);
    if(direct) assert.equal(await clock(),expiry);
    assert.equal(gas(stale),settlement.wire[0].floor);
    assert.equal(gas(dead),settlement.wire[0].floor);
    assert.deepEqual(await snapshot(),reference);
    console.log(JSON.stringify({tier,separate,reverseOrder:totals([firstRight,lastLeft]),
      combinedExpired:gas(dead),combinedStale:gas(stale),stagedStale:gas(oldLeg),
      reverseWire:[firstRight.wire[0],lastLeft.wire[0]],
      ...(direct ? {settledAtDeadline:true,cleanupGas,oneReadyCleanup,rivalGas} : {})}));
  } else {
    settlement=await rows.settlePair(expiry,...legs);
  }
  const after = await snapshot();
  assert.deepEqual(after.spent, [true,true,true,true]);
  assert.deepEqual(after.held, initial.held);
  assert.equal(after.count, 8);
  assert.equal(after.next, after.count);
  assert.notEqual(after.root, initial.root);
  await refuse(action);
  assert.deepEqual(await snapshot(), after);
  const trade = totals([...stages, settlement]);
  console.log(JSON.stringify({ tier, atomicQuote:true, stages, settlement, trade, expiredGas, staleGas }));

  const redeem = async (i, invoice, leg, slot) => {
    const wallet = await reopen(i ? 23 : 17);
    assert.equal(wallet.owner, invoice.owner);
    const account = accounts[i];
    // The wallet receives no plaintext opening, amount, asset or position.
    const args = {address:vault,destination:account,schedule,direct};
    const record = direct ? {sealed:invoice.sealed,scope:invoice.scope,expected:field(legs[leg],4+slot)} : invoice;
    if (direct) {
      const refuseRecord = bad => assert.rejects(
        () => wallet.page.evaluate(withdraw,{...args,invoice:bad}), /Wrong recovery record|Invalid EVM memo/);
      await refuseRecord({...record,sealed:invoices[1-i].sealed});
      await refuseRecord({...record,expected:word(0)});
      await refuseRecord({...record,scope:word(0)});
    }
    const proof = await wallet.page.evaluate(withdraw, { ...args, invoice:record });
    await wallet.page.context().close();
    assert.equal(proof.received, field(legs[leg], 4+slot));
    assert.equal(proof.index, 2 + leg * 3 + slot);
    const before = await balance(invoice.asset, account);
    const held = await balance(invoice.asset, vault);
    const result = await rows.spend(vault, proof);
    assert.equal(await balance(invoice.asset, account) - before, invoice.amount);
    assert.equal(held - await balance(invoice.asset, vault), invoice.amount);
    return result;
  };
  const exits = [];
  for (const i of [0, 1]) {
    exits.push(await redeem(i, invoices[i], 1-i, 0));
    assert.equal(await balance(invoices[i].asset, vault), changes[1-i].amount);
  }
  const throughBothExits = totals([...stages, settlement, ...exits]);
  console.log(JSON.stringify({ tier, reopened:true, atomicQuote:true, paidWei:Number(invoices[1].amount),
    paidTokenUnits:Number(invoices[0].amount), trade, exits, throughBothExits }));

  const changeExits = [];
  for (const i of [0, 1]) {
    changeExits.push(await redeem(i, changes[i], i, 1));
    assert.equal(await balance(changes[i].asset, vault), 0n);
  }
  const throughAllExits = totals([...stages, settlement, ...exits, ...changeExits]);
  const finalState=await snapshot();
  assert.deepEqual(finalState.held,[0n,0n]);
  if (direct) {
    assert.equal(finalState.count,after.count);
    assert.equal(finalState.next,after.next);
    assert.equal(finalState.root,after.root);
  }
  console.log(JSON.stringify({ tier, changeExits, throughAllExits, emptyReserves:true,
    ...(direct ? {recoveryRefusals:12, sealedOnly:true, noExitAppend:true} : {}) }));
}
