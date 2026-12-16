// Local control for ethereum-wallet-check.mjs. Replay the same browser packets
// against the separately deployed, independently pinned lazy S03 release.
import assert from "node:assert/strict";
import {keccak_256} from "@noble/hashes/sha3.js";

const topic = s => "0x" + Buffer.from(keccak_256(Buffer.from(s))).toString("hex");
const selector = s => topic(s).slice(0,10);
const root = topic("RootCommitted(uint64,bytes32,uint64)");
const leaf = topic("NoteInserted(uint32,bytes32)");
const spend = topic("ShieldedSpend(bytes32,bytes32,bytes32,uint128,address)");
const delivery = topic("Delivery(bytes32,bytes32,bytes)");
const events = (r, t) => r.logs.filter(l => l.topics[0] === t);

// In the immediate route the root event precedes Delivery. In the control
// it belongs to a later transaction. Only the publication timestamp varies.
function effects(receipts) {
  const logs = receipts.flatMap(r => r.logs);
  return {
    changes: logs.filter(l => l.topics[0] !== root).map(l => [l.address,l.topics,topic(l.data)]),
    publications: logs.filter(l => l.topics[0] === root).map(l => [l.address,l.topics]),
  };
}

export async function replayPublication({rpc, mined, manifest, steps}) {
  const {vault, verifier} = manifest;
  assert.equal(manifest.chainId,31337);
  assert.ok(!manifest.atomicPublication);
  assert.equal(await rpc("eth_chainId"),"0x7a69");
  assert.match(await rpc("web3_clientVersion"),/anvil/i);
  const view = (signature,args = "") => rpc("eth_call",{to:vault,data:selector(signature)+args},"latest");
  const send = async tx => mined(await rpc("eth_sendTransaction",{...tx,gas:"0x1000000"}));
  const rows = [];
  let fork, branch = 0;
  let state = {count:0n,liability:0n,root:await view("currentRoot()")};
  for (const step of steps) {
    if (step.branch === "start") {
      assert.ok(!fork);
      fork = {id:await rpc("evm_snapshot"),state};
      branch++;
      continue;
    }
    if (step.branch === "end") {
      assert.ok(fork);
      assert.equal(await rpc("evm_revert",fork.id),true);
      state = fork.state;
      fork = undefined;
      continue;
    }
    const {tx,receipt} = step;
    assert.equal(receipt.status,"0x1");
    assert.equal(tx.from,receipt.from);
    assert.equal(tx.to,receipt.to);
    const deposit = tx.to === vault;
    if (!deposit) assert.equal(tx.to,verifier);
    assert.equal(tx.data.slice(0,10),selector(deposit ?
      "depositEthAndCommit(bytes32,bytes32,bytes24)" : "spendDelivered(bytes,bytes,bytes)"));
    const inserts = events(receipt,leaf).length;
    assert.ok(deposit ? inserts === 1 : inserts === 0 || inserts === 3);
    assert.equal(events(receipt,root).length,Number(inserts > 0));
    assert.equal(events(receipt,delivery).length,Number(!deposit));
    const burns = events(receipt,spend);
    assert.equal(burns.length,Number(!deposit));
    const out = deposit ? 0n : BigInt(burns[0].data.slice(0,66));
    const lazy = await send(tx);
    const deferred = !deposit && inserts > 0;
    let publication;
    if (deferred) {
      assert.equal(events(lazy,root).length,0);
      assert.equal(await view("currentRoot()"),state.root);
      assert.equal(BigInt(await view("committedLeafCount()")),state.count);
      publication = await send({from:tx.from,to:vault,data:selector("commitRoot()")});
    }
    assert.deepEqual(effects(publication ? [lazy,publication] : [lazy]),effects([receipt]));
    state = {
      count:state.count + BigInt(inserts),
      liability:state.liability + BigInt(tx.value) - out,
      root:events(receipt,root)[0]?.topics[2] ?? state.root,
    };
    assert.equal(await view("currentRoot()"),state.root);
    assert.equal(BigInt(await view("committedLeafCount()")),state.count);
    assert.equal(BigInt(await view("nextLeafIndex()")),state.count);
    assert.equal(BigInt(await view("vaultLiability(bytes32)","00".repeat(32))),state.liability);
    assert.equal(BigInt(await rpc("eth_getBalance",vault,"latest")),state.liability);
    for (const nf of burns[0]?.topics.slice(1,3) ?? [])
      assert.equal(BigInt(await view("nullifiers(bytes32)",nf.slice(2))),1n);
    const action = deposit ? "deposit" : !inserts ? "exit" : out ? "partial" : "send";
    const atomic = Number(receipt.gasUsed), lazySpend = Number(lazy.gasUsed);
    const publish = Number(publication?.gasUsed ?? 0);
    rows.push({branch:fork ? branch : 0, action, bytes:(tx.data.length-2)/2,
      publicationBytes:deferred ? 4 : 0, atomic, lazySpend, publish, saved:lazySpend+publish-atomic});
  }
  assert.ok(!fork);
  assert.equal(state.liability,0n);
  const main = rows.filter(r => !r.branch);
  assert.ok(main.some(r => r.publish > 0));
  const sum = key => main.reduce((n,r) => n+r[key],0);
  const continuing = {atomic:sum("atomic"),lazy:sum("lazySpend")+sum("publish"),saved:sum("saved"),
    atomicCalls:main.length,lazyCalls:main.length+main.filter(r=>r.publish).length,
    atomicBytes:sum("bytes"),lazyBytes:sum("bytes")+sum("publicationBytes")};
  const summary = {continuing,rows};
  console.log("MATCHED "+JSON.stringify(summary));
  return summary;
}
