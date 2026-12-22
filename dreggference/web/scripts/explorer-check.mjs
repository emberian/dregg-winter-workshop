import assert from "node:assert/strict";
import { keccak_256 } from "@noble/hashes/sha3.js";
import { deployment as status } from "./pool5-fixture.mjs";
import { readFileSync } from "node:fs";
import { createServer } from "vite";
const file = (name) => readFileSync(new URL("../public/" + name, import.meta.url));
const data = JSON.parse(file("coreceipt-devnet.json"));
const s = await createServer({
  server: { middlewareMode: true, hmr: false },
  optimizeDeps: { noDiscovery: true },
});
try {
  const { SAMPLE, capturedCosts, inspect, pathRoot } = await s.ssrLoadModule("/src/coreceipt.ts");
  const { replay } = await s.ssrLoadModule("/src/replay-proof.ts");
  const { transaction: tx, pool, path, leaf } = data;
  const fill = inspect(tx, pool, SAMPLE);
  // The first wSOL delivery creates the destination vault token account.
  // A missing balance on an already existing account must still fail.
  const created = structuredClone(tx);
  created.meta.preTokenBalances = created.meta.preTokenBalances.filter(b => b.accountIndex !== 17);
  assert.throws(() => inspect(created, pool, SAMPLE));
  created.meta.preBalances[17] = 0;
  const dst = created.meta.postTokenBalances.find(b => b.accountIndex === 17);
  dst.uiTokenAmount.amount = String(fill.buy);
  assert.equal(inspect(created, pool, SAMPLE).buy, fill.buy);
  dst.uiTokenAmount.amount = String(fill.buy - 1n);
  assert.throws(() => inspect(created, pool, SAMPLE));
  dst.uiTokenAmount.amount = String(fill.buy);
  created.meta.postTokenBalances.push(structuredClone(dst));
  assert.throws(() => inspect(created, pool, SAMPLE));
  created.meta.postTokenBalances = created.meta.postTokenBalances.filter(b => b.accountIndex !== 17);
  assert.throws(() => inspect(created, pool, SAMPLE));
  const costs = JSON.parse(file("coreceipt-cost.json"));
  const captured = (history, archive, fee = tx.meta.fee) => capturedCosts(history, archive, fee);
  assert.equal(captured(data.history, costs), costs);
  assert.equal(captured(data.history.toReversed(), costs), undefined);
  assert.equal(captured(data.history, costs, tx.meta.fee + 1), undefined);
  for (const edit of [
    rows => rows.pop(),
    rows => rows[0].fee++,
    rows => rows[0].fee = -1,
    rows => rows[0].cu++,
    rows => rows.reverse(),
  ]) {
    const changed = structuredClone(costs);
    edit(changed.rows);
    assert.equal(captured(data.history, changed), undefined);
  }
  console.log("Matched ordered costs and rejected altered history, rows, fees and compute units.");

  // Synthetic unlinked route using the SDK swap1 layout. Keep the captured
  // statement and vault deltas. The SDK's linked MMR statement remains unsupported.
  function transferData(amount, decimals) {
    const bytes = Buffer.alloc(10);
    bytes[0] = 12;
    bytes.writeBigUInt64LE(amount, 1);
    bytes[9] = decimals;
    let n = BigInt("0x" + bytes.toString("hex")), out = "";
    while (n) {
      out = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz"[Number(n % 58n)] + out;
      n /= 58n;
    }
    return out;
  }
  const pair = structuredClone(tx);
  const { message } = pair.transaction;
  const token = "TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb";
  const [ ,begin,swap,end] = message.instructions;
  const programIdIndex = begin.accounts[12];
  const { writable, readonly } = pair.meta.loadedAddresses;
  const tokenIndex = programIdIndex - message.accountKeys.length - writable.length;
  assert.equal(readonly[tokenIndex], "TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA");
  readonly[tokenIndex] = token;
  message.instructions.splice(2, 1,
    {programIdIndex,accounts:[begin.accounts[11],begin.accounts[9],swap.accounts[4],0],
      data:transferData(fill.sold,fill.sellDecimals)},
    {programIdIndex,accounts:[swap.accounts[5],end.accounts[5],end.accounts[6],0],
      data:transferData(fill.buy,fill.buyDecimals)});
  const paired = inspect(pair, pool, SAMPLE);
  assert.equal(paired.exchange, token);
  for (const field of ["sold","buy","retained","released","minimum","expected"]) assert.equal(paired[field],fill[field]);
  for (const edit of [
    ix => ix[2].accounts[0] = 3,
    ix => ix[3].accounts[2] = 3,
    ix => ix[3].data = transferData(fill.buy-1n,fill.buyDecimals),
    ix => ix[4].accounts[3] = 2,
    ix => ix.splice(2,0,swap),
    ix => ix.splice(3,1),
  ]) {
    const changed = structuredClone(pair);
    edit(changed.transaction.message.instructions);
    assert.throws(() => inspect(changed, pool, SAMPLE));
  }
  // Keep the captured fill statement, but exercise the new verifier and
  // atomic op98 + 99/100 layout with an independently encoded funding receipt.
  const { deployment, fundingBinding, verifierId } = await s.ssrLoadModule("/src/pool5-deployment.ts");
  const { base58ToBytes } = await s.ssrLoadModule("/src/encoding.ts");
  const active = deployment(status);
  for (const edit of [{pool_id:"01".repeat(32)}, {pool_scope:"02".repeat(32)},
      {pool5_pda:fill.pool.address}, {dsig_verifier_program_id:fill.pool.verifier}]) {
    assert.throws(() => deployment({...status,...edit}));
  }
  assert.throws(() => inspect(tx,pool,SAMPLE,active));
  const repinned = deployment({...status, pool_id:Buffer.from(fill.pool.id).toString("hex"),
    pool_scope:Buffer.from(fill.pool.scope).toString("hex"),pool5_pda:fill.pool.address});
  const updated = structuredClone(pool);
  const accountBytes = Buffer.from(updated.value.data[0],"base64");
  accountBytes.set(base58ToBytes(verifierId()),72);
  updated.value.data[0] = accountBytes.toString("base64");
  const funded = structuredClone(tx);
  funded.meta.loadedAddresses.readonly[4] = verifierId();
  funded.meta.logMessages = funded.meta.logMessages.map(s => s.replace(fill.pool.verifier, verifierId()));
  const stageIndex = funded.meta.postBalances.length;
  funded.meta.loadedAddresses.readonly.push(status.pool5_pda);
  funded.meta.postBalances.push(0);
  funded.meta.preBalances.push(1000);
  const data98 = Buffer.alloc(266);
  data98[0] = 98;
  data98.fill(1,1,193);
  data98[65] = 2;
  data98.fill(9,233,265);
  function wire98() {
    let n98 = BigInt("0x" + data98.toString("hex")), wire = "";
    while (n98) {
      wire = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz"[Number(n98%58n)] + wire;
      n98 /= 58n;
    }
    return wire;
  }
  funded.transaction.message.instructions.splice(1,0,
    {programIdIndex:6,accounts:[0,stageIndex,7,8,9,10,0,22,18],data:wire98()});
  for (const row of funded.meta.innerInstructions) row.index++;
  funded.meta.innerInstructions.unshift({index:1,instructions:[{programIdIndex:22,accounts:[0,stageIndex],data:"8"}]});
  const binding = fundingBinding(repinned,base58ToBytes(fill.solver),data98.subarray(233,265));
  const words = Buffer.concat([data98.subarray(1,33),fill.pool.scope,data98.subarray(33,233),binding]);
  const encoded = Buffer.alloc(372);
  encoded.writeUInt16LE(37);
  for (let i=0;i<37;++i) {
    encoded.writeUInt16LE(i,2+10*i);
    encoded.writeBigUInt64LE(words.readBigUInt64LE(8*i),4+10*i);
  }
  const root98 = keccak_256(Buffer.concat([Buffer.of(1,0),keccak_256(encoded)]));
  const receipt98 = Buffer.from(fill.receipt,"hex");
  receipt98.set(accountBytes.subarray(104,136),8);
  receipt98.set(root98,40);
  const log98 = () => "Program return: "+verifierId()+" "+receipt98.toString("base64");
  funded.meta.logMessages.unshift(log98());
  assert.equal(inspect(funded,updated,SAMPLE,repinned).fundingRoot,Buffer.from(root98).toString("hex"));
  for (const index of [193,225,233,264,265]) {
    data98[index] ^= 1;
    funded.transaction.message.instructions[1].data = wire98();
    assert.throws(()=>inspect(funded,updated,SAMPLE,repinned),index===233 || index===264 ? /funding statement/ : /shielded spend/);
    data98[index] ^= 1;
  }
  funded.transaction.message.instructions[1].data = wire98();
  receipt98[41] ^= 1;
  funded.meta.logMessages[0] = log98();
  assert.throws(()=>inspect(funded,updated,SAMPLE,repinned),/funding statement/);
  funded.meta.logMessages.shift();
  assert.throws(()=>inspect(funded,updated,SAMPLE,repinned),/return count/);
  console.log("Checked PDA, scope, verifier, both receipt statements and missing or altered funding refusal.");
  assert.equal(fill.retained, 721000);
  assert.equal(fill.released, 1765383950);
  assert.equal(fill.marker, "AVcpHSU891BUub1x9Sd5ENb4majydxrMgrTtJjp1aZQ2");
  const prefunded = structuredClone(tx);
  prefunded.meta.preBalances[2] = 100;
  assert.equal(inspect(prefunded, pool, SAMPLE).retained, 720900);
  assert.equal(fill.sold, 15000000n);
  assert.equal(fill.minimum, 80000000n);
  assert.equal(fill.buy, 94965947n);
  assert.equal(fill.tier, 1);
  assert.equal(fill.pool.tier, 1);
  assert.equal(fill.rootFor(fill.buy), fill.expected);
  assert.notEqual(fill.rootFor(fill.buy - 1n), fill.expected);
  assert.equal(pathRoot(fill.proceeds, leaf, path), fill.pool.root);
  assert.throws(() => pathRoot(fill.proceeds, leaf + 1, path));
  assert.notEqual(pathRoot("00".repeat(32), leaf, path), fill.pool.root);
  for (const mutate of [
    (t) => (t.meta.postBalances[3] = 1),
    (t) => (t.meta.postBalances[2] = -1),
    (t) => (t.meta.preBalances[3] = Number.MAX_SAFE_INTEGER + 1),
    (t) => (t.meta.postTokenBalances.find((b) => b.accountIndex === 17).uiTokenAmount.amount = "194965946"),
    (t) => (t.meta.logMessages = []),
    (t) => (t.transaction.message.instructions[1].accounts[0] = 1),
    (t) => (t.transaction.message.instructions[3].accounts[3] = 2),
    (t) => (t.transaction.message.instructions[3].data = "6fEfeNAemqzoiZ"),
    (t) => (t.meta.err = {}),
  ]) {
    const edit = structuredClone(tx);
    mutate(edit);
    assert.throws(() => inspect(edit, pool, SAMPLE));
  }
  console.log(
    "Matched public statement, balances and inclusion. Rejected changed solver, lock, delivery, receipt, status and path.",
  );
  if (!process.argv.includes("--statement-only")) {
    const wasm = file("dregg_explorer.wasm"),
      vk = file("coreceipt-vk.bin"),
      proof = file("coreceipt-proof.bin");
    assert.equal(fill.proofBytes, proof.length);
    assert.equal(costs.rows.length, data.history.length);
    assert.equal(costs.rows.reduce((n, row) => n + row.fee, 0), 1860000);
    assert(costs.rows.slice(0, -1).every((row) => row.stage === fill.released));
    assert.equal(costs.rows.at(-1).stage, 0);
    assert.equal(costs.rows.at(-1).end, proof.length);
    const original = await replay(wasm, fill.receipt, vk, proof);
    assert.equal(original, 0);
    proof[proof.length - 17] ^= 1;
    assert.notEqual(await replay(wasm, fill.receipt, vk, proof), 0);
    proof[proof.length - 17] ^= 1;
    assert.notEqual(
      await replay(
        wasm,
        fill.receipt.slice(0, 80) + fill.rootFor(fill.buy - 1n) + fill.receipt.slice(144),
        vk,
        proof,
      ),
      0,
    );
    vk[80] ^= 1;
    assert.equal(await replay(wasm, fill.receipt, vk, proof), -3);
    console.log("Replayed Devnet proof and rejected changed proof, statement and verification key.");
  }
} finally {
  await s.close();
}
