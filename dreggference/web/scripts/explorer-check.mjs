import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { createServer } from "vite";
const file = (name) => readFileSync(new URL("../public/" + name, import.meta.url));
const data = JSON.parse(file("coreceipt-devnet.json"));
const s = await createServer({
  server: { middlewareMode: true, hmr: false },
  optimizeDeps: { noDiscovery: true },
});
try {
  const { SAMPLE, inspect, pathRoot } = await s.ssrLoadModule("/src/coreceipt.ts");
  const { replay } = await s.ssrLoadModule("/src/replay-proof.ts");
  const { transaction: tx, pool, path, leaf } = data;
  const fill = inspect(tx, pool, SAMPLE);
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
    const costs = JSON.parse(file("coreceipt-cost.json"));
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
