// cd dreggference/web && node scripts/profile-check.mjs
// Local Wasm. Exercise the wallet default and an EVM comparison profile.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { createServer } from "vite";

const server = await createServer({ server: { middlewareMode: true, hmr: false } });
try {
  const { WALLET_PROOF_TIER, spendProofToJson } = await server.ssrLoadModule("/src/vault.ts");
  const { runProverBench, workloadLabel } = await server.ssrLoadModule("/src/prover-bench.ts");
  globalThis.document = { baseURI: "https://test.invalid/" };
  globalThis.fetch = async url => new Response(readFileSync(`public${url.pathname}`), { headers: { "Content-Type": "application/wasm" } });
  assert.equal(WALLET_PROOF_TIER, 2);
  for (const tier of [0, 3, 4, 5, 257]) {
    assert.throws(() => spendProofToJson({tier}, 12), /cannot be submitted/);
  }
  assert.throws(() => workloadLabel({kind: "joinsplit", tier: 257, depth: 12}), /Unknown Pool5/);
  for (const [tier, name] of [[WALLET_PROOF_TIER, "Standard128"], [5, "EvmJohnson106"]]) {
    const workload = {kind: "joinsplit", tier, depth: 12};
    const pending = runProverBench({workload, threads: 1, repetitions: 1});
    workload.tier = 1;
    const result = await pending;
    assert.equal(result.parameters.tier, tier);
    assert.equal(result.settled, false);
    assert.ok(result.workload.includes(name) && result.workload.includes("dummy inputs"));
    assert.ok(result.runs[0].proofBytes > 0);
    console.log(result.workload, result.runs[0].proofBytes);
  }
  const evm = await runProverBench({
    workload: {kind: "evm", schedule: "quarter", action: "transfer"}, threads: 1, repetitions: 1,
  });
  assert.equal(evm.parameters.schedule, "quarter");
  assert.match(evm.workload, /BinPcs Standard128/);
  assert.equal(evm.settled, false);
  assert.ok(evm.runs[0].proofBytes > 0);
  console.log(evm.workload, evm.runs[0].proofBytes);
} finally {
  await server.close();
}
