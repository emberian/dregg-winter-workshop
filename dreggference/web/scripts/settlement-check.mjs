import assert from "node:assert/strict";
import { createServer } from "vite";
const server = await createServer({ server: { middlewareMode: true, hmr: false } });
try {
  const { swapOutcome, refreshAfterReceipt } = await server.ssrLoadModule("/src/settlement.ts");
  assert.deepEqual(swapOutcome({ settlement_route: "dark_cow_queued", order_id: "abc" }), { kind: "queued", id: "abc" });
  for (const route of ["atomic_flash_swap", "dark_cow_netted"]) {
    const r = { settlement_route: route, sold_amount: "100" };
    assert.equal(swapOutcome(r).kind, "unknown");
    assert.deepEqual(swapOutcome({ ...r, buy_delivered: "12" }), { kind: "filled", route, sold: "100", delivered: "12" });
  }
  for (const failAt of [0, 1]) {
    let calls = 0;
    const warnings = [];
    async function refresh() { if (calls++ === failAt) throw new Error("offline"); }
    await refreshAfterReceipt(refresh, refresh, e => warnings.push(e.message));
    assert.deepEqual(warnings, ["offline"]);
    assert.equal(calls, failAt + 1);
  }
  console.log("Swap routes and receipt refresh checks passed");
} finally { await server.close(); }
