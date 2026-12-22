import "./pool5-network.mjs";
import assert from "node:assert/strict";
import { createServer } from "vite";
const server = await createServer({ server: { middlewareMode: true, hmr: false } });
try {
  const { swapOutcome, refreshAfterReceipt, relayFailure } = await server.ssrLoadModule("/src/settlement.ts");
  // The relay keeps no order book: only an atomic fill is a filled swap.
  for (const route of ["dark_cow_queued", "dark_cow_netted"]) {
    assert.equal(swapOutcome({ settlement_route: route, order_id: "abc", sold_amount: "100", buy_delivered: "12" }).kind, "unknown");
  }
  for (const route of ["atomic_flash_swap"]) {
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
  const { DreggFiApi, ApiError, explorerTransactionUrl } = await server.ssrLoadModule("/src/api.ts");
  const api = new DreggFiApi("https://fixture.invalid");
  const signature = "3".repeat(88);
  const previousFetch = globalThis.fetch;
  globalThis.window = { setTimeout, clearTimeout };
  try {
    const cases = [
      [500, { tx_signature: signature, tx_status: "confirmed", mirror_status: "reconciliation_required" }, /reports confirmation/],
      [502, { tx_signature: signature, tx_status: "unknown" }, /Confirmation unknown/],
      [502, { tx_signature: signature }, /Confirmation unknown/],
      [500, { tx_signature: "bad/link", tx_status: "confirmed", mirror_status: "reconciliation_required" }, /fallback/],
      [400, {}, /fallback/],
    ];
    for (const [status, fields, expected] of cases) {
      let requests = 0;
      globalThis.fetch = async (url, options) => {
        requests++;
        assert.equal(url, "https://fixture.invalid/v1/relay/joinsplit");
        assert.equal(options.method, "POST");
        return Response.json({ error: "fixture", explorer_url: "https://fixture.invalid/", ...fields }, { status });
      };
      await assert.rejects(api.relayJoinSplit({}), error => {
        assert.ok(error instanceof ApiError);
        assert.equal(error.status, status);
        const result = relayFailure(error, "fallback");
        assert.equal(result.error, true);
        assert.match(result.title, expected);
        if (fields.tx_signature === signature) {
          assert.equal(result.signature, signature);
          assert.ok(result.output.includes(signature));
          assert.match(result.output, /Do not resend/);
          assert.equal(explorerTransactionUrl(result.signature), `https://explorer.solana.com/tx/${signature}?cluster=devnet`);
        } else {
          assert.equal(result.signature, undefined);
        }
        return true;
      });
      assert.equal(requests, 1);
    }
  } finally {
    globalThis.fetch = previousFetch;
    delete globalThis.window;
  }
  console.log("Swap routes, receipt refresh and JoinSplit error recovery passed");
} finally { await server.close(); }
