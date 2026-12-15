// Exercise the actual Cipherclerk bridge against an in-process transport.
// No daemon, browser credentials, live RPC or network requests.
import assert from "node:assert/strict";
import { createServer } from "vite";

const server = await createServer({ server: { middlewareMode: true, hmr: false } });
const originalFetch = globalThis.fetch;
try {
  const { DreggFiApi } = await server.ssrLoadModule("/src/api.ts");
  const { installCipherclerkBridge } = await server.ssrLoadModule("/src/cipherclerk.ts");
  globalThis.window = { setTimeout, clearTimeout };
  const api = new DreggFiApi("http://fixture.invalid");
  const absent = () => undefined;
  const { bridge } = installCipherclerkBridge({
    api, getVault: absent, getDescriptor: absent, getProver: absent, getNetwork: absent, lockVault: absent,
  });
  assert.equal(window.cipherclerk, bridge);
  assert.equal(bridge.capabilities().locked, true);
  assert.ok(bridge.capabilities().routes.includes("inference_status"));
  assert.ok(!bridge.capabilities().routes.includes("payword"));

  const token = "a9".repeat(32);
  const receipt = { http_status: 409, body: { error: "already claimed" } };
  const requests = [];
  const cohort = { format: "DRGWIBE1", mpk_hash: "ab".repeat(32), threshold: 2 };
  let status = { wibe_cohort: cohort, recent_txs: [] };
  globalThis.fetch = async (url, { method, body }) => {
    assert.equal(new URL(url).origin, api.baseUrl);
    const path = new URL(url).pathname;
    requests.push([method, path, body && JSON.parse(body)]);
    if (path === `/v1/receipt/${token}`) return Response.json(receipt);
    if (path === "/v1/status") return Response.json(status);
    if (path === "/v1/inference/status") return Response.json({ phase: "offline" });
    if (path === "/v1/wibe/claim") return Response.json({ action: JSON.parse(body).action });
    throw new Error("Unrecognized fixture route");
  };

  for (const wrong of ["", "a".repeat(63), "../status", token + "?token", [token]]) {
    await assert.rejects(bridge.pickupReceipt(wrong), /receipt token/);
  }
  assert.deepEqual(await bridge.pickupReceipt(token), receipt);
  assert.deepEqual(await bridge.inferenceStatus(), { phase: "offline" });
  assert.deepEqual(await bridge.wibe.cohort(), cohort);
  status = {};
  await assert.rejects(bridge.wibe.cohort(), /cohort metadata/);
  status = { wibe_cohort: { format: "unknown" } };
  await assert.rejects(bridge.wibe.cohort(), /cohort metadata/);
  const request = Object.freeze({ escrow_id: "fixture", proof: "opaque" });
  const extract = { ...request, action: "extract_blinded_shares" };
  const sweep = { ...request, action: "sweep_and_graduate" };
  assert.deepEqual(await bridge.wibe.claim(extract), { action: extract.action });
  assert.deepEqual(await bridge.wibe.sweepAndGraduate(request), { action: sweep.action });
  await assert.rejects(bridge.wibe.sweepAndGraduate(extract), /Conflicting/);
  assert.deepEqual(requests, [
    ["GET", `/v1/receipt/${token}`, undefined],
    ["GET", "/v1/inference/status", undefined],
    ...Array(3).fill(["GET", "/v1/status", undefined]),
    ["POST", "/v1/wibe/claim", extract],
    ["POST", "/v1/wibe/claim", sweep],
  ]);
  console.log("Cipherclerk receipt pickup, inference status and WIBE cohort, extraction and sweep checks passed.");
} finally {
  globalThis.fetch = originalFetch;
  delete globalThis.window;
  await server.close();
}
