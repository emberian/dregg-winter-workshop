// Local WASM + actual API serializer. Only the daemon responses are simulated.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { createServer } from "vite";

const server = await createServer({ server: { middlewareMode: true, hmr: false } });
try {
  const { VaultWasm } = await server.ssrLoadModule("/src/vault.ts");
  const { bytesToHex } = await server.ssrLoadModule("/src/encoding.ts");
  const { DreggFiApi } = await server.ssrLoadModule("/src/api.ts");
  const { inferPayword, registerPayword } = await server.ssrLoadModule("/src/payword.ts");
  globalThis.document = { baseURI: "https://test.invalid/" };
  globalThis.fetch = async url => new Response(readFileSync(`public${url.pathname}`),
    { headers: { "Content-Type": "application/wasm" } });
  const vault = await VaultWasm.load({ threads: 1 });
  const word = n => new Uint8Array(32).fill(n);
  const { ownerRoot } = await vault.open(word(42));
  const config = {
    ownerRoot, scope: word(2), maxTicks: 4, unitPrice: 3n,
    note: { leafIndex: 5n, commitment: word(9), amount: 12n },
  };
  const model = "Devnet-Toy-Ternary-64x64";
  const api = new DreggFiApi("https://test.invalid");
  const calls = [];
  let mode = "mismatch";
  let opened;
  globalThis.window = globalThis;
  globalThis.fetch = async (url, init) => {
    const path = new URL(url).pathname;
    const body = JSON.parse(init.body);
    calls.push(path);
    assert.equal(init.method, "POST");
    assert.equal(body.ownerRoot5, bytesToHex(ownerRoot));
    assert.equal(body.allowance_id, bytesToHex(config.scope));
    assert.equal(body.chain_id, bytesToHex(config.scope));
    assert.equal(body.unit_price, "3");
    assert.equal(body.max_ticks, 4);
    assert.equal(body.funding_note_cm, bytesToHex(config.note.commitment));
    assert.equal(body.funding_leaf_index, "5");
    const { tab_id, allowance_id, funding_note_cm, funding_leaf_index, tick } = body;
    if (path === "/v1/payword/open") {
      assert.equal(body.tick_frame, undefined);
      assert.equal(body.prompt, undefined);
      opened = body;
      return Response.json({ opened: true, tab_id, allowance_id, model,
        funding_leaf_index: mode === "mismatch" ? "8" : funding_leaf_index });
    }
    assert.equal(path, "/v1/payword/inference");
    assert.equal(tab_id, opened.tab_id);
    assert.equal(body.pay_root, opened.pay_root);
    assert.equal(body.model, model);
    const frame = Buffer.from(body.tick_frame, "base64");
    assert.equal(frame.length, 108);
    assert.equal(frame.subarray(8, 40).toString("hex"), tab_id);
    assert.equal(frame.subarray(40, 72).toString("hex"), allowance_id);
    assert.equal(frame.readUInt32LE(72), tick);
    if (mode === "lost") throw new Error("Lost response");
    return Response.json({
      accrued_payout: String(3 * tick), tick, token_output: "toy", receipt_verified: true,
      receipt: { accrued_payout: mode === "wrongPrice" ? "999" : String(3 * tick), verified: true, model, tab_id, funding_note_cm, funding_leaf_index, tick: mode === "stale" ? 1 : tick },
    });
  };
  const active = () => {};
  const open = () => registerPayword(vault, api, config, active);
  const infer = (channel, terms = config) => inferPayword(vault, api, channel, terms, "Toy", active);
  await assert.rejects(registerPayword(vault, api, { ...config, unitPrice: 4n }, active), /budget/);
  await assert.rejects(registerPayword(vault, api, config, () => { throw new Error("locked"); }), /locked/);
  assert.equal(calls.length, 0);
  await assert.rejects(open(), /confirm/);
  assert.deepEqual(calls, ["/v1/payword/open"]);
  mode = "ok";
  const channel = await open();
  await assert.rejects(infer(channel, { ...config, scope: word(4) }), /changing/);
  assert.equal((await infer(channel)).tick, 1);
  assert.equal((await infer(channel)).tick, 2);
  mode = "lost";
  await assert.rejects(infer(channel), /Lost response/);
  await assert.rejects(infer(channel), /stopped/);
  assert.equal(calls.length, 5);
  const other = await open();
  mode = "ok";
  await infer(other);
  mode = "stale";
  await assert.rejects(infer(other), /inconsistent/);
  await assert.rejects(infer(other), /stopped/);
  mode = "wrongPrice";
  await assert.rejects(infer(await open()), /inconsistent/);
  await vault.clear();
  console.log("PayWord passed. Registration, two sequential WASM ticks, changed terms, lost response, stale receipt.");
} finally {
  await server.close();
}
