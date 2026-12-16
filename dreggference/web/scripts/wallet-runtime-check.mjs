// Offline startup and numeric decoding with a silent worker and the shipped inline vault.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { createServer } from "vite";

const server = await createServer({ server: { middlewareMode: true, hmr: false } });
try {
  const { objectNumber } = await server.ssrLoadModule("/src/api.ts");
  assert.equal(objectNumber({ n: "9".repeat(400) }, "n"), undefined);
  assert.equal(objectNumber({ n: "9".repeat(400), fallback: "3" }, "n", "fallback"), 3);
  assert.equal(objectNumber({ n: "17976931348623157" + "0".repeat(292) }, "n"), Number.MAX_VALUE);
  assert.equal(objectNumber({ n: Infinity }, "n"), undefined);
  const { freshAuctionSlot, SwapReview } = await server.ssrLoadModule("/src/swap-review.ts");
  const scope = new Uint8Array(32).fill(3);
  const status = value => ({ status: async () => ({ pool_scope: "03".repeat(32), ...value }) });
  await assert.rejects(freshAuctionSlot(status({ current_slot: -1 }), scope), /invalid auction slot/i);
  await assert.rejects(freshAuctionSlot(status({ current_slot: "9".repeat(400) }), scope), /invalid auction slot/i);
  await assert.rejects(freshAuctionSlot(status({ current_slot: 14 }), new Uint8Array(32)), /pool changed/i);
  await assert.rejects(freshAuctionSlot(status({}), scope), /no fresh/i);
  let rpcCalls = 0;
  globalThis.fetch = async () => { rpcCalls++; return Response.json({ result: 32 }); };
  await assert.rejects(freshAuctionSlot(status({ current_slot: null, rpc_url: "https://fixture.invalid" }), scope), /no fresh/i);
  assert.equal(await freshAuctionSlot(status({ current_slot: "32" }), scope), 32n);
  assert.equal(rpcCalls, 0);
  const store = {
    getItem(k) { return this[k] ?? null; },
    setItem(k, v) { this[k] = v; },
    removeItem(k) { delete this[k]; },
  };
  const owner = new Uint8Array(32).fill(1);
  const pending = new SwapReview(scope, owner, store);
  const id = "01".repeat(32);
  pending.begin(id, null);
  assert.equal(new SwapReview(scope, owner, store).current(), id);
  assert.equal(new SwapReview(owner, scope, store).current(), null);
  assert.throws(() => pending.begin("02".repeat(32), null), /review/);
  pending.filled("02".repeat(32));
  assert.equal(pending.current(), id);
  pending.filled(id);
  assert.equal(pending.current(), null);
  const { VaultWasm } = await server.ssrLoadModule("/src/vault.ts");
  globalThis.document = { baseURI: "http://localhost/" };
  globalThis.crossOriginIsolated = true;
  const workers = [];
  globalThis.Worker = class {
    constructor() { this.terminated = false; workers.push(this); }
    postMessage(init) {
      assert.equal(init.type, "init");
      this.late = this.onmessage;
    }
    terminate() { this.terminated = true; }
  };
  const bytes = readFileSync("public/dreggfi_vault.wasm");
  let fetches = 0;
  globalThis.fetch = async () => {
    fetches++;
    return new Response(bytes, { headers: { "Content-Type": "application/wasm" } });
  };
  const warn = console.warn;
  const warnings = [];
  console.warn = (...args) => warnings.push(args);
  try {
    const vault = await VaultWasm.load({ threads: 2, startupTimeoutMs: 2000 });
    assert.equal(workers.length, 1);
    assert.equal(workers[0].terminated, true);
    assert.equal(workers[0].onmessage, null);
    workers[0].late({ data: { type: "ready", threads: 2, workers: 6, simd128: true } });
    assert.equal(vault.prover.mode, "st");
    assert.equal(fetches, 1);
    assert.equal(warnings.length, 1);
    assert.match(warnings[0][1].message, /threaded vault failed to start/);
    vault.dispose();
  } finally { console.warn = warn; }
  let aborted = false;
  globalThis.fetch = (_url, { signal }) => new Promise((_resolve, reject) => {
    signal.addEventListener("abort", () => { aborted = true; reject(signal.reason); });
  });
  await assert.rejects(VaultWasm.load({ threads: 1, startupTimeoutMs: 5 }), /single-threaded vault failed to start/);
  assert.equal(aborted, true);
  await assert.rejects(VaultWasm.load({ threads: 1, startupTimeoutMs: Infinity }), /Invalid vault/);
  console.log("Silent worker, inline fallback, late response, inline abort and finite numbers passed.");
} finally { await server.close(); }
