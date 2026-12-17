// Run in a standalone Node process. No network, real wallet or model needed.
// Exercise failure boundaries independently of the full GPU integration test.
import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { createServer } from "vite";
import { readFileSync } from "node:fs";
import { hash, simulatePayment } from "./buyer-payment-fixture.mjs";
import {
  OPERATOR, STRANGER_SEED, offerTerms, readyReport, registryReply, rpcUrl, signOffers, siteSolana,
} from "./offer-fixture.mjs";

const server = await createServer({server:{host:"127.0.0.1", hmr:false}, optimizeDeps:{noDiscovery:true}});
const { buy, listOrders, signedReceipt, projection } = await server.ssrLoadModule("/src/buyer/session.ts");
const pins = (await server.ssrLoadModule("/src/flows/service-pins.json")).default;
const one = await simulatePayment(server, 1);
const four = await simulatePayment(server, 4);
await server.close();
globalThis.location = new URL("https://fi-demo.dregg.pro");
globalThis.document = { baseURI: "https://fi-demo.dregg.pro/" };
// Ready reports carry offers signed when they are served: by the enrolled fixture operator, by a
// second enrolled operator (`changed`), by a key the registry does not hold (`pin`), on other
// terms (`price`) or issued a minute ago (`stale`). The registry reads and the vault module are
// served below (scripts/offer-fixture.mjs).
const solana = siteSolana();
const endpoint = "wss://fi-demo.dregg.pro/bonsai";
const registry = signOffers([], { solana });
const second = { ...OPERATOR, seed: "6b".repeat(57), operator: "2e".repeat(32) };
const registries = [registry, signOffers([], { solana, operator: second })];
const vaultModule = readFileSync(new URL("../public/dreggfi_vault.wasm", import.meta.url));
function signedOffer(fault, offers) {
  const now = Math.floor(Date.now() / 1000);
  const stale = fault === "stale";
  const terms = offerTerms(pins, solana.pool_id, now - (stale ? 60 : 0), stale ? 120 : 60);
  if (fault === "pin") terms.seed = STRANGER_SEED;
  if (fault === "price") terms.unit_price = "2";
  const operator = fault === "changed" && offers === 2 ? second : OPERATOR;
  return readyReport(signOffers([terms], { solana, operator }).offers[0], now);
}
// The vault module and the registry reads, or undefined for a request to the worker.
function served(url, init) {
  if (url.endsWith("/dreggfi_vault.wasm"))
    return new Response(vaultModule, { headers: { "Content-Type": "application/wasm" } });
  if (url !== rpcUrl(solana)) return;
  const { id, method, params } = JSON.parse(init.body);
  const result = registryReply(registries, method, params, { solana });
  assert.notEqual(result, undefined, "Unexpected Solana request " + method);
  return Response.json({ jsonrpc: "2.0", id, result });
}
const bytes = hex => Buffer.from(hex, "hex");
const tickBytes = n => Buffer.of(n, 0, 0, 0);
if (!navigator.locks) Object.defineProperty(navigator, "locks", {
  value: { request: (_, options, work) => work({}) },
});
const failure = {
  cap: /exceeds/, stale: /expired/, pin: /does not confirm/, price: /differ/, stop: /aborted/,
  terms: /disagree/, admit: /group 0/, nonce: /session mismatch/,
  word: /voucher/, skip: /voucher/, missing: /Missing projection/, swap: /does not match/,
  storage: /Disk full/, wrong: /group 1/, malformed: /Invalid worker reply/,
  result: /another lease/, drop: /connection closed/, changed: /changed between leases/, unfinished: /Incomplete/,
  seed: /private opening/, repeated: /Repeated reservation/, interrupted: /aborted/,
  text: /Invalid worker reply/, large: /upload exceeded/, staleRecord: /Unverified continuation/,
  workerExit: /Worker exited/,
};

function testStore(fault) {
  const records = new Map();
  return {
    async keys(prefix) { return [...records.keys()].filter(k => k.startsWith(prefix)); },
    async read(id) { return records.get(id)?.slice(); },
    async write(id, data, once) {
      if (fault === "storage" && id.startsWith("session.group.")) throw Error("Disk full");
      assert(!once || !records.has(id));
      records.set(id, data.slice());
    },
  };
}

// Recreate only wire framing. The real signer and decoder run in
// buyer-session-check.mjs. These receipts MUST fail signature rechecking.
function receipts(prefix, tick) {
  return Array.from({ length: 24 }, (_, i) => {
    const rc = Buffer.alloc(4450);
    const seq = (tick - 1) * 24 + i + 1;
    const matrix = (seq - 1) % 96;
    rc.writeBigUInt64LE(BigInt(matrix), 32);
    rc.set(bytes(registry.worker_ed448_pk), 144);
    const sr = rc.subarray(315);
    sr.set(prefix.subarray(64, 96));
    sr.set(bytes(registry.worker_ed448_pk), 32);
    sr.writeBigUInt64LE(1n, 89);
    sr.writeUInt32LE(matrix, 97);
    sr.writeUInt32LE(1, 101);
    sr.writeBigUInt64LE(BigInt(seq), 105);
    sr.set(bytes(registry.worker_mldsa44_hash), 257);
    return rc;
  });
}

async function run(fault, tokens = 1) {
  const storage = testStore(fault);
  const ctrl = new AbortController();
  const stats = { funded: [], offers: 0, vouchers: 0, sockets: 0 };
  let nonce, prefix, last;
  let started, resume, delayedLease;
  const funding = new Promise(resolve => { started = resolve; });
  const approval = new Promise(resolve => { resume = resolve; });
  globalThis.fetch = async (url, options) => {
    const other = served(String(url), options);
    if (other) return other;
    assert.equal(url, location.origin + "/v1/inference/offer");
    assert.equal(options.cache, "no-store");
    assert.equal(options.credentials, "omit");
    assert.equal(options.redirect, "error");
    assert.equal(options.referrerPolicy, "no-referrer");
    stats.offers++;
    return Response.json(signedOffer(fault, stats.offers));
  };
  globalThis.WebSocket = class {
    static OPEN = 1;
    readyState = 1;
    constructor(url) {
      assert([endpoint + "/control", endpoint + "/compute"].includes(url));
      stats.sockets++;
      this.control = url.endsWith("/control");
      this.first = true;
      queueMicrotask(() => this.onopen());
    }
    close() { this.readyState = 3; }
    send(data) {
      const frame = new Uint8Array(data);
      const reply = (...bytes) => queueMicrotask(() => this.onmessage({ data: Uint8Array.from(bytes).buffer }));
      if (this.first) {
        this.first = false;
        if (this.control) {
          if (nonce) assert.notDeepEqual(frame.slice(-32), nonce);
          nonce = frame.slice(-32);
          assert.deepEqual(frame.slice(0, -32), last.grant);
          if (fault === "admit") return reply(1);
          return reply(0);
        }
        assert.deepEqual(frame, nonce);
        return;
      }
      if (!this.control) {
        assert(frame.length <= 65536);
        if (frame.length < 65536) {
          if (fault === "text") return queueMicrotask(() => this.onmessage({ data: "invalid" }));
          reply(1, 2, 3);
          reply(4);
        }
        return;
      }
      stats.vouchers++;
      const tick = frame[72];
      if (fault === "drop" && tick === 4) return queueMicrotask(() => this.onclose());
      if (fault === "malformed") return reply(tick, 0);
      reply(fault === "wrong" ? 0 : tick);
    }
  };

  const runtime = {
    dispose() {},
    async buy(_, requested, buyerPins, handlers) {
      assert.equal(requested, tokens);
      assert.equal(buyerPins.ed448, registry.worker_ed448_pk);
      if (fault === "workerExit") {
        delayedLease = handlers.lease();
        await funding;
        throw Error("Worker exited while waiting for approval.");
      }
      let previous = Buffer.alloc(32), result;
      for (let offset = 0; offset < requested; offset += 4) {
        const local = await handlers.lease();
        assert.deepEqual(local.subarray(0, 224), prefix);
        await handlers.open();
        if (fault === "nonce") local[230] ^= 1;
        await handlers.write(local.subarray(224, 243));
        if (fault === "large") await handlers.write(Buffer.concat([local.subarray(243), Buffer.alloc(4194305)]));
        await handlers.write(Buffer.concat([local.subarray(243), Buffer.alloc(65537)]));
        for (const arr of [[1], [2, 3], [4]]) assert.deepEqual(await handlers.read(arr.length), Uint8Array.from(arr));
        const cap = prefix[192];
        const domain = hash("DRGPWDOM/1", prefix.subarray(192,216), prefix.subarray(96,160));
        const tag = hash("DRGPAYW/v1", prefix.subarray(160,192), domain);
        for (let tick = 1; tick <= cap; tick++) {
          let word = prefix.subarray(0,32);
          for (let j = tick; j < cap; j++) word = hash("DRGPW12\x01", domain, word);
          const frame = Buffer.concat([Buffer.from("DTIK0001"), tag, prefix.subarray(32,64), tickBytes(tick), word]);
          if (fault === "word") frame[76] ^= 1;
          if (fault === "skip") frame[72]++;
          const pairs = receipts(prefix, tick);
          if (fault === "missing") pairs.pop();
          if (fault === "swap") pairs[0][315] ^= 1;
          if (tick % 4 === 0) {
            const tokens = Array(offset + tick / 4 + 1).fill(51);
            const text = "private continuation";
            const leaf = [...prefix.subarray(64, 96)];
            if (fault === "result") leaf[0] ^= 1;
            const record = Buffer.from(JSON.stringify({ tokens, text, leaf, previous: [...previous], target: requested }));
            const pin = createHash("sha256").update(record).digest();
            if (fault === "staleRecord") pin[31] ^= 1;
            previous = pin;
            result = { tokens, text, record, pin };
          }
          assert.equal(await handlers.tick(frame, tick % 4 ? undefined : result, pairs), tick);
        }
        await handlers.close();
        if (fault === "unfinished") return result;
        await handlers.done();
      }
      return result;
    },
  };
  const req = {
    runtime, prompt:"private prompt", tokens, maxLamports: fault === "cap" ? 3 : tokens * 4, storage,
    signal:ctrl.signal,
    onProgress(order) {
      if (fault === "stop" && order.phase === "funding") ctrl.abort();
      if (fault === "interrupted" && order.leases[0]?.authorized === 1) ctrl.abort();
    },
    async fund({offset, count}) {
      if (fault === "workerExit") {
        started();
        await approval;
      }
      stats.funded.push([offset,count]);
      last = count === 1 ? one : four;
      prefix = last.prefix;
      const result = structuredClone(last);
      if (fault === "terms") result.prefix[200]++;
      if (fault === "seed") result.prefix[0]++;
      return result;
    },
  };
  if (fault) await assert.rejects(buy(req), failure[fault]);
  else await buy(req);
  if (delayedLease) {
    resume();
    await assert.rejects(delayedLease, /aborted/);
  }
  const [order] = await listOrders(storage);
  assert(!JSON.stringify(order ?? {}).includes(req.prompt));
  assert.equal(order?.phase, fault === "cap" ? undefined : fault ? "stopped" : "complete");
  return { storage, order, ...stats };
}

for (const fault of ["cap", "stale", "pin", "price", "stop"])
  assert.deepEqual((await run(fault)).funded, []);
for (const fault of ["terms", "seed", "admit", "nonce", "word", "skip", "missing", "swap", "storage", "text", "interrupted", "large"])
  assert.equal((await run(fault)).vouchers, 0);
for (const fault of ["wrong", "malformed"])
  assert.equal((await run(fault)).vouchers, 1);
assert.equal((await run("result")).vouchers, 3);
assert.equal((await run("staleRecord")).vouchers, 3);
assert.equal((await run("repeated", 8)).sockets, 2);
assert.equal((await run("workerExit")).sockets, 0);
for (const fault of ["drop", "changed", "unfinished"]) {
  const partial = await run(fault, 5);
  assert.deepEqual(partial.funded, [[0, 4]]);
  assert.equal(partial.order.leases[0].acknowledged, fault === "drop" ? 3 : 16);
  assert.equal(partial.order.result.tokens.length, fault === "drop" ? 2 : 5);
}
const { order, storage, funded, vouchers, sockets, offers } = await run("", 5);
assert.deepEqual(funded, [[0,4], [4,1]]);
assert.equal(vouchers, 20);
assert.equal(sockets, 4);
assert.equal(offers, 2);
assert.equal(order.result.tokens.length, 6);
const report = await signedReceipt(storage, order);
assert.equal(report.receipts.length, 480);
assert.ok(report.receipts.every(x => Buffer.from(x, "base64").length === 4450));
assert(!JSON.stringify(report).includes("private"));
await assert.rejects(projection(storage, order, 0), /signature/);
await assert.rejects(projection(storage, order, 480), /No such/);
console.log("Buyer session controls passed, including lost fourth ACK, 2 leases, 20 groups, 480 receipts.");
