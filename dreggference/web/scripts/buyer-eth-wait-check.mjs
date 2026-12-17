// No wallet, GPU, network, or real clock delays. The real buyer constructs
// the private lease. The provider simulates the escrow's public ABI only.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { execFileSync } from "node:child_process";
import { fileURLToPath } from "node:url";
import { keccak_256 } from "@noble/hashes/sha3.js";
import { createServer } from "vite";
import { PAYEE, offerTerms, readyReport, registryReply, rpcUrl, signOffers, siteSolana } from "./offer-fixture.mjs";

const hex = bytes => "0x" + Buffer.from(bytes).toString("hex");
const digest = bytes => hex(keccak_256(bytes));
const word = n => BigInt(n).toString(16).padStart(64, "0");
const qty = n => "0x" + n.toString(16);
const bytecode = Buffer.of(1, 2, 3, 4);
const p12 = readFileSync("../evm/artifacts/Zku1SemVmVerifier.bin");
const server = await createServer({ server: { host: "127.0.0.1", hmr: false }, optimizeDeps: { noDiscovery: true } });
const deployment = (await server.ssrLoadModule("/src/flows/eth-service-pins.json")).default;
// One operator's escrow and voucher signer, named by its offers. The installed pins carry only the
// escrow code: that of the simulated escrow bytecode, which has no immutables.
const ESCROW = "0x" + "11".repeat(20), WORKER = "0x" + "22".repeat(20);
deployment.escrow_code = { masked_hash: digest(bytecode), immutables: [] };
const model = (await server.ssrLoadModule("/src/flows/service-pins.json")).default;
const { pool: _solanaPool, ...terms } = model;
const s = deployment.service = { ...terms, network: "ethereum-sepolia", chain_id: 11155111,
  p12: "0x" + "33".repeat(20), unit_price: "1000000000000" };
const opted = process.argv.includes("--early");
if (opted) s.early_ticks = 4;
const { ethStatus } = await server.ssrLoadModule("/src/buyer/eth-payment.ts");
const { buy, listOrders } = await server.ssrLoadModule("/src/buyer/session.ts");
const { waitForOffer } = await server.ssrLoadModule("/src/buyer/session-transport.ts");
const { selector } = await server.ssrLoadModule("/src/buyer/evm-lease.ts");
const { report } = await server.ssrLoadModule("/src/inference-offer.ts");
await server.close();

const payer = "0x" + "12".repeat(20);
const tx = "0x" + "34".repeat(32);
const refundHash = "0x" + "d9".repeat(32);
const blockHash = "0x" + "56".repeat(32);
const event = digest(Buffer.from("Opened(bytes32,address,uint64,uint64)"));
const values = new Map(["p12", "worker", "workerOwner", "modelSha256", "weiPerTick"].map((name, i) =>
  [selector(name + "()"), "0x" + word([s.p12, WORKER, "0x" + PAYEE, "0x" + s.model_sha256, s.unit_price][i])]));

const epoch = 1_800_000_000;
const minute = 60_000;
let clock;
Date.now = () => epoch * 1000 + clock;
const realTimeout = globalThis.setTimeout;
globalThis.setTimeout = (run, ms, ...args) => {
  // Channel.open() and Channel.exchange() have real race timers. Only the
  // polling delays are simulated. Successful WSS calls clear their timers.
  if (ms === 15_000 || ms === 90_000) return realTimeout(run, ms, ...args);
  clock += ms;
  queueMicrotask(run);
  return 0;
};
globalThis.location = new URL("https://fi-demo.dregg.pro");
if (!navigator.locks) Object.defineProperty(navigator, "locks", {
  value: { request: (_, options, work) => work({}) },
});
// Ready reports carry offers the fixture operator signs at the simulated second, on the installed
// terms or with `settlement` changed; the page's registry reads and its vault module are served
// here too (scripts/offer-fixture.mjs).
const solana = siteSolana();
const sessions = ["wss://fi-demo.dregg.pro/eth/bonsai"];
const registry = signOffers([], { solana, sessions });
const signed = new Map();
const offer = (settlement = {}) => {
  const now = Math.floor(Date.now() / 1000);
  const terms = offerTerms(s, { escrow: ESCROW, worker: WORKER }, now);
  terms.settlement = { ...terms.settlement, ...settlement };
  const key = JSON.stringify(terms);
  if (!signed.has(key)) signed.set(key, signOffers([terms], { solana, sessions }).offers[0]);
  return Response.json(readyReport(signed.get(key), now));
};
const vaultModule = readFileSync(new URL("../public/dreggfi_vault.wasm", import.meta.url));
globalThis.document = { baseURI: "https://fi-demo.dregg.pro/" };
// The vault module and the registry reads, or undefined for a request to the worker.
function served(url, init) {
  if (url.endsWith("/dreggfi_vault.wasm"))
    return new Response(vaultModule, { headers: { "Content-Type": "application/wasm" } });
  if (url !== rpcUrl(solana)) return;
  const { id, method, params } = JSON.parse(init.body);
  const result = registryReply(registry, method, params, { solana });
  assert.notEqual(result, undefined, "Unexpected Solana request " + method);
  return Response.json({ jsonrpc: "2.0", id, result });
}
// Accept one offer through the vault module on real timers: its startup deadline is no polling
// delay, and the module stays loaded for every later check.
clock = 0;
const simulated = globalThis.setTimeout;
globalThis.setTimeout = realTimeout;
globalThis.fetch = async (url, init) => served(String(url), init);
assert.equal((await report(await offer().json(), s)).state, "ready");
globalThis.setTimeout = simulated;

function opening(data) {
  const nonce = data.slice(10, 74), root = data.slice(74, 138);
  const scope = digest(Buffer.from(
    Buffer.from("DRGFI/ETH/DTIK/v1").toString("hex").padEnd(64, "0") +
      word(s.chain_id) + word(ESCROW) + word(payer) + word(WORKER) + PAYEE +
      s.model_sha256 + nonce + word(s.unit_price), "hex"));
  const channel = digest(Buffer.from(scope.slice(2) + root, "hex"));
  return { scope, channel, root, expiry: data.slice(-64) };
}

async function exercise(mode) {
  clock = 0;
  const controller = new AbortController();
  const tokens = mode === "larger" ? 2 : 1;
  const ticks = tokens * 4;
  const early = mode === "early" || mode === "expiredOffer";
  let deposit, reads = 0, refunding = false, refundSent = false;
  const db = new Map(), seen = [];
  const storage = {
    read: key => db.get(key)?.slice(),
    keys: prefix => [...db.keys()].filter(k => k.startsWith(prefix)),
    write(key, data, once) {
      if (once) assert(!db.has(key));
      db.set(key, data.slice());
    },
  };
  let lease, sends = 0, receiptReads = 0, lagged = false, stalled = false, admitted = 0, opened = 0;
  const maturity = mode === "late" ? 54 * minute : 17 * minute;
  const provider = { async request({ method, params }) {
    const [arg] = params;
    switch (method) {
      case "eth_chainId": return qty(s.chain_id);
      case "eth_accounts": return [payer];
      case "eth_getCode": return hex(arg === ESCROW ? bytecode : p12);
      case "eth_getBlockByNumber": {
        if (arg === "safe" && mode === "finalized") throw Error("Safe unavailable");
        const lag = clock < maturity || mode === "timeout";
        const height = arg === "safe" || arg === "finalized" ? (lag ? 99 : refundSent ? 101 : 100)
          : arg === "latest" ? (sends ? 200 : 99) : Number(BigInt(arg));
        return { number: qty(height), hash: blockHash,
          timestamp: qty(epoch + (arg === "latest" ? Math.floor(clock / 1000) : 0)) };
      }
      case "eth_call":
        if (arg.value) return opening(arg.data).channel;
        if (values.has(arg.data)) return values.get(arg.data);
        assert.equal(arg.data, selector("leases(bytes32)") + lease.channel.slice(2));
        if (!stalled) { stalled = true; throw Error("Slow publication"); }
        if (mode === "expiredOffer" && reads === 2) clock += 61_000;
        const tail = refunding ? word(1) + word(1) + word(Number(refundSent)) : word(0).repeat(3);
        return "0x" + word(payer) + word(mode === "badState" ? 8 : ticks) + lease.expiry + lease.scope.slice(2) + lease.root + tail;
      case "eth_sendTransaction":
        if (refunding) {
          assert(!refundSent);
          assert.equal(arg.value, "0x0");
          assert.equal(arg.data, selector("refund(bytes32)") + lease.channel.slice(2));
          refundSent = true;
          return refundHash;
        }
        sends++;
        deposit = arg;
        assert.equal(sends, 1);
        assert.equal(arg.to, ESCROW);
        assert.equal(arg.value, qty(BigInt(s.unit_price) * BigInt(ticks)));
        lease = opening(arg.data);
        assert.equal(lease.expiry, word(epoch + 7200));
        if (mode === "lost") throw Error("Lost wallet response");
        return tx;
      case "eth_getTransactionByHash":
        reads++;
        assert.equal(arg, tx);
        return { ...deposit, hash: tx, blockHash: mode === "reorg" ? tx : blockHash, blockNumber: qty(100),
          from: mode === "badSender" ? WORKER : payer, value: mode === "badValue" ? "0x1" : deposit.value,
          input: mode === "badInput" ? "0x1234" : deposit.data };
      case "eth_getTransactionReceipt":
        if (arg === refundHash) return { transactionHash: refundHash, to: ESCROW, from: payer,
          status: "0x1", blockNumber: qty(101), blockHash, logs: [] };
        assert.equal(arg, tx);
        receiptReads++;
        if (clock < minute) return null;
        if (clock >= 10 * minute && !lagged) { lagged = true; throw Error("RPC rate limited"); }
        return { transactionHash: tx, to: ESCROW, from: payer, status: mode === "failed" ? "0x0" : "0x1",
          blockNumber: qty(100), blockHash: mode === "reorg" ? tx : blockHash, logs: [{ address: ESCROW,
            topics: [event, lease.channel, "0x" + word(payer)], data: "0x" + word(mode === "badEvent" ? 8 : ticks) + lease.expiry }] };
      default: throw Error("Unexpected call " + method);
    }
  } };
  globalThis.fetch = async (url, init) => {
    const other = served(String(url), init);
    if (other) return other;
    if (mode === "onlyWorker") return offer({ early_ticks: 4 });
    if (mode === "onlyBuyer" || (sends && mode === "revoked")) return offer({ early_ticks: 0 });
    if (sends && mode === "changed") return offer({ escrow: payer });
    if (sends && mode === "busy" && clock < maturity + minute)
      return Response.json({ version: 2, status: "busy", available: false, observed_unix_s: Math.floor(Date.now() / 1000) });
    return offer();
  };
  globalThis.WebSocket = class {
    static OPEN = 1;
    readyState = 1;
    constructor(url) {
      assert(early ? clock < maturity : clock >= maturity);
      if (url.endsWith("/compute")) opened++;
      queueMicrotask(() => this.onopen());
    }
    send(bytes) {
      const grant = JSON.parse(Buffer.from(bytes.slice(0, -32)).toString());
      assert.equal(grant.channel, lease.channel);
      assert.equal(Object.hasOwn(grant, "fundingTx"), early);
      if (early) assert.equal(grant.fundingTx, tx);
      admitted++;
      queueMicrotask(() => this.onmessage({ data: Uint8Array.of(0).buffer }));
    }
    close() { this.readyState = 3; }
  };
  const runtime = {
    dispose() {},
    async buy(_, count, keys, handlers) {
      const prefix = await handlers.lease();
      assert.equal(hex(prefix.slice(64, 96)), lease.channel);
      await handlers.open();
      throw Error("Test reached compute");
    },
  };
  const error = ({ onlyBuyer: /differ/, revoked: /differ/, badInput: /included transaction/, badSender: /included transaction/, badValue: /included transaction/,
    badEvent: /event mismatch/, badState: /lease differs/, reorg: /reorg/, changed: /differ/, failed: /failed or mismatched/, lost: /Lost wallet/, stop: /aborted/, timeout: /timed out/ })[mode];
  await assert.rejects(buy({
    runtime, prompt: "private prompt", tokens, payer: { address: payer, provider },
    maxWei: BigInt(s.unit_price) * BigInt(ticks), signal: controller.signal, storage,
    onProgress(order) {
      const progress = order.leases[0]?.confirmation;
      if (progress) seen.push(progress);
      if (mode === "stop" && progress?.included) controller.abort();
    },
  }), error ?? /Test reached compute/);
  if (mode === "onlyBuyer") {
    assert.equal(sends, 0);
    assert.equal(admitted, 0);
    return [mode, clock / 1000, sends, receiptReads, opened];
  }
  assert.equal(sends, 1);
  assert.equal(admitted, error ? 0 : 1);
  assert.equal(opened, admitted);
  const [order] = await listOrders(storage, true);
  assert.equal(order.leases.length, 1);
  assert.equal(order.leases[0].signature, mode === "lost" ? "" : tx);
  assert.equal([...db.keys()].filter(key => key.startsWith("eth.deposit.")).length, 1);
  assert.equal(!!order.leases[0].admittedOnInclusion, early);
  if (early) {
    assert(reads && stalled && clock < maturity);
    if (mode === "expiredOffer") assert(reads >= 3 && clock > 2 * minute);
    const computeTime = clock;
    refunding = true;
    globalThis.window = { ethereum: provider };
    const status = await ethStatus(storage, order.orderId, 0, controller.signal);
    assert.equal(await status.refund(), refundHash);
    assert(clock >= maturity && refundSent);
    return [mode, computeTime / 1000, sends, receiptReads, opened, "refund after", clock / 1000];
  }
  if (!error) {
    assert.equal(reads, 0);
    assert(lagged && stalled && receiptReads < 200);
    if (mode === "busy") assert(seen.some(p => p.waitingForWorker && p.elapsed >= 18 * 60));
    assert(seen.some(p => !p.included) && seen.some(p => p.retrying));
    assert(seen.some(p => p.included === "100" && p.head?.height === "99" &&
      p.head.kind === (mode === "finalized" ? "finalized" : "safe")));
    // A busy worker can delay the offer by another minute, plus backoff
    // for both the receipt and the lease response after that offer.
    assert(clock >= maturity && clock <= maturity + minute * (mode === "busy" ? 3 : 2));
  }
  if (mode === "timeout") assert.equal(clock, 58 * minute);
  return [mode, clock / 1000, sends, receiptReads, opened];
}
for (const mode of opted
  ? ["early", "expiredOffer", "larger", "busy", "onlyBuyer", "revoked", "badInput", "badSender", "badValue", "badEvent", "badState", "reorg"]
  : ["safe", "finalized", "late", "busy", "changed", "timeout", "lost", "stop", "failed", "onlyWorker"])
  console.log("mode, elapsed seconds, deposits, receipt reads, compute sockets", await exercise(mode));

clock = 0;
let calls = 0;
globalThis.fetch = async (url, init) => {
  const other = served(String(url), init);
  if (other) return other;
  calls++;
  if (calls === 4) throw Error("Gateway unavailable");
  if (calls === 5) return new Response(null, { status: 503 });
  if (clock < 16 * minute) return Response.json({ version: 2, status: "settlement_pending",
    available: false, observed_unix_s: Math.floor(Date.now() / 1000) });
  return offer();
};
assert.equal((await waitForOffer(true, new AbortController().signal, s)).network, s.network);
assert(clock >= 16 * minute && calls < 60);
console.log("Continuation received fresh offer after", clock / 1000, "seconds");

// A second module graph simulates a separately installed, opted-in build.
if (!opted) execFileSync(process.execPath, [fileURLToPath(import.meta.url), "--early"], { stdio: "inherit" });
